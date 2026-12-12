import asyncio
import json
import multiprocessing
import os
import resource
import struct
import sys
import time

from .params import get
from .protocol import Coordinator, RoundRecord, SignerEndpoint
from .scheme import KeyShare

HEADER = struct.Struct(">I")
CONTROL_STATS = 0xF0
CONTROL_STOP = 0xF1


class Link:
    def __init__(self, latency_ms=0.0, bandwidth_mbps=0.0):
        self.latency_ms = float(latency_ms)
        self.bandwidth_mbps = float(bandwidth_mbps)

    def delay(self, nbytes):
        seconds = self.latency_ms / 1000.0
        if self.bandwidth_mbps > 0:
            seconds += 8.0 * nbytes / (self.bandwidth_mbps * 1e6)
        return seconds

    def as_dict(self):
        return {"latency_ms": self.latency_ms, "bandwidth_mbps": self.bandwidth_mbps}


def peak_rss_bytes():
    value = resource.getrusage(resource.RUSAGE_SELF).ru_maxrss
    return int(value) if sys.platform == "darwin" else int(value) * 1024


async def read_frame(reader):
    (length,) = HEADER.unpack(await reader.readexactly(HEADER.size))
    return await reader.readexactly(length)


async def write_frame(writer, payload, link=None):
    if link is not None:
        wait = link.delay(len(payload) + HEADER.size)
        if wait > 0:
            await asyncio.sleep(wait)
    writer.write(HEADER.pack(len(payload)) + payload)
    await writer.drain()


def make_endpoint(share, behaviour):
    from .adversary import BadOpeningEndpoint, BadResponseEndpoint, SilentEndpoint
    if behaviour == "bad_opening":
        return BadOpeningEndpoint(share)
    if behaviour == "bad_response":
        return BadResponseEndpoint(share)
    if behaviour == "withheld_opening":
        return SilentEndpoint(share, 2)
    return SignerEndpoint(share)


async def _serve(blobs, behaviours, link, ports_out):
    from .sampler import base_sampler
    base_sampler("w")
    base_sampler("t")
    endpoints = {}
    for blob in blobs:
        share = KeyShare.decode(blob)
        share.vk.a_hat
        share.vk.tr
        share.s_hat
        endpoints[share.index] = make_endpoint(share, behaviours.get(share.index))
    stats = {i: [] for i in endpoints}
    remaining = [len(endpoints)]
    done = asyncio.Event()
    servers = []
    ports = {}

    def make_handler(index, endpoint):
        async def handler(reader, writer):
            try:
                while True:
                    data = await read_frame(reader)
                    if data[0] == CONTROL_STATS:
                        body = json.dumps({"party": index, "records": stats[index],
                                           "peak_rss": peak_rss_bytes(),
                                           "hosted": len(endpoints)}).encode()
                        await write_frame(writer, body)
                        continue
                    if data[0] == CONTROL_STOP:
                        break
                    begin = time.perf_counter_ns()
                    reply = endpoint.handle(data)
                    elapsed = time.perf_counter_ns() - begin
                    stats[index].append([data[0], elapsed, len(data),
                                         0 if reply is None else len(reply)])
                    if reply is not None:
                        await write_frame(writer, reply, link)
            except (asyncio.IncompleteReadError, ConnectionError):
                pass
            finally:
                writer.close()
                remaining[0] -= 1
                if remaining[0] == 0:
                    done.set()
        return handler

    for index, endpoint in endpoints.items():
        server = await asyncio.start_server(make_handler(index, endpoint), "127.0.0.1", 0)
        ports[index] = server.sockets[0].getsockname()[1]
        servers.append(server)
    ports_out.put(ports)
    await done.wait()
    for server in servers:
        server.close()


def worker_main(blobs, behaviours, link, ports_out):
    asyncio.run(_serve(blobs, behaviours, link, ports_out))


class NetworkTransport:
    def __init__(self, ports, link, timeout):
        self.link = link
        self.timeout = timeout
        self.loop = asyncio.new_event_loop()
        self.connections = {}
        self.records = []
        self.loop.run_until_complete(self._connect(ports))

    async def _connect(self, ports):
        for index, port in ports.items():
            self.connections[index] = await asyncio.open_connection("127.0.0.1", port)

    async def _one(self, index, request, record):
        reader, writer = self.connections[index]
        await write_frame(writer, request, self.link)
        try:
            reply = await asyncio.wait_for(read_frame(reader), self.timeout)
        except asyncio.TimeoutError:
            reply = None
        record.bytes_in[index] = len(request)
        record.bytes_out[index] = 0 if reply is None else len(reply)
        return index, reply

    async def _exchange(self, number, requests):
        record = RoundRecord(number)
        start = time.perf_counter_ns()
        pairs = await asyncio.gather(*(self._one(i, r, record) for i, r in requests.items()))
        record.wall_ns = time.perf_counter_ns() - start
        self.records.append(record)
        return dict(pairs)

    def exchange(self, number, requests):
        return self.loop.run_until_complete(self._exchange(number, requests))

    async def _stats(self):
        out = {}
        for index, (reader, writer) in self.connections.items():
            writer.write(HEADER.pack(1) + bytes([CONTROL_STATS]))
            await writer.drain()
            out[index] = json.loads(await read_frame(reader))
        return out

    def stats(self):
        return self.loop.run_until_complete(self._stats())

    async def _close(self):
        for reader, writer in self.connections.values():
            try:
                writer.write(HEADER.pack(1) + bytes([CONTROL_STOP]))
                await writer.drain()
                writer.close()
            except ConnectionError:
                pass

    def close(self):
        self.loop.run_until_complete(self._close())
        self.loop.close()


def run_network(material, candidates, message, workers=None, link=None, behaviours=None,
                timeout=30.0, retry=False):
    link = link or Link()
    behaviours = behaviours or {}
    threshold = material.share(candidates[0]).threshold
    workers = max(1, min(workers or os.cpu_count() or 1, len(candidates)))
    groups = [candidates[w::workers] for w in range(workers)]
    context = multiprocessing.get_context("spawn")
    ports_out = context.Queue()
    processes = []
    launch = time.perf_counter()
    for group in groups:
        blobs = [material.share(i).encode() for i in group]
        process = context.Process(target=worker_main,
                                  args=(blobs, {i: behaviours.get(i) for i in group}, link,
                                        ports_out))
        process.start()
        processes.append(process)
    ports = {}
    for _ in processes:
        ports.update(ports_out.get(timeout=300))
    startup = time.perf_counter() - launch
    transport = NetworkTransport(ports, link, timeout)
    coordinator = Coordinator(material.vk, transport)
    begin = time.perf_counter()
    result = coordinator.sign(message, list(candidates), threshold)
    attempts = [result]
    if retry and result.status != "valid":
        excluded = set(result.silent) | set(result.cheaters)
        remaining = [i for i in candidates if i not in excluded]
        attempts.append(coordinator.sign(message, remaining, threshold))
    elapsed = time.perf_counter() - begin
    stats = transport.stats()
    transport.close()
    for process in processes:
        process.join(timeout=60)
        if process.is_alive():
            process.terminate()
    final = attempts[-1]
    return {
        "status": final.status,
        "valid": final.valid,
        "attempts": [a.as_dict() for a in attempts],
        "elapsed_s": elapsed,
        "startup_s": startup,
        "workers": workers,
        "link": link.as_dict(),
        "party_stats": {str(k): v for k, v in stats.items()},
    }
