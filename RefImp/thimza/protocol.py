import os
import time

import numpy as np

from .codec import DecodingError, EncodingOverflow
from .scheme import ABORT_FORMAT, REASONS, Abort, Signer, combine, commit, verify
from .xof import u16, u32

REQ1 = 0x01
REQ2 = 0x02
REQ3 = 0x03
CMT = 0x11
OPEN = 0x12
RESP = 0x13
ABORT = 0x7F

ROUND_OF_REQUEST = {REQ1: 1, REQ2: 2, REQ3: 3}


def encode_req1(message):
    return bytes([REQ1]) + u32(len(message)) + bytes(message)


def encode_req2(message, signers, commitments):
    return (bytes([REQ2]) + u32(len(message)) + bytes(message) + u16(len(signers))
            + b"".join(u16(j) for j in signers) + b"".join(commitments))


def encode_req3(signers, commitments, openings):
    return (bytes([REQ3]) + u16(len(signers)) + b"".join(u16(j) for j in signers)
            + b"".join(commitments) + b"".join(openings))


class Reader:
    def __init__(self, data):
        self.data = memoryview(data)
        self.offset = 0

    def take(self, n):
        if n < 0 or self.offset + n > len(self.data):
            raise DecodingError("truncated message")
        out = self.data[self.offset:self.offset + n].tobytes()
        self.offset += n
        return out

    def integer(self, n):
        return int.from_bytes(self.take(n), "little")

    def end(self):
        if self.offset != len(self.data):
            raise DecodingError("trailing bytes")


def decode_request(params, data):
    reader = Reader(data)
    kind = reader.integer(1)
    if kind == REQ1:
        message = reader.take(reader.integer(4))
        reader.end()
        return kind, (message,)
    if kind == REQ2:
        message = reader.take(reader.integer(4))
        count = reader.integer(2)
        signers = [reader.integer(2) for _ in range(count)]
        commitments = [reader.take(params.cmt_bytes) for _ in range(count)]
        reader.end()
        return kind, (message, signers, commitments)
    if kind == REQ3:
        count = reader.integer(2)
        signers = [reader.integer(2) for _ in range(count)]
        commitments = [reader.take(params.cmt_bytes) for _ in range(count)]
        openings = [reader.take(params.opening_bytes) for _ in range(count)]
        reader.end()
        return kind, (signers, commitments, openings)
    raise DecodingError("unknown request")


def decode_reply(params, data):
    if not data:
        raise DecodingError("empty reply")
    kind = data[0]
    payload = bytes(data[1:])
    expected = {CMT: params.cmt_bytes, OPEN: params.opening_bytes,
                RESP: params.response_bytes, ABORT: 1}
    if kind not in expected or len(payload) != expected[kind]:
        raise DecodingError("malformed reply")
    return kind, payload


class SignerEndpoint:
    def __init__(self, share, compact=False):
        self.signer = Signer(share, compact=compact)
        self.index = share.index
        self.params = share.params

    def on_req1(self, message):
        return bytes([CMT]) + self.signer.sign1(message)

    def on_req2(self, message, signers, commitments):
        return bytes([OPEN]) + self.signer.sign2(message, signers, commitments)

    def on_req3(self, signers, commitments, openings):
        return bytes([RESP]) + self.signer.sign3(signers, commitments, openings)

    def handle(self, data):
        try:
            kind, fields = decode_request(self.params, data)
            if kind == REQ1:
                return self.on_req1(*fields)
            if kind == REQ2:
                return self.on_req2(*fields)
            return self.on_req3(*fields)
        except Abort as abort:
            return bytes([ABORT, abort.code])
        except (DecodingError, ValueError, IndexError):
            return bytes([ABORT, ABORT_FORMAT])


class RoundRecord:
    def __init__(self, number):
        self.number = number
        self.compute_ns = {}
        self.bytes_in = {}
        self.bytes_out = {}
        self.wall_ns = 0
        self.coordinator_ns = 0

    def as_dict(self):
        return {"round": self.number, "wall_ns": self.wall_ns,
                "coordinator_ns": self.coordinator_ns,
                "compute_ns": {str(k): v for k, v in self.compute_ns.items()},
                "bytes_in": {str(k): v for k, v in self.bytes_in.items()},
                "bytes_out": {str(k): v for k, v in self.bytes_out.items()}}


class LocalTransport:
    def __init__(self, endpoints):
        self.endpoints = endpoints
        self.records = []

    def exchange(self, number, requests):
        record = RoundRecord(number)
        replies = {}
        start = time.perf_counter_ns()
        for i, request in requests.items():
            endpoint = self.endpoints[i]
            begin = time.perf_counter_ns()
            reply = endpoint.handle(request)
            record.compute_ns[i] = time.perf_counter_ns() - begin
            record.bytes_in[i] = len(request)
            record.bytes_out[i] = 0 if reply is None else len(reply)
            replies[i] = reply
        record.wall_ns = time.perf_counter_ns() - start
        self.records.append(record)
        return replies


class SessionResult:
    def __init__(self):
        self.status = "pending"
        self.round_reached = 0
        self.signers = []
        self.signature = None
        self.valid = None
        self.aborts = {}
        self.silent = []
        self.cheaters = []
        self.combine_ns = 0
        self.verify_ns = 0
        self.records = []

    def as_dict(self):
        return {"status": self.status, "round_reached": self.round_reached,
                "signers": self.signers, "valid": self.valid,
                "aborts": {str(k): REASONS.get(v, str(v)) for k, v in self.aborts.items()},
                "silent": self.silent, "cheaters": self.cheaters,
                "combine_ns": self.combine_ns,
                "verify_ns": self.verify_ns,
                "signature_bytes": None if self.signature is None else len(self.signature),
                "rounds": [r.as_dict() for r in self.records]}


class Coordinator:
    def __init__(self, vk, transport):
        self.vk = vk
        self.params = vk.params
        self.transport = transport

    def round_one(self, message, candidates):
        replies = self.transport.exchange(1, {i: encode_req1(message) for i in candidates})
        commitments = {}
        for i, reply in replies.items():
            if reply is None:
                continue
            kind, payload = decode_reply(self.params, reply)
            if kind == CMT:
                commitments[i] = payload
        return commitments

    def choose(self, commitments, threshold):
        return sorted(commitments)[:threshold]

    def requests_two(self, message, signers, commitments):
        request = encode_req2(message, signers, [commitments[j] for j in signers])
        return {i: request for i in signers}

    def requests_three(self, signers, commitments, openings):
        request = encode_req3(signers, [commitments[j] for j in signers],
                              [openings[j] for j in signers])
        return {i: request for i in signers}

    def collect(self, replies, kind, result):
        values = {}
        for i, reply in replies.items():
            if reply is None:
                result.silent.append(i)
                continue
            got, payload = decode_reply(self.params, reply)
            if got == ABORT:
                result.aborts[i] = payload[0]
            elif got == kind:
                values[i] = payload
        return values

    def identify(self, message, signers, commitments, openings):
        tr = self.vk.tr
        return [j for j in signers
                if commit(self.params, tr, message, j, openings[j]) != commitments[j]]

    def finish(self, message, signers, openings, responses, result):
        begin = time.perf_counter_ns()
        try:
            signature = combine(self.vk, message, signers, [openings[j] for j in signers],
                                [responses[j] for j in signers])
        except (DecodingError, EncodingOverflow):
            result.combine_ns = time.perf_counter_ns() - begin
            result.status = "rejected_at_combine"
            result.valid = False
            return result
        result.combine_ns = time.perf_counter_ns() - begin
        begin = time.perf_counter_ns()
        result.valid = verify(self.vk, message, signature)
        result.verify_ns = time.perf_counter_ns() - begin
        result.signature = signature
        result.status = "valid" if result.valid else "invalid_signature"
        return result

    def sign(self, message, candidates, threshold):
        result = SessionResult()
        message = bytes(message)
        commitments = self.round_one(message, candidates)
        result.round_reached = 1
        if len(commitments) < threshold:
            result.status = "too_few_commitments"
            return self._close(result)
        signers = self.choose(commitments, threshold)
        result.signers = signers
        begin = time.perf_counter_ns()
        requests = self.requests_two(message, signers, commitments)
        build = time.perf_counter_ns() - begin
        replies = self.transport.exchange(2, requests)
        self.transport.records[-1].coordinator_ns = build
        result.round_reached = 2
        openings = self.collect(replies, OPEN, result)
        if len(openings) < len(signers):
            result.status = "aborted_round_2"
            return self._close(result)
        begin = time.perf_counter_ns()
        requests = self.requests_three(signers, commitments, openings)
        build = time.perf_counter_ns() - begin
        replies = self.transport.exchange(3, requests)
        self.transport.records[-1].coordinator_ns = build
        result.round_reached = 3
        responses = self.collect(replies, RESP, result)
        if len(responses) < len(signers):
            result.status = "aborted_round_3"
            result.cheaters = self.identify(message, signers, commitments, openings)
            return self._close(result)
        self.finish(message, signers, openings, responses, result)
        return self._close(result)

    def _close(self, result):
        result.records = list(self.transport.records)
        self.transport.records.clear()
        return result


def local_session(material, message, signers, endpoint_factory=None):
    factory = endpoint_factory or (lambda share: SignerEndpoint(share))
    endpoints = {i: factory(material.share(i)) for i in signers}
    coordinator = Coordinator(material.vk, LocalTransport(endpoints))
    return coordinator.sign(message, list(signers), material.share(signers[0]).threshold)


def summarize(records, parties=None):
    out = []
    for record in records:
        keys = [k for k in record.compute_ns if parties is None or k in parties]
        times = np.array([record.compute_ns[k] for k in keys], dtype=np.float64) / 1e6
        out.append({
            "round": record.number,
            "parties": len(keys),
            "median_ms": float(np.median(times)) if times.size else None,
            "mean_ms": float(np.mean(times)) if times.size else None,
            "min_ms": float(np.min(times)) if times.size else None,
            "max_ms": float(np.max(times)) if times.size else None,
            "bytes_in": int(np.max([record.bytes_in[k] for k in keys])) if keys else 0,
            "bytes_out": int(np.max([record.bytes_out[k] for k in keys])) if keys else 0,
            "coordinator_ms": record.coordinator_ns / 1e6,
        })
    return out


def random_message(size=32):
    return os.urandom(size)
