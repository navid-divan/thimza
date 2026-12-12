import csv
import datetime
import hashlib
import json
import math
import os
import platform
import ssl
import subprocess
import sys
import time
import tracemalloc

import numpy as np

from . import adversary, net
from .params import LEVELS, VERSION, get
from .protocol import Coordinator, LocalTransport, SignerEndpoint, encode_req2, encode_req3
from .sampler import base_sampler
from .scheme import Signer, keygen

DEFAULT_TS = (2, 4, 8, 16, 32, 64, 128, 256, 512, 1024)


def _write(out_dir, name, rows, payload=None):
    os.makedirs(out_dir, exist_ok=True)
    if rows:
        keys = []
        for row in rows:
            for key in row:
                if key not in keys:
                    keys.append(key)
        with open(os.path.join(out_dir, name + ".csv"), "w", newline="") as handle:
            writer = csv.DictWriter(handle, fieldnames=keys)
            writer.writeheader()
            for row in rows:
                writer.writerow(row)
    with open(os.path.join(out_dir, name + ".json"), "w") as handle:
        json.dump(payload if payload is not None else rows, handle, indent=1)


def _sysctl(key):
    try:
        return subprocess.run(["sysctl", "-n", key], capture_output=True, text=True,
                              timeout=5).stdout.strip()
    except (OSError, subprocess.SubprocessError):
        return ""


def environment():
    return {
        "date": datetime.datetime.now().isoformat(timespec="seconds"),
        "implementation_version": VERSION,
        "platform": platform.platform(),
        "machine": platform.machine(),
        "processor": _sysctl("machdep.cpu.brand_string") or platform.processor(),
        "logical_cpus": os.cpu_count(),
        "performance_cores": _sysctl("hw.perflevel0.physicalcpu"),
        "efficiency_cores": _sysctl("hw.perflevel1.physicalcpu"),
        "memory_bytes": _sysctl("hw.memsize"),
        "python": sys.version.split()[0],
        "numpy": np.__version__,
        "openssl": ssl.OPENSSL_VERSION,
    }


def _warm():
    base_sampler("w")
    base_sampler("t")


def _stats(values):
    a = np.asarray(values, dtype=np.float64)
    return {"samples": int(a.size), "median_ms": float(np.median(a)), "mean_ms": float(a.mean()),
            "min_ms": float(a.min()), "max_ms": float(a.max()),
            "p90_ms": float(np.percentile(a, 90))}


def rounds(levels, ts, out_dir, min_samples=64, message_size=32):
    _warm()
    rows = []
    for level in levels:
        P = get(level)
        for t in ts:
            begin = time.perf_counter()
            material = keygen(P, t, t)
            keygen_s = time.perf_counter() - begin
            signers = list(range(1, t + 1))
            sessions = max(1, -(-min_samples // t))
            per_round = {1: [], 2: [], 3: []}
            bytes_in = {}
            bytes_out = {}
            combine_ms = []
            verify_ms = []
            valid = True
            for _ in range(sessions):
                endpoints = {i: SignerEndpoint(material.share(i)) for i in signers}
                result = Coordinator(material.vk, LocalTransport(endpoints)).sign(
                    os.urandom(message_size), signers, t)
                valid = valid and bool(result.valid)
                for record in result.records:
                    per_round[record.number].extend(v / 1e6 for v in record.compute_ns.values())
                    bytes_in[record.number] = max(record.bytes_in.values())
                    bytes_out[record.number] = max(record.bytes_out.values())
                combine_ms.append(result.combine_ns / 1e6)
                verify_ms.append(result.verify_ns / 1e6)
            for number in (1, 2, 3):
                row = {"parameter_set": P.name, "t": t, "phase": "round_%d" % number}
                row.update(_stats(per_round[number]))
                row["bytes_sent"] = bytes_out[number]
                row["bytes_received"] = bytes_in[number]
                rows.append(row)
            for phase, values in (("combine", combine_ms), ("verify", verify_ms)):
                row = {"parameter_set": P.name, "t": t, "phase": phase}
                row.update(_stats(values))
                rows.append(row)
            rows.append({"parameter_set": P.name, "t": t, "phase": "keygen_dealer",
                         "samples": 1, "median_ms": keygen_s * 1000, "mean_ms": keygen_s * 1000,
                         "min_ms": keygen_s * 1000, "max_ms": keygen_s * 1000,
                         "p90_ms": keygen_s * 1000, "all_valid": valid})
            print("rounds", P.name, t, "done", flush=True)
    _write(out_dir, "rounds", rows)
    return rows


def keygen_bench(levels, ns, out_dir, reps=3):
    _warm()
    rows = []
    for level in levels:
        P = get(level)
        for n in ns:
            for t in sorted({max(1, n // 2 + 1), n}):
                times = []
                for _ in range(reps):
                    begin = time.perf_counter()
                    keygen(P, n, t)
                    times.append((time.perf_counter() - begin) * 1000)
                row = {"parameter_set": P.name, "n": n, "t": t}
                row.update(_stats(times))
                row["share_bytes"] = P.share_bytes(n)
                rows.append(row)
            print("keygen", P.name, n, "done", flush=True)
    _write(out_dir, "keygen", rows)
    return rows


def _prepare(material, signers, message):
    parties = {i: Signer(material.share(i)) for i in signers}
    commitments = [parties[i].sign1(message) for i in signers]
    openings = [parties[i].sign2(message, signers, commitments) for i in signers]
    return parties, commitments, openings


def memory(levels, ts, out_dir):
    _warm()
    rows = []
    for level in levels:
        P = get(level)
        for t in ts:
            material = keygen(P, t, t)
            signers = list(range(1, t + 1))
            message = os.urandom(32)
            parties, commitments, openings = _prepare(material, signers, message)
            target = signers[0]
            for compact in (False, True):
                signer = Signer(material.share(target), compact=compact)
                tracemalloc.start()
                cmt = signer.sign1(message)
                peak1 = tracemalloc.get_traced_memory()[1]
                token = signer.tokens[cmt]
                after1 = token.stored_bytes(P)
                cmts = list(commitments)
                cmts[0] = cmt
                tracemalloc.reset_peak()
                opening = signer.sign2(message, signers, cmts)
                peak2 = tracemalloc.get_traced_memory()[1]
                after2 = token.stored_bytes(P)
                ops = list(openings)
                ops[0] = opening
                tracemalloc.reset_peak()
                signer.sign3(signers, cmts, ops)
                peak3 = tracemalloc.get_traced_memory()[1]
                tracemalloc.stop()
                rows.append({"parameter_set": P.name, "t": t, "compact_token": compact,
                             "secret_share_bytes": P.share_bytes(t),
                             "token_bytes_after_round_1": after1,
                             "token_bytes_after_round_2": after2,
                             "peak_heap_round_1": peak1, "peak_heap_round_2": peak2,
                             "peak_heap_round_3": peak3,
                             "request_round_3_bytes": len(encode_req3(signers, cmts, ops))})
            print("memory", P.name, t, "done", flush=True)
    rows.append({"process_peak_rss": net.peak_rss_bytes()})
    _write(out_dir, "memory", rows)
    return rows


def compact(levels, ts, out_dir, reps=5):
    _warm()
    rows = []
    for level in levels:
        P = get(level)
        for t in ts:
            material = keygen(P, t, t)
            signers = list(range(1, t + 1))
            message = os.urandom(32)
            parties, commitments, openings = _prepare(material, signers, message)
            for mode in (False, True):
                times = {1: [], 2: [], 3: []}
                for _ in range(reps):
                    signer = Signer(material.share(1), compact=mode)
                    begin = time.perf_counter()
                    cmt = signer.sign1(message)
                    times[1].append((time.perf_counter() - begin) * 1000)
                    cmts = list(commitments)
                    cmts[0] = cmt
                    begin = time.perf_counter()
                    opening = signer.sign2(message, signers, cmts)
                    times[2].append((time.perf_counter() - begin) * 1000)
                    ops = list(openings)
                    ops[0] = opening
                    begin = time.perf_counter()
                    signer.sign3(signers, cmts, ops)
                    times[3].append((time.perf_counter() - begin) * 1000)
                for number in (1, 2, 3):
                    row = {"parameter_set": P.name, "t": t, "compact_token": mode,
                           "phase": "round_%d" % number}
                    row.update(_stats(times[number]))
                    rows.append(row)
            print("compact", P.name, t, "done", flush=True)
    _write(out_dir, "compact", rows)
    return rows


def scenarios(levels, ts, out_dir):
    _warm()
    rows = []
    details = []
    for level in levels:
        P = get(level)
        for t in ts:
            material = keygen(P, t + 1, t)
            signers = list(range(1, t + 1))
            for name in adversary.SCENARIOS:
                out = adversary.run(material, name, os.urandom(32), signers, spare=t + 1)
                out["parameter_set"] = P.name
                details.append(out)
                medians = {r["round"]: r["median_ms"] for r in out["rounds"]}
                rows.append({
                    "parameter_set": P.name, "t": t, "scenario": name,
                    "status": out["status"], "valid": out["valid"],
                    "honest_aborts": out.get("honest_aborts", 0),
                    "rounds_total": out["rounds_total"],
                    "round_1_median_ms": medians.get(1), "round_2_median_ms": medians.get(2),
                    "round_3_median_ms": medians.get(3),
                    "combine_ms": out["combine_ms"], "verify_ms": out["verify_ms"],
                    "bytes_sent_per_honest_signer": out["bytes_sent_per_honest_signer"],
                    "bytes_received_per_honest_signer": out["bytes_received_per_honest_signer"],
                    "identified": ",".join(str(i) for i in out.get("identified", [])),
                    "replay_round_3": out.get("replayed_round_3_reply", ""),
                    "replay_round_2": out.get("replayed_round_2_reply", ""),
                })
                print("scenario", P.name, t, name, out["status"], flush=True)
    _write(out_dir, "scenarios", rows, {"rows": rows, "details": details})
    return rows


LINKS = {"loopback": (0.0, 0.0), "lan": (0.25, 1000.0), "wan": (25.0, 100.0)}


def network(levels, ts, out_dir, links=("loopback", "lan", "wan"), workers=None,
            behaviours=("honest", "bad_opening", "withheld_opening"), behaviour_t=64):
    _warm()
    rows = []
    details = []
    for level in levels:
        P = get(level)
        for t in ts:
            material = keygen(P, t + 1, t)
            for link_name in links:
                link = net.Link(*LINKS[link_name])
                out = net.run_network(material, list(range(1, t + 1)), os.urandom(32),
                                      workers=workers, link=link)
                rows.append(_network_row(P, t, link_name, "honest", out))
                details.append(dict(out, parameter_set=P.name, t=t, link_name=link_name,
                                    scenario="honest"))
                print("network", P.name, t, link_name, out["status"], flush=True)
            if t == behaviour_t:
                for name in behaviours:
                    if name == "honest":
                        continue
                    for link_name in links:
                        link = net.Link(*LINKS[link_name])
                        out = net.run_network(material, list(range(1, t + 2)), os.urandom(32),
                                              workers=workers, link=link,
                                              behaviours={t: name}, timeout=2.0, retry=True)
                        rows.append(_network_row(P, t, link_name, name, out))
                        details.append(dict(out, parameter_set=P.name, t=t,
                                            link_name=link_name, scenario=name))
                        print("network", P.name, t, link_name, name, out["status"], flush=True)
    _write(out_dir, "network", rows, {"rows": rows, "details": details})
    return rows


def _network_row(P, t, link_name, scenario, out):
    row = {"parameter_set": P.name, "t": t, "link": link_name, "scenario": scenario,
           "status": out["status"], "valid": out["valid"], "attempts": len(out["attempts"]),
           "elapsed_ms": out["elapsed_s"] * 1000, "workers": out["workers"]}
    walls = {}
    for attempt in out["attempts"]:
        for record in attempt["rounds"]:
            key = record["round"]
            walls[key] = walls.get(key, 0.0) + record["wall_ns"] / 1e6
    for number in (1, 2, 3):
        row["round_%d_wall_ms" % number] = walls.get(number)
    compute = {1: [], 2: [], 3: []}
    rss = {}
    for party, stats in out["party_stats"].items():
        rss[party] = stats["peak_rss"]
        for kind, elapsed, _, _ in stats["records"]:
            if kind in (1, 2, 3):
                compute[kind].append(elapsed / 1e6)
    for number in (1, 2, 3):
        row["round_%d_party_median_ms" % number] = (float(np.median(compute[number]))
                                                    if compute[number] else None)
    final = out["attempts"][-1]
    row["combine_ms"] = final["combine_ns"] / 1e6
    row["verify_ms"] = final["verify_ns"] / 1e6
    row["max_worker_rss_bytes"] = max(rss.values()) if rss else None
    return row


def sizes(levels, ts, out_dir):
    rows = []
    for level in levels:
        P = get(level)
        for t in ts:
            req1 = 1 + 4 + 32
            req2 = req1 + 2 + 2 * t + t * P.cmt_bytes
            req3 = 1 + 2 + 2 * t + t * (P.cmt_bytes + P.opening_bytes)
            rows.append({"parameter_set": P.name, "t": t, "vk_bytes": P.vk_bytes,
                         "signature_bytes": P.sig_bytes, "secret_share_bytes_n_eq_t":
                         P.share_bytes(t),
                         "sent_round_1": P.cmt_bytes, "sent_round_2": P.opening_bytes,
                         "sent_round_3": P.response_bytes,
                         "sent_total": P.cmt_bytes + P.opening_bytes + P.response_bytes,
                         "received_round_1_msg32": req1, "received_round_2_msg32": req2,
                         "received_round_3": req3,
                         "received_total_msg32": req1 + req2 + req3})
    _write(out_dir, "sizes", rows)
    return rows


def _unary_distribution(sigma, low, terms=64):
    cdf = []
    for k in range(terms + 1):
        bound = (k << low) - 0.5
        cdf.append(math.erfc(bound / (sigma * math.sqrt(2.0))) if k else 1.0)
    probs = []
    for k in range(terms):
        probs.append(max(cdf[k] - cdf[k + 1], 0.0))
    return probs


def _chernoff_log2(probs, count, budget):
    best = 0.0
    for step in np.linspace(0.01, 6.0, 600):
        mgf = sum(p * math.exp(step * k) for k, p in enumerate(probs))
        value = count * math.log(mgf) - step * budget
        best = min(best, value)
    return best / math.log(2)


def encoding(levels, out_dir):
    rows = []
    for level in levels:
        P = get(level)
        variance = float(P.coordinate_variance)
        sigma = math.sqrt(variance)
        for part, count, low, width, scale in (
                ("z", P.ell * P.phi, P.z_low, P.z_width, 1.0),
                ("h", P.k * P.phi, P.h_low, P.h_width, 2.0 ** P.nu_w)):
            s = sigma / scale
            probs = _unary_distribution(s, low)
            mean = sum(k * p for k, p in enumerate(probs))
            budget = count * (width - low - 1) - count
            rows.append({"parameter_set": P.name, "part": part, "coefficients": count,
                         "sigma": s, "low_bits": low, "width_bits": width,
                         "expected_unary_bits": count * (mean + 1),
                         "unary_budget_bits": count * (width - low - 1),
                         "log2_overflow_bound": _chernoff_log2(probs, count, budget)})
    _write(out_dir, "encoding", rows)
    return rows


def tables(out_dir):
    rows = []
    for name in ("w", "t"):
        sampler = base_sampler(name)
        rows.append({"sampler": name, "entries": len(sampler.table), "sha3_256": sampler.digest()})
    _write(out_dir, "sampler_tables", rows)
    return rows


def all_benchmarks(out_dir, quick=False):
    levels = sorted(LEVELS)
    ts = (2, 4, 8, 16) if quick else DEFAULT_TS
    _write(out_dir, "environment", [environment()])
    tables(out_dir)
    sizes(levels, DEFAULT_TS, out_dir)
    encoding(levels, out_dir)
    keygen_bench(levels, (4, 16) if quick else (4, 16, 64, 256, 1024), out_dir)
    rounds(levels, ts, out_dir)
    memory(levels, (2, 16) if quick else (2, 64, 1024), out_dir)
    compact(levels, (16,) if quick else (16, 256, 1024), out_dir)
    scenarios([1], (16,) if quick else (16, 64, 256), out_dir)
    network([1], (4, 8) if quick else (4, 16, 64, 256), out_dir,
            behaviour_t=8 if quick else 64)
