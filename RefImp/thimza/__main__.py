import argparse
import json
import os
import sys
import time

from . import adversary, bench, kat, net
from .params import LEVELS, get
from .protocol import local_session
from .scheme import KeyMaterial, KeyShare, PublicKey, keygen, verify


def _message(args):
    if args.message_hex is not None:
        return bytes.fromhex(args.message_hex)
    return args.message.encode("utf-8")


def _signers(text):
    return sorted({int(v) for v in text.split(",") if v.strip()})


def cmd_demo(args):
    P = get(args.level)
    message = _message(args)
    begin = time.perf_counter()
    material = keygen(P, args.n, args.t)
    keygen_ms = (time.perf_counter() - begin) * 1000
    signers = _signers(args.signers) if args.signers else list(range(1, args.t + 1))
    result = local_session(material, message, signers)
    report = {"parameter_set": P.name, "n": args.n, "t": args.t, "signers": signers,
              "keygen_ms": round(keygen_ms, 3), "status": result.status, "valid": result.valid,
              "vk_bytes": P.vk_bytes, "signature_bytes": P.sig_bytes,
              "secret_share_bytes": P.share_bytes(args.n)}
    for record in result.records:
        times = sorted(record.compute_ns.values())
        report["round_%d" % record.number] = {
            "median_ms": round(times[len(times) // 2] / 1e6, 3),
            "sent_bytes": max(record.bytes_out.values()),
            "received_bytes": max(record.bytes_in.values())}
    report["combine_ms"] = round(result.combine_ns / 1e6, 3)
    report["verify_ms"] = round(result.verify_ns / 1e6, 3)
    print(json.dumps(report, indent=1))
    return 0 if result.valid else 1


def cmd_keygen(args):
    P = get(args.level)
    material = keygen(P, args.n, args.t)
    os.makedirs(args.out, exist_ok=True)
    with open(os.path.join(args.out, "vk.bin"), "wb") as handle:
        handle.write(bytes([P.level]) + material.vk.encode())
    for share in material.shares:
        with open(os.path.join(args.out, "share_%d.bin" % share.index), "wb") as handle:
            handle.write(share.encode())
    print("wrote vk.bin and %d key shares to %s" % (args.n, args.out))
    return 0


def _read_vk(path):
    with open(path, "rb") as handle:
        data = handle.read()
    return PublicKey.decode(get(data[0]), data[1:])


def cmd_sign(args):
    vk = _read_vk(os.path.join(args.keys, "vk.bin"))
    signers = _signers(args.signers)
    shares = []
    for i in signers:
        with open(os.path.join(args.keys, "share_%d.bin" % i), "rb") as handle:
            shares.append(KeyShare.decode(handle.read()))
    by_index = {s.index: s for s in shares}
    n = shares[0].n
    material = KeyMaterial(vk, [by_index.get(i) for i in range(1, n + 1)])
    result = local_session(material, _message(args), signers)
    if not result.valid:
        print("signing failed: %s" % result.status)
        return 1
    with open(args.out, "wb") as handle:
        handle.write(result.signature)
    print("wrote a %d byte signature to %s" % (len(result.signature), args.out))
    return 0


def cmd_verify(args):
    vk = _read_vk(args.vk)
    with open(args.sig, "rb") as handle:
        signature = handle.read()
    ok = verify(vk, _message(args), signature)
    print("valid" if ok else "invalid")
    return 0 if ok else 1


def cmd_kat_gen(args):
    os.makedirs(args.out, exist_ok=True)
    for P in kat.all_levels():
        path = os.path.join(args.out, kat.file_name(P))
        with open(path, "w") as handle:
            handle.write(kat.generate(P))
        print("wrote", path)
    return 0


def cmd_kat_check(args):
    status = 0
    for P in kat.all_levels():
        path = os.path.join(args.dir, kat.file_name(P))
        with open(path) as handle:
            count, failures = kat.check(handle.read())
        print("%s: %d entries, %d mismatches" % (P.name, count, len(failures)))
        if failures:
            status = 1
            for failure in failures[:10]:
                print("  mismatch", failure)
    return status


def cmd_scenario(args):
    P = get(args.level)
    material = keygen(P, args.t + 1, args.t)
    out = adversary.run(material, args.name, _message(args), list(range(1, args.t + 1)),
                        spare=args.t + 1)
    print(json.dumps(out, indent=1, default=str))
    return 0


def cmd_network(args):
    P = get(args.level)
    material = keygen(P, args.t + 1, args.t)
    behaviours = {args.t: args.behaviour} if args.behaviour != "honest" else {}
    candidates = list(range(1, args.t + 2 if behaviours else args.t + 1))
    out = net.run_network(material, candidates, _message(args), workers=args.workers,
                          link=net.Link(args.latency_ms, args.bandwidth_mbps),
                          behaviours=behaviours, timeout=args.timeout, retry=bool(behaviours))
    summary = {key: out[key] for key in ("status", "valid", "elapsed_s", "startup_s",
                                         "workers", "link")}
    summary["attempts"] = [{"status": a["status"], "signers": a["signers"],
                            "round_wall_ms": [round(r["wall_ns"] / 1e6, 3) for r in a["rounds"]],
                            "aborts": a["aborts"], "silent": a["silent"],
                            "cheaters": a["cheaters"]} for a in out["attempts"]]
    print(json.dumps(summary, indent=1))
    return 0 if out["valid"] else 1


def cmd_bench(args):
    levels = [get(v).level for v in args.levels] if args.levels else sorted(LEVELS)
    ts = tuple(args.ts) if args.ts else (bench.DEFAULT_TS if not args.quick else (2, 4, 8, 16))
    out = args.out
    what = args.what
    if what == "all":
        bench.all_benchmarks(out, quick=args.quick)
    elif what == "rounds":
        bench.rounds(levels, ts, out)
    elif what == "keygen":
        bench.keygen_bench(levels, ts, out)
    elif what == "memory":
        bench.memory(levels, ts, out)
    elif what == "compact":
        bench.compact(levels, ts, out)
    elif what == "scenarios":
        bench.scenarios(levels, ts, out)
    elif what == "network":
        bench.network(levels, ts, out, workers=args.workers)
    elif what == "sizes":
        bench.sizes(levels, ts, out)
    elif what == "encoding":
        bench.encoding(levels, out)
    elif what == "tables":
        bench.tables(out)
    elif what == "environment":
        bench._write(out, "environment", [bench.environment()])
    return 0


def cmd_figures(args):
    from .figures import make_all
    for path in make_all(args.results, args.out):
        print("wrote", path)
    return 0


def build_parser():
    parser = argparse.ArgumentParser(prog="python3 -m thimza")
    sub = parser.add_subparsers(dest="command", required=True)

    def message_options(p):
        p.add_argument("--message", default="Thimza reference implementation")
        p.add_argument("--message-hex", default=None)

    p = sub.add_parser("demo")
    p.add_argument("--level", default="1")
    p.add_argument("--n", type=int, default=5)
    p.add_argument("--t", type=int, default=3)
    p.add_argument("--signers", default=None)
    message_options(p)
    p.set_defaults(func=cmd_demo)

    p = sub.add_parser("keygen")
    p.add_argument("--level", default="1")
    p.add_argument("--n", type=int, required=True)
    p.add_argument("--t", type=int, required=True)
    p.add_argument("--out", required=True)
    p.set_defaults(func=cmd_keygen)

    p = sub.add_parser("sign")
    p.add_argument("--keys", required=True)
    p.add_argument("--signers", required=True)
    p.add_argument("--out", required=True)
    message_options(p)
    p.set_defaults(func=cmd_sign)

    p = sub.add_parser("verify")
    p.add_argument("--vk", required=True)
    p.add_argument("--sig", required=True)
    message_options(p)
    p.set_defaults(func=cmd_verify)

    p = sub.add_parser("kat-gen")
    p.add_argument("--out", default="kat")
    p.set_defaults(func=cmd_kat_gen)

    p = sub.add_parser("kat-check")
    p.add_argument("--dir", default="kat")
    p.set_defaults(func=cmd_kat_check)

    p = sub.add_parser("scenario")
    p.add_argument("--level", default="1")
    p.add_argument("--t", type=int, default=16)
    p.add_argument("--name", choices=adversary.SCENARIOS, default="honest")
    message_options(p)
    p.set_defaults(func=cmd_scenario)

    p = sub.add_parser("network")
    p.add_argument("--level", default="1")
    p.add_argument("--t", type=int, default=16)
    p.add_argument("--workers", type=int, default=None)
    p.add_argument("--latency-ms", type=float, default=0.0)
    p.add_argument("--bandwidth-mbps", type=float, default=0.0)
    p.add_argument("--timeout", type=float, default=5.0)
    p.add_argument("--behaviour", choices=("honest", "bad_opening", "bad_response",
                                           "withheld_opening"), default="honest")
    message_options(p)
    p.set_defaults(func=cmd_network)

    p = sub.add_parser("bench")
    p.add_argument("what", choices=("all", "rounds", "keygen", "memory", "compact", "scenarios",
                                    "network", "sizes", "encoding", "tables", "environment"))
    p.add_argument("--levels", nargs="*", default=None)
    p.add_argument("--ts", nargs="*", type=int, default=None)
    p.add_argument("--workers", type=int, default=None)
    p.add_argument("--quick", action="store_true")
    p.add_argument("--out", default="results")
    p.set_defaults(func=cmd_bench)

    p = sub.add_parser("figures")
    p.add_argument("--results", default="results")
    p.add_argument("--out", default=os.path.join("results", "figures"))
    p.set_defaults(func=cmd_figures)
    return parser


def main(argv=None):
    args = build_parser().parse_args(argv)
    return args.func(args)


if __name__ == "__main__":
    sys.exit(main())
