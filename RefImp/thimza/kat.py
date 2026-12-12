import hashlib

from .params import LEVELS, get
from .scheme import PublicKey, Signer, combine, keygen_internal, verify

CASES = ((2, 2), (3, 2), (5, 3), (16, 9))

TABLE_DIGESTS = {
    "w": "ad5ff39c6b566382bb8ef115d71c90354d8b523cc99c3b32bd7a2ff7a087c93a",
    "t": "80178aa41b958fca4160e86300d4f844b18727f9bf5b099eee6e130043d57a86",
}


def _seed(tag, size):
    return hashlib.shake_256(b"Thimza KAT/" + tag.encode("ascii")).digest(size)


def _sha3(data):
    return hashlib.sha3_256(data).hexdigest()


def generate_entry(params, count, n, t):
    P = params
    xi = _seed("%s/%d/xi" % (P.name, count), P.seed_bytes)
    message = _seed("%s/%d/msg" % (P.name, count), 33 * (count + 1))
    material = keygen_internal(P, n, t, xi)
    signers = list(range(n - t + 1, n + 1)) if count % 2 else list(range(1, t + 1))
    rhos = {i: _seed("%s/%d/rho/%d" % (P.name, count, i), P.seed_bytes) for i in signers}
    parties = {i: Signer(material.share(i)) for i in signers}
    commitments = [parties[i].sign1(message, rhos[i]) for i in signers]
    openings = [parties[i].sign2(message, signers, commitments) for i in signers]
    responses = [parties[i].sign3(signers, commitments, openings) for i in signers]
    signature = combine(material.vk, message, signers, openings, responses)
    entry = [("count", str(count)), ("parameter_set", P.name), ("n", str(n)), ("t", str(t)),
             ("xi", xi.hex()), ("msg", message.hex()),
             ("signers", ",".join(str(i) for i in signers))]
    entry.append(("vk", material.vk.encode().hex()))
    entry.append(("tr", material.vk.tr.hex()))
    for i in range(1, n + 1):
        entry.append(("sha3_sk_%d" % i, _sha3(material.share(i).encode())))
    for pos, i in enumerate(signers):
        entry.append(("rho_%d" % i, rhos[i].hex()))
        entry.append(("cmt_%d" % i, commitments[pos].hex()))
        entry.append(("sha3_opening_%d" % i, _sha3(openings[pos])))
        entry.append(("sha3_response_%d" % i, _sha3(responses[pos])))
    entry.append(("sig", signature.hex()))
    return entry


def generate(params):
    lines = []
    for count, (n, t) in enumerate(CASES):
        for key, value in generate_entry(params, count, n, t):
            lines.append("%s = %s" % (key, value))
        lines.append("")
    return "\n".join(lines)


def parse(text):
    entries = []
    current = {}
    for line in text.splitlines():
        line = line.strip()
        if not line:
            if current:
                entries.append(current)
                current = {}
            continue
        key, _, value = line.partition(" = ")
        current[key] = value
    if current:
        entries.append(current)
    return entries


def check(text):
    failures = []
    entries = parse(text)
    for entry in entries:
        P = get(entry["parameter_set"])
        count = int(entry["count"])
        n = int(entry["n"])
        t = int(entry["t"])
        expected = dict(generate_entry(P, count, n, t))
        for key, value in entry.items():
            if expected.get(key) != value:
                failures.append((entry["parameter_set"], count, key))
        vk = PublicKey.decode(P, bytes.fromhex(entry["vk"]))
        if not verify(vk, bytes.fromhex(entry["msg"]), bytes.fromhex(entry["sig"])):
            failures.append((entry["parameter_set"], count, "verify"))
        tampered = bytearray(bytes.fromhex(entry["sig"]))
        tampered[-1] ^= 0x80
        tampered[P.chal_bytes] ^= 0x01
        if verify(vk, bytes.fromhex(entry["msg"]), bytes(tampered)):
            failures.append((entry["parameter_set"], count, "tampered accepted"))
    return len(entries), failures


def file_name(params):
    return params.name + ".kat"


def all_levels():
    return [LEVELS[level] for level in sorted(LEVELS)]
