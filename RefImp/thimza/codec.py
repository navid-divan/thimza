import numpy as np

U64 = np.uint64
I64 = np.int64


class DecodingError(ValueError):
    pass


class EncodingOverflow(ValueError):
    pass


def _layout(bits):
    words = (bits + 7) // 8
    plan = []
    for j in range(8):
        offset = j * bits
        plan.append((offset >> 6, offset & 63, (offset & 63) + bits > 64))
    return words, plan


_PLANS = {}


def _plan(bits):
    if bits not in _PLANS:
        _PLANS[bits] = _layout(bits)
    return _PLANS[bits]


def pack(values, bits):
    v = np.ascontiguousarray(values, dtype=U64).reshape(-1)
    if v.size % 8:
        raise ValueError("length must be a multiple of 8")
    columns = np.ascontiguousarray(v.reshape(-1, 8).T)
    words, plan = _plan(bits)
    out = [np.zeros(columns.shape[1], dtype=U64) for _ in range(words)]
    for j, (index, shift, spill) in enumerate(plan):
        out[index] |= columns[j] << U64(shift)
        if spill:
            out[index + 1] |= columns[j] >> U64(64 - shift)
    stacked = np.stack(out, axis=1)
    return np.ascontiguousarray(stacked.view(np.uint8)[:, :bits]).tobytes()


def unpack_columns(data, bits, count):
    if count % 8 or len(data) != count * bits // 8:
        raise DecodingError("wrong length")
    rows = count // 8
    words, plan = _plan(bits)
    buffer = bytes(data) + bytes(8 * words)
    w = [np.ndarray(shape=(rows,), dtype="<u8", buffer=buffer, offset=8 * m, strides=(bits,))
         for m in range(words)]
    mask = U64((1 << bits) - 1)
    out = []
    for index, shift, spill in plan:
        x = w[index] >> U64(shift)
        if spill:
            x |= w[index + 1] << U64(64 - shift)
        x &= mask
        out.append(x)
    return out


def unpack(data, bits, count):
    return np.stack(unpack_columns(data, bits, count), axis=1).reshape(count)


def unpack_sum(data, bits, count, items, bound):
    rows = count // 8
    sums = []
    for x in unpack_columns(data, bits, count * items):
        if np.any(x >= U64(bound)):
            raise DecodingError("coefficient out of range")
        sums.append(x.reshape(items, rows).sum(axis=0, dtype=U64))
    return np.stack(sums, axis=1).reshape(count)


def unpack_bounded(data, bits, count, bound):
    v = unpack(data, bits, count)
    if np.any(v >= U64(bound)):
        raise DecodingError("coefficient out of range")
    return v


def rice_encode(x, low, total_bits):
    x = np.asarray(x, dtype=I64).reshape(-1)
    n = x.size
    mag = np.abs(x).astype(U64)
    high = (mag >> U64(low)).astype(I64)
    unary = int(high.sum()) + n
    if n * low + n + unary > total_bits:
        raise EncodingOverflow("signature part exceeds its size")
    bits = np.zeros(total_bits, dtype=np.uint8)
    if low:
        lows = (mag[:, None] >> np.arange(low, dtype=U64)[None, :]) & U64(1)
        bits[:n * low] = lows.astype(np.uint8).reshape(-1)
    bits[n * low:n * low + n] = (x < 0).astype(np.uint8)
    base = n * low + n
    total_high = int(high.sum())
    if total_high:
        ends = base + np.cumsum(high + 1) - 1
        starts = ends - high
        offsets = np.arange(total_high) - np.repeat(np.cumsum(high) - high, high)
        bits[np.repeat(starts, high) + offsets] = 1
    return np.packbits(bits, bitorder="little").tobytes()


def rice_decode(data, n, low, total_bits, max_magnitude):
    if len(data) * 8 != total_bits:
        raise DecodingError("wrong length")
    bits = np.unpackbits(np.frombuffer(data, dtype=np.uint8), bitorder="little")
    if low:
        lows = bits[:n * low].reshape(n, low).astype(U64)
        mag = (lows << np.arange(low, dtype=U64)[None, :]).sum(axis=1, dtype=U64)
    else:
        mag = np.zeros(n, dtype=U64)
    sign = bits[n * low:n * low + n].astype(bool)
    rest = bits[n * low + n:]
    zeros = np.flatnonzero(rest == 0)
    if zeros.size < n:
        raise DecodingError("truncated unary part")
    ends = zeros[:n]
    if np.any(rest[ends[-1] + 1:]):
        raise DecodingError("nonzero padding")
    high = np.diff(np.concatenate(([-1], ends))) - 1
    if np.any(high > (int(max_magnitude) >> low)):
        raise DecodingError("coefficient out of range")
    mag = mag + (high.astype(U64) << U64(low))
    if np.any(mag > U64(max_magnitude)):
        raise DecodingError("coefficient out of range")
    if np.any(sign & (mag == 0)):
        raise DecodingError("negative zero")
    m = mag.astype(I64)
    return np.where(sign, -m, m)
