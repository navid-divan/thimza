import hashlib
from bisect import bisect_right
from decimal import Decimal, localcontext, ROUND_CEILING, ROUND_FLOOR

import numpy as np

from .params import Q, PHI

U64 = np.uint64
I64 = np.int64
MASK49 = U64((1 << 49) - 1)
QU = U64(Q)
K1 = 1 << 8
K2 = 1 << 17
PRECISION = 127
TAIL = 14


def uniform(stream, count):
    parts = []
    need = count
    while need > 0:
        draws = need + (need >> 6) + 16
        raw = stream.read(7 * draws) + bytes(1)
        values = np.ndarray(shape=(draws,), dtype="<u8", buffer=raw, strides=(7,)) & MASK49
        values = values[values < QU][:need]
        parts.append(values)
        need -= values.size
    if not parts:
        return np.zeros(0, dtype=U64)
    return parts[0] if len(parts) == 1 else np.concatenate(parts)


def cumulative_table(variance_num, variance_den):
    with localcontext() as ctx:
        ctx.prec = 70
        variance = Decimal(variance_num) / Decimal(variance_den)
        support = int((variance.sqrt() * TAIL).to_integral_value(rounding=ROUND_CEILING))
        a = (Decimal(-1) / (2 * variance)).exp()
        a2 = a * a
        rho = Decimal(1)
        step = a
        weights = [Decimal(1)]
        for _ in range(support):
            rho *= step
            step *= a2
            weights.append(2 * rho)
        total = sum(weights)
        scale = Decimal(1 << PRECISION) / total
        acc = Decimal(0)
        table = []
        for x in range(support):
            acc += weights[x]
            table.append(int((acc * scale).to_integral_value(rounding=ROUND_FLOOR)))
    return table


class BaseSampler:
    def __init__(self, variance_num, variance_den):
        self.table = cumulative_table(variance_num, variance_den)
        self.high = np.array([c >> 64 for c in self.table], dtype=U64)

    def digest(self):
        h = hashlib.sha3_256()
        for c in self.table:
            h.update(c.to_bytes(16, "little"))
        return h.hexdigest()

    def sample(self, raw):
        words = np.frombuffer(raw, dtype="<u8").reshape(-1, 2)
        lo = words[:, 0]
        hi = words[:, 1]
        sign = (lo & U64(1)).astype(bool)
        u_hi = hi >> U64(1)
        u_lo = ((hi & U64(1)) << U64(63)) | (lo >> U64(1))
        count = np.searchsorted(self.high, u_hi, side="right").astype(I64)
        tie = count > 0
        tie[tie] = self.high[count[tie] - 1] == u_hi[tie]
        for idx in np.flatnonzero(tie):
            u = (int(u_hi[idx]) << 64) | int(u_lo[idx])
            count[idx] = bisect_right(self.table, u)
        return np.where(sign, -count, count)


_SAMPLERS = {}


def base_sampler(kind):
    if kind not in _SAMPLERS:
        if kind == "w":
            _SAMPLERS[kind] = BaseSampler(1 << 74, (1 + K1 * K1) * (1 + K2 * K2))
        elif kind == "t":
            _SAMPLERS[kind] = BaseSampler(1 << 40, 1 + K1 * K1)
        else:
            raise ValueError(kind)
    return _SAMPLERS[kind]


def gaussian_w(stream, count):
    y = base_sampler("w").sample(stream.read(64 * count))
    return y[0::4] + K1 * y[1::4] + K2 * (y[2::4] + K1 * y[3::4])


def gaussian_t(stream, count):
    y = base_sampler("t").sample(stream.read(32 * count))
    return y[0::2] + K1 * y[1::2]


def challenge(stream, omega):
    positions = []
    signs = []
    chosen = set()
    while len(positions) < omega:
        block = stream.read(2 * 68)
        for m in range(0, len(block), 2):
            word = block[m] | (block[m + 1] << 8)
            pos = word & (PHI - 1)
            if pos in chosen:
                continue
            chosen.add(pos)
            positions.append(pos)
            signs.append((word >> 9) & 1)
            if len(positions) == omega:
                break
    c = np.zeros(PHI, dtype=I64)
    for pos, sign in zip(positions, signs):
        c[pos] = -1 if sign else 1
    return c
