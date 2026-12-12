import numpy as np

from .params import Q, PHI

U64 = np.uint64
I64 = np.int64
QU = U64(Q)
QF = float(Q)


def mulmod(a, b):
    a = np.asarray(a, dtype=U64)
    b = np.asarray(b, dtype=U64)
    quo = np.floor(a.astype(np.float64) * b.astype(np.float64) / QF).astype(U64)
    r = (a * b - quo * QU).view(I64)
    r = np.where(r < 0, r + Q, r)
    r = np.where(r >= Q, r - Q, r)
    return r.astype(U64)


def addmod(a, b):
    r = np.asarray(a, dtype=U64) + np.asarray(b, dtype=U64)
    return np.where(r >= QU, r - QU, r)


def submod(a, b):
    r = np.asarray(a, dtype=U64) + QU - np.asarray(b, dtype=U64)
    return np.where(r >= QU, r - QU, r)


def reduce_signed(x):
    return (np.asarray(x, dtype=I64) % I64(Q)).astype(U64)


def center(x, m=Q):
    x = np.asarray(x, dtype=U64).astype(I64)
    return np.where(x > (m >> 1), x - I64(m), x)


def round_bits(x, nu, q_nu):
    x = np.asarray(x, dtype=U64)
    return ((x + U64(1 << (nu - 1))) >> U64(nu)) % U64(q_nu)


def _generator():
    factors = (2, 3, 5, 17)
    g = 2
    while any(pow(g, (Q - 1) // f, Q) == 1 for f in factors):
        g += 1
    return g


def _bit_reverse(i, bits):
    return int(format(i, "0{}b".format(bits))[::-1], 2)


class Ring:
    def __init__(self):
        bits = PHI.bit_length() - 1
        psi = pow(_generator(), (Q - 1) // (2 * PHI), Q)
        psi_inv = pow(psi, Q - 2, Q)
        self.fwd = np.array([pow(psi, _bit_reverse(i, bits), Q) for i in range(PHI)], dtype=U64)
        self.inv = np.array([pow(psi_inv, _bit_reverse(i, bits), Q) for i in range(PHI)], dtype=U64)
        self.phi_inv = U64(pow(PHI, Q - 2, Q))

    def ntt(self, a):
        x = np.array(a, dtype=U64, copy=True)
        shape = x.shape
        x = x.reshape(-1, PHI)
        rows = x.shape[0]
        half = PHI
        m = 1
        while m < PHI:
            half //= 2
            y = x.reshape(rows, m, 2 * half)
            lo = y[:, :, :half]
            hi = y[:, :, half:]
            v = mulmod(hi, self.fwd[m:2 * m].reshape(1, m, 1))
            x = np.concatenate([addmod(lo, v), submod(lo, v)], axis=2).reshape(rows, PHI)
            m *= 2
        return x.reshape(shape)

    def intt(self, a):
        x = np.array(a, dtype=U64, copy=True)
        shape = x.shape
        x = x.reshape(-1, PHI)
        rows = x.shape[0]
        half = 1
        m = PHI
        while m > 1:
            h = m // 2
            y = x.reshape(rows, h, 2 * half)
            lo = y[:, :, :half]
            hi = y[:, :, half:]
            s = addmod(lo, hi)
            d = mulmod(submod(lo, hi), self.inv[h:2 * h].reshape(1, h, 1))
            x = np.concatenate([s, d], axis=2).reshape(rows, PHI)
            half *= 2
            m = h
        return mulmod(x, self.phi_inv).reshape(shape)

    @staticmethod
    def mat_vec(a_hat, x_hat):
        prod = mulmod(a_hat, x_hat[None, :, :])
        return prod.sum(axis=1, dtype=U64) % QU

    @staticmethod
    def scalar_vec(c_hat, x_hat):
        return mulmod(c_hat[None, :], x_hat)


RING = Ring()


def schoolbook(a, b):
    a = [int(v) for v in a]
    b = [int(v) for v in b]
    out = [0] * PHI
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j, bj in enumerate(b):
            idx = i + j
            if idx < PHI:
                out[idx] += ai * bj
            else:
                out[idx - PHI] -= ai * bj
    return np.array([v % Q for v in out], dtype=U64)
