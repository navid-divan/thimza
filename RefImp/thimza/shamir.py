import numpy as np

from .params import Q
from .ring import mulmod, addmod

U64 = np.uint64
LIMB = 17
LIMB_MASK = (1 << LIMB) - 1


def point(i):
    return i


def lagrange(T, i):
    num = 1
    den = 1
    a_i = point(i)
    for j in T:
        if j == i:
            continue
        a_j = point(j)
        num = num * a_j % Q
        den = den * ((a_j - a_i) % Q) % Q
    return num * pow(den, Q - 2, Q) % Q


def vandermonde(n, t):
    rows = np.empty((n, t - 1), dtype=U64)
    for i in range(1, n + 1):
        a = point(i)
        acc = 1
        for u in range(t - 1):
            acc = acc * a % Q
            rows[i - 1, u] = acc
    return rows


def _limbs(x):
    x = np.asarray(x, dtype=U64)
    return [((x >> U64(LIMB * m)) & U64(LIMB_MASK)).astype(np.float64) for m in range(3)]


def evaluate(secret, coeffs, n):
    shape = secret.shape
    flat_secret = np.asarray(secret, dtype=U64).reshape(-1)
    t = coeffs.shape[0] + 1
    if t == 1:
        return np.broadcast_to(flat_secret, (n, flat_secret.size)).reshape((n,) + shape).copy()
    v_limbs = _limbs(vandermonde(n, t))
    p_limbs = _limbs(coeffs.reshape(t - 1, -1))
    acc = np.zeros((n, flat_secret.size), dtype=U64)
    for a in range(3):
        for b in range(3):
            prod = (v_limbs[a] @ p_limbs[b]).astype(U64) % U64(Q)
            factor = U64(pow(2, LIMB * (a + b), Q))
            acc = addmod(acc, mulmod(prod, factor))
    acc = addmod(acc, flat_secret[None, :])
    return acc.reshape((n,) + shape)


def evaluate_reference(secret, coeffs, n):
    flat_secret = [int(v) for v in np.asarray(secret).reshape(-1)]
    flat_coeffs = [[int(v) for v in c.reshape(-1)] for c in coeffs]
    out = []
    for i in range(1, n + 1):
        a = point(i)
        row = []
        for idx, s in enumerate(flat_secret):
            acc = 0
            for c in reversed(flat_coeffs):
                acc = (acc + c[idx]) * a % Q
            row.append((acc + s) % Q)
        out.append(row)
    return np.array(out, dtype=U64).reshape((n,) + np.asarray(secret).shape)


def reconstruct(T, shares):
    acc = None
    for i in T:
        term = mulmod(shares[i], U64(lagrange(T, i)))
        acc = term if acc is None else addmod(acc, term)
    return acc
