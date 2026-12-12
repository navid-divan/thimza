import os

import numpy as np

from .codec import (DecodingError, EncodingOverflow, pack, rice_decode, rice_encode,
                    unpack_bounded, unpack_sum)
from .params import Q
from .ring import (RING, QU, addmod, center, mulmod, reduce_signed, round_bits, submod)
from .sampler import challenge as sample_challenge
from .sampler import gaussian_t, gaussian_w, uniform
from .shamir import evaluate, lagrange
from .xof import Stream, u8, u16, with_length, xof

U64 = np.uint64
I64 = np.int64

ABORT_TOKEN = 1
ABORT_SET = 2
ABORT_MEMBER = 3
ABORT_COMMITMENT = 4
ABORT_MESSAGE = 5
ABORT_DIGEST = 6
ABORT_OPENING = 7
ABORT_OWN_OPENING = 8
ABORT_FORMAT = 9

REASONS = {
    ABORT_TOKEN: "no token in the required phase",
    ABORT_SET: "malformed or different signer set",
    ABORT_MEMBER: "signer not in the signer set",
    ABORT_COMMITMENT: "own first message missing from the request",
    ABORT_MESSAGE: "message differs from the token",
    ABORT_DIGEST: "request differs from the stored digest",
    ABORT_OPENING: "opening does not match its first message",
    ABORT_OWN_OPENING: "own opening altered",
    ABORT_FORMAT: "malformed encoding",
}


class Abort(Exception):
    def __init__(self, code):
        super().__init__(REASONS.get(code, "abort"))
        self.code = code


_MATRICES = {}


def expand_matrix(P, seed):
    a = np.empty((P.k, P.ell, P.phi), dtype=U64)
    for row in range(P.k):
        for col in range(P.ell):
            a[row, col] = uniform(Stream(P, "Expand", seed + u8(row) + u8(col)), P.phi)
    return a


def matrix_ntt(P, seed):
    key = (P.name, bytes(seed))
    if key not in _MATRICES:
        if len(_MATRICES) > 16:
            _MATRICES.clear()
        _MATRICES[key] = RING.ntt(expand_matrix(P, seed))
    return _MATRICES[key]


class PublicKey:
    def __init__(self, params, seed, t):
        self.params = params
        self.seed = bytes(seed)
        self.t = np.asarray(t, dtype=U64).reshape(params.k, params.phi)
        self._encoded = None
        self._tr = None
        self._t_hat = None

    def encode(self):
        if self._encoded is None:
            self._encoded = self.seed + pack(self.t, self.params.bits_t)
        return self._encoded

    @classmethod
    def decode(cls, params, data):
        if len(data) != params.vk_bytes:
            raise DecodingError("wrong public key length")
        seed = bytes(data[:params.matrix_seed_bytes])
        t = unpack_bounded(bytes(data[params.matrix_seed_bytes:]), params.bits_t,
                           params.k * params.phi, params.q_t)
        return cls(params, seed, t)

    @property
    def tr(self):
        if self._tr is None:
            self._tr = xof(self.params, "tr", self.encode(), self.params.tr_bytes)
        return self._tr

    @property
    def a_hat(self):
        return matrix_ntt(self.params, self.seed)

    @property
    def t_hat(self):
        if self._t_hat is None:
            self._t_hat = RING.ntt((self.t << U64(self.params.nu_t)) % QU)
        return self._t_hat

    def __eq__(self, other):
        return isinstance(other, PublicKey) and self.encode() == other.encode()

    def __hash__(self):
        return hash(self.encode())


class KeyShare:
    def __init__(self, params, n, threshold, index, vk, s, seeds):
        self.params = params
        self.n = n
        self.threshold = threshold
        self.index = index
        self.vk = vk
        self.s = np.asarray(s, dtype=U64).reshape(params.ell, params.phi)
        self.seeds = np.asarray(seeds, dtype=np.uint8).reshape(n, params.seed_bytes)
        self._s_hat = None

    @property
    def s_hat(self):
        if self._s_hat is None:
            self._s_hat = RING.ntt(self.s)
        return self._s_hat

    def seed_for(self, j):
        return self.seeds[j - 1].tobytes()

    def encode(self):
        P = self.params
        others = np.delete(self.seeds, self.index - 1, axis=0)
        return (u8(P.level) + u16(self.n) + u16(self.threshold) + u16(self.index)
                + self.vk.encode() + pack(self.s, P.bits_q) + others.tobytes())

    @classmethod
    def decode(cls, data):
        from .params import get
        P = get(data[0])
        n = int.from_bytes(data[1:3], "little")
        threshold = int.from_bytes(data[3:5], "little")
        index = int.from_bytes(data[5:7], "little")
        if not (1 <= threshold <= n and 1 <= index <= n):
            raise DecodingError("malformed key share header")
        offset = 7
        vk = PublicKey.decode(P, data[offset:offset + P.vk_bytes])
        offset += P.vk_bytes
        s_len = P.ell * P.phi * P.bits_q // 8
        s = unpack_bounded(bytes(data[offset:offset + s_len]), P.bits_q, P.ell * P.phi, P.q)
        offset += s_len
        rest = np.frombuffer(bytes(data[offset:]), dtype=np.uint8)
        if rest.size != (n - 1) * P.seed_bytes:
            raise DecodingError("wrong key share length")
        seeds = np.insert(rest.reshape(n - 1, P.seed_bytes), index - 1,
                          np.zeros(P.seed_bytes, dtype=np.uint8), axis=0)
        return cls(P, n, threshold, index, vk, s, seeds)


class KeyMaterial:
    def __init__(self, vk, shares):
        self.vk = vk
        self.shares = shares

    def share(self, i):
        return self.shares[i - 1]


def keygen_internal(params, n, threshold, xi):
    P = params
    if not (1 <= threshold <= n <= 65535) or threshold > P.t_max:
        raise ValueError("require 1 <= t <= n <= 65535 and t <= T_max")
    if len(xi) != P.seed_bytes:
        raise ValueError("wrong seed length")
    seed = xof(P, "MatrixSeed", xi, P.matrix_seed_bytes)
    a_hat = matrix_ntt(P, seed)
    secret = gaussian_t(Stream(P, "KeySecret", xi), (P.ell + P.k) * P.phi)
    s = reduce_signed(secret[:P.ell * P.phi].reshape(P.ell, P.phi))
    e = reduce_signed(secret[P.ell * P.phi:].reshape(P.k, P.phi))
    b = addmod(RING.intt(RING.mat_vec(a_hat, RING.ntt(s))), e)
    vk = PublicKey(P, seed, round_bits(b, P.nu_t, P.q_t))
    coeffs = uniform(Stream(P, "ShareCoeffs", xi),
                     (threshold - 1) * P.ell * P.phi).reshape(threshold - 1, P.ell, P.phi)
    values = evaluate(s, coeffs, n)
    pairs = n * (n - 1) // 2
    raw = np.frombuffer(xof(P, "PairSeeds", xi, pairs * P.seed_bytes), dtype=np.uint8)
    table = np.zeros((n, n, P.seed_bytes), dtype=np.uint8)
    if pairs:
        rows, cols = np.triu_indices(n, 1)
        blocks = raw.reshape(pairs, P.seed_bytes)
        table[rows, cols] = blocks
        table[cols, rows] = blocks
    shares = [KeyShare(P, n, threshold, i, vk, values[i - 1], table[i - 1].copy())
              for i in range(1, n + 1)]
    return KeyMaterial(vk, shares)


def keygen(params, n, threshold, rng=os.urandom):
    return keygen_internal(params, n, threshold, rng(params.seed_bytes))


def commit(P, tr, message, j, opening):
    return xof(P, "H0", tr + with_length(message) + u16(j) + opening, P.hash_bytes)


def request_digest(P, tr, message, signers, commitments):
    body = (tr + with_length(message) + u16(len(signers))
            + b"".join(u16(j) for j in signers) + b"".join(commitments))
    return xof(P, "H1", body, P.hash_bytes)


def challenge_hash(P, tr, w, message):
    return xof(P, "Hc", tr + pack(w, P.bits_w) + with_length(message), P.chal_bytes)


def challenge_poly(P, ctilde):
    return sample_challenge(Stream(P, "Chal", ctilde), P.omega)


def aggregate(P, openings):
    total = unpack_sum(b"".join(openings), P.bits_c, P.k * P.phi, len(openings), P.q_c)
    return ((total << U64(P.nu_c)) % QU).reshape(P.k, P.phi)


def nonce(P, rho):
    y = gaussian_w(Stream(P, "Nonce", rho), (P.ell + P.k) * P.phi)
    r = reduce_signed(y[:P.ell * P.phi].reshape(P.ell, P.phi))
    e = reduce_signed(y[P.ell * P.phi:].reshape(P.k, P.phi))
    return r, e


def mask(P, share, signers, vw):
    plus = np.zeros(P.ell * P.phi, dtype=U64)
    minus = np.zeros(P.ell * P.phi, dtype=U64)
    i = share.index
    for j in signers:
        if j == i:
            continue
        value = uniform(Stream(P, "PRF", share.seed_for(j) + vw), P.ell * P.phi)
        if i < j:
            plus += value
        else:
            minus += value
    return submod(plus % QU, minus % QU).reshape(P.ell, P.phi)


def response_core(P, share, signers, ctilde, r, vw):
    c_hat = RING.ntt(reduce_signed(challenge_poly(P, ctilde)))
    cs = RING.intt(RING.scalar_vec(c_hat, share.s_hat))
    z = addmod(mulmod(cs, U64(lagrange(signers, share.index))), r)
    return addmod(z, mask(P, share, signers, vw))


class Token:
    __slots__ = ("message", "rho", "r", "opening", "commitment", "phase", "digest", "signers")

    def __init__(self, message, rho, r, opening, commitment):
        self.message = message
        self.rho = rho
        self.r = r
        self.opening = opening
        self.commitment = commitment
        self.phase = 1
        self.digest = None
        self.signers = None

    def stored_bytes(self, P):
        size = len(self.message) + P.cmt_bytes + 1
        if self.r is None:
            size += len(self.rho)
        else:
            size += P.ell * P.phi * 8 + len(self.opening)
        if self.phase == 2:
            size += P.hash_bytes + 2 * len(self.signers)
        return size


class Signer:
    def __init__(self, share, compact=False):
        self.share = share
        self.params = share.params
        self.vk = share.vk
        self.index = share.index
        self.compact = compact
        self.tokens = {}

    def _token_values(self, token):
        if token.r is not None:
            return token.r, token.opening
        P = self.params
        r, e = nonce(P, token.rho)
        w = addmod(RING.intt(RING.mat_vec(self.vk.a_hat, RING.ntt(r))), e)
        return r, pack(round_bits(w, P.nu_c, P.q_c), P.bits_c)

    def sign1(self, message, rho=None):
        P = self.params
        message = bytes(message)
        if rho is None:
            rho = os.urandom(P.seed_bytes)
        r, e = nonce(P, rho)
        w = addmod(RING.intt(RING.mat_vec(self.vk.a_hat, RING.ntt(r))), e)
        opening = pack(round_bits(w, P.nu_c, P.q_c), P.bits_c)
        cmt = commit(P, self.vk.tr, message, self.index, opening)
        if self.compact:
            token = Token(message, bytes(rho), None, None, cmt)
        else:
            token = Token(message, None, r, opening, cmt)
        self.tokens[cmt] = token
        return cmt

    def _check_set(self, signers, count):
        share = self.share
        if len(signers) != share.threshold or count != share.threshold:
            raise Abort(ABORT_SET)
        if signers[0] < 1 or signers[-1] > share.n:
            raise Abort(ABORT_SET)
        if any(signers[m] >= signers[m + 1] for m in range(len(signers) - 1)):
            raise Abort(ABORT_SET)
        if self.index not in signers:
            raise Abort(ABORT_MEMBER)
        return signers.index(self.index)

    def sign2(self, message, signers, commitments):
        P = self.params
        signers = [int(j) for j in signers]
        position = self._check_set(signers, len(commitments))
        if any(len(c) != P.cmt_bytes for c in commitments):
            raise Abort(ABORT_FORMAT)
        token = self.tokens.get(commitments[position])
        if token is None or token.phase != 1:
            raise Abort(ABORT_COMMITMENT)
        if token.message != bytes(message):
            raise Abort(ABORT_MESSAGE)
        token.digest = request_digest(P, self.vk.tr, token.message, signers, commitments)
        token.signers = tuple(signers)
        token.phase = 2
        if token.opening is not None:
            return token.opening
        return self._token_values(token)[1]

    def sign3(self, signers, commitments, openings):
        P = self.params
        signers = [int(j) for j in signers]
        if len(commitments) != len(signers) or len(openings) != len(signers):
            raise Abort(ABORT_SET)
        if self.index not in signers:
            raise Abort(ABORT_MEMBER)
        position = signers.index(self.index)
        token = self.tokens.get(commitments[position])
        if token is None or token.phase != 2:
            raise Abort(ABORT_TOKEN)
        if tuple(signers) != token.signers:
            raise Abort(ABORT_SET)
        tr = self.vk.tr
        if request_digest(P, tr, token.message, signers, commitments) != token.digest:
            raise Abort(ABORT_DIGEST)
        for j, cmt, opening in zip(signers, commitments, openings):
            if len(opening) != P.opening_bytes or commit(P, tr, token.message, j, opening) != cmt:
                raise Abort(ABORT_OPENING)
        r, own_opening = self._token_values(token)
        if openings[position] != own_opening:
            raise Abort(ABORT_OWN_OPENING)
        try:
            w = round_bits(aggregate(P, openings), P.nu_w, P.q_w)
        except DecodingError:
            raise Abort(ABORT_FORMAT)
        ctilde = challenge_hash(P, tr, w, token.message)
        z = response_core(P, self.share, signers, ctilde, r, token.digest)
        del self.tokens[commitments[position]]
        return pack(z, P.bits_q)

    def discard(self, commitment):
        self.tokens.pop(commitment, None)


def encode_signature(P, ctilde, z, h):
    return (bytes(ctilde)
            + rice_encode(z, P.z_low, P.ell * P.phi * P.z_width)
            + rice_encode(h, P.h_low, P.k * P.phi * P.h_width))


def decode_signature(P, data):
    if len(data) != P.sig_bytes:
        raise DecodingError("wrong signature length")
    a = P.chal_bytes
    b = a + P.z_part_bytes
    z = rice_decode(bytes(data[a:b]), P.ell * P.phi, P.z_low, P.ell * P.phi * P.z_width,
                    (Q - 1) // 2)
    h = rice_decode(bytes(data[b:]), P.k * P.phi, P.h_low, P.k * P.phi * P.h_width,
                    P.q_w // 2)
    if np.any(h < -((P.q_w - 1) // 2)):
        raise DecodingError("hint out of range")
    return bytes(data[:a]), z.reshape(P.ell, P.phi), h.reshape(P.k, P.phi)


def commitment_from_response(vk, ctilde, z):
    P = vk.params
    c_hat = RING.ntt(reduce_signed(challenge_poly(P, ctilde)))
    az = RING.intt(RING.mat_vec(vk.a_hat, RING.ntt(z)))
    ct = RING.intt(RING.scalar_vec(c_hat, vk.t_hat))
    return round_bits(submod(az, ct), P.nu_w, P.q_w)


def combine(vk, message, signers, openings, responses):
    P = vk.params
    message = bytes(message)
    w = round_bits(aggregate(P, openings), P.nu_w, P.q_w)
    ctilde = challenge_hash(P, vk.tr, w, message)
    total = unpack_sum(b"".join(responses), P.bits_q, P.ell * P.phi, len(responses), P.q)
    z = (total % QU).reshape(P.ell, P.phi)
    base = commitment_from_response(vk, ctilde, z)
    h = center(((w.astype(I64) - base.astype(I64)) % P.q_w).astype(U64), P.q_w)
    return encode_signature(P, ctilde, center(z), h)


def squared_norm(P, z, h):
    nz = sum(v * v for v in np.asarray(z, dtype=I64).reshape(-1).tolist())
    nh = int(np.sum(np.asarray(h, dtype=I64) ** 2))
    return nz + (nh << (2 * P.nu_w))


def verify(vk, message, signature):
    P = vk.params
    try:
        ctilde, z, h = decode_signature(P, signature)
    except DecodingError:
        return False
    base = commitment_from_response(vk, ctilde, reduce_signed(z))
    w = ((base.astype(I64) + h) % P.q_w).astype(U64)
    if challenge_hash(P, vk.tr, w, bytes(message)) != ctilde:
        return False
    return squared_norm(P, z, h) <= P.bound_squared


def sign_locally(material, message, signers, rng=os.urandom):
    P = material.vk.params
    parties = {i: Signer(material.share(i)) for i in signers}
    cmts = [parties[i].sign1(message, rng(P.seed_bytes)) for i in signers]
    openings = [parties[i].sign2(message, signers, cmts) for i in signers]
    responses = [parties[i].sign3(signers, cmts, openings) for i in signers]
    return combine(material.vk, message, signers, openings, responses)
