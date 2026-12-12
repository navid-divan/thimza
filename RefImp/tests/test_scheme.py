import os
import unittest

import numpy as np

from thimza.params import LEVELS, THIMZA_I
from thimza.ring import RING, center, reduce_signed, round_bits, submod
from thimza.scheme import (ABORT_COMMITMENT, ABORT_DIGEST, ABORT_MEMBER, ABORT_MESSAGE,
                           ABORT_OPENING, ABORT_OWN_OPENING, ABORT_SET, ABORT_TOKEN, Abort,
                           KeyShare, PublicKey, Signer, combine, decode_signature,
                           keygen, keygen_internal, sign_locally, verify)
from thimza.shamir import reconstruct


class SchemeTest(unittest.TestCase):
    def test_sign_and_verify_all_levels(self):
        for P in LEVELS.values():
            for n, t, signers in ((1, 1, [1]), (2, 2, [1, 2]), (5, 3, [1, 3, 5]),
                                  (7, 7, list(range(1, 8)))):
                material = keygen(P, n, t)
                message = os.urandom(40)
                signature = sign_locally(material, message, signers)
                self.assertEqual(len(signature), P.sig_bytes)
                self.assertTrue(verify(material.vk, message, signature))
                self.assertFalse(verify(material.vk, message + b"x", signature))
                other = keygen(P, n, t)
                self.assertFalse(verify(other.vk, message, signature))

    def test_sizes_match_specification(self):
        expected = {1: (3872, 13152, 80, 4160, 12544), 3: (5856, 19568, 120, 5824, 18816),
                    5: (7200, 22272, 160, 6656, 21952)}
        for level, P in LEVELS.items():
            self.assertEqual((P.vk_bytes, P.sig_bytes, P.cmt_bytes, P.opening_bytes,
                              P.response_bytes), expected[level])

    def test_tampering_is_rejected(self):
        material = keygen(THIMZA_I, 4, 3)
        message = b"tamper"
        signature = sign_locally(material, message, [1, 2, 4])
        for position in (0, THIMZA_I.chal_bytes + 3, THIMZA_I.sig_bytes - 5):
            bad = bytearray(signature)
            bad[position] ^= 0x04
            self.assertFalse(verify(material.vk, message, bytes(bad)))
        self.assertFalse(verify(material.vk, message, signature[:-1]))

    def test_key_relation(self):
        P = THIMZA_I
        material = keygen_internal(P, 6, 4, bytes(P.seed_bytes))
        shares = {i: material.share(i).s for i in range(1, 7)}
        s = reconstruct([2, 3, 5, 6], shares)
        self.assertTrue(np.array_equal(s, reconstruct([1, 2, 3, 4], shares)))
        vk = material.vk
        a_s = RING.intt(RING.mat_vec(vk.a_hat, RING.ntt(s)))
        diff = center(submod(a_s, (vk.t << np.uint64(P.nu_t)) % np.uint64(P.q)))
        self.assertLess(int(np.abs(diff).max()), 2 ** P.nu_t + 16 * P.sigma_t)
        self.assertLess(int(np.abs(center(s)).max()), 16 * P.sigma_t)

    def test_encodings_roundtrip(self):
        P = THIMZA_I
        material = keygen(P, 5, 3)
        vk = PublicKey.decode(P, material.vk.encode())
        self.assertEqual(vk, material.vk)
        share = KeyShare.decode(material.share(2).encode())
        self.assertEqual(share.index, 2)
        self.assertTrue(np.array_equal(share.s, material.share(2).s))
        self.assertTrue(np.array_equal(share.seeds, material.share(2).seeds))
        self.assertEqual(len(material.share(2).encode()) - 7 - P.vk_bytes, P.share_bytes(5))

    def test_pair_seeds_are_symmetric(self):
        material = keygen(THIMZA_I, 5, 3)
        for i in range(1, 6):
            for j in range(1, 6):
                if i != j:
                    self.assertEqual(material.share(i).seed_for(j), material.share(j).seed_for(i))

    def test_masks_cancel(self):
        P = THIMZA_I
        material = keygen(P, 5, 3)
        signers = [1, 2, 5]
        message = b"masks"
        parties = {i: Signer(material.share(i)) for i in signers}
        cmts = [parties[i].sign1(message) for i in signers]
        tokens = {i: parties[i].tokens[cmts[k]] for k, i in enumerate(signers)}
        openings = [parties[i].sign2(message, signers, cmts) for i in signers]
        responses = [parties[i].sign3(signers, cmts, openings) for i in signers]
        signature = combine(material.vk, message, signers, openings, responses)
        ctilde, z, h = decode_signature(P, signature)
        s = reconstruct(signers, {i: material.share(i).s for i in signers})
        from thimza.scheme import challenge_poly
        c_hat = RING.ntt(reduce_signed(challenge_poly(P, ctilde)))
        cs = RING.intt(RING.scalar_vec(c_hat, RING.ntt(s)))
        r = np.zeros_like(cs)
        for i in signers:
            r = (r + tokens[i].r) % np.uint64(P.q)
        self.assertTrue(np.array_equal(reduce_signed(z), (cs + r) % np.uint64(P.q)))

    def test_compact_tokens(self):
        material = keygen(THIMZA_I, 4, 3)
        signers = [1, 2, 3]
        message = b"compact"
        parties = {i: Signer(material.share(i), compact=(i != 2)) for i in signers}
        cmts = [parties[i].sign1(message) for i in signers]
        openings = [parties[i].sign2(message, signers, cmts) for i in signers]
        responses = [parties[i].sign3(signers, cmts, openings) for i in signers]
        self.assertTrue(verify(material.vk, message,
                               combine(material.vk, message, signers, openings, responses)))

    def test_deterministic_internal_functions(self):
        P = THIMZA_I
        xi = bytes(range(P.seed_bytes))
        a = keygen_internal(P, 3, 2, xi)
        b = keygen_internal(P, 3, 2, xi)
        self.assertEqual(a.vk.encode(), b.vk.encode())
        self.assertEqual(a.share(3).encode(), b.share(3).encode())
        rho = bytes(P.seed_bytes)
        self.assertEqual(Signer(a.share(1)).sign1(b"m", rho), Signer(b.share(1)).sign1(b"m", rho))


class AbortTest(unittest.TestCase):
    def setUp(self):
        self.P = THIMZA_I
        self.material = keygen(self.P, 5, 3)
        self.signers = [1, 3, 4]
        self.message = b"aborts"
        self.parties = {i: Signer(self.material.share(i)) for i in range(1, 6)}
        self.cmts = [self.parties[i].sign1(self.message) for i in self.signers]

    def code(self, call):
        with self.assertRaises(Abort) as ctx:
            call()
        return ctx.exception.code

    def test_round_two_checks(self):
        p = self.parties[1]
        self.assertEqual(self.code(lambda: p.sign2(self.message, [1, 3], self.cmts[:2])), ABORT_SET)
        self.assertEqual(self.code(lambda: p.sign2(self.message, [3, 1, 4], self.cmts)), ABORT_SET)
        self.assertEqual(self.code(lambda: p.sign2(self.message, [1, 3, 9], self.cmts)), ABORT_SET)
        self.assertEqual(self.code(lambda: self.parties[2].sign2(self.message, self.signers,
                                                                 self.cmts)), ABORT_MEMBER)
        swapped = [self.cmts[1], self.cmts[0], self.cmts[2]]
        self.assertEqual(self.code(lambda: p.sign2(self.message, self.signers, swapped)),
                         ABORT_COMMITMENT)
        self.assertEqual(self.code(lambda: p.sign2(b"other", self.signers, self.cmts)),
                         ABORT_MESSAGE)
        p.sign2(self.message, self.signers, self.cmts)
        self.assertEqual(self.code(lambda: p.sign2(self.message, self.signers, self.cmts)),
                         ABORT_COMMITMENT)

    def test_round_three_checks(self):
        openings = [self.parties[i].sign2(self.message, self.signers, self.cmts)
                    for i in self.signers]
        p = self.parties[1]
        other = list(self.cmts)
        other[2] = self.parties[4].sign1(self.message)
        self.assertEqual(self.code(lambda: p.sign3(self.signers, other, openings)), ABORT_DIGEST)
        bad = list(openings)
        bad[1] = openings[2]
        self.assertEqual(self.code(lambda: p.sign3(self.signers, self.cmts, bad)), ABORT_OPENING)
        self.assertEqual(self.code(lambda: p.sign3([1, 3, 5], self.cmts, openings)), ABORT_SET)
        response = p.sign3(self.signers, self.cmts, openings)
        self.assertEqual(len(response), self.P.response_bytes)
        self.assertEqual(self.code(lambda: p.sign3(self.signers, self.cmts, openings)),
                         ABORT_TOKEN)

    def test_own_opening_altered(self):
        openings = [self.parties[i].sign2(self.message, self.signers, self.cmts)
                    for i in self.signers]
        p = self.parties[1]
        token = p.tokens[self.cmts[0]]
        altered = bytearray(token.opening)
        altered[0] ^= 1
        token.opening = bytes(altered)
        self.assertEqual(self.code(lambda: p.sign3(self.signers, self.cmts, openings)),
                         ABORT_OWN_OPENING)


if __name__ == "__main__":
    unittest.main()
