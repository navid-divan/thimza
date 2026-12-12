import unittest

import numpy as np

from thimza.params import PHI, Q
from thimza.ring import RING, addmod, center, mulmod, round_bits, schoolbook, submod


class RingTest(unittest.TestCase):
    def setUp(self):
        self.rng = np.random.default_rng(2026)

    def random(self, *shape):
        return self.rng.integers(0, Q, size=shape + (PHI,), dtype=np.uint64)

    def test_mulmod_matches_integers(self):
        a = self.rng.integers(0, Q, 4096, dtype=np.uint64)
        b = self.rng.integers(0, Q, 4096, dtype=np.uint64)
        a[:4] = [0, 1, Q - 1, Q - 2]
        b[:4] = [Q - 1, Q - 1, Q - 1, Q - 2]
        got = mulmod(a, b)
        want = np.array([int(x) * int(y) % Q for x, y in zip(a, b)], dtype=np.uint64)
        self.assertTrue(np.array_equal(got, want))

    def test_add_sub(self):
        a = self.random(3)
        b = self.random(3)
        self.assertTrue(np.array_equal(submod(addmod(a, b), b), a))

    def test_ntt_roundtrip(self):
        a = self.random(4)
        self.assertTrue(np.array_equal(RING.intt(RING.ntt(a)), a))

    def test_negacyclic_product(self):
        for _ in range(3):
            a = self.random()
            b = self.random()
            got = RING.intt(mulmod(RING.ntt(a), RING.ntt(b)))
            self.assertTrue(np.array_equal(got, schoolbook(a, b)))

    def test_matrix_vector(self):
        a = self.random(2, 3)
        x = self.random(3)
        got = RING.intt(RING.mat_vec(RING.ntt(a), RING.ntt(x)))
        for row in range(2):
            want = np.zeros(PHI, dtype=np.uint64)
            for col in range(3):
                want = addmod(want, schoolbook(a[row, col], x[col]))
            self.assertTrue(np.array_equal(got[row], want))

    def test_rounding(self):
        nu = 36
        q_nu = Q >> nu
        values = np.array([0, (1 << 35) - 1, 1 << 35, Q - 1, Q - (1 << 35)], dtype=np.uint64)
        got = round_bits(values, nu, q_nu)
        want = [((int(v) + (1 << 35)) >> nu) % q_nu for v in values]
        self.assertEqual(got.tolist(), want)
        self.assertEqual(int(got[3]), 0)

    def test_center(self):
        self.assertEqual(center(np.array([Q - 1], dtype=np.uint64)).tolist(), [-1])
        self.assertEqual(center(np.array([(Q - 1) // 2], dtype=np.uint64)).tolist(),
                         [(Q - 1) // 2])


if __name__ == "__main__":
    unittest.main()
