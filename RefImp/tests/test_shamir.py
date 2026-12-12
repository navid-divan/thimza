import unittest

import numpy as np

from thimza.params import Q
from thimza.shamir import evaluate, evaluate_reference, lagrange, reconstruct


class ShamirTest(unittest.TestCase):
    def setUp(self):
        self.rng = np.random.default_rng(11)

    def test_matches_reference(self):
        for n, t in ((1, 1), (3, 2), (6, 4), (9, 9)):
            secret = self.rng.integers(0, Q, (2, 16), dtype=np.uint64)
            coeffs = self.rng.integers(0, Q, (t - 1, 2, 16), dtype=np.uint64)
            self.assertTrue(np.array_equal(evaluate(secret, coeffs, n),
                                           evaluate_reference(secret, coeffs, n)))

    def test_reconstruction(self):
        n, t = 9, 5
        secret = self.rng.integers(0, Q, (2, 64), dtype=np.uint64)
        coeffs = self.rng.integers(0, Q, (t - 1, 2, 64), dtype=np.uint64)
        values = evaluate(secret, coeffs, n)
        shares = {i: values[i - 1] for i in range(1, n + 1)}
        for T in ([1, 2, 3, 4, 5], [2, 4, 6, 8, 9], [5, 6, 7, 8, 9]):
            self.assertTrue(np.array_equal(reconstruct(T, shares), secret))

    def test_lagrange_sum(self):
        T = [2, 5, 7, 11]
        self.assertEqual(sum(lagrange(T, i) for i in T) % Q, 1)


if __name__ == "__main__":
    unittest.main()
