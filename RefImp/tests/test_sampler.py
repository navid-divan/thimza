import unittest

import numpy as np

from thimza.params import PHI, THIMZA_I, THIMZA_V
from thimza.sampler import (K1, K2, base_sampler, challenge, gaussian_t, gaussian_w,
                            uniform)
from thimza.xof import Stream


class SamplerTest(unittest.TestCase):
    def test_uniform_range_and_determinism(self):
        a = uniform(Stream(THIMZA_I, "Test", b"seed"), 5000)
        b = uniform(Stream(THIMZA_I, "Test", b"seed"), 5000)
        self.assertTrue(np.array_equal(a, b))
        self.assertTrue(np.all(a < THIMZA_I.q))
        self.assertGreater(float(a.astype(np.float64).std()), 0.25 * THIMZA_I.q)

    def test_tables_are_monotone(self):
        for kind in ("w", "t"):
            table = base_sampler(kind).table
            self.assertTrue(all(x <= y for x, y in zip(table, table[1:])))
            self.assertLess(table[-1], 1 << 127)
            self.assertEqual(len(table), 57344)

    def test_tie_path(self):
        sampler = base_sampler("t")
        j = 1000
        target = sampler.table[j]
        word = target << 1
        raw = word.to_bytes(16, "little") + ((target - 1) << 1).to_bytes(16, "little")
        out = sampler.sample(raw)
        self.assertEqual(int(out[0]), j + 1)
        self.assertEqual(int(out[1]), j)

    def test_key_width(self):
        x = gaussian_t(Stream(THIMZA_I, "Test", b"key"), 200000).astype(np.float64)
        self.assertAlmostEqual(x.std() / THIMZA_I.sigma_t, 1.0, delta=0.01)
        self.assertLess(abs(x.mean()) / THIMZA_I.sigma_t, 0.01)

    def test_nonce_width(self):
        x = gaussian_w(Stream(THIMZA_I, "Test", b"nonce"), 200000).astype(np.float64)
        self.assertAlmostEqual(x.std() / THIMZA_I.sigma_w, 1.0, delta=0.01)
        self.assertLess(abs(x.mean()) / THIMZA_I.sigma_w, 0.01)

    def test_base_width(self):
        y = base_sampler("w").sample(Stream(THIMZA_I, "Test", b"base").read(16 * 200000))
        sigma0 = (2 ** 74 / ((1 + K1 * K1) * (1 + K2 * K2))) ** 0.5
        self.assertAlmostEqual(y.astype(np.float64).std() / sigma0, 1.0, delta=0.01)

    def test_challenge(self):
        for P in (THIMZA_I, THIMZA_V):
            c = challenge(Stream(P, "Chal", b"c"), P.omega)
            self.assertEqual(c.shape, (PHI,))
            self.assertEqual(int(np.count_nonzero(c)), P.omega)
            self.assertTrue(set(np.unique(c).tolist()) <= {-1, 0, 1})
            d = challenge(Stream(P, "Chal", b"c"), P.omega)
            self.assertTrue(np.array_equal(c, d))


if __name__ == "__main__":
    unittest.main()
