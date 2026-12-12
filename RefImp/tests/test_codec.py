import unittest

import numpy as np

from thimza.codec import (DecodingError, EncodingOverflow, pack, rice_decode, rice_encode,
                          unpack, unpack_sum)


class CodecTest(unittest.TestCase):
    def setUp(self):
        self.rng = np.random.default_rng(7)

    def reference_pack(self, v, bits):
        expanded = (v[:, None] >> np.arange(bits, dtype=np.uint64)) & np.uint64(1)
        return np.packbits(expanded.astype(np.uint8).reshape(-1), bitorder="little").tobytes()

    def test_pack_matches_bit_order(self):
        for bits in (1, 8, 9, 12, 13, 14, 49, 57):
            v = self.rng.integers(0, 1 << bits, 512, dtype=np.uint64)
            data = pack(v, bits)
            self.assertEqual(data, self.reference_pack(v, bits))
            self.assertTrue(np.array_equal(unpack(data, bits, 512), v))

    def test_unpack_sum(self):
        v = self.rng.integers(0, 8160, (20, 512), dtype=np.uint64)
        data = b"".join(pack(row, 13) for row in v)
        self.assertTrue(np.array_equal(unpack_sum(data, 13, 512, 20, 8160),
                                       v.sum(axis=0, dtype=np.uint64)))
        v[3, 5] = 8170
        data = b"".join(pack(row, 13) for row in v)
        with self.assertRaises(DecodingError):
            unpack_sum(data, 13, 512, 20, 8160)

    def test_rice_roundtrip(self):
        x = np.round(self.rng.normal(0, 4.0, 2560)).astype(np.int64)
        data = rice_encode(x, 2, 2560 * 5)
        self.assertEqual(len(data), 1600)
        self.assertTrue(np.array_equal(rice_decode(data, 2560, 2, 2560 * 5, 255), x))
        z = np.round(self.rng.normal(0, 2.0 ** 42, 2048)).astype(np.int64)
        data = rice_encode(z, 42, 2048 * 45)
        self.assertTrue(np.array_equal(rice_decode(data, 2048, 42, 2048 * 45, 2 ** 48), z))

    def test_rice_rejects_noncanonical(self):
        x = np.zeros(64, dtype=np.int64)
        data = bytearray(rice_encode(x, 2, 64 * 5))
        bad = bytearray(data)
        bad[2 * 64 // 8] |= 1
        with self.assertRaises(DecodingError):
            rice_decode(bytes(bad), 64, 2, 64 * 5, 255)
        bad = bytearray(data)
        bad[-1] |= 0x80
        with self.assertRaises(DecodingError):
            rice_decode(bytes(bad), 64, 2, 64 * 5, 255)
        with self.assertRaises(DecodingError):
            rice_decode(bytes(data[:-1]), 64, 2, 64 * 5, 255)

    def test_rice_overflow(self):
        x = np.full(64, 1000, dtype=np.int64)
        with self.assertRaises(EncodingOverflow):
            rice_encode(x, 2, 64 * 5)


if __name__ == "__main__":
    unittest.main()
