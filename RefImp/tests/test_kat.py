import os
import unittest

from thimza import kat

KAT_DIR = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "kat")


class KatTest(unittest.TestCase):
    def test_known_answers(self):
        for P in kat.all_levels():
            with open(os.path.join(KAT_DIR, kat.file_name(P))) as handle:
                count, failures = kat.check(handle.read())
            self.assertEqual(count, len(kat.CASES))
            self.assertEqual(failures, [])

    def test_sampler_tables(self):
        from thimza.sampler import base_sampler
        self.assertEqual(base_sampler("w").digest(), kat.TABLE_DIGESTS["w"])
        self.assertEqual(base_sampler("t").digest(), kat.TABLE_DIGESTS["t"])


if __name__ == "__main__":
    unittest.main()
