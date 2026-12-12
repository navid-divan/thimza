import unittest

from thimza import net
from thimza.params import THIMZA_I
from thimza.scheme import keygen


class NetworkTest(unittest.TestCase):
    def test_networked_session(self):
        material = keygen(THIMZA_I, 5, 4)
        out = net.run_network(material, [1, 2, 3, 4], b"network", workers=2,
                              link=net.Link(1.0, 1000.0))
        self.assertEqual(out["status"], "valid")
        self.assertEqual(len(out["party_stats"]), 4)

    def test_networked_retry(self):
        material = keygen(THIMZA_I, 5, 4)
        out = net.run_network(material, [1, 2, 3, 4, 5], b"network", workers=2,
                              behaviours={4: "bad_opening"}, retry=True)
        self.assertEqual([a["status"] for a in out["attempts"]], ["aborted_round_3", "valid"])
        self.assertEqual(out["attempts"][0]["cheaters"], [4])


if __name__ == "__main__":
    unittest.main()
