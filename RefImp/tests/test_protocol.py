import os
import unittest

from thimza import adversary
from thimza.params import THIMZA_I, THIMZA_III
from thimza.protocol import (decode_request, encode_req1, encode_req2, encode_req3,
                             local_session)
from thimza.scheme import ABORT_OPENING, keygen


class ProtocolTest(unittest.TestCase):
    def test_request_encodings(self):
        P = THIMZA_I
        cmts = [os.urandom(P.cmt_bytes) for _ in range(3)]
        openings = [os.urandom(P.opening_bytes) for _ in range(3)]
        self.assertEqual(decode_request(P, encode_req1(b"m")), (1, (b"m",)))
        kind, fields = decode_request(P, encode_req2(b"m", [1, 2, 9], cmts))
        self.assertEqual((kind, fields[1], fields[2]), (2, [1, 2, 9], cmts))
        kind, fields = decode_request(P, encode_req3([1, 2, 9], cmts, openings))
        self.assertEqual((kind, fields[2]), (3, openings))

    def test_local_session_sizes(self):
        for P in (THIMZA_I, THIMZA_III):
            material = keygen(P, 6, 4)
            result = local_session(material, b"protocol", [2, 3, 5, 6])
            self.assertEqual(result.status, "valid")
            sent = [max(r.bytes_out.values()) - 1 for r in result.records]
            self.assertEqual(sent, [P.cmt_bytes, P.opening_bytes, P.response_bytes])

    def test_scenarios(self):
        material = keygen(THIMZA_I, 9, 8)
        signers = list(range(1, 9))
        outcomes = {}
        for name in adversary.SCENARIOS:
            outcomes[name] = adversary.run(material, name, b"scenarios", signers, spare=9)
        self.assertEqual(outcomes["honest"]["status"], "valid")
        bad = outcomes["bad_opening"]
        self.assertEqual(bad["status"], "aborted_round_3")
        self.assertEqual(bad["honest_aborts"], 7)
        self.assertTrue(all(code == ABORT_OPENING for code in bad["aborts"].values()))
        self.assertEqual(bad["identified"], [8])
        self.assertEqual(outcomes["bad_response"]["valid"], False)
        self.assertEqual(outcomes["split_view"]["valid"], False)
        self.assertEqual(outcomes["split_view"]["honest_aborts"], 0)
        self.assertEqual(outcomes["withheld_opening"]["status"], "valid")
        self.assertEqual(outcomes["withheld_opening"]["first_attempt"]["silent"], [8])
        self.assertEqual(outcomes["replay"]["replayed_round_3_reply"], "abort 1")
        self.assertEqual(outcomes["replay"]["replayed_round_2_reply"], "abort 4")


if __name__ == "__main__":
    unittest.main()
