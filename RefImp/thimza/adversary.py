import os

import numpy as np

from .codec import pack, unpack
from .protocol import (ABORT, CMT, OPEN, REQ1, REQ2, REQ3, RESP, Coordinator, LocalTransport,
                       SessionResult, SignerEndpoint, decode_reply, encode_req2, encode_req3,
                       summarize)
from .sampler import uniform
from .xof import Stream

SCENARIOS = ("honest", "bad_opening", "bad_response", "withheld_opening", "split_view",
             "replay")


class BadOpeningEndpoint(SignerEndpoint):
    def on_req2(self, message, signers, commitments):
        reply = super().on_req2(message, signers, commitments)
        if reply[0] != OPEN:
            return reply
        P = self.params
        values = unpack(reply[1:], P.bits_c, P.k * P.phi)
        values[0] = (values[0] + np.uint64(1)) % np.uint64(P.q_c)
        return bytes([OPEN]) + pack(values, P.bits_c)


class BadResponseEndpoint(SignerEndpoint):
    def on_req3(self, signers, commitments, openings):
        reply = super().on_req3(signers, commitments, openings)
        if reply[0] != RESP:
            return reply
        P = self.params
        noise = uniform(Stream(P, "Test", os.urandom(32)), P.ell * P.phi)
        return bytes([RESP]) + pack(noise, P.bits_q)


class SilentEndpoint(SignerEndpoint):
    def __init__(self, share, silent_round):
        super().__init__(share)
        self.silent_round = silent_round

    def handle(self, data):
        if data and data[0] == {1: REQ1, 2: REQ2, 3: REQ3}[self.silent_round]:
            return None
        return super().handle(data)


class EquivocatingEndpoint(SignerEndpoint):
    def __init__(self, share):
        super().__init__(share)
        self.alternate = None

    def on_req1(self, message):
        first = self.signer.sign1(message)
        self.alternate = self.signer.sign1(message)
        return bytes([CMT]) + first


class SplitViewCoordinator(Coordinator):
    def __init__(self, vk, transport, corrupt, equivocator):
        super().__init__(vk, transport)
        self.corrupt = corrupt
        self.equivocator = equivocator

    def sign(self, message, candidates, threshold):
        result = SessionResult()
        message = bytes(message)
        commitments = self.round_one(message, candidates)
        signers = self.choose(commitments, threshold)
        result.signers = signers
        alternate = dict(commitments)
        alternate[self.corrupt] = self.equivocator.alternate
        honest = [i for i in signers if i != self.corrupt]
        group_b = set(honest[len(honest) // 2:])
        view_a = encode_req2(message, signers, [commitments[j] for j in signers])
        view_b = encode_req2(message, signers, [alternate[j] for j in signers])
        replies = self.transport.exchange(2, {i: (view_b if i in group_b else view_a)
                                              for i in signers})
        result.round_reached = 2
        openings = self.collect(replies, OPEN, result)
        second = self.equivocator.handle(view_b)
        openings_b = dict(openings)
        openings_b[self.corrupt] = decode_reply(self.params, second)[1]
        req_a = encode_req3(signers, [commitments[j] for j in signers],
                            [openings[j] for j in signers])
        req_b = encode_req3(signers, [alternate[j] for j in signers],
                            [openings_b[j] for j in signers])
        replies = self.transport.exchange(3, {i: (req_b if i in group_b else req_a)
                                              for i in signers})
        result.round_reached = 3
        responses = self.collect(replies, RESP, result)
        if len(responses) < len(signers):
            result.status = "aborted_round_3"
            return self._close(result)
        self.finish(message, signers, openings, responses, result)
        return self._close(result)


class RecordingCoordinator(Coordinator):
    def __init__(self, vk, transport):
        super().__init__(vk, transport)
        self.sent = {}

    def requests_two(self, message, signers, commitments):
        requests = super().requests_two(message, signers, commitments)
        self.sent[2] = requests
        return requests

    def requests_three(self, signers, commitments, openings):
        requests = super().requests_three(signers, commitments, openings)
        self.sent[3] = requests
        return requests


def _honest_summary(result, corrupt):
    honest = set(result.signers) - set(corrupt)
    return summarize(result.records, honest)


def _session_bytes(result, corrupt=()):
    sent = 0
    received = 0
    for record in result.records:
        honest = [p for p in record.bytes_in if p not in corrupt]
        if honest:
            received += max(record.bytes_in[p] for p in honest)
            sent += max(record.bytes_out[p] for p in honest)
    return sent, received


def run(material, scenario, message, signers, spare=None):
    vk = material.vk
    threshold = material.share(signers[0]).threshold
    corrupt = signers[-1]
    out = {"scenario": scenario, "t": threshold, "corrupt": None}
    if scenario == "honest":
        endpoints = {i: SignerEndpoint(material.share(i)) for i in signers}
        result = Coordinator(vk, LocalTransport(endpoints)).sign(message, signers, threshold)
        corrupt_set = ()
    elif scenario in ("bad_opening", "bad_response"):
        cls = BadOpeningEndpoint if scenario == "bad_opening" else BadResponseEndpoint
        endpoints = {i: (cls(material.share(i)) if i == corrupt
                         else SignerEndpoint(material.share(i))) for i in signers}
        result = Coordinator(vk, LocalTransport(endpoints)).sign(message, signers, threshold)
        corrupt_set = (corrupt,)
        out["corrupt"] = corrupt
    elif scenario == "withheld_opening":
        candidates = list(signers) + [spare]
        endpoints = {i: (SilentEndpoint(material.share(i), 2) if i == corrupt
                         else SignerEndpoint(material.share(i))) for i in candidates}
        transport = LocalTransport(endpoints)
        first = Coordinator(vk, transport).sign(message, candidates, threshold)
        retry_candidates = [i for i in candidates if i != corrupt]
        second = Coordinator(vk, transport).sign(message, retry_candidates, threshold)
        corrupt_set = (corrupt,)
        out["corrupt"] = corrupt
        out["first_attempt"] = {"status": first.status, "round_reached": first.round_reached,
                                "silent": first.silent,
                                "rounds": _honest_summary(first, corrupt_set)}
        sent1, recv1 = _session_bytes(first, corrupt_set)
        sent2, recv2 = _session_bytes(second, corrupt_set)
        out["bytes_sent_per_honest_signer"] = sent1 + sent2
        out["bytes_received_per_honest_signer"] = recv1 + recv2
        out["status"] = second.status
        out["valid"] = second.valid
        out["rounds"] = _honest_summary(second, corrupt_set)
        out["rounds_total"] = len(first.records) + len(second.records)
        out["combine_ms"] = second.combine_ns / 1e6
        out["verify_ms"] = second.verify_ns / 1e6
        return out
    elif scenario == "split_view":
        endpoints = {i: (EquivocatingEndpoint(material.share(i)) if i == corrupt
                         else SignerEndpoint(material.share(i))) for i in signers}
        transport = LocalTransport(endpoints)
        coordinator = SplitViewCoordinator(vk, transport, corrupt, endpoints[corrupt])
        result = coordinator.sign(message, signers, threshold)
        corrupt_set = (corrupt,)
        out["corrupt"] = corrupt
    elif scenario == "replay":
        endpoints = {i: SignerEndpoint(material.share(i)) for i in signers}
        coordinator = RecordingCoordinator(vk, LocalTransport(endpoints))
        result = coordinator.sign(message, signers, threshold)
        target = signers[0]
        replay3 = endpoints[target].handle(coordinator.sent[3][target])
        replay2 = endpoints[target].handle(coordinator.sent[2][target])
        out["replayed_round_3_reply"] = "abort %d" % replay3[1] if replay3[0] == ABORT else "accepted"
        out["replayed_round_2_reply"] = "abort %d" % replay2[1] if replay2[0] == ABORT else "accepted"
        corrupt_set = ()
    else:
        raise ValueError(scenario)
    sent, received = _session_bytes(result, corrupt_set)
    out.update({
        "status": result.status,
        "valid": result.valid,
        "round_reached": result.round_reached,
        "aborts": {str(k): v for k, v in result.aborts.items()},
        "identified": list(result.cheaters),
        "honest_aborts": sum(1 for k in result.aborts if k not in corrupt_set),
        "rounds": _honest_summary(result, corrupt_set),
        "rounds_total": len(result.records),
        "bytes_sent_per_honest_signer": sent,
        "bytes_received_per_honest_signer": received,
        "combine_ms": result.combine_ns / 1e6,
        "verify_ms": result.verify_ns / 1e6,
    })
    return out
