# Application Programming Interface of the Thimza Reference Implementation

This file describes the interface of the Python package `thimza`, so that other implementations can be compared with it and higher level applications can call it. The package exports the names below from `thimza/__init__.py`, and the protocol layer in `thimza/protocol.py` adds the messages of a coordinated session. All byte strings are Python `bytes`, and all party indices are integers from 1 to n.

## Parameter Sets

| Name | Description |
|---|---|
| `THIMZA_I`, `THIMZA_III`, `THIMZA_V` | Objects of the class `ParameterSet` for the security levels I, III and V |
| `LEVELS` | Dictionary from the names `Thimza-I`, `Thimza-III` and `Thimza-V` to the parameter sets |
| `get(level)` | Returns the parameter set for `1`, `3`, `5`, `I`, `III`, `V` or a name of `LEVELS` |

A `ParameterSet` holds the values of the parameter table of the TechSpec and derives the sizes in bytes of every object, for example `vk_bytes`, `cmt_bytes`, `opening_bytes`, `response_bytes`, `sig_bytes` and `share_bytes(n)`, the squared norm bound `bound_squared` as an exact integer, and the domain separation tag `domain(label)` of every hash function.

## Key Generation

| Function | Result |
|---|---|
| `keygen(params, n, threshold, rng=os.urandom)` | Object of the class `KeyMaterial` for `n` parties and the given threshold, with a fresh dealer seed |
| `keygen_internal(params, n, threshold, xi)` | Same as `keygen`, with the dealer seed `xi` of `params.seed_bytes` bytes given by the caller |

A `KeyMaterial` holds the verification key `vk`, an object of the class `PublicKey`, and the secret key shares, of which `share(i)` returns the share of party `i`, an object of the class `KeyShare`. The method `encode()` of both classes returns the byte encoding of the TechSpec, and the class methods `PublicKey.decode(params, data)` and `KeyShare.decode(data)` parse it and raise `DecodingError`, a subclass of `ValueError` defined in `thimza/codec.py`, on any malformed input. The property `PublicKey.tr` returns the hash of the encoded verification key that every hash input of the protocol contains.

## Signing

The class `Signer(share, compact=False)` runs the three rounds of one party and keeps its tokens. With `compact=True`, a token stores the nonce seed in place of the nonce and the opening, and the signer recomputes both when it needs them.

| Method | Input | Output |
|---|---|---|
| `sign1(message, rho=None)` | Message, and optionally the nonce seed of `params.seed_bytes` bytes | First message `cmt` of `params.cmt_bytes` bytes |
| `sign2(message, signers, commitments)` | Message, signer set in ascending order, one first message per member in the same order | Opening of `params.opening_bytes` bytes |
| `sign3(signers, commitments, openings)` | Signer set, first messages and openings of all members in the order of the signer set | Response of `params.response_bytes` bytes |
| `discard(commitment)` | First message of an open token | Removes the token |

The methods `sign2` and `sign3` raise the exception `Abort` when a check fails. Its attribute `code` holds the abort code of the TechSpec, from 1 to 9, and a failed call leaves the token unchanged. A successful call of `sign3` erases the token.

| Function | Input | Output |
|---|---|---|
| `combine(vk, message, signers, openings, responses)` | Verification key, message, signer set and the openings and responses of its members | Encoded signature of `params.sig_bytes` bytes, or the exception `DecodingError` for an opening or a response out of range, or `EncodingOverflow` for a signature that does not fit into its fixed size, both subclasses of `ValueError` |
| `verify(vk, message, signature)` | Verification key, message and encoded signature | `True` or `False`, where a malformed signature gives `False` |
| `sign_locally(material, message, signers, rng=os.urandom)` | Key material, message, signer set and the source of the nonce seeds | Encoded signature, computed by running all members in one process |

## Coordinated Sessions

The module `thimza.protocol` encodes the requests and replies of the wire format of the TechSpec.

| Name | Description |
|---|---|
| `encode_req1(message)`, `encode_req2(message, signers, commitments)`, `encode_req3(signers, commitments, openings)` | Requests of the three rounds |
| `decode_request(params, data)`, `decode_reply(params, data)` | Parsers that reject truncated input and trailing bytes |
| `SignerEndpoint(share, compact=False)` | Party that answers an encoded request with an encoded reply through its method `handle(data)`, where an abort becomes the reply `ABORT` with its code |
| `LocalTransport(endpoints)` | Delivers requests to endpoints in the same process and records the computation time and the bytes of every round |
| `Coordinator(vk, transport)` | Runs a session through the method `sign(message, candidates, threshold)` and returns a `SessionResult` |

A `SessionResult` holds the status, which is one of `valid`, `invalid_signature`, `too_few_commitments`, `aborted_round_2`, `aborted_round_3` and `rejected_at_combine`, the signer set, the signature, the abort codes of the parties, the silent parties, the parties identified by a mismatching opening, and the records of the rounds. Its method `as_dict()` returns the same data for a JSON report.

The module `thimza.net` runs a session with the parties in worker processes on TCP sockets through `run_network(material, candidates, message, workers=None, link=None, behaviours=None, timeout=30.0, retry=False)`, where `link` is a `Link(latency_ms, bandwidth_mbps)` and `behaviours` maps party indices to the corrupted behaviours of `thimza.adversary`. The module `thimza.adversary` runs the scenarios with corrupted parties through `run(material, scenario, message, signers, spare=None)`.

## Command Line

Key generation, signing, verification, the coordinated sessions over TCP and the scenarios with corrupted parties are also reachable from the command line with `python3 -m thimza <command>`, as the README describes. The commands `keygen`, `sign` and `verify` exchange the encodings of the TechSpec through files, so another implementation can verify signatures of this one and the reverse.
