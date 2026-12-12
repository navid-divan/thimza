# Thimza Reference Implementation

Threshold signatures over lattices face two practical problems. The messages of each signing round grow with the size of the signer set, and the parties often keep a state between sessions, which complicates deployment. Thimza is a three round threshold signature scheme over module lattices in the sense of Threshold Raccoon, which keeps the parties stateless across sessions and sends short messages in every round. This folder contains the reference implementation of Thimza, which accompanies the Technical Specification (TechSpec) and the Report on Experimental Evaluation (ExpEval) of the Thimza package.

The implementation is written in Python 3 with NumPy. It covers key generation by a trusted dealer, the three signing rounds, the combiner, verification, all byte encodings, known answer tests (KATs), a benchmark suite, a networked execution over TCP with separate worker processes, and executions with corrupted parties. The source code contains no comments, and this file serves as its documentation.

## Authors and Contacts

| Author | Affiliation | Email |
|---|---|---|
| Navid Abapour (primary contact) | Surrey Centre for Cyber Security, University of Surrey, UK | n.abapour@surrey.ac.uk |
| Hamidreza Amini Khorasgani | Department of Computer Science, Purdue University, USA | haminikh@purdue.edu |

The team mailing list is thimza@googlegroups.com, and the public repository of the project is https://github.com/navid-divan/thimza.

## Requirements

The core code needs Python 3.9 or later and NumPy 1.24 or later. The plotting command needs matplotlib 3.5 or later in addition. The hash functions SHAKE256 and SHA3-256 come from the `hashlib` module of the Python standard library, so no cryptographic library is required. The test suite passes with Python 3.12.3 and NumPy 2.3.1, and with Python 3.9.6 and NumPy 1.24.3. The file `requirements-lock.txt` lists the exact versions of all dependencies that produced the measurements in `results/`. On the Baseline Platform of the Threshold Call, Ubuntu 24.04 or 26.04, the virtual environment of the build script needs the system package `python3-venv`, which `sudo apt install python3-venv` installs.

## Folder Layout

| Path | Content |
|---|---|
| `thimza/` | Python package with the core code |
| `scripts/` | Scripts for the build, the tests, the known answer tests and the benchmarks |
| `tests/` | Unit and integration tests based on `unittest` |
| `kat/` | Known answer test files `Thimza-I.kat`, `Thimza-III.kat` and `Thimza-V.kat` |
| `results/` | Measurements in CSV and JSON format and the figures produced from them |
| `requirements.txt` | Python dependencies of the core code |
| `requirements-lock.txt` | Exact versions of all dependencies used for the measurements |
| `API.md` | Application programming interface of the package |
| `pyproject.toml` | Package metadata for installation with `pip` |
| `LICENSE` | MIT License |

## Quick Start

Clone the repository with `git clone https://github.com/navid-divan/thimza.git` and enter the folder that contains this file. The commands below build the implementation in a virtual environment, run one signing session at security level I with five parties and threshold three, run the tests and the executions with corrupted parties, and check the known answer tests. All commands run from this folder.

```bash
./scripts/build.sh
.venv/bin/python -m thimza demo --level 1 --n 5 --t 3
./scripts/test.sh
./scripts/kat.sh
```

## Scripts

The scripts in `scripts/` use the virtual environment `.venv` that the build script creates, and fall back to `python3` when it does not exist.

| Script | Purpose |
|---|---|
| `scripts/build.sh` | Creates `.venv`, installs NumPy and matplotlib, compiles the modules to bytecode and runs one signing session. The option `--pinned` installs the exact versions of `requirements-lock.txt`. The variable `PYTHON` selects the interpreter. |
| `scripts/test.sh` | Runs the 41 unit and integration tests, the six scenarios of the section on corrupted parties at threshold five and one networked session with four parties |
| `scripts/kat.sh [DIR]` | Generates the known answer tests into `DIR`, default `kat-generated`, compares them byte by byte with the files in `kat/` and checks every entry of `kat/` |
| `scripts/bench.sh [--quick]` | Runs the complete benchmark suite into `results/`, or the folder given by the variable `OUT`, and draws the figures |

The command `demo` prints a JSON report with the parameter set, the signer set, the time of key generation, the median computation time of each round over the signers, the bytes each signer sends and receives per round, the time of the combiner and of verification, and the sizes of the verification key, the signature and a secret key share.

## Command Line Interface

The package runs as `python3 -m thimza <command>`. The option `--level` accepts `1`, `3`, `5`, the roman numerals `I`, `III`, `V` or the names `Thimza-I`, `Thimza-III`, `Thimza-V`. Messages are given as text with `--message` or in hexadecimal with `--message-hex`.

| Command | Purpose |
|---|---|
| `demo` | Key generation and one honest signing session in one process |
| `keygen --n N --t T --out DIR` | Dealer key generation, which writes `vk.bin` and `share_i.bin` for every party `i` |
| `sign --keys DIR --signers 1,3,5 --out FILE` | Signing session among the listed parties with the key files in `DIR` |
| `verify --vk FILE --sig FILE` | Verification of a signature, which prints `valid` or `invalid` |
| `kat-gen --out DIR` | Generation of the known answer test files |
| `kat-check --dir DIR` | Recomputation and comparison of every known answer test entry |
| `scenario --name NAME --t T` | Signing session with one corrupted party, see the section on corrupted parties |
| `network --t T --latency-ms L --bandwidth-mbps B` | Signing session over TCP with worker processes and a link model |
| `bench WHAT` | Benchmarks, where `WHAT` is `all`, `rounds`, `keygen`, `memory`, `compact`, `scenarios`, `network`, `sizes`, `encoding`, `tables` or `environment` |
| `figures --results DIR --out DIR` | Figures in PDF format from the benchmark results |

The file `vk.bin` holds one byte with the security level followed by the encoded verification key. The command `sign` writes the encoded signature, and the command `verify` reads the same files.

## Library Interface

The file `API.md` describes every exported function and class. The main functions are exported by the package. The first example signs and verifies in one call, and the second example runs the three rounds explicitly.

```python
from thimza import THIMZA_I, keygen, sign_locally, verify

material = keygen(THIMZA_I, 5, 3)
signature = sign_locally(material, b"message", [1, 3, 5])
assert verify(material.vk, b"message", signature)
```

```python
from thimza import THIMZA_III, Signer, combine, keygen, verify

material = keygen(THIMZA_III, 7, 4)
signers = [2, 3, 5, 7]
parties = {i: Signer(material.share(i)) for i in signers}
message = b"message"
commitments = [parties[i].sign1(message) for i in signers]
openings = [parties[i].sign2(message, signers, commitments) for i in signers]
responses = [parties[i].sign3(signers, commitments, openings) for i in signers]
signature = combine(material.vk, message, signers, openings, responses)
assert verify(material.vk, message, signature)
```

A signer raises the exception `Abort` with an abort code when a check of round two or round three fails. The codes are listed in the TechSpec and in the table below.

| Code | Reason |
|---|---|
| 1 | No token of this signer in the required phase |
| 2 | Malformed signer set, or a signer set that differs from round two |
| 3 | The signer is not in the signer set |
| 4 | The first message of the signer is missing from the request |
| 5 | The message differs from the message of the token |
| 6 | The request differs from the digest stored in round two |
| 7 | An opening does not match its first message |
| 8 | The own opening of the signer was altered |
| 9 | Malformed encoding |

The class `Signer` accepts the option `compact=True`. In this mode a token stores the nonce seed instead of the nonce vector and the opening, and the signer recomputes both in rounds two and three. The token of an open session then takes about 150 bytes instead of about 20 kilobytes at level I.

## Parameter Sets

All parameter sets use the ring of integer polynomials modulo X^512 + 1 and the prime modulus q = 2^49 - 2^41 + 1, with nonce width 2^37, secret width 2^20, rounding of the first messages by 36 bits and at most 1024 signers. The sizes below are in bytes. The last three columns give the bytes that one signer sends in rounds one, two and three.

| Name | Level | (l, k) | Challenge weight | Rounding (t, w) | Verification key | Signature | Round 1 | Round 2 | Round 3 |
|---|---|---|---|---|---|---|---|---|---|
| `Thimza-I` | I | (4, 5) | 19 | (37, 40) | 3872 | 13152 | 80 | 4160 | 12544 |
| `Thimza-III` | III | (6, 7) | 31 | (36, 40) | 5856 | 19568 | 120 | 5824 | 18816 |
| `Thimza-V` | V | (7, 8) | 44 | (35, 41) | 7200 | 22272 | 160 | 6656 | 21952 |

A secret key share of party i takes 3136 l + 2 lambda (n - 1) / 8 bytes, where lambda is 128, 192 or 256 and n is the number of parties. The derived quantities, such as the norm bound B, appear in `thimza/params.py` and in the output of `python3 -m thimza bench sizes`.

## Mapping to the Specification

| Module | Content |
|---|---|
| `params.py` | Parameter sets, derived sizes, the norm bound and the domain separation tags |
| `ring.py` | Arithmetic modulo q, the number theoretic transform, rounding and centered reduction |
| `xof.py` | Little endian integer encodings and SHAKE256 streams with domain separation |
| `sampler.py` | Uniform sampling modulo q, the discrete Gaussian samplers and the challenge sampler |
| `codec.py` | Bit packing of vectors and the Rice encoding of the signature parts |
| `shamir.py` | Shamir sharing with evaluation points 1 to n and Lagrange coefficients |
| `scheme.py` | Key generation, the three signing rounds, the combiner, verification and all hash functions |
| `protocol.py` | Wire format of requests and replies, signer endpoints, the coordinator and the local transport |
| `adversary.py` | Corrupted signer endpoints and coordinators for the evaluation |
| `net.py` | Execution over TCP with worker processes, timeouts, retries and a link model |
| `kat.py` | Generation and checking of known answer tests |
| `bench.py` | Benchmark suite and the record of the platform |
| `figures.py` | Figures from the benchmark results |
| `__main__.py` | Command line interface |

## Encodings

Integers in headers are encoded in little endian order. A vector of coefficients in a range of b bits is packed in groups of eight coefficients into b bytes, with the least significant bits first. The verification key is the 32 byte matrix seed followed by the packed rounded vector t. A key share holds the level, n, t and the index of the party, the verification key, the packed share of the secret and the seeds that the party shares with every other party.

The signature is the challenge seed followed by the encodings of z and of the hint h. Each of the two parts uses a Rice layout of fixed size. The layout stores the low bits of all coefficients, then one sign bit per coefficient, then the high part of every coefficient in unary, and finally zero bits up to the fixed size. Decoding is canonical, since it rejects nonzero padding, a negative sign on a zero coefficient, truncated input and coefficients out of range. The probability that an honest signature does not fit into its fixed size is below 2^-1000 for every parameter set.

Requests and replies of the signing protocol start with one type byte. Over TCP every message is preceded by its length in four bytes in big endian order. The TechSpec gives the complete byte layout of every object.

## Randomness and Known Answer Tests

The implementation draws fresh randomness in two places only. Key generation draws one seed xi of 2 lambda bits, and round one of every signer draws one nonce seed rho of 2 lambda bits, both from `os.urandom`. Every other value is derived from these seeds and from public data by SHAKE256 streams with distinct domain separation tags. The functions `keygen_internal(params, n, t, xi)` and `Signer.sign1(message, rho)` accept the seeds as arguments, which allows deterministic tests.

Each file in `kat/` contains four entries for the pairs (n, t) equal to (2, 2), (3, 2), (5, 3) and (16, 9). Every entry lists the dealer seed, the message, the signer set, the verification key, its hash tr, the SHA3-256 digest of every key share, the nonce seeds, the first messages, the SHA3-256 digests of the openings and of the responses, and the final signature. The command `kat-check` recomputes every value, verifies the signature and checks that a modified signature is rejected. The tests also check the SHA3-256 digests of the two cumulative distribution tables of the Gaussian sampler.

## Tests

The command `python3 -m unittest discover -s tests` runs 41 tests in a few seconds. They compare the number theoretic transform with schoolbook multiplication, check the samplers and their tables, the packing and Rice encodings, Shamir sharing and the fast evaluation, run end to end signing at all levels for several pairs (n, t), check the sizes, the abort codes of rounds two and three, the compact tokens, determinism, the wire format, the scenarios with corrupted parties, the known answer tests and a networked session with a retry.

## Benchmarks

The command below runs the complete benchmark suite and writes CSV and JSON files to `results/`. The suite measures every phase of the protocol for t from 2 to 1024 at the three levels, key generation for n up to 1024, the memory of each round and of the tokens, the compact tokens, the scenarios with corrupted parties, networked sessions over three link models, the analytic sizes, the overflow bounds of the signature encoding and the sampler tables. The complete run takes about ten minutes on the platform of the evaluation, and the option `--quick` runs a reduced suite in less than a minute.

```bash
./scripts/bench.sh
```

The script runs the two commands below, which can also be called directly.

```bash
python3 -m thimza bench all --out results
python3 -m thimza figures --results results --out results/figures
```

The rows of `rounds.csv` report, per parameter set, t and phase, the median, mean, minimum and maximum time in milliseconds over all parties and repetitions, and the bytes sent and received by one party. The file `environment.csv` records the processor, the memory, the operating system and the versions of Python, NumPy and OpenSSL.

## Networked Execution

The command `network` and the benchmark `network` start the parties in separate worker processes. Each worker serves a group of parties on TCP sockets of the loopback interface, and the coordinator runs in the main process. A link model adds a delay of L milliseconds plus the transmission time of every message at B megabits per second. The coordinator waits for each reply up to a timeout. A party that does not reply in time, or whose opening does not match its first message, is excluded, and the coordinator restarts the session with another signer set when the option to retry is set.

## Executions with Corrupted Parties

The command `scenario` and the benchmark `scenarios` run the following executions, of which all but the first have one corrupted party or a corrupted coordinator.

| Scenario | Behaviour | Outcome |
|---|---|---|
| `honest` | All parties follow the protocol | Valid signature |
| `bad_opening` | One party sends an opening that does not match its first message | All honest parties abort in round three with code 7, and the coordinator identifies the party |
| `bad_response` | One party sends a random response | The combiner rejects the result, and no valid signature is produced |
| `withheld_opening` | One party does not reply in round two | The coordinator replaces the party and the second attempt produces a valid signature |
| `split_view` | The coordinator sends two different signer views | The masks do not cancel and the combiner rejects the result |
| `replay` | The coordinator replays requests of a finished session | The signer aborts with code 1 in round three and code 4 in round two |

## Design Rationale

The implementation favors clarity over speed, as the Threshold Call asks of the core code. Python lets every function follow an algorithm of the TechSpec line by line, NumPy provides the vectorized arithmetic modulo the 49 bit prime q on unsigned 64 bit integers, with the quotient of a product estimated in double precision, and the module `hashlib` provides SHAKE256 and SHA3-256 through OpenSSL. The package contains no compiled code of its own, so the build only installs NumPy and matplotlib. The Gaussian samplers use exact cumulative distribution tables with 127 bits of precision, which costs time in round one but makes every sample a deterministic function of the SHAKE256 output, as the known answer tests require.

## Security Notes

This implementation serves as a reference for the specification and for the evaluation. It is not constant time, since Python integers, NumPy arithmetic, rejection sampling and the table search of the Gaussian sampler depend on secret values. It does not erase secret values from memory, and key generation relies on a trusted dealer. It should not protect real data in its current form.

## License

The code is released under the MIT License, see `LICENSE`. NumPy is distributed under the `BSD-3-Clause` license, and matplotlib, which only the figures need, is distributed under the matplotlib license, which is based on the license of the Python Software Foundation.
