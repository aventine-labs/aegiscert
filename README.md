# AegisCert

[![CI](https://github.com/aventine-labs/aegiscert/actions/workflows/ci.yml/badge.svg)](https://github.com/aventine-labs/aegiscert/actions/workflows/ci.yml)
[![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/aventine-labs/aegiscert/badge)](https://scorecard.dev/viewer/?uri=github.com/aventine-labs/aegiscert)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

**Standalone, Rocq-verified offline verifier for formal proofs (`.acert`, DIMACS + LRAT, VIPR 1.0 MILP, Metamath `.mm`) and in-toto DSSE v1.0 Ed25519 attestations.**

Verify SAT, SMT, MILP, polynomial-ring, and Metamath proofs in milliseconds with a **< 1,000-line zero-I/O mathematical Trusted Computing Base** (`include/aegiscert_core_tcb.hpp`), without ever trusting the SAT/SMT solver that produced the proof.

```bash
# Build native C++20 verifier (OpenSSL 3 libcrypto/libssl + pthreads only)
make build

# Run self-test (offline .acert, PolyRing, PackedNmod, Metamath, Ed25519, forged rejection)
./bin/aegiscert self-test --json

# Verify raw DIMACS CNF + ASCII LRAT proof from CaDiCaL / Kissat
./bin/aegiscert verify-raw --cnf formula.cnf --lrat proof.lrat --json

# Verify raw VIPR 1.0 MILP infeasibility certificate (Farkas + Chvatal-Gomory cuts)
./bin/aegiscert verify-raw --vipr infeas.vipr --json

# Verify raw Metamath .mm theorem database
./bin/aegiscert verify-raw --mm demo.mm --json

# Sign & verify in-toto DSSE v1.0 Ed25519 envelopes
./bin/aegiscert dsse-verify --envelope proof.dsse.json --pubkey key.pub --json
```

---

## Why AegisCert?

Modern SAT solvers, SMT solvers, and optimizing compilers contain hundreds of thousands of lines of complex C++ heuristics. Treating solver output as ground truth puts the entire solver inside your Trusted Computing Base (TCB).

**AegisCert** shrinks the verification TCB to a tiny, inspectable, pure-memory mathematical core backed by machine-checked soundness proofs in **The Rocq Prover 9.1.1**:

| Component | Hard Gate | What It Proves / Checks |
| :--- | :--- | :--- |
| **`include/aegiscert_core_tcb.hpp`** | **`984` LOC (`< 1,000`)**, zero filesystem/socket/exec/fork | LRAT/RUP propositional chains, canonical Tseitin gate-to-CNF, arbitrary-precision Farkas & Chvatal-Gomory integer cuts, polynomial-ring normalization |
| **`include/aegiscert_metamath_tcb.hpp`** | **`238` LOC (`< 250`)**, zero I/O | Metamath RPN proof stack, `$f`/`$e` hypotheses, and `$d` disjoint-variable substitution rules |
| **`include/aegiscert_packed_poly_nmod_tcb.hpp`** | **`211` LOC (`< 250`)**, zero I/O | Guard-bit 16-bit lane monomial packing & precomputed modular polynomial homomorphisms |
| **`rocq/AegisCertSoundness.v`** | **`21/21` Closed Theorems**, **`* Axioms: <none>`** via `rocq check -o` | Constructive soundness proofs for RUP/LRAT, Tseitin, Farkas, Chvatal-Gomory floor cuts, McCarthy arrays, Metamath `$d`, PolyRing, FSST/ALP/VSR, Merkle redaction, and x86_64 forward simulation |
| **`src/cakeml/cake_vipr.cml`** | Independent CakeML reference kernel | Cross-language VIPR rational/Chvatal-Gomory certificate verification |

---

## Key Capabilities

- **Orthogonal Mathematical Truth vs. Cryptographic Identity:** Unsigned mathematically valid `.acert` proofs verify as `VERIFIED_UNSAT` (math holds without a key); cryptographically signed proofs with a single mutated proof step are **always rejected** (a valid Ed25519 signature never rescues a false proof).
- **Raw Open Proof Standards (No Lock-In):** Verify raw DIMACS CNF + LRAT, raw VIPR 1.0 MILP certificates, raw Metamath `.mm` databases, and standard in-toto DSSE v1.0 envelopes directly from the CLI.
- **Assurance Passports & Blast-Radius Auditing:** Render standalone SVG Assurance Passports (`aegiscert passport proof.acert --svg passport.svg`) and query every certificate affected if an upstream checker is ever compromised (`aegiscert blast-radius <dir> --compromised-checker <id>`).
- **Hostile Proof Testing (`ASan+UBSan` + `-O3`):** Every CI run compiles and runs our standalone adversarial proof lab (`test/aegiscert_public_oss_oracle.cpp`) and raw/DSSE falsification oracle (`test/aegiscert_raw_and_dsse_arch30_oracle.cpp`), including a 2,000-iteration hostile proof fuzzer on satisfiable CNF and linear systems.

---

## Proof-Carrying PRs GitHub Action

Gate pull requests on verifiable formal proofs or in-toto DSSE attestations:

```yaml
- name: Verify Proof-Carrying PR
  uses: aventine-labs/aegiscert@v1.0.0
  with:
    mode: acert
    file: proofs/critical_invariant.acert
```

---

## Build & Verify From Source

### Native C++20 Verifier & Oracles (Linux / macOS)

Requirements: `g++` or `clang++` (C++20) and OpenSSL 3 (`libssl-dev` on Debian/Ubuntu, `openssl@3` via Homebrew on macOS).

```bash
git clone https://github.com/aventine-labs/aegiscert.git
cd aegiscert
make build
make test
```

### Machine-Checked Rocq 9.1.1 Soundness Proof Verification (Optional)

If you have The Rocq Prover `9.1.1` installed (`rocq` / `coqchk`):

```bash
make verify-rocq
```

This enforces zero `Admitted`/`Axiom`/`Parameter`/`Conjecture` declarations, checks `<1,000` / `<250` LOC TCB ceilings, compiles `rocq/AegisCertSoundness.v`, verifies all `21/21` `Print Assumptions` statements report `Closed under the global context`, and runs the independent tactic-free kernel checker `rocq check -o` asserting `* Axioms: <none>`.

---

## License, Security & Patent Boundary

- **License:** Apache License, Version 2.0 ([LICENSE](LICENSE)).
- **Patent Boundary:** Independently audited with `NONE` overlap across all 24 filed Aventine Labs LLC USPTO provisional patent applications; see [PATENT_BOUNDARY_AUDIT.md](PATENT_BOUNDARY_AUDIT.md).
- **Security Policy:** See [SECURITY.md](SECURITY.md).
