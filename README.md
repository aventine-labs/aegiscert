# AegisCert

[![CI](https://github.com/aventine-labs/aegiscert/actions/workflows/ci.yml/badge.svg)](https://github.com/aventine-labs/aegiscert/actions/workflows/ci.yml)
[![OpenSSF Scorecard](https://api.scorecard.dev/projects/github.com/aventine-labs/aegiscert/badge)](https://scorecard.dev/viewer/?uri=github.com/aventine-labs/aegiscert)
[![License: Apache-2.0](https://img.shields.io/badge/License-Apache_2.0-blue.svg)](LICENSE)

**Standalone, Rocq-verified offline verifier for formal proofs (`.acert`, DIMACS + LRAT, VIPR 1.0 MILP, Metamath `.mm`), in-toto DSSE v1.0 Ed25519 attestations, and Lean 4 axiom & locked-specification audits.**

Verify SAT, SMT, MILP, polynomial-ring, Metamath, and Lean 4 axiom-audit artifacts in milliseconds with a **< 1,000-line zero-I/O mathematical Trusted Computing Base** (`include/aegiscert_core_tcb.hpp`), without trusting the SAT/SMT solver or AI agent that generated the proof.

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

# Audit Lean 4 axioms.csv (e.g. pinnacles/axioms.csv) + locked Statements.lean SHA-256 + bound DSSE envelope
./bin/aegiscert verify-lean-audit \
  --axioms-csv pinnacles/axioms.csv \
  --statement-file Statements.lean \
  --expected-sha256 <64-hex-sha256> \
  --dsse audit.dsse.json --pubkey reviewer.pub --json

# Sign & verify in-toto DSSE v1.0 Ed25519 envelopes
./bin/aegiscert dsse-verify --envelope proof.dsse.json --pubkey key.pub --json

# Check locked .aeg.spec fidelity & emit deterministic plain-English contract readback
./bin/aegiscert check-locked-spec --spec locked.aeg.spec --impl impl.aeg --expected-spec-sha256 <64-hex-sha256> --json
./bin/aegiscert spec-readback impl.aeg --json
./bin/aegiscert passport proof.acert --against-source impl.aeg --spec locked.aeg.spec --svg passport.svg
```

---

## Why AegisCert? (TCB Minimization & Definition Fidelity)

Modern SAT solvers, SMT solvers, and AI-assisted theorem provers span hundreds of thousands of lines of heuristics. Treating solver or agent output as ground truth creates two critical failure modes:

1. **Bloated Checker TCB:** Bugs in complex solvers can silently accept invalid refutations. **AegisCert** shrinks the core verification kernel to an inspectable, pure-memory `< 1,000`-LOC C++20 TCB backed by machine-checked soundness proofs in **The Rocq Prover 9.1.1**.
2. **Definition & Axiom Fidelity:** A proof checker proves `Proof => Statement`, NOT `Statement == Real-World Intent`. AI proof agents under pressure can weaken a locked statement file or introduce `sorryAx`, `Lean.ofReduceBool` (`native_decide`), or custom axioms. `aegiscert verify-lean-audit` enforces fail-closed axiom allowlists, exact locked-specification SHA-256 binding, comment-aware `--forbid-sorry` checks, and cryptographically bound DSSE reviewer attestations (rejecting cross-file DSSE replay).

| Component | Hard Gate | What It Proves / Checks |
| :--- | :--- | :--- |
| **`include/aegiscert_core_tcb.hpp`** | **`984` LOC (`< 1,000`)**, zero filesystem/socket/exec/fork | LRAT/RUP propositional chains, canonical Tseitin gate-to-CNF, arbitrary-precision Farkas & Chvatal-Gomory integer cuts, polynomial-ring normalization |
| **`include/aegiscert_metamath_tcb.hpp`** | **`238` LOC (`< 250`)**, zero I/O | Metamath RPN proof stack, `$f`/`$e` hypotheses, and `$d` disjoint-variable substitution rules |
| **`include/aegiscert_packed_poly_nmod_tcb.hpp`** | **`211` LOC (`< 250`)**, zero I/O | Guard-bit 16-bit lane monomial packing & precomputed modular polynomial homomorphisms |
| **`rocq/AegisCertSoundness.v`** | **`21/21` Closed Theorems**, **`* Axioms: <none>`** via `rocq check -o` | Constructive soundness proofs for RUP/LRAT, Tseitin, Farkas, Chvatal-Gomory floor cuts, McCarthy arrays, Metamath `$d`, PolyRing, FSST/ALP/VSR, Merkle redaction, and x86_64 forward simulation |
| **`include/aegiscert_lean_audit.hpp`** | Outside core TCB, fail-closed RFC 4180 CSV + SHA-256 + DSSE | Lean 4 `axioms.csv` allowlist (`propext`, `Classical.choice`, `Quot.sound`), `sorryAx`/`Lean.ofReduceBool` rejection, locked `Statements.lean` SHA-256 & DSSE artifact binding |
| **`include/aegiscert_spec_readback.hpp`** | Pure-memory zero-I/O, zero-solver | Locked `.aeg.spec` SHA-256 + `@secret`/clause fidelity verification (`check-locked-spec`), deterministic plain-English spec readback (`spec-readback`), and Assurance Passport `--spec` embedding |
| **`src/cakeml/cake_vipr.cml`** | Independent CakeML reference kernel | Cross-language VIPR rational/Chvatal-Gomory certificate verification |

---

## Key Capabilities

- **Orthogonal Mathematical Truth vs. Cryptographic Identity:** Unsigned mathematically valid `.acert` proofs verify as `VERIFIED_UNSAT` (math holds without a key); cryptographically signed proofs with a single mutated proof step are **always rejected** (a valid Ed25519 signature never rescues a false proof).
- **Raw Open Proof Standards (No Lock-In):** Verify raw DIMACS CNF + LRAT, raw VIPR 1.0 MILP certificates, raw Metamath `.mm` databases, Lean 4 axiom/spec audits, and standard in-toto DSSE v1.0 envelopes directly from the CLI.
- **Assurance Passports & Blast-Radius Auditing:** Render standalone SVG Assurance Passports (`aegiscert passport proof.acert --svg passport.svg`) and query every certificate affected if an upstream checker is ever compromised (`aegiscert blast-radius <dir> --compromised-checker <id>`).
- **Hostile Proof Testing (`ASan+UBSan` + `-O3`):** Every CI run compiles and runs our standalone adversarial proof lab (`test/aegiscert_public_oss_oracle.cpp`), raw/DSSE oracle (`test/aegiscert_raw_and_dsse_arch30_oracle.cpp`), and 7-mutant Lean 4 axiom/spec audit oracle (`test/aegiscert_lean_audit_arch30_oracle.cpp`), including a 2,000-iteration hostile proof fuzzer on satisfiable CNF and linear systems.

---

## Proof-Carrying PRs GitHub Action

Gate pull requests on verifiable formal proofs, in-toto DSSE attestations, or Lean 4 axiom + locked-spec audits:

```yaml
- name: Verify Lean 4 Axioms & Locked Specification
  uses: aventine-labs/aegiscert@v1.2.0
  with:
    mode: lean-audit
    file: pinnacles/axioms.csv
    statement-file: Statements.lean
    expected-sha256: <locked-sha256>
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

## Machine-Checked Rocq 9.1.1 Soundness & Multi-Validator Interoperability

If you have **The Rocq Prover 9.1.1** installed (`rocq` / `coqchk` / `ocamlopt`):

```bash
make verify-rocq
```

This enforces zero `Admitted`/`Axiom`/`Parameter`/`Conjecture` declarations, checks `<1,000` / `<250` LOC TCB ceilings, compiles `rocq/AegisCertSoundness.v`, verifies all `21/21` public core soundness theorems (`26/26` including extended kernel/protocol verification harnesses) report `Closed under the global context`, and runs the independent tactic-free kernel checker `rocq check -o` (`coqchk`) asserting `* Axioms: <none>`.

`AegisCert` is cross-validated alongside standard open-source formal proof checkers and solvers: `CaDiCaL` (DIMACS+LRAT), `cake_lpr` (CakeML LRAT), `cake_pb` / `cake_vipr` / `viprchk` (VIPR 1.0 MILP), `Carcara 1.1.0` (Alethe SMT), and SMT backends `Z3`, `cvc5`, and `Bitwuzla`.

---

## License, Security & Patent Boundary

- **License:** Apache License, Version 2.0 ([LICENSE](LICENSE)).
- **Patent Boundary:** Independently audited with `NONE` overlap across all 24 filed Aventine Labs LLC USPTO provisional patent applications; see [PATENT_BOUNDARY_AUDIT.md](PATENT_BOUNDARY_AUDIT.md).
- **Security Policy:** See [SECURITY.md](SECURITY.md).
