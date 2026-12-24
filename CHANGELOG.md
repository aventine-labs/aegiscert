# Changelog

## v1.2.0 (2026-12-24)
- Added standalone pure-memory `include/aegiscert_spec_readback.hpp` implementing `aegiscert spec-readback` (deterministic AST-to-plain-English contract readback + axiom/assumption ledger) and `aegiscert check-locked-spec` (locked `.aeg.spec` SHA-256 pinning, signature & `@secret` taint parity, exact clause fidelity, and vacuity/tautology rejection).
- Extended `aegiscert passport` with `--spec <locked.aeg.spec>` and `--expected-spec-sha256 <hex64>` to embed plain-English spec readback and fail closed (`WITHDRAWN_LOCKED_SPEC_DRIFT`) on contract drift.
- Added `spec-readback` and `check-locked-spec` modes to `action.yml`, updated `--help` with full CLI parity, and wired 6-mutant `ASan+UBSan` oracle `test/aegiscert_spec_fidelity_al_cap_0206_arch30_oracle.cpp`.

## [1.1.0] - 2026-12-24

### Added
- Offline Lean 4 Axiom-Audit & Locked-Specification Verifier (`aegiscert verify-lean-audit`) in `include/aegiscert_lean_audit.hpp` (strictly outside the frozen `<1,000`-LOC zero-I/O core TCB).
- RFC 4180 CRLF/quoted CSV parser supporting both `no,lean_name,axioms` (compatible with `formal-math-library/quantum-topology/pinnacles/axioms.csv`) and 2-column `lean_name,axioms` exports; rejects `sorryAx`, `Lean.ofReduceBool`, unapproved custom axioms, and empty/malformed CSV tables fail-closed.
- Locked `Statements.lean` SHA-256 verification (`--expected-sha256`), comment/string-aware `--forbid-sorry` scanning, and DSSE v1.0 Ed25519 cross-file replay protection binding the signed payload to audited SHA-256 digests.
- 7-mutant `ASan+UBSan` + `-O3` oracle (`test/aegiscert_lean_audit_arch30_oracle.cpp`) and `mode: lean-audit` support in `action.yml`.

### Fixed
- `dsse-verify` now accepts both positional `<file.dsse.json>` and `--envelope <file.dsse.json>`, as well as `--pubkey <hex64|keyfile>`, aligning CLI ergonomics with `README.md` and `action.yml`.

## [1.0.0] - 2026-12-23

### Added
- Initial public Apache-2.0 standalone release of `AegisCert` offline mathematical proof verifier.
- Pure in-memory `<1,000`-LOC core TCB (`aegiscert_core_tcb.hpp`), `<250`-LOC Metamath TCB, and `<250`-LOC packed modular polynomial TCB.
- `21/21` axiom-free closed Rocq 9.1.1 soundness proofs (`rocq/AegisCertSoundness.v`) checked by `rocq check -o`.
- Native raw proof verification for DIMACS CNF + ASCII LRAT (`verify-raw --cnf --lrat`), VIPR 1.0 MILP (`verify-raw --vipr`), Metamath `.mm` (`verify-raw --mm`), and in-toto DSSE v1.0 Ed25519 signing/verification (`dsse-sign` / `dsse-verify`).
- Standalone Proof-Carrying PR GitHub Action (`action.yml`) and public hostile proof oracle (`ASan+UBSan` + `-O3` + 2,000-iter adversarial fuzzer).
