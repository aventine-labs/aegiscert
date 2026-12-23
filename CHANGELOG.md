# Changelog

## [1.0.0] - 2026-12-23

### Added
- Initial public Apache-2.0 standalone release of `AegisCert` offline mathematical proof verifier.
- Pure in-memory `<1,000`-LOC core TCB (`aegiscert_core_tcb.hpp`), `<250`-LOC Metamath TCB, and `<250`-LOC packed modular polynomial TCB.
- `21/21` axiom-free closed Rocq 9.1.1 soundness proofs (`rocq/AegisCertSoundness.v`) checked by `rocq check -o`.
- Native raw proof verification for DIMACS CNF + ASCII LRAT (`verify-raw --cnf --lrat`), VIPR 1.0 MILP (`verify-raw --vipr`), Metamath `.mm` (`verify-raw --mm`), and in-toto DSSE v1.0 Ed25519 signing/verification (`dsse-sign` / `dsse-verify`).
- Standalone Proof-Carrying PR GitHub Action (`action.yml`) and public hostile proof oracle (`ASan+UBSan` + `-O3` + 2,000-iter adversarial fuzzer).
