# Contributing to AegisCert

## Build & Verify Locally

```bash
make build
make test
# Optional (requires The Rocq Prover 9.1.1):
make verify-rocq
```

## Non-Negotiable Soundness Rules

1. Never exceed the `<1,000`-LOC ceiling on `include/aegiscert_core_tcb.hpp` or `<250`-LOC ceilings on `aegiscert_metamath_tcb.hpp` and `aegiscert_packed_poly_nmod_tcb.hpp`.
2. Never add I/O, filesystem, networking, or subprocess calls into `*_tcb.hpp` headers.
3. Never introduce `Axiom`, `Admitted`, `Parameter`, or `Conjecture` into `rocq/AegisCertSoundness.v`.
4. Every new proof rule must include a fail-closed hostile mutant proving an unsound proof is rejected.
