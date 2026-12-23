# Security Policy

## Reporting a Soundness Bug or Vulnerability

A soundness bug (any mathematically false SAT/MILP/Metamath/PolyRing certificate accepted as `VERIFIED_UNSAT`, or any signature/PAE bypass in DSSE/Ed25519) is treated as a **Critical** security issue.

Please report privately via:
- **GitHub Security Advisories:** Private report on the repository Security tab.
- **Email:** `security@aventinelabs.com`

Include the minimal proof artifact (`.acert`, `.cnf`/`.lrat`, `.vipr`, `.mm`, or `.dsse.json`) and expected vs actual verdict. We acknowledge reports within 48 hours and add permanent regression mutants to our hostile proof lab.

## Trusted Computing Base (TCB) Invariants

- `include/aegiscert_core_tcb.hpp` is hard-capped below `1,000` LOC with zero filesystem, socket, or process execution imports.
- `include/aegiscert_metamath_tcb.hpp` and `include/aegiscert_packed_poly_nmod_tcb.hpp` are each hard-capped below `250` LOC.
- Every core mathematical check is backed by axiom-free Rocq 9.1.1 proofs verified by the independent kernel checker `rocq check -o`.
