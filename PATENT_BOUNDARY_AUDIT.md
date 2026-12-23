# Patent & Commercial IP Boundary Audit: aegiscert

**Audit Date:** 2026-12-23
**Work Order:** `AL-DEV-1027`
**Auditor Standard:** Aventine Labs LLC Canonical Entity Fact Registry (24 Filed USPTO PPAs)

## 1. Clean-Room Construction Guarantee

- Public `aventine-labs/aegiscert` publishes ONLY the standalone, Apache-2.0 mathematical proof verifier (`include/aegiscert_core_tcb.hpp`, `aegiscert_metamath_tcb.hpp`, `aegiscert_packed_poly_nmod_tcb.hpp`, `aegiscert_kernel.hpp`, `aegiscert_raw_and_dsse.hpp`, `src/native/aegiscert_cli.cpp`), the pure mathematical Rocq 9.1.1 soundness proofs (`rocq/AegisCertSoundness.v`), the CakeML VIPR reference (`src/cakeml/cake_vipr.cml`), and public hostile proof tests.
- All proprietary commercial product-gate lemmas, autonomous vulnerability-hunting engines (`Aegis A3`), and closed commercial compliance workflows are strictly excluded from the public repository.

## 2. Filed USPTO PPA Non-Overlap Verification

| Patent Cluster | USPTO Serials | Overlap with `aegiscert`? | Reason |
| :--- | :--- | :--- | :--- |
| `#1` OOB Optical ECDH QR Key Exchange | `64/099,999` | **NONE** | No optical QR key exchange or ECDH protocol. |
| `#2` BLE RSSI Proximity Lock + Heap Scrubbing | `64/100,018` | **NONE** | No BLE, hardware lock, or vault scrubbing. |
| `#3` SovereignScan eBPF Syscall IPC Tracing | `64/103,643` | **NONE** | Zero eBPF or kernel syscall tracing; offline proof verification only. |
| `#4` LatticeProxy PQC Seed Ratcheting | `64/103,649` | **NONE** | Zero PQC network proxy or seed ratcheting. |
| `#5-#8`, `#13` TEE Attestation, Rollback, Decoy Vault, TPM/HSM | `64/113,496..500`, `64/122,086` | **NONE** | Zero TEE, TPM, HSM, enclave, or rollback guard. |
| `#9` Dynamic Vector Canvas Keypad | `64/122,058` | **NONE** | CLI proof checker only; no auth UI keypad. |
| `#10` QuantumWrap PQC Local DB | `64/122,067` | **NONE** | No encrypted local DB. |
| `#11` Patient Root Node & eBPF Health | `64/122,073` | **NONE** | No health data or eBPF. |
| `#12` Multi-Stream Defensive AI (Epistemic Ue) | `64/122,081` | **NONE** | Pure deductive formal proof checking; zero AI/neural inference. |
| `#14-#23` ARX Micro-Grid, SCIF, Photonics, Cooling, Maritime CBOM | `64/133,357..403` | **NONE** | Physical hardware and maritime infrastructure unrelated to proof verification. |
| `#24` QR Cross-Device FCRA Document Signing | `64/133,410` | **NONE** | Standard Ed25519 / DSSE proof signing only; no FCRA consumer workflow. |

## 3. Commercial Open-Core Boundary

- **Public OSS Scope (`aventine-labs/aegiscert`, Apache-2.0):** Offline mathematical proof checker (LRAT, VIPR, Metamath, PolyRing, `.acert`, in-toto DSSE v1.0), Rocq 9.1.1 soundness proofs, and Proof-Carrying PR GitHub Action.
- **Closed Commercial Scope (`Aegis A3` Enterprise Verification Suite):** Autonomous SMT/SAT proof synthesis, `aa3 autopatch`, cross-binary constant-time analysis, private vulnerability genome, and CMMC/ISO-42001 compliance dossiers.
