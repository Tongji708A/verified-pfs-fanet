# Verified PFS-FANET: Cryptanalysis of FANET-PUF-AKA (arXiv:2509.17409v1 — Universal Smart-Card Master-Verifier Exposure, Single-Nonce ESL, Lifecycle Deadlocks & Tracking Breaks), Dual-Layer Ephemeral Repair & Lean 4 Formalization [Preliminary Work]

> [!WARNING]
> **Status: unreviewed preliminary analysis.** This work has not been peer reviewed, and the original authors have not yet been contacted. The findings, attack models, and benchmark figures may contain errors or overstatements; the C11 baselines are mostly our own reimplementation of the original scheme, and the Lean proofs cover simplified algebraic models, not the full protocol. Corrections from the original authors and the community are welcome via GitHub issues.


[![Lean CI](https://github.com/Tongji708A/verified-pfs-fanet/actions/workflows/lean_action_ci.yml/badge.svg?branch=main)](https://github.com/Tongji708A/verified-pfs-fanet/actions/workflows/lean_action_ci.yml)

> [!WARNING]
> **Preliminary Work Status Notice**: This repository hosts **preliminary academic research work** (December 2026), including an **unrefereed preliminary working manuscript** ([`paper/PFS-FANET-Preliminary-Draft.pdf`](paper/PFS-FANET-Preliminary-Draft.pdf)), reproducible native C11 256-bit prime-order Ed25519 + `28×BCH(15,5,7)` cryptanalysis and benchmark code ([`experiments/pfs_fanet_eval.c`](experiments/pfs_fanet_eval.c)), and mechanized Lean 4.31.0 formal proofs ([`VerifiedPFSFANET/`](VerifiedPFSFANET)). All theoretical analyses, protocol specifications, and empirical measurements represent ongoing preliminary research that has **not yet undergone peer review** and may be revised in subsequent versions.

> [!NOTE]
> **Mandatory Disclaimer & Original Authors' Rights Notice**: All rights, intellectual property, protocol designs, system models, any applicable patent rights, and academic credit for external baseline constructions analyzed in this repository—specifically *A Lightweight Authentication and Key Agreement Protocol Design for FANET* ([arXiv:2509.17409v1](https://arxiv.org/abs/2509.17409)) by Yao Wu, Ziye Jia, Qihui Wu, and Yian Zhu—belong **exclusively to their respective original authors and rightsholders**. This repository is an independent, non-commercial academic effort provided strictly **"AS IS"**, without warranty of any kind, express or implied, for academic research and educational verification only; it claims no ownership, endorsement, affiliation, or license over any external work, and is not intended for operational avionics or UAV deployment without independent security certification.

---

## Preliminary Working Paper & Reproducible Artifacts

- **Preliminary Manuscript PDF**: [**`paper/PFS-FANET-Preliminary-Draft.pdf`**](paper/PFS-FANET-Preliminary-Draft.pdf) — *[Preliminary Work] Cryptanalysis and Dual-Layer Ephemeral Repair of a Lightweight PUF-Based Authentication Protocol for FANETs* by Hao Xu (College of Electronic and Information Engineering, Tongji University, December 2026, Preliminary Working Draft).
- **LaTeX Source & Vector Figures**: [`paper/main.tex`](paper/main.tex), [`paper/refs.bib`](paper/refs.bib), [`paper/figures/fig_pfs_fanet_eval.pdf`](paper/figures/fig_pfs_fanet_eval.pdf).
- **Self-Contained Native C11 `FANET-PUF` Cryptanalysis & `PFS-FANET` Benchmark Suite**: [`experiments/pfs_fanet_eval.c`](experiments/pfs_fanet_eval.c) and [`experiments/benchmark_results.json`](experiments/benchmark_results.json) (compiled via `clang 22.1 -O3 -std=c11 -Wall -Wextra`).
- **Zero-`sorry` Lean 4.31.0 Formalization**: [`VerifiedPFSFANET/`](VerifiedPFSFANET) (`28` machine-checked declarations pinned to `Lean 4.31.0` + `mathlib v4.31.0`, audited in [`VerifiedPFSFANET/Audit/Axioms.lean`](VerifiedPFSFANET/Audit/Axioms.lean)).

---

## What Problems Were Identified in `arXiv:2509.17409v1` (`FANET-PUF`) & How We Improved Them in `PFS-FANET`

While auditing the protocol specification (`Section IV`) and security/feature claims (`Section V` and `Table IV`, `FSF_1–FSF_{14}`) of Wu et al.'s `FANET-PUF` ([arXiv:2509.17409v1](https://arxiv.org/abs/2509.17409)), we identified **three verbatim specification deadlocks** (`ATK-3`) and—even after patching those deadlocks to obtain a `100%`-functional baseline `FANET-PUF*`—**three structural polynomial-time cryptographic breaks** (`ATK-1`, `ATK-2`, `ATK-4`), then constructed **`PFS-FANET`** to eliminate all four classes while cutting wire size by `5.17%`:

1. **`ATK-1` — Universal Unmasked Gateway Master-Verifier `C_i = h(ID_G || s)` Stored on Every User Smart Card (`100.0%` Global Passive Decryption, Permanent UAV `V_3` Theft, & Arbitrary User/UAV Impersonation — Refutes `FSF_1, FSF_3, FSF_4, FSF_6, FSF_8`)**:
   - **Problem in `FANET-PUF`**: User Registration Step 2 (`Section IV-A`) computes `TC_{ID_i} = TID_i ⊕ TPW_i ⊕ h(ID_G || s)`, and Step 3 stores `C_i = TC_{ID_i} ⊕ TID_i ⊕ TPW_i` on smart card `SC_i`. Bitwise XOR cancellation collapses `C_i` identically to **`h(ID_G || s)`** on **every** registered user's smart card. Under the stolen smart-card model of `Section V-A` (**zero** password or biometric guessing required) or any single curious registered user `U_a`, reading `C_a = h(ID_G || s)`: (a) passively unmasks `E_v = h(C_a || TS_1)`, `F_v = F_v' ⊕ E_v`, `TID_v = G_v ⊕ F_v`, `ID_j = RID_j ⊕ F_v`, `n_k = V_5 ⊕ h(TID_v || RID_j || TS_3)`, permanent UAV static secret `V_3 = V_4 ⊕ h(TID_v || RID_j || n_k)`, and victim session key `SK_{vj}` across **`1,000/1,000` (`100.0%`)** sessions; (b) forges `MSG1` accepted by `GWN` and `UA_j` for **any** victim or arbitrary unregistered pseudonym `TID_fake` (**`1,000/1,000 = 100.0%`**, as `GWN` maintains no per-user lookup table); and (c) uses stolen `V_3` to forge `MSG3` directly to any victim user without `GWN` or `UA_j` (**`1,000/1,000 = 100.0%`**).
   - **Improvement in `PFS-FANET`**: Derives per-user epoch-bound gateway keys `K_{G,i} = H_usr(s, ID_i, ep_i)` and stores `C_i = K_{G,i} ⊕ H_mk(ID_i, TPW_i, σ_i)` **double-masked** under both password and fuzzy-extracted biometrics, reducing passive decryption, user impersonation, and UAV impersonation to **`0/3,000` (`0.0%`)** even against a full malicious insider user holding a valid `K_{G,0}`.

2. **`ATK-2` — Single-Nonce Ephemeral Secret Leakage Break With Zero Long-Term Secrets (Directly Falsifies `Section V-I`, `Section VI-C`, & `Table IV FSF_9`)**:
   - **Problem in `FANET-PUF`**: `Section V-I` and `Section VI-C` single out resistance to leaking short-term secrets (`"such as n_j or n_k"`) without long-term credentials (`FSF_9`) as a key advantage over prior schemes. In reality, from public `(MSG1, MSG2, MSG3)` and the **single** nonce `n_j` alone (`0` smart card, `0` PUF, `0` gateway secret `s`), an adversary computes `TID_i = H_i ⊕ n_j`, `n_k = V_5 ⊕ h(TID_i || RID_j || TS_3)`, `V_3 = V_4 ⊕ h(TID_i || RID_j || n_k)`, and `SK_{ij} = h(V_3 || TID_i || RID_j || n_k || TS_3)` in **`1,000/1,000` (`100.0%`)** trials.
   - **Improvement in `PFS-FANET`**: Combines end-to-end ephemeral Ed25519 ECDHE `K_dh = x_i y_j B` with an encrypted per-session gateway bridge token `S_{iG}` (`never transmitted unmasked in MSG3`), achieving **`0/1,000` (`0.0%`)** session-key leakage even when **both** ephemeral scalars `(x_i, y_j)` leak simultaneously.

3. **`ATK-3` — Triple Verbatim Specification Deadlock (`0.0%` Honest Login) & `100.0%` Unauthenticated Smart-Card Replacement Takeover**:
   - **Problem in `FANET-PUF`**: (a) Registration stores `B_i = h(ID_i || TPW_i || σ_i)` whereas Login Step 1 checks `B_i* = h(TID_i* || TPW_i* || n_i*) == B_i` (`0/1,000` honest logins); (b) Registration sets `C_i = h(ID_G || s)` whereas `GWN` Step 2 computes `M_1 = h(s || ID_G)` (`0/1,000` `MAC_1` acceptance); and (c) Smart Card Replacement (`Section IV-E`) allocates a new card whenever `TID_i' = h(ID_i || n_i')` is absent from `GWN`'s DB (`1,000/1,000` unauthenticated takeover for any victim `ID_i`), yet issues no refreshed `TC_{ID_i}'`, causing `C_i^new != h(ID_G || s)` (`0/1,000` post-replacement logins).
   - **Improvement in `PFS-FANET`**: Aligns `B_i` across all lifecycle phases (`1,000/1,000` honest login), supports zero-GWN local password/biometric re-masking, and enforces authenticated epoch-increment replacement (`ep_i <- ep_i + 1`) that rejects `1,000/1,000` old stolen cards while succeeding `1,000/1,000` on new cards.

4. **`ATK-4` — `100.0%` Zero-Key Passive Tracking, Uncorrected UAV PUF Bit-Error Collapse (`26.6%` at `1%` BER), & Zero Forward Secrecy Under UAV Capture**:
   - **Problem in `FANET-PUF`**: (a) Static registration nonce `n_j` makes `MSG2.V_1` bit-identical across every session to `UA_j` (`1,000/1,000` zero-key UAV tracking) and `MSG2.H_i = TID_i ⊕ n_j` constant per `(U_i, UA_j)` pair (`1,000/1,000` user tracking); (b) `UA_j` hashes raw noisy `PUF(C_j)` directly into `MAC_2*` with zero error correction, dropping honest availability to `49.8%` (`0.5%` BER), `26.6%` (`1.0%` BER), `8.1%` (`2.0%` BER), and `0.0%` (`5.0%` BER); and (c) physical UAV capture retroactively decrypts **`1,000/1,000` (`100.0%`)** of all historical sessions.
   - **Improvement in `PFS-FANET`**: Randomizes every wire field via fresh ephemeral `(x_i, y_j)` (`0/1,000` static collisions and **`0/1,000` (`0.0%`)** historical key leakage even under simultaneous post-session compromise of **all** long-term secrets `(s, s_G, K_{G,i}, K_{U,j})`), and deploys on-UAV **`28×BCH(15,5,7)` (`t = 3`)** syndrome decoding (`100.0%` availability at `0.5%` and `1.0%` BER, `99.0%` at `2.0%` BER, `98.2%` at `3.0%` BER) in **`0.420 ms`** total C11 execution time (`37.6%` faster than `0.672 ms` in Table II of `arXiv:2509.17409v1`) and **`1,760 bits` (`220 B`)** wire traffic (`-5.17%` vs `1,856 bits`).

---

## What We Accomplished & Native C11 Benchmark Summary

| Security / Availability / Cost Metric | Baseline `FANET-PUF` (`arXiv:2509.17409v1`) | Proposed `PFS-FANET` |
|---|---:|---:|
| `ATK-3a/b` Verbatim Honest Login / GWN `MAC_1` | `0/1,000` (`0.0%` deadlock) | **`1,000/1,000` (`100.0%`)** |
| `ATK-3c` Unauth. Card Replacement / Post-Replace Login | `1,000/1,000` takeover / `0/1,000` login | **`0/1,000` takeover / `1,000/1,000` login** |
| `ATK-1a` Stolen-Card / Insider Victim `SK_{vj}` & `V_3` Theft | `1,000/1,000` (`100.0%` broken on `FANET-PUF*`) | **`0/1,000` (`0.0%`, double-masked `K_{G,i}`)** |
| `ATK-1b/c` Universal User & Direct UAV Impersonation | `2,000/2,000` (`100.0%` broken on `FANET-PUF*`) | **`0/2,000` (`0.0%`, epoch-bound auth)** |
| `ATK-2` Ephemeral Secret Leakage (`n_j` vs `(x_i, y_j)`) | `1,000/1,000` (`100.0%` broken w/ single `n_j`) | **`0/1,000` (`0.0%`, encrypted bridge `S_{iG}`)** |
| `ATK-4a` Zero-Key Passive UAV & User Tracking | `2,000/2,000` (`100.0%` static `V_1`/`H_i`) | **`0/2,000` (`0.0%`, fresh ephemeral envelope)** |
| `ATK-4c` Post-Session Capture Historical `SK` Leak | `1,000/1,000` (`100.0%`, zero PFS) | **`0/1,000` (`0.0%` even under full LT leak)** |
| `ATK-4b` Honest UAV Auth (`0.5%` / `1.0%` / `2.0%` / `3.0%` BER) | `49.8%` / `26.6%` / `8.1%` / `1.5%` | **`100.0%` / `100.0%` / `99.0%` / `98.2%`** |
| Classical Security / Total Wire Bandwidth (`3` msgs) | `80`-bit SHA-1 / `1,856 bits` (`232 B`) | **`128`-bit Ed25519+SHA-256 / `1,760 bits` (`220 B`)** |
| Total Handshake Time (`U_i + GWN + UA_j`) | `0.672 ms` (Paper Table II) / `0.010 ms` (C11 hash) | **`0.420 ms` (`0.210 + 0.069 + 0.141 ms`)** |

### Lean 4.31.0 Mechanized Declaration Map (`28` Zero-`sorry` Theorems)

| Module Focus | Key Declarations | File |
|---|---|---|
| Falsification of `FANET-PUF` Sections V-A/C/D/F/H via universal unmasked smart-card master verifier `C_i = h(ID_G || s)` (`100%` victim `SK_{vj}` decryption, permanent UAV `V_3` theft, & arbitrary user/UAV impersonation), and `PFS-FANET` double-masked per-user key isolation | `universal_smartcard_C_exposes_gateway_master_key`, `stolen_card_deanonymizes_any_victim_user_and_uav`, `stolen_card_steals_permanent_uav_secret_and_session_key`, `universal_C_enables_arbitrary_identity_user_impersonation`, `harvested_V3_enables_direct_uav_impersonation`, `pfs_fanet_double_masked_card_bijection`, `pfs_fanet_per_user_key_isolation` | [`MasterVerifierExposureAndImpersonation.lean`](VerifiedPFSFANET/MasterVerifierExposureAndImpersonation.lean) |
| Falsification of `FANET-PUF` Section V-I & Table IV `FSF_9` via single-nonce `n_j` ephemeral secret leakage (`100%` `SK_{ij}` & `V_3` recovery with zero long-term keys) and post-session UAV-capture PFS collapse, and `PFS-FANET` dual-layer Ed25519 ECDHE + encrypted bridge `S_{iG}` soundness | `single_nonce_nj_esl_recovers_TID_and_nk`, `single_nonce_nj_esl_recovers_permanent_V3_and_SK`, `uav_capture_retroactively_decrypts_all_past_sessions`, `pfs_fanet_ecdhe_commutativity`, `pfs_fanet_bridge_SiG_agreement`, `pfs_fanet_resists_dual_ephemeral_leakage`, `pfs_fanet_forward_secrecy_under_full_longterm_compromise` | [`SingleNonceESLAndDualLayerKey.lean`](VerifiedPFSFANET/SingleNonceESLAndDualLayerKey.lean) |
| Falsification of `FANET-PUF` verbatim honest completeness (`B_i* != B_i`, `h(s || ID_G) != h(ID_G || s)`, and `100%` unauthenticated card-replacement takeover / `0%` post-replacement login), and `PFS-FANET` local re-masking invariant + authenticated epoch revocation | `verbatim_login_verifier_deadlock`, `verbatim_gateway_hash_order_deadlock`, `verbatim_replacement_unauthenticated_takeover`, `verbatim_replacement_post_update_login_deadlock`, `pfs_fanet_local_credential_update_preserves_gateway_key`, `pfs_fanet_epoch_increment_invalidates_stolen_old_card`, `pfs_fanet_post_replacement_new_card_completeness` | [`SpecificationDeadlocksAndLifecycle.lean`](VerifiedPFSFANET/SpecificationDeadlocksAndLifecycle.lean) |
| Falsification of `FANET-PUF` zero-key untraceability (`100%` static `MSG2.V_1` & `MSG2.H_i` beacons) and raw PUF single-bit-flip `MAC_2` failure, plus `PFS-FANET` `BCH(15,5,7)` (`t=3`) unique decoding and `1,760 < 1,856`-bit (`-5.17%`) bandwidth compression | `static_nj_causes_constant_V1_uav_beacon`, `static_nj_causes_constant_Hi_and_cross_user_xor_leak`, `raw_puf_single_bit_flip_aborts_uav_mac2`, `bch_distance_seven_unique_decoding_up_to_three_errors`, `pfs_fanet_fresh_envelope_hides_identities`, `pfs_fanet_strict_wire_bandwidth_reduction`, `pfs_fanet_end_to_end_security_upgrade` | [`UntraceabilityPUFNoiseAndWireOverhead.lean`](VerifiedPFSFANET/UntraceabilityPUFNoiseAndWireOverhead.lean) |

---

## Open Problems Encountered During Verification & Our Solutions

1. **Achieving Both Dual-Ephemeral ESL Security (`ATK-2`) and Full Long-Term-Compromise Forward Secrecy (`ATK-4c`) in a `3`-Message `U_i -> GWN -> UA_j -> U_i` Triangle Under `1,760` Bits ([`SingleNonceESLAndDualLayerKey.lean`](VerifiedPFSFANET/SingleNonceESLAndDualLayerKey.lean))**:
   - **Open Problem During Verification**: In a three-message triangle (`MSG1: U_i -> GWN`, `MSG2: GWN -> UA_j`, `MSG3: UA_j -> U_i`), `FANET-PUF` attempted to transfer `UA_j`'s long-term secret `V_3` back to `U_i` inside `MSG3` (`V_4 = V_3 ⊕ h(TID_i || RID_j || n_k)`), which allowed *anyone* learning `TID_i` (via single-nonce `n_j` leakage in `MSG2.H_i` or `C_a` in `MSG1`) to extract `V_3` and `SK_{ij}`! Conversely, pure unauthenticated ECDHE `(X_i, Y_j)` alone would lose ESL protection when `(x_i, y_j)` leak.
   - **Our Solution**: Instead of transmitting any UAV secret back in `MSG3`, `U_i` and `GWN` independently derive a per-session authenticated bridge secret `S_{iG} = H_sig(K_{G,i}, ID_i, ID_j, X_i, TS_1)` in Steps 1–2, and `GWN` forwards `S_{iG}` encrypted under `K_{U,j}` in `MSG2.V_1` (`pfs_fanet_bridge_SiG_agreement`). `UA_j` never echoes `S_{iG}` or `K_{U,j}` in `MSG3`, cutting `MSG3` to `52 B` (`416 bits`, total `1,760 < 1,856 bits`) while keeping `SK_{ij}` simultaneously protected by `S_{iG}` against `(x_i, y_j)` leakage (`pfs_fanet_resists_dual_ephemeral_leakage`) and by `K_dh = x_i y_j B` against post-session compromise of all long-term secrets (`pfs_fanet_forward_secrecy_under_full_longterm_compromise`)!
2. **Reusing One Ephemeral Point `X_i = x_i B` for Both Stateless Anonymous `U_i -> GWN` Envelope Encryption and End-to-End `U_i <-> UA_j` ECDHE ([`UntraceabilityPUFNoiseAndWireOverhead.lean`](VerifiedPFSFANET/UntraceabilityPUFNoiseAndWireOverhead.lean))**:
   - **Open Problem During Verification**: Stateful rolling pseudonyms permanently desynchronize under wireless `MSG1`/`MSG3` packet drops, whereas sending two separate curve points would exceed `FANET-PUF`'s `1,856`-bit wire budget.
   - **Our Solution**: `U_i` generates a single ephemeral point `X_i = x_i B` (`32 B`), using `x_i PK_G` to blind `(ID_i || ID_j)` statelessly toward `GWN` (`pfs_fanet_fresh_envelope_hides_identities`) while `GWN` forwards the same `X_i` in `MSG2` for end-to-end ECDHE `K_dh = y_j X_i = x_i Y_j` with `UA_j` (`pfs_fanet_strict_wire_bandwidth_reduction`).

---

## Verification Guarantees & Build Instructions

- **Zero `sorry` / `admit` / custom `axiom` / `unsafe` / `native_decide`**: Audited by [`VerifiedPFSFANET/Audit/Axioms.lean`](VerifiedPFSFANET/Audit/Axioms.lean).
- **Build & Audit**:
  ```bash
  lake build
  lake env lean VerifiedPFSFANET/Audit/Axioms.lean
  ```
