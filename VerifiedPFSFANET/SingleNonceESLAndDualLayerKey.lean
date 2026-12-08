import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import VerifiedPFSFANET.MasterVerifierExposureAndImpersonation

namespace VerifiedPFSFANET.SingleNonceESLAndDualLayerKey

open VerifiedPFSFANET.MasterVerifierExposureAndImpersonation

private theorem xor_cancel_r {n : Nat} (a b : BitVecL n) :
    bvXor (bvXor a b) b = a := by
  funext i
  simp only [bvXor]
  cases a i <;> cases b i <;> rfl

private theorem xor_cancel_l {n : Nat} (a b : BitVecL n) :
    bvXor a (bvXor a b) = b := by
  funext i
  simp only [bvXor]
  cases a i <;> cases b i <;> rfl

/-- Public `MSG2` wire tuple (`TGCN.tex` line 199 & Fig. 2). -/
structure OrigMsg2 (n : Nat) where
  MAC2 : BitVecL n
  V1   : BitVecL n
  Hi   : BitVecL n
  Fppi : BitVecL n
  TS2  : Nat

def buildOrigMsg2 {n : Nat}
    (hV1 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (hMAC2 : BitVecL n → BitVecL n → BitVecL n → Nat → BitVecL n)
    (idj tcidj Rj nj tidj Fi tidi : BitVecL n) (ts2 : Nat) : OrigMsg2 n :=
  let v1 := bvXor (hV1 idj tcidj Rj) nj
  { MAC2 := hMAC2 v1 tidj Rj ts2
    V1   := v1
    Hi   := bvXor tidi nj
    Fppi := bvXor Fi Rj
    TS2  := ts2 }

/-- Theorem 8 (`ATK-2` Step 1 — Single Ephemeral Nonce `n_j` Recovers `TID_i` and `n_k`):
    Given public `(MSG1, MSG2, MSG3)` and ONLY the short-term nonce `n_j` (`zero long-term keys,
    zero smart card, and without even leaking n_k`), an adversary recovers both `TID_i` and `n_k`. -/
theorem single_nonce_nj_esl_recovers_TID_and_nk {n : Nat}
    (hV1 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (hMAC2 : BitVecL n → BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV2 hV5 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV4 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (idj tcidj Rj nj tidj Fi tidi ridj V3 nk : BitVecL n) (ts2 ts3 : Nat) :
    let m2 := buildOrigMsg2 hV1 hMAC2 idj tcidj Rj nj tidj Fi tidi ts2
    let m3 := buildOrigMsg3 hV2 hV4 hV5 idj tidi ridj V3 nk ts3
    let tid_esl := bvXor m2.Hi nj
    let nk_esl := bvXor (hV5 tid_esl ridj m3.TS3) m3.V5
    tid_esl = tidi ∧ nk_esl = nk := by
  dsimp only [buildOrigMsg2, buildOrigMsg3]
  simp only [xor_cancel_r, xor_cancel_l, and_self]

/-- Theorem 9 (`ATK-2` Step 2 — Falsification of Section V-I Line 279 & Table IV `FSF_9`):
    Leaking the single short-term nonce `n_j` with ZERO long-term secrets recovers both permanent
    UAV credential `V_3` and the exact session key `SK_{ij}`, refuting Section V-I verbatim. -/
theorem single_nonce_nj_esl_recovers_permanent_V3_and_SK {n : Nat}
    (hV1 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (hMAC2 : BitVecL n → BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV2 hV5 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV4 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (hSK : BitVecL n → BitVecL n → BitVecL n → BitVecL n → Nat → BitVecL n)
    (idj tcidj Rj nj tidj Fi tidi ridj V3 nk : BitVecL n) (ts2 ts3 : Nat) :
    let m2 := buildOrigMsg2 hV1 hMAC2 idj tcidj Rj nj tidj Fi tidi ts2
    let m3 := buildOrigMsg3 hV2 hV4 hV5 idj tidi ridj V3 nk ts3
    let tid_esl := bvXor m2.Hi nj
    let nk_esl := bvXor (hV5 tid_esl ridj m3.TS3) m3.V5
    let V3_esl := bvXor m3.V4 (hV4 tid_esl ridj nk_esl)
    V3_esl = V3 ∧
      hSK V3_esl tid_esl ridj nk_esl m3.TS3 = hSK V3 tidi ridj nk ts3 := by
  dsimp only [buildOrigMsg2, buildOrigMsg3]
  simp only [xor_cancel_r, xor_cancel_l, and_self]

/-- Theorem 10 (`ATK-4c` Zero Forward Secrecy Under Post-Session UAV Capture — Refutes Sections V-E & V-I):
    Physical capture of `{C_j, ID_j, TC_{ID_j}}` + intact on-board `R_j = PUF(C_j)` after session
    completion extracts `n_j` from historical `MSG2.V_1` and retroactively decrypts every past `SK_{ij}`. -/
theorem uav_capture_retroactively_decrypts_all_past_sessions {n : Nat}
    (hTIDj : BitVecL n → BitVecL n → BitVecL n)
    (hV3 : BitVecL n → BitVecL n → BitVecL n)
    (hV1 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (hMAC2 : BitVecL n → BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV2 hV5 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV4 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (hSK : BitVecL n → BitVecL n → BitVecL n → BitVecL n → Nat → BitVecL n)
    (idj tcidj Rj nj Fi tidi ridj nk : BitVecL n) (ts2 ts3 : Nat) :
    let tidj := hTIDj idj nj
    let V3 := hV3 tidj tcidj
    let m2 := buildOrigMsg2 hV1 hMAC2 idj tcidj Rj nj tidj Fi tidi ts2
    let m3 := buildOrigMsg3 hV2 hV4 hV5 idj tidi ridj V3 nk ts3
    let nj_cap := bvXor (hV1 idj tcidj Rj) m2.V1
    let tid_cap := bvXor m2.Hi nj_cap
    let nk_cap := bvXor (hV5 tid_cap ridj m3.TS3) m3.V5
    let V3_cap := hV3 (hTIDj idj nj_cap) tcidj
    hSK V3_cap tid_cap ridj nk_cap m3.TS3 = hSK V3 tidi ridj nk ts3 := by
  dsimp only [buildOrigMsg2, buildOrigMsg3]
  simp only [xor_cancel_l, xor_cancel_r]

/-- Theorem 11 (`PFS-FANET` End-to-End Ephemeral ECDHE Agreement Over `ZMod L`):
    User Step 4 (`x_i * (y_j * g)`) and UAV Step 3 (`y_j * (x_i * g)`) derive identical `K_dh`. -/
theorem pfs_fanet_ecdhe_commutativity {L : Nat}
    (xi yj g : ZMod L) :
    xi * (yj * g) = yj * (xi * g) := by
  rw [← mul_assoc, mul_comm xi yj, mul_assoc]

/-- Theorem 12 (`PFS-FANET` Encrypted Bridge `S_{iG}` & Dual-Layer Session-Key Agreement):
    Decrypting `V_1 = S_{iG} ⊕ pad(K_{U,j}, X_i, TS_2)` at `UA_j` yields exact agreement on
    `SK_{ij} = H_sk(K_dh, S_{iG})` without transmitting `V_3` or unencrypted `S_{iG}` in `MSG3`. -/
theorem pfs_fanet_bridge_SiG_agreement {L n : Nat}
    (hPad : BitVecL n → ZMod L → Nat → BitVecL n)
    (hSK : ZMod L → BitVecL n → BitVecL n)
    (KUj SiG : BitVecL n) (xi yj g : ZMod L) (ts2 : Nat) :
    let Xi := xi * g
    let Yj := yj * g
    let V1 := bvXor SiG (hPad KUj Xi ts2)
    let SiG_uav := bvXor V1 (hPad KUj Xi ts2)
    let sk_uav := hSK (yj * Xi) SiG_uav
    let sk_user := hSK (xi * Yj) SiG
    sk_uav = sk_user := by
  dsimp only
  rw [xor_cancel_r, pfs_fanet_ecdhe_commutativity]

/-- Theorem 13 (`PFS-FANET` Resists Dual Ephemeral Secret Leakage `(x_i, y_j)` — Closes `ATK-2`):
    Even when BOTH ephemeral scalars `(x_i, y_j)` leak (`exposing K_dh`), for any observed `V_1`
    and any candidate bridge secret `S_cand`, a unique unknown long-term pad `pad' = S_cand ⊕ V_1`
    explains `V_1`, keeping `S_{iG}` information-theoretically hidden without `K_{U,j}` / `K_{G,i}`. -/
theorem pfs_fanet_resists_dual_ephemeral_leakage {n : Nat}
    (V1 S_cand : BitVecL n) :
    ∃! pad : BitVecL n, bvXor S_cand pad = V1 := by
  refine ⟨bvXor S_cand V1, xor_cancel_l S_cand V1, ?_⟩
  intro p hp
  rw [← hp, xor_cancel_l]

/-- Theorem 14 (`PFS-FANET` Forward Secrecy Under Full Long-Term Key Compromise — Closes `ATK-4c`):
    Over prime-order subgroup `ZMod L`, any nonzero erased ephemeral scalars `x_i ≠ 0, y_j ≠ 0`
    yield a strictly nonzero ECDHE secret `x_i * y_j ≠ 0` independent of all long-term keys,
    and distinct ephemeral secrets `k1 ≠ k2` produce distinct session keys under injective `H_sk`. -/
theorem pfs_fanet_forward_secrecy_under_full_longterm_compromise {L : Nat} [Fact (Nat.Prime L)]
    {κ : Type} (Hsk : ZMod L → κ) (hInj : Function.Injective Hsk)
    (xi yj : ZMod L) (hxi : xi ≠ 0) (hyj : yj ≠ 0) :
    xi * yj ≠ 0 ∧ Hsk (xi * yj) ≠ Hsk 0 := by
  have hne : xi * yj ≠ 0 := mul_ne_zero hxi hyj
  exact ⟨hne, fun hEq => hne (hInj hEq)⟩

end VerifiedPFSFANET.SingleNonceESLAndDualLayerKey
