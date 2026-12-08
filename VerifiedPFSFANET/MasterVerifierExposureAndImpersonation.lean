import Mathlib.Data.Fintype.Basic

namespace VerifiedPFSFANET.MasterVerifierExposureAndImpersonation

/-- Fixed-width `n`-bit string modeled as `Fin n → Bool`. -/
abbrev BitVecL (n : Nat) := Fin n → Bool

/-- Pointwise bitwise XOR (`⊕`) over `n`-bit strings. -/
def bvXor {n : Nat} (a b : BitVecL n) : BitVecL n :=
  fun i => xor (a i) (b i)

private theorem bvXor_cancel_right {n : Nat} (a b : BitVecL n) :
    bvXor (bvXor a b) b = a := by
  funext i
  simp only [bvXor]
  cases a i <;> cases b i <;> rfl

private theorem bvXor_cancel_left {n : Nat} (a b : BitVecL n) :
    bvXor a (bvXor a b) = b := by
  funext i
  simp only [bvXor]
  cases a i <;> cases b i <;> rfl

/-- Verbatim User Registration Step 2 & Step 3 (`TGCN.tex` lines 157 & 160):
    `TC_{ID_i} = TID_i ⊕ TPW_i ⊕ h(ID_G || s)` and `C_i = TC_{ID_i} ⊕ TID_i ⊕ TPW_i`. -/
def origRegTC {n : Nat} (tid tpw hGwn : BitVecL n) : BitVecL n :=
  bvXor (bvXor tid tpw) hGwn

def origCardC {n : Nat} (tc tid tpw : BitVecL n) : BitVecL n :=
  bvXor (bvXor tc tid) tpw

/-- Theorem 1 (`ATK-1` Root Algebraic Collapse):
    For EVERY registered user `(tid, tpw)`, the value `C_i` stored in plaintext on smart card
    `SC_i` simplifies identically to the universal gateway master verifier `h(ID_G || s)`. -/
theorem universal_smartcard_C_exposes_gateway_master_key {n : Nat}
    (tid tpw hGwn : BitVecL n) :
    origCardC (origRegTC tid tpw hGwn) tid tpw = hGwn := by
  funext i
  simp only [origCardC, origRegTC, bvXor]
  cases tid i <;> cases tpw i <;> cases hGwn i <;> rfl

/-- Public `MSG1` wire tuple (`TGCN.tex` line 195 & Fig. 2). -/
structure OrigMsg1 (n : Nat) where
  MAC1 : BitVecL n
  RIDj : BitVecL n
  Gi   : BitVecL n
  Fpi  : BitVecL n
  TS1  : Nat

/-- Public `MSG3` wire tuple (`TGCN.tex` line 203 & Fig. 2). -/
structure OrigMsg3 (n : Nat) where
  V5  : BitVecL n
  V4  : BitVecL n
  TS3 : Nat
  V2  : BitVecL n

def buildOrigMsg1 {n : Nat}
    (hE : BitVecL n → Nat → BitVecL n)
    (hMAC1 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (Ci tid Fi idj : BitVecL n) (ts1 : Nat) : OrigMsg1 n :=
  let Ei := hE Ci ts1
  { MAC1 := hMAC1 tid Ei ts1
    RIDj := bvXor idj Fi
    Gi   := bvXor tid Fi
    Fpi  := bvXor Ei Fi
    TS1  := ts1 }

/-- Theorem 2 (`ATK-1a` Global Passive De-Anonymization — Refutes Sections V-A & V-D `FSF_1, FSF_4`):
    Any adversary holding `C_a` from a single stolen smart card `SC_a` (`tid_a, tpw_a`)
    passively recovers both `tid_v` and target UAV `id_j` from any victim `U_v`'s `MSG1`. -/
theorem stolen_card_deanonymizes_any_victim_user_and_uav {n : Nat}
    (hE : BitVecL n → Nat → BitVecL n)
    (hMAC1 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (tid_a tpw_a tid_v tpw_v hGwn F_v id_j : BitVecL n) (ts1 : Nat) :
    let Ca := origCardC (origRegTC tid_a tpw_a hGwn) tid_a tpw_a
    let Cv := origCardC (origRegTC tid_v tpw_v hGwn) tid_v tpw_v
    let m1 := buildOrigMsg1 hE hMAC1 Cv tid_v F_v id_j ts1
    let F_rec := bvXor (hE Ca m1.TS1) m1.Fpi
    bvXor m1.Gi F_rec = tid_v ∧ bvXor m1.RIDj F_rec = id_j := by
  dsimp only
  rw [universal_smartcard_C_exposes_gateway_master_key tid_a tpw_a hGwn,
      universal_smartcard_C_exposes_gateway_master_key tid_v tpw_v hGwn]
  simp only [buildOrigMsg1, bvXor_cancel_left, bvXor_cancel_right, and_self]

def buildOrigMsg3 {n : Nat}
    (hV2 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV4 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (hV5 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (idj tid ridj V3 nk : BitVecL n) (ts3 : Nat) : OrigMsg3 n :=
  { V5  := bvXor (hV5 tid ridj ts3) nk
    V4  := bvXor V3 (hV4 tid ridj nk)
    TS3 := ts3
    V2  := bvXor (hV2 idj tid ts3) nk }

/-- Theorem 3 (`ATK-1a` Passive Permanent UAV Secret `V_3` Theft & Session-Key Decryption):
    From public `(MSG1, MSG3)` and stolen `C_a`, the passive attacker extracts target UAV
    permanent key `V_3` and victim session key `SK_{vj}`. -/
theorem stolen_card_steals_permanent_uav_secret_and_session_key {n : Nat}
    (hE : BitVecL n → Nat → BitVecL n)
    (hMAC1 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV2 hV5 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV4 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (hSK : BitVecL n → BitVecL n → BitVecL n → BitVecL n → Nat → BitVecL n)
    (tid_a tpw_a tid_v tpw_v hGwn F_v id_j V3 nk : BitVecL n) (ts1 ts3 : Nat) :
    let Ca := origCardC (origRegTC tid_a tpw_a hGwn) tid_a tpw_a
    let Cv := origCardC (origRegTC tid_v tpw_v hGwn) tid_v tpw_v
    let m1 := buildOrigMsg1 hE hMAC1 Cv tid_v F_v id_j ts1
    let m3 := buildOrigMsg3 hV2 hV4 hV5 id_j tid_v m1.RIDj V3 nk ts3
    let F_rec := bvXor (hE Ca m1.TS1) m1.Fpi
    let tid_rec := bvXor m1.Gi F_rec
    let nk_rec := bvXor (hV5 tid_rec m1.RIDj m3.TS3) m3.V5
    let V3_rec := bvXor m3.V4 (hV4 tid_rec m1.RIDj nk_rec)
    V3_rec = V3 ∧
      hSK V3_rec tid_rec m1.RIDj nk_rec m3.TS3 = hSK V3 tid_v m1.RIDj nk ts3 := by
  dsimp only
  rw [universal_smartcard_C_exposes_gateway_master_key tid_a tpw_a hGwn,
      universal_smartcard_C_exposes_gateway_master_key tid_v tpw_v hGwn]
  simp only [buildOrigMsg1, buildOrigMsg3, bvXor_cancel_left, bvXor_cancel_right, and_self]

/-- GWN Step 2 verification predicate on `MSG1` (`TGCN.tex` line 199, patched `M_1 = hGwn`). -/
def origGwnAcceptsMsg1 {n : Nat}
    (hE : BitVecL n → Nat → BitVecL n)
    (hMAC1 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (hGwn : BitVecL n) (m1 : OrigMsg1 n) : Prop :=
  let Eg := hE hGwn m1.TS1
  let Fg := bvXor Eg m1.Fpi
  let TIDg := bvXor m1.Gi Fg
  hMAC1 TIDg Eg m1.TS1 = m1.MAC1

/-- Theorem 4 (`ATK-1b` Universal Arbitrary-Identity User Impersonation — Refutes `FSF_3, FSF_6`):
    Using `C_a` from any single card `SC_a`, an attacker forges a `MSG1` accepted by GWN for
    ANY arbitrary fake pseudonym `tid_fake` and target UAV `id_j`. -/
theorem universal_C_enables_arbitrary_identity_user_impersonation {n : Nat}
    (hE : BitVecL n → Nat → BitVecL n)
    (hMAC1 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (tid_a tpw_a hGwn tid_fake F_fake id_j : BitVecL n) (ts1 : Nat) :
    let Ca := origCardC (origRegTC tid_a tpw_a hGwn) tid_a tpw_a
    let forged := buildOrigMsg1 hE hMAC1 Ca tid_fake F_fake id_j ts1
    origGwnAcceptsMsg1 hE hMAC1 hGwn forged := by
  dsimp only [origGwnAcceptsMsg1]
  rw [universal_smartcard_C_exposes_gateway_master_key tid_a tpw_a hGwn]
  simp only [buildOrigMsg1, bvXor_cancel_left, bvXor_cancel_right]

/-- User Step 4 verification predicate on `MSG3` (`TGCN.tex` line 207). -/
def origUserAcceptsMsg3 {n : Nat}
    (hV2 hV5 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (tid idj ridj : BitVecL n) (m3 : OrigMsg3 n) : Prop :=
  let nku := bvXor (hV5 tid ridj m3.TS3) m3.V5
  bvXor (hV2 idj tid m3.TS3) nku = m3.V2

/-- Theorem 5 (`ATK-1c` Direct Target-UAV Impersonation & MITM — Refutes `FSF_3, FSF_6, FSF_8`):
    Once `V_3` is harvested, an active MITM holding `(C_a, V_3)` forges `MSG3` for any chosen
    `nk_att` without contacting GWN or `UA_j`, and victim `U_v` accepts the forged session key. -/
theorem harvested_V3_enables_direct_uav_impersonation {n : Nat}
    (hV2 hV5 : BitVecL n → BitVecL n → Nat → BitVecL n)
    (hV4 : BitVecL n → BitVecL n → BitVecL n → BitVecL n)
    (hSK : BitVecL n → BitVecL n → BitVecL n → BitVecL n → Nat → BitVecL n)
    (tid_v id_j rid_j V3 nk_att : BitVecL n) (ts3 : Nat) :
    let fm3 := buildOrigMsg3 hV2 hV4 hV5 id_j tid_v rid_j V3 nk_att ts3
    let nku := bvXor (hV5 tid_v rid_j fm3.TS3) fm3.V5
    let V3u := bvXor fm3.V4 (hV4 tid_v rid_j nku)
    origUserAcceptsMsg3 hV2 hV5 tid_v id_j rid_j fm3 ∧
      hSK V3u tid_v rid_j nku fm3.TS3 = hSK V3 tid_v rid_j nk_att ts3 := by
  dsimp only [origUserAcceptsMsg3, buildOrigMsg3]
  simp only [bvXor_cancel_left, bvXor_cancel_right, and_self]

/-- Theorem 6 (`PFS-FANET` Double-Masked Smart-Card One-Time-Pad Hiding):
    For any observed card ciphertext `C_i` and any candidate per-user gateway key `K_cand`,
    there exists a unique credential mask `mask_k = C_i ⊕ K_cand` satisfying `C_i = K_cand ⊕ mask_k`. -/
theorem pfs_fanet_double_masked_card_bijection {n : Nat}
    (Ci K_cand : BitVecL n) :
    ∃! mask_k : BitVecL n, bvXor K_cand mask_k = Ci := by
  refine ⟨bvXor K_cand Ci, bvXor_cancel_left K_cand Ci, ?_⟩
  intro m hm
  rw [← hm, bvXor_cancel_left]

/-- Theorem 7 (`PFS-FANET` Per-User & Per-Epoch Gateway Key Isolation):
    Under injective domain-separated derivation `H_gwn(s, id, ep)`, any two distinct users
    `id_a ≠ id_v` (or distinct revocation epochs `ep_a ≠ ep_v`) receive strictly distinct keys. -/
theorem pfs_fanet_per_user_key_isolation {α κ : Type}
    (Hgwn : α → Nat → κ)
    (hInj : Function.Injective2 Hgwn)
    (id_a id_v : α) (ep_a ep_v : Nat)
    (hDiff : id_a ≠ id_v ∨ ep_a ≠ ep_v) :
    Hgwn id_a ep_a ≠ Hgwn id_v ep_v := by
  intro hEq
  have ⟨hId, hEp⟩ := hInj hEq
  rcases hDiff with h1 | h2
  · exact h1 hId
  · exact h2 hEp

end VerifiedPFSFANET.MasterVerifierExposureAndImpersonation
