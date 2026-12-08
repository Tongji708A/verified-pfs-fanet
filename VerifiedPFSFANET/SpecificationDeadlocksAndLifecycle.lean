import VerifiedPFSFANET.MasterVerifierExposureAndImpersonation

namespace VerifiedPFSFANET.SpecificationDeadlocksAndLifecycle

open VerifiedPFSFANET.MasterVerifierExposureAndImpersonation

private theorem xor3_cancel_r {n : Nat} (a b : BitVecL n) :
    bvXor (bvXor a b) b = a := by
  funext i
  simp only [bvXor]
  cases a i <;> cases b i <;> rfl

/-- Theorem 15 (`ATK-3a` Verbatim Login Verifier Deadlock — `TGCN.tex` Line 160 vs Line 195 & Fig. 2):
    Registration stores `B_i = h3(ID_i, TPW_i, σ_i)` whereas Login Step 1 checks
    `B_i^* = h3(TID_i, TPW_i, n_i)`. Whenever `ID_i ≠ TID_i` or `σ_i ≠ n_i` under collision-free
    `h3`, `B_i^* ≠ B_i` (`0%` honest login acceptance). -/
theorem verbatim_login_verifier_deadlock {α : Type}
    (h3 : α → α → α → α)
    (hInj : ∀ a1 b1 c1 a2 b2 c2, h3 a1 b1 c1 = h3 a2 b2 c2 → a1 = a2 ∧ b1 = b2 ∧ c1 = c2)
    (id_i tid_i tpw_i sigma_i n_i : α)
    (hDiff : id_i ≠ tid_i ∨ sigma_i ≠ n_i) :
    h3 tid_i tpw_i n_i ≠ h3 id_i tpw_i sigma_i := by
  intro hEq
  obtain ⟨h1, _, h3'⟩ := hInj _ _ _ _ _ _ hEq
  rcases hDiff with hd1 | hd2
  · exact hd1 h1.symm
  · exact hd2 h3'.symm

/-- Theorem 16 (`ATK-3b` Verbatim Gateway Hash-Order Deadlock — `TGCN.tex` Line 157 vs Line 199 & Fig. 2):
    Registration computes `C_i = h2(ID_G, s)` whereas GWN Step 2 computes `M_1 = h2(s, ID_G)`.
    For any `ID_G ≠ s` under injective `h2` and `hE`, GWN derives `E_i^* ≠ E_i` and rejects `MAC_1`. -/
theorem verbatim_gateway_hash_order_deadlock {α : Type}
    (h2 : α → α → α)
    (hE : α → Nat → α)
    (hInj2 : Function.Injective2 h2)
    (hInjE : ∀ k1 k2 ts, hE k1 ts = hE k2 ts → k1 = k2)
    (idG s : α) (ts1 : Nat) (hNe : idG ≠ s) :
    hE (h2 s idG) ts1 ≠ hE (h2 idG s) ts1 := by
  intro hEq
  have hm := hInjE _ _ ts1 hEq
  have ⟨hId, _⟩ := hInj2 hm
  exact hNe hId.symm

/-- Verbatim Smart Card Replacement Step 2 acceptance rule (`TGCN.tex` line 232):
    "verifies whether `TID_i` exists in its database. If no match is found, allocates `SC_i^new`". -/
def origReplacementGwnGrants {α : Type} (db : Finset α) (tidReq : α) : Prop :=
  tidReq ∉ db

/-- Theorem 17 (`ATK-3c-i` Unauthenticated Smart Card Replacement Takeover — `TGCN.tex` Lines 229–232):
    Any unauthenticated attacker picking a fresh nonce `n_att` whose `h2(ID_v, n_att) ∉ db`
    is immediately granted a replacement card for victim `ID_v` without knowing `(PW_v, BIO_v, n_v)`. -/
theorem verbatim_replacement_unauthenticated_takeover {α : Type}
    (db : Finset α) (h2 : α → α → α)
    (id_v n_att : α) (hFresh : h2 id_v n_att ∉ db) :
    origReplacementGwnGrants db (h2 id_v n_att) :=
  hFresh

/-- Theorem 18 (`ATK-3c-ii` Post-Replacement Login Deadlock — `TGCN.tex` Line 235):
    Because GWN never issues a refreshed `TC_{ID_i}'`, Step 3 sets `C_i^{new} = TC_{ID_i}^{old} ⊕ TID' ⊕ TPW'`.
    Whenever `TID_old ⊕ TPW_old ≠ TID' ⊕ TPW'`, `C_i^{new} ≠ hGwn`, breaking all post-replacement logins! -/
theorem verbatim_replacement_post_update_login_deadlock {n : Nat}
    (tid_old tpw_old tid_new tpw_new hGwn : BitVecL n)
    (hChanged : bvXor tid_old tpw_old ≠ bvXor tid_new tpw_new) :
    origCardC (origRegTC tid_old tpw_old hGwn) tid_new tpw_new ≠ hGwn := by
  intro hEq
  apply hChanged
  funext i
  have hi : origCardC (origRegTC tid_old tpw_old hGwn) tid_new tpw_new i = hGwn i :=
    congrFun hEq i
  simp only [origCardC, origRegTC, bvXor] at hi ⊢
  revert hi
  cases tid_old i <;> cases tpw_old i <;> cases tid_new i <;> cases tpw_new i <;> cases hGwn i <;> decide

/-- Theorem 19 (`PFS-FANET` Local Password/Biometric Re-Encapsulation Invariant):
    Locally re-masking `C_i^{new} = (C_i^{old} ⊕ mask_old) ⊕ mask_new` preserves `K_{G,i}`
    so subsequent logins recover `K_{G,i}` identically without contacting GWN. -/
theorem pfs_fanet_local_credential_update_preserves_gateway_key {n : Nat}
    (KGi mask_old mask_new : BitVecL n) :
    let Ci_old := bvXor KGi mask_old
    let Ci_new := bvXor (bvXor Ci_old mask_old) mask_new
    bvXor Ci_new mask_new = KGi := by
  dsimp only
  simp only [xor3_cancel_r]

/-- `PFS-FANET` GWN epoch-bound check on user credential epoch `ep_req` against active `ep_db`. -/
def pfsGwnEpochValid (ep_db ep_req : Nat) : Prop :=
  ep_req = ep_db

/-- Theorem 20 (`PFS-FANET` Authenticated Epoch Increment Immediately Revokes Old Stolen Card):
    Incrementing `ep_db ↦ ep_db + 1` upon authenticated card replacement causes GWN to reject
    every request generated using the old card's epoch `ep_db`. -/
theorem pfs_fanet_epoch_increment_invalidates_stolen_old_card (ep_db : Nat) :
    ¬ pfsGwnEpochValid (ep_db + 1) ep_db := by
  simp [pfsGwnEpochValid]

/-- Theorem 21 (`PFS-FANET` Post-Replacement New Smart Card Completeness):
    The replacement card provisioned with `K_{G,i}' = Hgwn(id_i, ep_db + 1)` at epoch `ep_db + 1`
    passes GWN's epoch check and unmasks the exact active gateway key `K_{G,i}'`. -/
theorem pfs_fanet_post_replacement_new_card_completeness {α : Type} {n : Nat}
    (Hgwn : α → Nat → BitVecL n)
    (id_i : α) (ep_db : Nat) (mask_new : BitVecL n) :
    let ep_new := ep_db + 1
    let KGi_new := Hgwn id_i ep_new
    let Ci_new := bvXor KGi_new mask_new
    pfsGwnEpochValid ep_new ep_new ∧ bvXor Ci_new mask_new = KGi_new := by
  dsimp only [pfsGwnEpochValid]
  exact ⟨rfl, xor3_cancel_r _ _⟩

end VerifiedPFSFANET.SpecificationDeadlocksAndLifecycle
