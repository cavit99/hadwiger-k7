module

public import Paper2.CylinderSlice

/-! Homogenisation of the stationary contacts in Theorem 5.3. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

/-- The number of blocks of layers required in Theorem 5.3. -/
def cylinderBlockCount (t : ℕ) : ℕ := 1000 * (t + 1) ^ 3

namespace CylindricalPortion

variable (P : CylindricalPortion G S m t)

/-- The contacts with deleted vertices across a half-open block of layers. -/
def contacts (a b : ℕ) : Set V :=
  {v ∈ S | ∃ i : Fin m, a ≤ i.val ∧ i.val < b ∧ ∃ x ∈ (P.layer i).verts, G.Adj x v}

/-- The half-open blocks cover every layer between the first and last cut. -/
theorem exists_block_containing {k : ℕ} {c : Fin (k + 1) → ℕ}
    {j : ℕ} (hl : c 0 ≤ j) (hr : j < c (Fin.last k)) :
    ∃ i : Fin k, c i.castSucc ≤ j ∧ j < c i.succ := by
  classical
  let p (q : ℕ) : Prop := ∃ hq : q < k + 1, j < c ⟨q, hq⟩
  have hex : ∃ q, p q := ⟨k, Nat.lt_succ_self _, hr⟩
  obtain ⟨hq, hqj⟩ := Nat.find_spec hex
  have hpos : 0 < Nat.find hex := by
    by_contra! hz
    have he : (⟨Nat.find hex, hq⟩ : Fin (k + 1)) = 0 :=
      Fin.ext (by change Nat.find hex = 0; omega)
    rw [he] at hqj
    omega
  let i : Fin k := ⟨Nat.find hex - 1, by omega⟩
  have hs : i.succ = ⟨Nat.find hex, hq⟩ :=
    Fin.ext (by change Nat.find hex - 1 + 1 = Nat.find hex; omega)
  refine ⟨i, ?_, hs.symm ▸ hqj⟩
  by_contra! hi
  apply Nat.find_min hex (m := i.val) (by change Nat.find hex - 1 < _; omega)
  exact ⟨i.castSucc.isLt, hi⟩

private theorem final_cut_lower {k : ℕ} {cut : Fin (k + 1) → ℕ} (hc : StrictMono cut) :
    cut 0 + k ≤ cut (Fin.last k) := by
  have lower (r : ℕ) (hr : r < k + 1) : cut 0 + r ≤ cut ⟨r, hr⟩ := by
    induction r with
    | zero => simp
    | succ r ih =>
      have h := hc (show (⟨r, by omega⟩ : Fin (k + 1)) < ⟨r + 1, hr⟩ from Nat.lt_succ_self _)
      have hi := ih (show r < k + 1 by omega)
      omega
  exact lower k (Nat.lt_succ_self _)

/-- Apply KNTWbdtw Lemma 3.4 to the actual deleted neighbours in each layer.
Every retained block has precisely the same set of contacts, including
the possible empty set. -/
theorem homogenise_contacts [Finite V] (ext : BoundedTwExternalInputs)
    (hsize : (cylinderBlockCount t) ^ (S.ncard + 1) * S.ncard.factorial ≤ m) :
    ∃ (cut : Fin (cylinderBlockCount t + 1) → ℕ) (A : Set V),
      StrictMono cut ∧ (∀ j, cut j ≤ m) ∧ A ⊆ S ∧
      cylinderBlockCount t ≤ cut (Fin.last (cylinderBlockCount t)) - cut 0 ∧
      (∀ j : Fin (cylinderBlockCount t), P.contacts (cut j.castSucc) (cut j.succ) = A) ∧
      P.contacts (cut 0) (cut (Fin.last (cylinderBlockCount t))) = A := by
  classical
  let := Fintype.ofFinite S
  let e : Fin (S.ncard) ≃ S :=
    (Fintype.equivFinOfCardEq (Set.fintypeCard_eq_ncard S)).symm
  let record (i : Fin m) := (Finset.univ : Finset (Fin S.ncard)).filter
    (fun r => ∃ x ∈ (P.layer i).verts, G.Adj x (e r).val)
  have hk : 1 ≤ cylinderBlockCount t := by
    apply Nat.succ_le_of_lt
    unfold cylinderBlockCount
    positivity
  obtain ⟨cut, common, hc, hle, hcommon⟩ := ext.KNTWbdtw hk hsize record
  let A : Set V := (fun r => (e r).val) '' (↑common : Set (Fin S.ncard))
  have hA : A ⊆ S := by rintro _ ⟨r, -, rfl⟩; exact (e r).property
  have hblock (j : Fin (cylinderBlockCount t)) : P.contacts (cut j.castSucc) (cut j.succ) = A := by
    ext v
    constructor
    · rintro ⟨hv, i, hl, hr, hcontact⟩
      let r := e.symm ⟨v, hv⟩
      have he : e r = ⟨v, hv⟩ := e.apply_symm_apply _
      refine ⟨r, ?_, congrArg Subtype.val he⟩
      change r ∈ common
      rw [← hcommon j]
      exact Finset.mem_biUnion.mpr ⟨i,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hl, hr⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he.symm ▸ hcontact⟩⟩
    · rintro ⟨r, hr, rfl⟩
      change r ∈ common at hr
      rw [← hcommon j] at hr
      obtain ⟨i, hi, hr⟩ := Finset.mem_biUnion.mp hr
      exact ⟨(e r).property, i, (Finset.mem_filter.mp hi).2.1,
        (Finset.mem_filter.mp hi).2.2, (Finset.mem_filter.mp hr).2⟩
  have hcuts := final_cut_lower hc
  refine ⟨cut, A, hc, hle, hA, by omega, hblock, ?_⟩
  ext v
  constructor
  · rintro ⟨hv, i, hi₁, hi₂, hcontact⟩
    obtain ⟨j, hl, hr⟩ := exists_block_containing hi₁ hi₂
    rw [← hblock j]
    exact ⟨hv, i, hl, hr, hcontact⟩
  · intro hv
    let j : Fin (cylinderBlockCount t) := ⟨0, hk⟩
    obtain ⟨hvS, i, hl, hr, hcontact⟩ := show v ∈ P.contacts (cut j.castSucc) (cut j.succ) from
      (hblock j).symm ▸ hv
    exact ⟨hvS, i, hl, hr.trans_le (hc.monotone (Fin.le_last j.succ)), hcontact⟩

/-- Keep exactly the interval left by homogenisation. A deleted vertex
moves to the exterior when none of this interval's layers sees it. -/
theorem homogenised_drawn_slice [Finite V] (ext : BoundedTwExternalInputs)
    (hsize : (cylinderBlockCount t) ^ (S.ncard + 1) * S.ncard.factorial ≤ m)
    (E : DrawnCylindricalPortion P) :
    ∃ (cut : Fin (cylinderBlockCount t + 1) → ℕ) (A : Set V)
      (Q : CylindricalPortion G A (cut (Fin.last (cylinderBlockCount t)) - cut 0) t),
      A ⊆ S ∧ StrictMono cut ∧ (∀ j, cut j ≤ m) ∧
      cylinderBlockCount t ≤ cut (Fin.last (cylinderBlockCount t)) - cut 0 ∧
      (∀ j : Fin (cylinderBlockCount t), P.contacts (cut j.castSucc) (cut j.succ) = A) ∧
      Nonempty (DrawnCylindricalPortion Q) := by
  obtain ⟨cut, A, hc, hle, hA, hn, hblock, hcontact⟩ := P.homogenise_contacts ext hsize
  let a := cut 0
  let b := cut (Fin.last (cylinderBlockCount t))
  let n := b - a
  have h : a + n ≤ m := by
    have hab : a ≤ b := hc.monotone (Fin.zero_le _)
    have hbm : b ≤ m := hle (Fin.last (cylinderBlockCount t))
    dsimp [n]
    omega
  have hpos : 0 < n := by
    have hk : 0 < cylinderBlockCount t := by unfold cylinderBlockCount; positivity
    exact hk.trans_le hn
  have hh : ∀ x ∈ P.sliceInterior h, ∀ v ∈ S, G.Adj x v → v ∈ A := by
    intro x hx v hv he
    have hx' : x ∈ (P.sliceCore h).verts := hx.1
    obtain ⟨i, hi⟩ : ∃ i : Fin n, x ∈ (P.layer (sliceLayer h i)).verts := by
      simpa only [sliceCore, Subgraph.verts_iSup, Set.mem_iUnion] using hx'
    have hleft : a ≤ (sliceLayer h i).val := Nat.le_add_right _ _
    have hright : (sliceLayer h i).val < b := by
      have := i.isLt
      change a + i.val < b
      dsimp [n] at *
      omega
    exact hcontact ▸ ⟨hv, sliceLayer h i, hleft, hright, x, hi, he⟩
  exact ⟨cut, A, P.slice h hpos hA hh, hA, hc, hle, hn, hblock, ⟨E.slice h hpos hA hh⟩⟩

/-- The common contact set supplied by homogenisation is nonempty. This
discharges Case 3 even when the original deleted set is nonempty. -/
theorem homogenised_contact_set_nonempty [Finite V] (ext : BoundedTwExternalInputs)
    (hG : IsSevenConnected G) {k : ℕ} {A : Set V} (Q : CylindricalPortion G A k t)
    (E : DrawnCylindricalPortion Q) (hsize : cylinderBlockCount t ≤ k) : A.Nonempty := by
  by_contra! h
  have hk : 13 ≤ cylinderBlockCount t := by
    have hp : 0 < (t + 1) ^ 3 := by positivity
    exact (by decide : 13 ≤ 1000).trans (Nat.le_mul_of_pos_right _ hp)
  exact Q.no_long_contact_free ext hG E (hk.trans hsize) (fun _ _ v hv => by simp [h] at hv)

/-- The homogenised slice either has at least two deleted vertices, or
has the clean block required by the singleton case. -/
theorem homogenised_drawn_cases [Finite V] (ext : BoundedTwExternalInputs) (hG : IsSevenConnected G)
    (hsize : (cylinderBlockCount t) ^ (S.ncard + 1) * S.ncard.factorial ≤ m)
    (E : DrawnCylindricalPortion P) :
    ∃ (A : Set V) (n : ℕ) (Q : CylindricalPortion G A n t),
      A ⊆ S ∧ cylinderBlockCount t ≤ n ∧ Nonempty (DrawnCylindricalPortion Q) ∧
      (2 ≤ A.ncard ∨
        ∃ a, A = {a} ∧ ∃ b : ℕ, t ^ 2 + 3 * t + 4 ≤ b ∧ b + 41 + (t ^ 2 + 3 * t + 4) ≤ n ∧
          ∀ i : Fin n, b ≤ i.val → i.val < b + 41 → ∀ x ∈ (Q.layer i).verts, G.Adj x a) := by
  obtain ⟨cut, A, Q, hA, -, -, hlen, -, ⟨F⟩⟩ := P.homogenised_drawn_slice ext hsize E
  refine ⟨A, _, Q, hA, hlen, ⟨F⟩, ?_⟩
  by_cases hc : 2 ≤ A.ncard
  · exact Or.inl hc
  · have hn := homogenised_contact_set_nonempty ext hG Q F hlen
    have hcard : A.ncard = 1 := by
      have := hn.ncard_pos
      omega
    obtain ⟨a, hS⟩ := Set.ncard_eq_one.mp hcard
    exact Or.inr ⟨a, hS, Q.exists_clean_apex_block ext hG F a hS hlen⟩

end CylindricalPortion
end Paper2
