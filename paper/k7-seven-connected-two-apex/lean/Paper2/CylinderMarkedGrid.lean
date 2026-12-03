module

public import Paper2.CylinderCapGluing
public import Paper2.CylinderBlocks

/-! From literal stationary contacts to a marked Cartesian-product minor. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

namespace CylindricalPortion

/-- Cases with at least two common contacts have a real amalgamated
cylindrical portion whose every layer sees every retained apex. -/
theorem homogenised_grouped_or_two_apex [Finite V] (P : CylindricalPortion G S m t)
    (ext : BoundedTwExternalInputs) (inputReturns : KNTWbdtw_4_1) (inputCrosses : KNTWbdtw_8_1)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (E : DrawnCylindricalPortion P)
    (hsize : cylinderBlockCount t ^ (S.ncard + 1) * S.ncard.factorial ≤ m) :
    IsTwoApex G ∨
      ∃ (A : Set V) (R : CylindricalPortion G A (cylinderBlockCount t) t),
        A ⊆ S ∧ 2 ≤ A.ncard ∧
        (∀ i, (⋃ j, (R.cycle i).bag j) = univ) ∧
        ∀ i v, v ∈ A → ∃ x ∈ (R.layer i).verts, G.Adj x v := by
  let h := cylinderBlockCount t
  obtain ⟨c, A, hc, hcb, hA, hlen, hblock, hcontact⟩ := P.homogenise_contacts ext hsize
  let lo := c 0
  let hi := c (Fin.last h)
  let n := hi - lo
  have hloHi : lo ≤ hi := hc.monotone (Fin.zero_le _)
  have hcut : lo + n ≤ m := by
    have := hcb (Fin.last h)
    dsimp [n]
    omega
  have hh : 0 < h := by dsimp [h, cylinderBlockCount]; positivity
  have hn : 0 < n := hh.trans_le hlen
  have includes : ∀ x ∈ P.sliceInterior hcut, ∀ v ∈ S, G.Adj x v → v ∈ A := by
    intro x hx v hv he
    have hx' : x ∈ (P.sliceCore hcut).verts := hx.1
    obtain ⟨i, hxi⟩ : ∃ i : Fin n, x ∈ (P.layer (sliceLayer hcut i)).verts := by
      simpa only [sliceCore, Subgraph.verts_iSup, Set.mem_iUnion] using hx'
    have heL : lo ≤ (sliceLayer hcut i).val := Nat.le_add_right _ _
    have heR : (sliceLayer hcut i).val < c (Fin.last h) := by
      have := i.isLt
      change lo + i.val < hi
      dsimp [n] at *
      omega
    exact hcontact ▸ ⟨hv, sliceLayer hcut i, heL, heR, x, hxi, he⟩
  let Q := P.slice hcut hn hA includes
  have EQ : DrawnCylindricalPortion Q := E.slice hcut hn hA includes
  by_cases hcard : 2 ≤ A.ncard
  · let C : CylinderCuts n h := {
      cut := fun i => c i - lo
      strict := by
        intro u v hu
        have huL : lo ≤ c u := hc.monotone (Fin.zero_le _)
        have hlt := hc hu
        change c u - lo < c v - lo
        omega
      first := Nat.sub_self _
      last := rfl }
    let R := C.grouped Q hh
    refine Or.inr ⟨A, R, hA, hcard, C.grouped_cycle_covers Q hh, ?_⟩
    intro i v hv
    have cl : v ∈ P.contacts (c i.castSucc) (c i.succ) := (hblock i).symm ▸ hv
    obtain ⟨-, j, hj₁, hj₂, x, hx, he⟩ := cl
    have hlo : lo ≤ j.val := (hc.monotone (Fin.zero_le i.castSucc)).trans hj₁
    have hu : j.val < hi := hj₂.trans_le (hc.monotone (Fin.le_last i.succ))
    let s : Fin n := ⟨j.val - lo, by dsimp [n]; omega⟩
    have eq : sliceLayer hcut s = j := Fin.ext (by change lo + (j.val - lo) = j.val; omega)
    have hx' : x ∈ (Q.layer s).verts := by
      change x ∈ (P.layer (sliceLayer hcut s)).verts
      rwa [eq]
    refine ⟨x, (C.block_verts Q).mpr ⟨s, ?_, ?_, hx'⟩, he⟩
    · change c i.castSucc - lo ≤ j.val - lo
      omega
    · have hmin : lo ≤ c i.castSucc := hc.monotone (Fin.zero_le i.castSucc)
      change j.val - lo < c i.succ - lo
      omega
  · have he := homogenised_contact_set_nonempty ext hG Q EQ hlen
    have hcard' : A.ncard = 1 := by have := he.ncard_pos; omega
    obtain ⟨a, he⟩ := Set.ncard_eq_one.mp hcard'
    exact Or.inl (Q.single_apex_two_apex ext inputReturns inputCrosses hG hfree EQ a he hlen)

/-- Choose an odd number of the grouped layers. The rooted grid retains
a contact with each retained apex on every ring. -/
theorem grouped_has_marked_grid {A : Set V} {h r : ℕ}
    (P : CylindricalPortion G A h t) (hr : 2 * r + 1 ≤ h)
    (cover : ∀ i, (⋃ j, (P.cycle i).bag j) = univ)
    (contacts : ∀ i v, v ∈ A → ∃ x ∈ (P.layer i).verts, G.Adj x v) :
    ∃ M : MinorModel (ringGrid (r + 1) t) G,
      (∀ i, Disjoint (M.bag i) A) ∧
      ∀ i : Fin (r + 1), ∀ v ∈ A, ∃ j : Fin t, ∃ x ∈ M.bag (toLex (i, j)), G.Adj x v := by
  let Q := P.slice (a := 0) (n := 2 * r + 1) (by simpa using hr)
    (by omega) Set.Subset.rfl (fun _ _ _ h _ => h)
  have hcover i : (⋃ j, (Q.cycle i).bag j) = univ := cover _
  obtain ⟨M, hM, hmark⟩ := Q.rooted_ring_grid_covers_rings hcover
  refine ⟨M, fun i => Q.core_disjoint_deleted.mono_left (hM i), ?_⟩
  intro i v hv
  let k : Fin (2 * r + 1) := ⟨2 * i.val, by have := i.isLt; omega⟩
  obtain ⟨x, hx, hadj⟩ := contacts (sliceLayer (a := 0) (n := 2 * r + 1) (by simpa using hr) k) v hv
  obtain ⟨j, hj⟩ := hmark i x hx
  exact ⟨j, x, hj, hadj⟩

/-- Keep both outermost portals by amalgamating every remaining layer
into the final block. All its contacts survive in the final ring. -/
theorem marked_grid_with_end_portals [Finite V] {A : Set V} {r : ℕ}
    (P : CylindricalPortion G A m t) (hr : 2 * r + 1 ≤ m)
    (contacts : ∀ i v, v ∈ A → ∃ x ∈ (P.layer i).verts, G.Adj x v) :
    ∃ M : MinorModel (ringGrid (r + 1) t) G,
      (∀ j, P.portal 0 j ∈ M.bag (toLex (0, j))) ∧
      (∀ j, P.portal (Fin.last m) j ∈ M.bag (toLex (Fin.last r, j))) ∧
      (∀ i, M.bag i ⊆ P.core.verts) ∧
      ∀ i : Fin (r + 1), ∀ v ∈ A, ∃ j : Fin t, ∃ x ∈ M.bag (toLex (i, j)), G.Adj x v := by
  let q := 2 * r + 1
  let cut (i : Fin (q + 1)) : ℕ := if i.val = q then m else i.val
  have hcut : StrictMono cut := by
    intro i j h
    have hi := i.isLt
    have hj := j.isLt
    have h' : i.val < j.val := h
    have he : i.val ≠ q := by omega
    by_cases hj' : j.val = q
    · simp only [cut, ite_eq_right he, ite_eq_left hj']
      omega
    · simpa only [cut, ite_eq_right he, ite_eq_right hj'] using h'
  let C : CylinderCuts m q := ⟨cut, hcut, by simp [cut, q], by simp [cut]⟩
  let Q := C.grouped P (by dsimp [q]; omega)
  obtain ⟨M, hL, hR, hM, hmarks⟩ := Q.rooted_ring_grid_with_ends
    (C.grouped_cycle_covers P (by dsimp [q]; omega))
  have hcore : Q.core = P.core := C.core_eq P
  have eqL : Q.portal 0 = P.portal 0 := congrArg P.portal (Fin.ext C.first)
  have eqR : Q.portal (Fin.last q) = P.portal (Fin.last m) := congrArg P.portal (Fin.ext C.last)
  refine ⟨M, fun j => eqL ▸ hL j, fun j => eqR ▸ hR j, fun j => hcore ▸ hM j, ?_⟩
  intro i v hv
  let k : Fin q := ⟨2 * i.val, by have := i.isLt; dsimp [q]; omega⟩
  have hk := C.strict k.castSucc_lt_succ
  have hhi := C.bounded k.succ
  let j : Fin m := ⟨C.cut k.castSucc, by omega⟩
  obtain ⟨x, hx, hadj⟩ := contacts j v hv
  have hq : x ∈ (Q.layer k).verts := (C.layer_le_block P (i := k) (j := j) le_rfl hk).1 hx
  obtain ⟨s, hs⟩ := hmarks i x hq
  exact ⟨s, x, hs, hadj⟩

end CylindricalPortion
end Paper2
