module

public import Paper2.ExtNT2016.RemoteRailJump
import Paper2.Elementary

/-! The vane omissions at the two feet of a remote jump are outside
the interval where the six vanes of the smaller pinwheel are retained. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {kept : Set (Fin 52)}

/-- Omitted marks other than those on the two columns carrying the
feet of an opposite-rail jump. -/
def jumpOtherOmissions (kept : Set (Fin 52)) (i j : Fin 104) : Set (Fin 52) :=
  {q | q ∉ kept ∧ markedColumn q ≠ i ∧ markedColumn q ≠ j}

private theorem short_jump_with_foot_omissions {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {i j : Fin 104} (flip : Bool)
    (hlo : 2 ≤ (j - i).val) (hhi : (j - i).val ≤ 52)
    (hkept : (jumpOtherOmissions kept i j).ncard ≤ 3)
    (hjump : J.Adj (.inl ((if flip then 1 else 0), i)) (.inl ((if flip then 0 else 1), j))) :
    IsMinor (MobiusPinwheel.graph 12) J := by
  let K := kept ∪ {q | markedColumn q = i ∨ markedColumn q = j}
  have hK : Kᶜ = jumpOtherOmissions kept i j := by
    ext q
    change (¬ (q ∈ kept ∨ (markedColumn q = i ∨ markedColumn q = j))) ↔ _
    simp only [jumpOtherOmissions, mem_ofPred_eq, not_or]
  obtain ⟨a, hb, hbm, hM⟩ := exists_jump_rotation (kept := K) hlo hhi (hK.symm ▸ hkept)
  let f := shiftPinwheel (kept := kept) a flip
  have hM' (q : Fin 6) : q.castLE (by decide : 6 ≤ 52) ∈ shiftedKept kept a := by
    let t := q.castLE (by decide : 6 ≤ 52)
    change t + a ∈ kept
    have ht : t + a ∈ K := hM q
    have hpos : (markedColumn t).val < 12 := by
      change 2 * q.val + 1 < 12
      have := q.isLt
      omega
    have hmark : markedColumn (t + a) = markedColumn t + evenColumn a :=
      shift_markedColumn t a
    rcases ht with ht | ht
    · exact ht
    · rcases ht with hi | hj
      · have he : markedColumn t = i - evenColumn a := by
          rw [hmark] at hi
          exact (eq_sub_iff_add_eq).mpr hi
        have hval := congrArg Fin.val he
        omega
      · have he : markedColumn t = j - evenColumn a := by
          rw [hmark] at hj
          exact (eq_sub_iff_add_eq).mpr hj
        have hval := congrArg Fin.val he
        omega
  have h' : (J.comap f).Adj (.inl (0, i - evenColumn a)) (.inl (1, j - evenColumn a)) := by
    change J.Adj (shiftPinwheel a flip (.inl (0, i - evenColumn a)))
      (shiftPinwheel a flip (.inl (1, j - evenColumn a)))
    rw [shiftPinwheel_rail, shiftPinwheel_rail, sub_add_cancel, sub_add_cancel]
    cases flip <;> exact hjump
  exact (mobius_of_normalized_remote_rail_jump (pinwheel_le_shift_comap hJ a flip) hb hbm hM' h').trans
    ⟨MinorModel.ofHom (Hom.comap f J) (shiftPinwheel_injective a flip)⟩

theorem mobius_of_remote_rail_jump_excluding_foot_omissions {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {i j : Fin 104}
    (hij : 2 ≤ (j - i).val) (hji : 2 ≤ (i - j).val)
    (hkept : (jumpOtherOmissions kept i j).ncard ≤ 3)
    (hjump : J.Adj (.inl (0, i)) (.inl (1, j))) :
    IsMinor (MobiusPinwheel.graph 12) J := by
  by_cases h : (j - i).val ≤ 52
  · exact short_jump_with_foot_omissions hJ false hij h hkept hjump
  · have hzero : (j - i) + (i - j) = 0 := by abel
    have hsum := congrArg Fin.val hzero
    simp only [Fin.val_add, Fin.val_zero] at hsum
    have hshort : (i - j).val ≤ 52 := by
      have := (j - i).isLt
      have := (i - j).isLt
      omega
    have hs : jumpOtherOmissions kept j i = jumpOtherOmissions kept i j := by
      ext q
      change (q ∉ kept ∧ markedColumn q ≠ j ∧ markedColumn q ≠ i) ↔
        (q ∉ kept ∧ markedColumn q ≠ i ∧ markedColumn q ≠ j)
      exact and_congr_right (fun _ => and_comm)
    exact short_jump_with_foot_omissions hJ true hji hshort (hs.symm ▸ hkept) hjump.symm

theorem hasK7Minor_of_remote_rail_jump_excluding_foot_omissions {J : SimpleGraph (PinwheelVertex kept)}
    (hJ : pinwheel kept ≤ J) {i j : Fin 104}
    (hij : 2 ≤ (j - i).val) (hji : 2 ≤ (i - j).val)
    (hkept : (jumpOtherOmissions kept i j).ncard ≤ 3)
    (hjump : J.Adj (.inl (0, i)) (.inl (1, j))) : HasK7Minor J :=
  MobiusPinwheel.twelve_hasK7Minor.trans
    (mobius_of_remote_rail_jump_excluding_foot_omissions hJ hij hji hkept hjump)

end Paper2.ExtNT2016
