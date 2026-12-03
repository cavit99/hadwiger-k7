module

public import Paper2.ExtNT2016.RemoteRailJump

/-! A gap between consecutive feet leaves a strip of marked columns
before the first foot of the rotated rim. -/

@[expose] public section

namespace Paper2.ExtNT2016

private theorem large_gap (step : Fin 4 → Fin 104) :
    ∃ k : Fin 4, (step (k + 3)).val + 26 ≤ (step k).val + if k = 0 then 104 else 0 := by
  by_cases h₁ : (step 0).val + 26 ≤ (step 1).val
  · exact ⟨1, h₁⟩
  by_cases h₂ : (step 1).val + 26 ≤ (step 2).val
  · exact ⟨2, h₂⟩
  by_cases h₃ : (step 2).val + 26 ≤ (step 3).val
  · exact ⟨3, h₃⟩
  refine ⟨0, ?_⟩
  change (step 3).val + 26 ≤ (step 0).val + 104
  omega

/-- Under a rotation by an even number of columns, a cyclically ordered
four-tuple begins after twenty-three columns and ends before the final
column. Equal columns in the rotated list retain their original order. -/
theorem exists_large_rim_gap (step : Fin 4 → Fin 104) (hm : Monotone step) :
    ∃ (k : Fin 4) (a : Fin 52),
      let rel (i : Fin 4) := (step (i + k) - evenColumn a).val
      Monotone rel ∧ 23 ≤ rel 0 ∧ rel 3 ≤ 102 ∧
        ∀ ⦃i j : Fin 4⦄, i < j → rel i = rel j → i + k < j + k := by
  obtain ⟨k, hk⟩ := large_gap step
  let lap (i : Fin 4) := (i.val + k.val) / 4
  let bump := if k = 0 then 1 else 0
  let lift (i : Fin 4) := (step (i + k)).val + 104 * (lap i + bump)
  have hlift : Monotone lift := by
    intro i j hij
    change i.val ≤ j.val at hij
    have hi := (step (i + k)).isLt
    have hj := (step (j + k)).isLt
    by_cases h : lap i = lap j
    · have hi' : (i + k).val = (i.val + k.val) % 4 := Fin.val_add ..
      have hj' : (j + k).val = (j.val + k.val) % 4 := Fin.val_add ..
      have h' : i + k ≤ j + k := by
        change (i+k).val ≤ (j+k).val
        dsimp [lap] at h
        omega
      have hm' : (step (i + k)).val ≤ (step (j + k)).val := hm h'
      dsimp only [lift]
      omega
    · have h' : lap i < lap j := by dsimp only [lap] at h ⊢; omega
      dsimp only [lift]
      omega
  have horder {i j : Fin 4} (hij : i < j) (h : lift i = lift j) : i + k < j + k := by
    change i.val < j.val at hij
    have hi := (step (i + k)).isLt
    have hj := (step (j + k)).isLt
    have h' : lap i = lap j := by dsimp only [lift] at h; omega
    have hi' : (i + k).val = (i.val + k.val) % 4 := Fin.val_add ..
    have hj' : (j + k).val = (j.val + k.val) % 4 := Fin.val_add ..
    change (i+k).val < (j+k).val
    dsimp only [lap] at h'
    omega
  let stop := (step (k + 3)).val
  have hstop : stop < 104 := (step (k + 3)).isLt
  have hlast : lift 3 = stop + 104 := by
    have he : (3 : Fin 4) + k = k + 3 := add_comm ..
    rw [show lift 3 = (step ((3 : Fin 4) + k)).val + 104 * (lap 3 + bump) from rfl, he]
    change stop + 104 * (lap 3 + bump) = stop + 104
    have h : lap 3 + bump = 1 := by
      by_cases hzero : k = 0
      · simp [lap, bump, hzero]
      · have hne : k.val ≠ 0 := fun he => hzero (Fin.ext he)
        have := k.isLt
        rw [show bump = 0 by simp [bump, hzero], add_zero]
        change (3 + k.val) / 4 = 1
        omega
    rw [h, mul_one]
  have hfirst : stop + 26 ≤ lift 0 := by
    have hl0 : lap 0 = 0 := by
      change (0 + k.val) / 4 = 0
      rw [zero_add]
      exact Nat.div_eq_of_lt k.isLt
    dsimp only [lift]
    rw [zero_add, hl0, zero_add]
    by_cases h : k = 0 <;> simpa [bump, h, stop] using hk
  let z := 2 * ((stop + 3) / 2)
  let a : Fin 52 := ⟨((stop + 3) / 2) % 52, by omega⟩
  let col := evenColumn a
  have hz : stop + 2 ≤ z ∧ z ≤ stop + 3 := by dsimp only [z]; omega
  have hcol : col.val = z % 104 := by dsimp only [col, evenColumn, a, z]; omega
  have hlower (i : Fin 4) : z + 23 ≤ lift i := by
    have := hlift (Fin.zero_le i)
    omega
  have hupper (i : Fin 4) : lift i - z ≤ 102 := by
    have := hlift (show i ≤ (3 : Fin 4) from Fin.le_last i)
    omega
  have hrel (i : Fin 4) : (step (i + k) - col).val = lift i - z := by
    have he : (⟨lift i - z, by have := hupper i; omega⟩ : Fin 104) + col = step (i + k) := by
      apply Fin.ext
      rw [Fin.val_add, hcol]
      change (lift i - z + z % 104) % 104 = (step (i+k)).val
      have := hlower i
      have := (step (i + k)).isLt
      simp only [lift] at *
      omega
    exact congrArg Fin.val (eq_sub_of_add_eq he).symm
  refine ⟨k, a, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    change (step (i + k) - col).val ≤ (step (j + k) - col).val
    rw [hrel, hrel]
    exact Nat.sub_le_sub_right (hlift hij) _
  · change 23 ≤ (step (0 + k) - col).val
    rw [hrel]
    have := hlower 0
    omega
  · change (step (3 + k) - col).val ≤ 102
    rw [hrel]
    exact hupper 3
  · intro i j hij he
    change (step (i + k) - col).val = (step (j + k) - col).val at he
    rw [hrel, hrel] at he
    have := hlower i
    have := hlower j
    exact horder hij (by omega)

end Paper2.ExtNT2016
