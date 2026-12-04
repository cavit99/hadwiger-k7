module

public import Paper2.ExtNT2016.RimAssignment

/-! The order of the four feet of a weakly free cross supported by two
consecutive directed segments. Offsets increase along the face, so the
statement also applies to a replacement path traversed in reverse. -/

@[expose] public section

namespace Paper2.ExtNT2016

/-- The first two feet belong to the first segment and the last two
belong to the second. Both feet nearest the common branch vertex lie
strictly inside their respective segments. The final foot may be the
final vertex of the second segment. -/
theorem adjacent_segments_cross_order (step pos : Fin 4 → ℕ) (e : ℕ)
    (hm : Monotone step)
    (hpos : ∀ ⦃i j⦄, i < j → step i = step j → pos i < pos j)
    (hcover : ∀ i, RimFootOn step pos e i ∨ RimFootOn step pos (e + 1) i)
    (h02 : ¬ (RimFootOn step pos e 0 ∧ RimFootOn step pos e 2))
    (h13 : ¬ (RimFootOn step pos (e + 1) 1 ∧ RimFootOn step pos (e + 1) 3)) :
    step 0 = e ∧ step 1 = e ∧ pos 0 < pos 1 ∧
      step 2 = e + 1 ∧ 0 < pos 2 ∧ RimFootOn step pos (e + 1) 3 ∧
        (step 3 = e + 1 → pos 2 < pos 3) := by
  have hlo (i : Fin 4) : e ≤ step i := by
    rcases hcover i with (h | ⟨h, _⟩) | (h | ⟨h, _⟩) <;> omega
  have down {i j : Fin 4} (hij : i ≤ j) (h : RimFootOn step pos e j) :
      RimFootOn step pos e i := by
    have hl := hlo i
    have hu := hm hij
    rcases h with h | ⟨h, hz⟩
    · exact Or.inl (by omega)
    · by_cases he : step i = e
      · exact Or.inl he
      · rcases eq_or_lt_of_le hij with rfl | hlt
        · exact Or.inr ⟨h, hz⟩
        · have hs : step i = step j := by omega
          have hp := hpos hlt hs
          omega
  have h0_2 : (0 : Fin 4) ≤ 2 := by decide
  have h2_3 : (2 : Fin 4) < 3 := by decide
  have hnot₂ : ¬ RimFootOn step pos e 2 := fun h => h02 ⟨down h0_2 h, h⟩
  have hnot₃ : ¬ RimFootOn step pos e 3 := fun h => hnot₂ (down h2_3.le h)
  have h₂ := (hcover 2).resolve_left hnot₂
  have h₃ := (hcover 3).resolve_left hnot₃
  have hnot₁ : ¬ RimFootOn step pos (e + 1) 1 := fun h => h13 ⟨h, h₃⟩
  have hstep₁ : step 1 = e := by
    rcases (hcover 1).resolve_right hnot₁ with h | ⟨h, _⟩
    · exact h
    · exact (hnot₁ (Or.inl h)).elim
  have h0_1 : (0 : Fin 4) < 1 := by decide
  have hstep₀ : step 0 = e := by
    have hl := hlo 0
    have hu := hm h0_1.le
    omega
  have hstep₂ : step 2 = e + 1 := by
    rcases h₂ with h | ⟨h, _⟩
    · exact h
    · have hu := hm h2_3.le
      rcases h₃ with hh | ⟨hh, hz⟩
      · omega
      · have hp := hpos h2_3 (h.trans hh.symm)
        omega
  have hpos₂ : 0 < pos 2 :=
    Nat.pos_of_ne_zero fun h => hnot₂ (Or.inr ⟨hstep₂, h⟩)
  exact ⟨hstep₀, hstep₁, hpos h0_1 (hstep₀.trans hstep₁.symm), hstep₂, hpos₂, h₃,
    fun he => hpos h2_3 (hstep₂.trans he.symm)⟩

end Paper2.ExtNT2016
