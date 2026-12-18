import PaperFour.SortLabels

namespace PaperFour.ColumnSort
open C21 C21.Graph Finset
open scoped Classical
theorem column_sort : ∀ (A B C : Finset (Fin 4)), ∃ p : Fin 4 ≃ Fin 4, let X := A.image p; let Y := B.image p; let Z := C.image p; (∀ i j : Fin 4, i < j → j ∈ X → i ∈ X) ∧ (∀ i j : Fin 4, i < j → (i ∈ X ↔ j ∈ X) → j ∈ Y → i ∈ Y) ∧ (∀ i j : Fin 4, i < j → (i ∈ X ↔ j ∈ X) → (i ∈ Y ↔ j ∈ Y) → j ∈ Z → i ∈ Z) := by
  intro A B C
  let key := fun i : Fin 4 =>
    (if i ∈ A then 0 else 4 : ℕ) +
    (if i ∈ B then 0 else 2) +
    (if i ∈ C then 0 else 1)
  obtain ⟨p, hp⟩ := PaperFour.SortLabels.sort_labels 4 key
  have hkey (i j : Fin 4) (hij : i < j) : key (p.symm i) ≤ key (p.symm j) :=
    hp (p.symm i) (p.symm j) (by simpa only [Equiv.apply_symm_apply] using hij)
  have hmem (D : Finset (Fin 4)) (i : Fin 4) :
      i ∈ D.image p ↔ p.symm i ∈ D := by
    constructor
    · intro hi
      obtain ⟨x, hx, hxi⟩ := Finset.mem_image.mp hi
      have he : x = p.symm i := by
        simpa only [Equiv.symm_apply_apply] using congrArg p.symm hxi
      rw [← he]
      exact hx
    · intro hi
      exact Finset.mem_image.mpr ⟨p.symm i, hi, p.apply_symm_apply i⟩
  have bit_le (D : Finset (Fin 4)) (w : ℕ) (i : Fin 4) :
      (if i ∈ D then 0 else w) ≤ w := by
    by_cases hi : i ∈ D <;> simp [hi]
  have bit_eq (D : Finset (Fin 4)) (w : ℕ) (i j : Fin 4) (h : i ∈ D ↔ j ∈ D) :
      (if i ∈ D then 0 else w) = (if j ∈ D then 0 else w) := by
    by_cases hi : i ∈ D
    · simp [hi, h.mp hi]
    · have hj : j ∉ D := fun hj => hi (h.mpr hj)
      simp [hi, hj]
  refine ⟨p, ?_, ?_, ?_⟩
  · intro i j hij hj
    simp only [hmem] at hj ⊢
    by_contra hi
    have hk := hkey i j hij
    have hb := bit_le B 2 (p.symm j)
    have hc := bit_le C 1 (p.symm j)
    simp only [key, if_neg hi, if_pos hj] at hk
    omega
  · intro i j hij ha hj
    simp only [hmem] at ha hj ⊢
    by_contra hi
    have hk := hkey i j hij
    have ea := bit_eq A 4 (p.symm i) (p.symm j) ha
    have hc := bit_le C 1 (p.symm j)
    simp only [key, if_neg hi, if_pos hj, ← ea] at hk
    omega
  · intro i j hij ha hb hj
    simp only [hmem] at ha hb hj ⊢
    by_contra hi
    have hk := hkey i j hij
    have ea := bit_eq A 4 (p.symm i) (p.symm j) ha
    have eb := bit_eq B 2 (p.symm i) (p.symm j) hb
    simp only [key, if_neg hi, if_pos hj, ← ea, ← eb] at hk
    omega

end PaperFour.ColumnSort

#print axioms PaperFour.ColumnSort.column_sort
