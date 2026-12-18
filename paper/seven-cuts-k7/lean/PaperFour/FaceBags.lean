import PaperFour

namespace PaperFour.FaceBags
open C21 C21.Graph Finset
open scoped Classical
theorem face_bags : ∀ (G : Graph) (t : Fin 3 → Fin G.n) (C Z : Finset (Fin G.n)) (U : Fin 3 → Finset (Fin G.n)), (∀ i j, i ≠ j → G.graph.Adj (t i) (t j)) → ((∀ i, U i ⊆ C ∧ (U i).Nonempty ∧ (∀ u ∈ (U i), ∀ v ∈ (U i), Within G.graph (fun z => z ∈ (U i)) u v) ∧ (∃ u ∈ U i, ∀ j, G.graph.Adj (t j) u)) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j) ∧ (∃ a ∈ (U i), ∃ b ∈ (U j), G.graph.Adj a b))) → (Disjoint C Z ∧ Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ j, t j ∉ C ∧ t j ∉ Z) ∧ (∀ x ∈ C, ∃ z ∈ Z, G.graph.Adj x z)) → let B := fun i : Fin 4 => if hi : i.val < 3 then U ⟨i.val,hi⟩ else Z; (∀ i, (B i).Nonempty) ∧ (∀ i, (∀ u ∈ (B i), ∀ v ∈ (B i), Within G.graph (fun z => z ∈ (B i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (∀ i j, t i ∉ B j) := by
  intro G t C Z U _ht hU hZ
  rcases hU with ⟨hUi, hUij⟩
  rcases hZ with ⟨hCZ, hZn, hZc, htCZ, _⟩
  let B : Fin 4 → Finset (Fin G.n) :=
    fun i => if hi : i.val < 3 then U ⟨i.val, hi⟩ else Z
  change (∀ i, (B i).Nonempty) ∧
    (∀ i, ∀ u ∈ B i, ∀ v ∈ B i, Within G.graph (fun z => z ∈ B i) u v) ∧
    (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧ (∀ i j, t i ∉ B j)
  have hpos (i : Fin 4) (hi : i.val < 3) : B i = U ⟨i.val, hi⟩ := by
    simp only [B, dif_pos hi]
  have hneg (i : Fin 4) (hi : ¬ i.val < 3) : B i = Z := by
    simp only [B, dif_neg hi]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < 3
    · rw [hpos i hi]
      exact (hUi ⟨i.val, hi⟩).2.1
    · rw [hneg i hi]
      exact hZn
  · intro i
    by_cases hi : i.val < 3
    · rw [hpos i hi]
      exact (hUi ⟨i.val, hi⟩).2.2.1
    · rw [hneg i hi]
      exact hZc
  · intro i j hij
    by_cases hi : i.val < 3 <;> by_cases hj : j.val < 3
    · rw [hpos i hi, hpos j hj]
      have hne : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := by
        intro h
        have hv := congrArg (fun k : Fin 3 => k.val) h
        exact hij (Fin.ext hv)
      exact (hUij _ _ hne).1
    · rw [hpos i hi, hneg j hj]
      apply Finset.disjoint_left.mpr
      intro x hx hz
      exact Finset.disjoint_left.mp hCZ ((hUi ⟨i.val, hi⟩).1 hx) hz
    · rw [hneg i hi, hpos j hj]
      apply Finset.disjoint_left.mpr
      intro x hz hx
      exact Finset.disjoint_left.mp hCZ ((hUi ⟨j.val, hj⟩).1 hx) hz
    · have hil : i.val < 4 := i.isLt
      have hjl : j.val < 4 := j.isLt
      exact (hij (Fin.ext (by omega))).elim
  · intro i j
    by_cases hj : j.val < 3
    · rw [hpos j hj]
      intro h
      exact (htCZ i).1 ((hUi ⟨j.val, hj⟩).1 h)
    · rw [hneg j hj]
      exact (htCZ i).2

end PaperFour.FaceBags

#print axioms PaperFour.FaceBags.face_bags
