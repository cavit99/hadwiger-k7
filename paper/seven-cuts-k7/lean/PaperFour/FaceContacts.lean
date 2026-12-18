import PaperFour

namespace PaperFour.FaceContacts
open C21 C21.Graph Finset
open scoped Classical
theorem face_contacts : ∀ (G : Graph) (t : Fin 3 → Fin G.n) (C Z : Finset (Fin G.n)) (U : Fin 3 → Finset (Fin G.n)), (∀ i j, i ≠ j → G.graph.Adj (t i) (t j)) → ((∀ i, U i ⊆ C ∧ (U i).Nonempty ∧ (∀ u ∈ (U i), ∀ v ∈ (U i), Within G.graph (fun z => z ∈ (U i)) u v) ∧ (∃ u ∈ U i, ∀ j, G.graph.Adj (t j) u)) ∧ (∀ i j, i ≠ j → Disjoint (U i) (U j) ∧ (∃ a ∈ (U i), ∃ b ∈ (U j), G.graph.Adj a b))) → (Disjoint C Z ∧ Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ j, t j ∉ C ∧ t j ∉ Z) ∧ (∀ x ∈ C, ∃ z ∈ Z, G.graph.Adj x z)) → (∀ i, ∃ z ∈ Z, G.graph.Adj (t i) z) → let B := fun i : Fin 4 => if hi : i.val < 3 then U ⟨i.val,hi⟩ else Z; (∀ i j, i ≠ j → (∃ a ∈ (B i), ∃ b ∈ (B j), G.graph.Adj a b)) ∧ (∀ i j, ∃ x ∈ B j, G.graph.Adj (t i) x) := by
  intro G t C Z U _hTriangle hU hZ htZ
  rcases hU with ⟨hArc, hPair⟩
  have hArcZ (k : Fin 3) : ∃ a ∈ U k, ∃ z ∈ Z, G.graph.Adj a z := by
    obtain ⟨a, ha⟩ := (hArc k).2.1
    exact ⟨a, ha, hZ.2.2.2.2 a ((hArc k).1 ha)⟩
  let B := fun i : Fin 4 => if hi : i.val < 3 then U ⟨i.val, hi⟩ else Z
  change (∀ i j, i ≠ j → (∃ a ∈ B i, ∃ b ∈ B j, G.graph.Adj a b)) ∧
    (∀ i j, ∃ x ∈ B j, G.graph.Adj (t i) x)
  have hsmall (i : Fin 4) (hi : i.val < 3) : B i = U ⟨i.val, hi⟩ := by
    simp [B, hi]
  have hlarge (i : Fin 4) (hi : ¬ i.val < 3) : B i = Z := by
    simp [B, hi]
  constructor
  · intro i j hij
    by_cases hi : i.val < 3
    · rw [hsmall i hi]
      by_cases hj : j.val < 3
      · rw [hsmall j hj]
        have hij' : (⟨i.val, hi⟩ : Fin 3) ≠ ⟨j.val, hj⟩ := by
          intro he
          have hval : i.val = j.val := congrArg (fun k : Fin 3 => k.val) he
          exact hij (Fin.ext hval)
        exact (hPair _ _ hij').2
      · rw [hlarge j hj]
        exact hArcZ ⟨i.val, hi⟩
    · rw [hlarge i hi]
      by_cases hj : j.val < 3
      · rw [hsmall j hj]
        obtain ⟨a, ha, z, hz, haz⟩ := hArcZ ⟨j.val, hj⟩
        exact ⟨z, hz, a, ha, haz.symm⟩
      · exfalso
        apply hij
        apply Fin.ext
        have h_i := i.isLt
        have h_j := j.isLt
        omega
  · intro i j
    by_cases hj : j.val < 3
    · rw [hsmall j hj]
      obtain ⟨x, hx, htx⟩ := (hArc ⟨j.val, hj⟩).2.2.2
      exact ⟨x, hx, htx i⟩
    · rw [hlarge j hj]
      exact htZ i

end PaperFour.FaceContacts

#print axioms PaperFour.FaceContacts.face_contacts
