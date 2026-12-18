import PaperFour

namespace PaperFour.TriangleBags
open C21 C21.Graph Finset
open scoped Classical
theorem triangle_bags : ∀ (G : Graph) (t : Fin 3 → Fin G.n) (B : Fin 4 → Finset (Fin G.n)), (∀ i j, i ≠ j → G.graph.Adj (t i) (t j)) → ((∀ i, (B i).Nonempty) ∧ (∀ i, (∀ u ∈ (B i), ∀ v ∈ (B i), Within G.graph (fun z => z ∈ (B i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (B i) (B j))) → (∀ i j, t i ∉ B j) → let M := fun i : Fin 7 => if h : i.val < 3 then ({t ⟨i.val,h⟩} : Finset (Fin G.n)) else B ⟨i.val - 3, by omega⟩; (∀ i, (M i).Nonempty) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) := by
  intro G t B ht hB hav
  rcases hB with ⟨hne, hconn, hdisj⟩
  have hinj : Function.Injective t := by
    intro i j he
    by_contra hij
    exact (G.graph.ne_of_adj (ht i j hij)) he
  let M := fun i : Fin 7 =>
    if h : i.val < 3 then ({t ⟨i.val, h⟩} : Finset (Fin G.n))
    else B ⟨i.val - 3, by omega⟩
  change (∀ i, (M i).Nonempty) ∧
    (∀ i, ∀ u ∈ M i, ∀ v ∈ M i,
      Within G.graph (fun z => z ∈ M i) u v) ∧
    (∀ i j, i ≠ j → Disjoint (M i) (M j))
  have hsmall (i : Fin 7) (hi : i.val < 3) : M i = {t ⟨i.val, hi⟩} := by
    simp only [M, dif_pos hi]
  have hlarge (i : Fin 7) (hi : ¬ i.val < 3) :
      M i = B ⟨i.val - 3, by omega⟩ := by
    simp only [M, dif_neg hi]
  refine ⟨?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < 3
    · rw [hsmall i hi]
      exact ⟨t ⟨i.val, hi⟩, by simp⟩
    · rw [hlarge i hi]
      exact hne _
  · intro i u hu v hv
    by_cases hi : i.val < 3
    · rw [hsmall i hi] at hu hv ⊢
      have huv : u = v :=
        (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm
      subst v
      exact Within.refl hu
    · rw [hlarge i hi] at hu hv ⊢
      exact hconn ⟨i.val - 3, by omega⟩ u hu v hv
  · intro i j hij
    by_cases hi : i.val < 3
    · by_cases hj : j.val < 3
      · rw [hsmall i hi, hsmall j hj]
        apply Finset.disjoint_left.mpr
        intro v hvi hvj
        have he : t ⟨i.val, hi⟩ = t ⟨j.val, hj⟩ :=
          (Finset.mem_singleton.mp hvi).symm.trans (Finset.mem_singleton.mp hvj)
        have hval : i.val = j.val := congrArg (fun a : Fin 3 => a.val) (hinj he)
        exact hij (Fin.ext hval)
      · rw [hsmall i hi, hlarge j hj]
        apply Finset.disjoint_left.mpr
        intro v hvi hvj
        have he := Finset.mem_singleton.mp hvi
        rw [he] at hvj
        exact hav _ _ hvj
    · by_cases hj : j.val < 3
      · rw [hlarge i hi, hsmall j hj]
        apply Finset.disjoint_left.mpr
        intro v hvi hvj
        have he := Finset.mem_singleton.mp hvj
        rw [he] at hvi
        exact hav _ _ hvi
      · rw [hlarge i hi, hlarge j hj]
        apply hdisj
        intro he
        have hv := congrArg Fin.val he
        change i.val - 3 = j.val - 3 at hv
        apply hij
        apply Fin.ext
        omega

end PaperFour.TriangleBags

#print axioms PaperFour.TriangleBags.triangle_bags
