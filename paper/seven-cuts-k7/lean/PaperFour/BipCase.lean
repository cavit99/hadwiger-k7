import PaperFour.BipClassification

namespace PaperFour.BipCase
open C21 C21.Graph Finset
open scoped Classical
theorem bip_case_shores (G : Graph) (T : Finset (Fin G.n))
    (hT : T.card = 7)
    (hbound : ∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) → U.card ≤ 4)
    (hbip : ∃ R C : Finset (Fin G.n), Disjoint R C ∧ R ∪ C = T ∧
      (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) ∧
      (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y)) :
    ∃ R C : Finset (Fin G.n), R.card = 4 ∧ C.card = 3 ∧
      Disjoint R C ∧ R ∪ C = T ∧
      (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) ∧
      (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y) := by
  classical
  obtain ⟨R, C, hdisj, hunion, hR, hC⟩ := hbip
  have hRT : R ⊆ T := by
    rw [← hunion]
    intro x hx
    exact Finset.mem_union.mpr (Or.inl hx)
  have hCT : C ⊆ T := by
    rw [← hunion]
    intro x hx
    exact Finset.mem_union.mpr (Or.inr hx)
  have hRb : R.card ≤ 4 := hbound R hRT hR
  have hCb : C.card ≤ 4 := hbound C hCT hC
  have hsum : R.card + C.card = 7 := by
    calc
      R.card + C.card = (R ∪ C).card := (Finset.card_union_of_disjoint hdisj).symm
      _ = 7 := by rw [hunion, hT]
  by_cases hR4 : R.card = 4
  · exact ⟨R, C, hR4, by omega, hdisj, hunion, hR, hC⟩
  · have hCR : C ∪ R = T := by rw [Finset.union_comm C R, hunion]
    exact ⟨C, R, by omega, by omega, hdisj.symm, hCR, hC, hR⟩
theorem bip_case : ∀ (G : Graph) (T : Finset (Fin G.n)), T.card = 7 → (∀ U ⊆ T, (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) → U.card ≤ 4) → (∃ R C : Finset (Fin G.n), Disjoint R C ∧ R ∪ C = T ∧ (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) ∧ (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y)) → ∃ t : Fin 7 → Fin G.n, Function.Injective t ∧ (∀ x, x ∈ T ↔ ∃ i, t i = x) ∧ ∃ E ∈ ([([(0,4),(1,5),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(2,5),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))] ++ [([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7)),([(0,4),(1,4),(2,4),(3,4),(0,5),(1,5),(2,5),(3,5),(0,6),(1,6),(2,6),(3,6)] : List (Fin 7 × Fin 7))]), let f := fun x y : Fin 7 => (E.contains (x,y) || E.contains (y,x)) = true; ∀ i j : Fin 7, f i j ↔ G.graph.Adj (t i) (t j) := by
  intro G T hT hbound hbip
  rcases bip_case_shores G T hT hbound hbip with
    ⟨R, C, hR, hC, hdisj, hunion, hindR, hindC⟩
  subst T
  have hlarge : ∀ U ⊆ R ∪ C, 4 < U.card → ∃ x ∈ U, ∃ y ∈ U, G.graph.Adj x y := by
    intro U hU hcard
    by_contra! h
    have hle := hbound U hU h
    omega
  first
  | first
    | have classify := @PaperFour.BipClassification.bip_classification
    | have classify := @PaperFour.bip_classification
    | have classify := @PaperFour.BipClassification.classify_bipartite
    | have classify := @PaperFour.BipClassification.classification
    first
    | apply classify <;> solve_by_elim [And.intro, Disjoint.symm]
      done
    | first
      | have hc := classify G R C
      | have hc := classify G (R ∪ C) R C
      | have hc := classify G.graph R C
      repeat
        first
        | specialize hc (by assumption)
        | specialize hc (by solve_by_elim [And.intro, Disjoint.symm])
        | specialize hc (by simpa only [Finset.mem_union] using hbound)
        | specialize hc (by
            intro U hU hcard
            exact hlarge U hU (by omega))
        | specialize hc (by
            intro U hU hind
            apply hbound U hU
            intro x hx y hy hadj
            exact hind hx hy (fun heq => G.graph.loopless x (heq ▸ hadj)) hadj)
      first
      | exact hc
      | simpa only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and,
          iff_comm, eq_comm] using hc
      | rcases hc with ⟨t, ht, hmem, E, hE, hadj⟩
        refine ⟨t, ht, ?_, E, hE, ?_⟩
        · simpa only [Finset.mem_union, Finset.mem_image, Finset.mem_univ,
            true_and, iff_comm, eq_comm] using hmem
        · intro i j
          first
          | exact hadj i j
          | exact (hadj i j).symm
  | exact?

end PaperFour.BipCase

#print axioms PaperFour.BipCase.bip_case
