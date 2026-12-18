import PaperFour.FiveCliqueBudgetAtCutFromPublishedAlternative

namespace PaperFour.CriticalSixFiveCliqueBudgetFromNiuZhangPlanarity
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_five_clique_budget_from_niu_zhang_planarity : ∀ (G : Graph) (T : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → (∀ X : Finset (Fin G.n), X.card = 3 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) → ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) → let K33 : SimpleGraph (Fin 6) := SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val); let planar := fun (X : Type) (K : SimpleGraph X) => ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) K ∧ ¬ C21.IsMinor K33 K; (∀ (H : Graph) (A B C : Finset (Fin H.n)), KConnected 7 H → (∀ Q ∈ [A,B,C], Q.card = 5 ∧ (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → H.graph.Adj u v)) → (A ∩ B).card ≤ 3 → (A ∩ C).card ≤ 3 → (B ∩ C).card ≤ 3 → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) H.graph ∨ ∃ a b : Fin H.n, a ≠ b ∧ planar (Fin H.n) (SimpleGraph.fromRel (fun x y => x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ H.graph.Adj x y))) → (∀ (X : Type) [Fintype X] (H : SimpleGraph X), planar X H → ∃ f : X → Fin 4, ∀ x y, H.Adj x y → f x ≠ f y) → ((univ : Finset (Finset (Fin G.n))).filter (fun Q => Q.card = 5 ∧ (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.graph.Adj u v))).card ≤ 4 := by
  intro G T hcrit hconn hT hcut htri
  dsimp only
  intro hNZ hFour
  refine PaperFour.FiveCliqueBudgetAtCutFromPublishedAlternative.five_clique_budget_at_cut_from_published_alternative
    G T _ hcrit hconn hT hcut ?_ htri ?_
  · intro Q hQ
    exact (Finset.mem_filter.mp hQ).2
  · intro A hA B hB C hC _ _ _ hAB hAC hBC
    have hcliques : ∀ Q ∈ [A, B, C],
        Q.card = 5 ∧ (∀ u ∈ Q, ∀ v ∈ Q, u ≠ v → G.graph.Adj u v) := by
      intro Q hQ
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hQ
      rcases hQ with hQA | hQB | hQC
      · rw [hQA]
        exact (Finset.mem_filter.mp hA).2
      · rw [hQB]
        exact (Finset.mem_filter.mp hB).2
      · rw [hQC]
        exact (Finset.mem_filter.mp hC).2
    rcases hNZ G A B C hconn hcliques hAB hAC hBC with hm | ⟨a, b, hab, hp⟩
    · exact Or.inl hm
    · obtain ⟨f, hf⟩ := hFour (Fin G.n) (SimpleGraph.fromRel
        (fun x y => x ≠ a ∧ x ≠ b ∧ y ≠ a ∧ y ≠ b ∧ G.graph.Adj x y)) hp
      refine Or.inr ⟨a, b, hab, f, ?_⟩
      intro x y hxa hxb hya hyb hxy
      have hne : x ≠ y := by
        intro he
        subst y
        simpa using hxy
      apply hf x y
      first
      | exact ⟨hne, Or.inl ⟨hxa, hxb, hya, hyb, hxy⟩⟩
      | simp [SimpleGraph.fromRel, hne, Ne.symm hne, hxa, hxb, hya, hyb, hxy]

end PaperFour.CriticalSixFiveCliqueBudgetFromNiuZhangPlanarity

#print axioms PaperFour.CriticalSixFiveCliqueBudgetFromNiuZhangPlanarity.critical_six_five_clique_budget_from_niu_zhang_planarity
