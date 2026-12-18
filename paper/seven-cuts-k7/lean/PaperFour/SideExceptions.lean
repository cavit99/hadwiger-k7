import PaperFour.SideDischarge

namespace PaperFour.SideExceptions
open C21 C21.Graph Finset
open scoped Classical
theorem side_exceptions : ∀ (G : Graph) (I L C W F Z : Finset (Fin G.n)) (p : Fin G.n → ℕ) (k : ℕ), W.card = 4 → F ⊆ W → F.card = 2 → (∀ v ∈ I, ∀ x ∈ F, ¬ G.graph.Adj v x) → (∀ v ∈ I ∪ L, 7 ≤ G.deg v) → (∀ v ∈ I ∪ L, G.deg v ≤ p v + (W ∩ G.neighbours v).card) → 6 ≤ k → 6 + (∑ x ∈ I, p x) + (∑ x ∈ L, p x) + k ≤ 6*I.card + 4*L.card + 8 → Z ⊆ I.filter (fun x => p x = 5) → (∀ z ∈ Z, 5 ≤ ((I ∪ L ∪ C) ∩ G.neighbours z).card) → (∑ t ∈ C, (Z ∩ G.neighbours t).card) ≤ k → (∀ z ∈ Z, ∀ v ∈ I ∪ L, G.graph.Adj z v → 8 ≤ G.deg v ∧ (W \ F ⊆ G.neighbours v → 9 ≤ G.deg v)) → (∀ v, ∀ S ⊆ G.neighbours v, G.graph.IsIndepSet (↑S : Set (Fin G.n)) → S.card + 5 ≤ G.deg v) → Disjoint I L → let J := ((I.filter (fun x => p x = 5)) \ Z) ∪ (L.filter (fun x => p x = 3)); 3 ≤ J.card ∧ J ⊆ I ∪ L := by
  intro G I L C W F Z p k hW hFW hF hAnti hDeg hUpper hk hBudget
    hZ hSend hReceive hAdj hIndep hDisj
  have hI : (I.filter (fun x => p x = 5)) \ Z ⊆ I := by
    intro x hx
    exact (Finset.mem_filter.mp (Finset.mem_sdiff.mp hx).1).1
  have hL : L.filter (fun x => p x = 3) ⊆ L := by
    intro x hx
    exact (Finset.mem_filter.mp hx).1
  have hParts : Disjoint ((I.filter (fun x => p x = 5)) \ Z)
      (L.filter (fun x => p x = 3)) := by
    apply Finset.disjoint_left.mpr
    intro x hxI hxL
    exact Finset.disjoint_left.mp hDisj (hI hxI) (hL hxL)
  dsimp only
  constructor
  · rw [Finset.card_union_of_disjoint hParts]
    exact PaperFour.SideDischarge.side_discharge G I L C W F Z p k
      hW hFW hF hAnti hDeg hUpper hk hBudget hZ hSend hReceive hAdj hIndep
  · intro x hx
    rcases Finset.mem_union.mp hx with hxI | hxL
    · exact Finset.mem_union.mpr (Or.inl (hI hxI))
    · exact Finset.mem_union.mpr (Or.inr (hL hxL))

end PaperFour.SideExceptions

#print axioms PaperFour.SideExceptions.side_exceptions
