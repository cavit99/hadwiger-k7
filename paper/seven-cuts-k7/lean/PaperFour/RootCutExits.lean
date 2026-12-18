import PaperFour.InteriorExits

namespace PaperFour.RootCutExits
open C21 C21.Graph Finset
open scoped Classical
theorem root_cut_exits : ∀ (G : Graph) (E W : Finset (Fin G.n)), let D := G.boundary E \ W; ∀ P Q : Finset (Fin G.n), P ∪ Q = E ∪ D → D ⊆ P → (∀ u ∈ Q \ P, ∀ v ∈ P \ Q, ¬ G.graph.Adj u v) → Q \ P ⊆ E ∧ G.boundary (Q \ P) \ W ⊆ P ∩ Q := by
  intro G E W
  dsimp only
  intro P Q hPQ hDP hAdj
  have hside : Q \ P ⊆ E := by
    intro x hx
    obtain ⟨hxQ, hxP⟩ := Finset.mem_sdiff.mp hx
    have hxU : x ∈ P ∪ Q := Finset.mem_union.mpr (Or.inr hxQ)
    rw [hPQ] at hxU
    exact (Finset.mem_union.mp hxU).resolve_right (fun hxD => hxP (hDP hxD))
  refine ⟨hside, ?_⟩
  intro x hx
  have hxU : x ∈ P ∪ Q := by
    rw [hPQ]
    exact PaperFour.InteriorExits.interior_exits G E W (Q \ P) hside hx
  have hb := (Finset.mem_sdiff.mp hx).1
  have hboundary : x ∉ Q \ P ∧ ∃ u ∈ Q \ P, G.graph.Adj u x := by
    first
    | rw [C21.Graph.mem_boundary] at hb
      grind [SimpleGraph.Adj.symm]
    | rw [C21.Graph.mem_boundary_iff] at hb
      grind [SimpleGraph.Adj.symm]
    | have h : x ∈ G.boundary (Q \ P) ↔
          x ∉ Q \ P ∧ ∃ u ∈ Q \ P, G.graph.Adj u x := by exact?
      exact h.mp hb
    | have h : x ∈ G.boundary (Q \ P) ↔
          x ∉ Q \ P ∧ ∃ u ∈ Q \ P, G.graph.Adj x u := by exact?
      obtain ⟨hout, u, hu, he⟩ := h.mp hb
      exact ⟨hout, u, hu, he.symm⟩
    | simp [C21.Graph.boundary, C21.Graph.neighbours, Finset.mem_biUnion] at hb ⊢
      grind [SimpleGraph.Adj.symm]
  obtain ⟨hxout, u, hu, he⟩ := hboundary
  have hxP : x ∈ P := by
    by_contra hnP
    have hxQ := (Finset.mem_union.mp hxU).resolve_left hnP
    exact hxout (Finset.mem_sdiff.mpr ⟨hxQ, hnP⟩)
  have hxQ : x ∈ Q := by
    by_contra hnQ
    exact hAdj u hu x (Finset.mem_sdiff.mpr ⟨hxP, hnQ⟩) he
  exact Finset.mem_inter.mpr ⟨hxP, hxQ⟩

end PaperFour.RootCutExits

#print axioms PaperFour.RootCutExits.root_cut_exits
