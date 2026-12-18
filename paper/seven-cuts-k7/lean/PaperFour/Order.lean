import PaperFour.Drop
import PaperFour.Lift

namespace PaperFour.Order
open C21 C21.Graph Finset

theorem noncomplete_order : ∀ (G : Graph), SevenColour.CriticalAt 6 G →
    (∃ u v, u ≠ v ∧ ¬ G.graph.Adj u v) →
    KConnected 7 G ∧ 9 ≤ G.n := by
  classical
  rintro G crit ⟨u,v,ne,missing⟩
  have nc : IsEmpty (G.graph ≃g Paper2.clique 7) := by
    refine ⟨fun e => missing (e.map_adj_iff.mp ?_)⟩
    exact e.injective.ne ne
  have c := (critical_iff_paper2 G).mp crit
  have conn := C21.Graph.ofPaper2Connected 7 G
    (Paper2.Mader1968b G.graph (Paper2.colourable_seven_of_minorMinimal c) c nc)
  refine ⟨conn, ?_⟩
  have hu : u ∉ G.neighbours u := fun h => ((G.mem_neighbours u u).mp h).ne rfl
  have hv : v ∉ insert u (G.neighbours u) := by
    simp [mem_neighbours, ne.symm, missing]
  have h := card_le_univ (insert v (insert u (G.neighbours u)))
  rw [card_insert_of_notMem hv, card_insert_of_notMem hu, card_neighbours, Fintype.card_fin] at h
  have := degree_of_connected conn u
  omega

theorem contraction_iff {G : Graph} (crit : SevenColour.CriticalAt 6 G)
    (noncomplete : ∃ u v, u ≠ v ∧ ¬ G.graph.Adj u v)
    (main : SevenCutConclusion G) {x y : Fin G.n} (e : G.graph.Adj x y) :
    KConnected 7 (edgeContraction e) ↔
      ¬ ∃ v, G.graph.Adj v x ∧ G.graph.Adj v y ∧ G.deg v = 7 := by
  obtain ⟨conn, order⟩ := noncomplete_order G crit noncomplete
  constructor
  · rintro h ⟨v,hx,hy,hd⟩
    exact Drop.common_obstruction G x y e h v hx hy hd
  · exact fun h => Lift.contraction_connected G x y e order conn main
      (fun v hx hy hd => h ⟨v,hx,hy,hd⟩)

#print axioms contraction_iff
end PaperFour.Order
