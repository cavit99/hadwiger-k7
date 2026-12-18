import C21.Reduction
import Paper2.ExtBridges.MaderFinite

/-! Paper 2 to C21, Lean 4.35. The conversion preserves each bag verbatim.
    In the consumer, use `C21.Graph.maderEdgeBound` at type `SevenColour.MaderEdgeBound`. -/

namespace C21

theorem within_of_induced_walk {V : Type} {G : SimpleGraph V} {S : Set V}
    {a b : S} (p : (G.induce S).Walk a b) : Within G (· ∈ S) a.val b.val := by
  induction p with
  | nil => exact .refl (Subtype.property _)
  | @cons x y z edge _ tail =>
    exact ((Within.refl x.property).step (show G.Adj x.val y.val from edge) y.property).trans tail

def Model.ofPaper2 {W V : Type} {H : SimpleGraph W} {G : SimpleGraph V}
    (M : Paper2.MinorModel H G) : Model H G where
  bag := M.bag
  inhabited i := by
    obtain ⟨x⟩ := (M.connected i).nonempty
    exact ⟨x.val, x.property⟩
  exclusive := by
    intro i j x hi hj
    exact of_not_not fun ne => Set.disjoint_left.mp (M.disjoint ne) hi hj
  connected := by
    intro i x y hx hy
    obtain ⟨p⟩ := (M.connected i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    exact within_of_induced_walk p
  contact := by
    intro i j edge
    obtain ⟨x, hx, y, hy, e⟩ := M.contact edge
    exact ⟨x, y, hx, hy, e⟩

end C21

/-- The type of SevenColour.MaderEdgeBound, without importing the consumer. -/
theorem C21.Graph.maderEdgeBound (G : C21.Graph) (hn : 7 ≤ G.n)
    (hf : ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph) :
    G.edges + 15 ≤ 5 * G.n := by
  classical
  have free : ¬ Paper2.HasK7Minor G.graph := fun ⟨M⟩ => hf ⟨C21.Model.ofPaper2 M⟩
  have he : G.edges = Paper2.edgeCount G.graph :=
    G.graph.edgeFinset_card.trans (Set.fintypeCard_eq_ncard _)
  have := Paper2.ExtBridges.mader1968a G.graph (by omega) free
  omega
