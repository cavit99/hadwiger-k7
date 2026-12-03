module

public import Paper2.ExtLinkages.CylinderCertificates
public import Paper2.HandoffLifting
public import GraphMinor.GM01.SubdivisionMinor
import GraphMinor.GM01.SimplificationConnected

/-! From the three-ring configurations of KNTW Figures 8–11, via
GraphMinor's subdivision contraction, to explicit Paper 2 minor models. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor SimpleGraph GraphMinor.GM09

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

private theorem simple_adj_of_link {e : Sym2 V} {x y : V}
    (h : (Graph.ofSimpleGraph G).IsLink e x y) : G.Adj x y := by
  rw [Graph.ofSimpleGraph_isLink] at h
  obtain ⟨rfl, he⟩ := h
  exact he

/-- Read a connected labelled subgraph as a connected induced set in the
ambient simple graph. -/
theorem connected_induced_of_graphConnected {K : Graph V (Sym2 V)}
    (hK : K ≤ Graph.ofSimpleGraph G) (h : GraphConnected K) :
    (G.induce V(K)).Connected := by
  let f : K.toSimpleGraph →g G.induce V(K) := {
    toFun := id
    map_rel' := by
      intro x y hxy
      obtain ⟨_, e, he⟩ := hxy
      exact simple_adj_of_link (G := G) (hK.isLink_mono he) }
  exact (GM01.toSimpleGraph_connected h).map f (fun x => ⟨x, rfl⟩)

/-- Use the same vertex bags when interpreting a labelled GraphMinor model
as a minor model of simple graphs in Paper 2. -/
def MinorModel.of_labelled {η : W → Set V} {ε : Sym2 W → Sym2 V}
    (M : IsMinorModel (Graph.ofSimpleGraph H) (Graph.ofSimpleGraph G) η ε) :
    MinorModel H G where
  bag := η
  connected i := by
    obtain ⟨K, hK, hV, hconn⟩ := M.connected i (mem_univ _)
    rw [← hV]
    exact connected_induced_of_graphConnected (hK.trans deleteEdges_le) hconn
  disjoint := fun _ _ h => M.vertex_disjoint _ (mem_univ _) _ (mem_univ _) h
  contact := by
    intro i j h
    have hlink : (Graph.ofSimpleGraph H).IsLink s(i, j) i j := by
      rw [Graph.ofSimpleGraph_isLink]
      exact ⟨rfl, h⟩
    obtain ⟨x, hx, hi⟩ := (M.inc_iff i (mem_univ _) _ hlink.edge_mem).mp hlink.inc_left
    obtain ⟨y, hy, hj⟩ := (M.inc_iff j (mem_univ _) _ hlink.edge_mem).mp hlink.inc_right
    have hne : x ≠ y := fun he =>
      Set.disjoint_left.mp (M.vertex_disjoint i (mem_univ _) j (mem_univ _) h.ne) hx (he.symm ▸ hy)
    have hxy := hi.isLink_other
    have hyOther := hj.eq_of_isLink_of_ne_left hxy hne.symm
    rw [← hyOther] at hxy
    exact ⟨x, hx, y, hy, simple_adj_of_link hxy⟩

/-- Edge paths on disjoint interiors carry every minor of their unsubdivided
template. In particular this lifts each of the four KNTW figure certificates. -/
theorem minor_of_subdivision {U : Type} {F : SimpleGraph U} [Finite W] [Nonempty (Sym2 V)]
    (hminor : IsMinor F H) (centre : W → V) (hinj : Function.Injective centre)
    (path : H.edgeSet → Graph V (Sym2 V))
    (hpath : ∀ e : H.edgeSet, ∃ a b, e.val = s(a, b) ∧
      IsGraphPathWithEnds (Graph.ofSimpleGraph G) (path e) (centre a) (centre b) ∧
      V(path e) ∩ range centre = {centre a, centre b})
    (hdisjoint : ∀ e f : H.edgeSet, e ≠ f →
      V(path e) ∩ V(path f) ⊆ range centre ∧ Disjoint E(path e) E(path f)) :
    IsMinor F G := by
  obtain ⟨η, ε, M, _⟩ := GM01.exists_minorModel_of_finite_subdivision centre hinj
    (fun _ => mem_univ _) path hpath hdisjoint
  exact hminor.trans ⟨MinorModel.of_labelled M⟩

end Paper2.ExtLinkages
