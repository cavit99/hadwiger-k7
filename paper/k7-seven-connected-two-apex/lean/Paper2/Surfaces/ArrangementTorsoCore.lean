module

public import Paper2.Surfaces.ArrangementConformalCore
public import Paper2.Surfaces.ArrangementTorsoDrawing

/-! The cleared literal core embeds in the positioned torso with its
original vertices and closed edge arcs. -/

public section

namespace Paper2.Surfaces.ApexSegregation.Placed

open SimpleGraph GraphMinor Surface Set

variable {V I : Type} [Finite V] {G : SimpleGraph V} {A : Set V}
  {S : ApexSegregation G A I} {ordinary : Set I} {s : SurfaceKind} [T2Space s.Space]
  {P : S.Placed ordinary s}

theorem TorsoCrossingDrawing.preserves_core (F : P.TorsoCrossingDrawing)
    {J : Type} {major : Set V} (hSeven : IsSevenConnected G)
    (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle P.drawing.drawing) (hOrder : 4 ≤ τ.order) (inner : J → Set s.Space)
    (hFit : ∀ a ∈ A \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ j, P.disc i ⊆ inner j)
    (Q : LiteralDrawing G s)
    (hV : ∀ x : Q.vertices, x.val ∈ P.vertices ∧ (Q.drawing.vertex x).val = P.point x.val)
    (hE : ∀ e : Q.graph.edgeSet, ∃ f : P.Edge, (P.drawing.edge f).val = (Q.drawing.edge e).val ∧
      Sym2.map Subtype.val e.val = s((P.graph.left f).val,(P.graph.right f).val))
    (hAway : ∀ j, Disjoint Q.drawing.drawing.U (inner j)) :
    ∃ f : Q.graph →g S.torso ordinary, (∀ x, (f x).val = x.val) ∧
      (∀ x, F.drawing.point (f x) = (Q.drawing.vertex x).val) ∧
      ∀ e : Q.graph.edgeSet, F.drawing.line (f.mapEdgeSet e) = closure (Q.drawing.edge e).val := by
  have hB (x : Q.vertices) : x.val ∈ ⋃ i, S.boundary i := by
    obtain ⟨i,_,hi⟩ := (P.vertex_mem x.val).mp (hV x).1
    exact mem_iUnion.mpr ⟨i,hi⟩
  have hT (x : Q.vertices) : x.val ∈ S.torsoVertices ordinary := Or.inl (hB x)
  let f : Q.graph →g S.torso ordinary := ⟨fun x => ⟨x.val,hT x⟩,
    fun {_ _} h => S.torso_adj_of_adj ordinary (Q.literal h)⟩
  refine ⟨f,fun _ => rfl,fun x => (F.boundary_position (f x) (hB x)).trans (hV x).2.symm,?_⟩
  intro e
  obtain ⟨g,hArc,hLabel⟩ := hE e
  have hEq : f.mapEdgeSet e = P.torsoOrdinaryEdge g := by
    apply Subtype.ext
    apply Sym2.map.injective Subtype.val_injective
    exact (Sym2.map_map e.val).trans hLabel
  rw [hEq,← hArc]
  refine TorsoCrossingDrawing.preserves_exterior_arc P F hSeven hMajor hMajorA τ hOrder inner
    hFit g (Sym2.mem_mk_left _ _) ?_
  intro j
  apply Set.disjoint_left.mp (hAway j)
  apply Q.drawing.drawing.closure_subset_U (Q.drawing.edge e).property
  rw [← hArc,P.point_drawn]
  exact (P.drawing.incident _ _).mpr (Or.inl rfl)

end Paper2.Surfaces.ApexSegregation.Placed
