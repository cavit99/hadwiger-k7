module

public import Paper2.HighTangle.CleanDiscWallSystem
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM11.RadialCorners
import GraphMinor.Surface.TriPath

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor Surface Set SimpleGraph

variable {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

/-- The core drawing is a literal subdrawing of the induced sphere graph. -/
theorem SphericalCut.core_isSubdrawing (cut : SphericalCut T A₀ a₁ u₁ b₁ h) :
    cut.coreDrawing.drawing.IsSubdrawing cut.drawing.drawing := by
  constructor
  · intro x hx
    obtain ⟨v, hv⟩ := cut.coreDrawing.vertex.surjective ⟨x, hx⟩
    have he : (cut.drawing.vertex ⟨v.val, cut.core_subset v.property⟩).val = x :=
      (cut.same_vertex v).trans (congrArg Subtype.val hv)
    rw [← he]
    exact (cut.drawing.vertex ⟨v.val, cut.core_subset v.property⟩).property
  · intro e he
    obtain ⟨⟨z, hz⟩, hz'⟩ := cut.coreDrawing.edge.surjective ⟨e, he⟩
    induction z using Sym2.inductionOn with
    | _ x y =>
      have hadj : cut.coreGraph.Adj x y := hz
      let e' := cut.drawing.edge ⟨s(⟨x.val, cut.core_subset x.property⟩,
        ⟨y.val, cut.core_subset y.property⟩), cut.core_literal hadj⟩
      have heq : e'.val = e := (cut.same_edge x y hadj).trans (congrArg Subtype.val hz')
      rw [← heq]
      exact e'.property

/-- A closed region bounded by a literal subdrawing has no edge from a
strict interior vertex to a vertex outside the closed region. -/
theorem SurfaceGraphDrawing.no_adj_across_frontier {X V : Type} [TopologicalSpace X] [T2Space X]
    {G : SimpleGraph V} (D : SurfaceGraphDrawing X G) {J : Drawing X}
    (hJ : J.IsSubdrawing D.drawing) {Δ : Set X} (hΔ : IsClosed Δ) (hfront : frontier Δ = J.U)
    {x y : V} (hx : D.vertexPoint x ∈ interior Δ) (hy : D.vertexPoint y ∉ Δ) : ¬ G.Adj x y := by
  intro hxy
  let e := D.edge ⟨s(x, y), hxy⟩
  have hlink := (D.isLink hxy).2.2.2
  have hp : D.vertexPoint x ∈ closure e.val :=
    (show D.vertexPoint x ∈ closure e.val ∩ D.drawing.V from hlink.symm ▸ mem_insert _ _).1
  have hq : D.vertexPoint y ∈ closure e.val :=
    (show D.vertexPoint y ∈ closure e.val ∩ D.drawing.V from hlink.symm ▸ mem_insert_of_mem _ rfl).1
  have hxF : D.vertexPoint x ∉ frontier Δ := fun hz => hz.2 hx
  have hyF : D.vertexPoint y ∉ frontier Δ := fun hz => hy (hΔ.frontier_subset hz)
  have heNot : e.val ∉ J.E := fun he => hxF (hfront.symm ▸ J.closure_subset_U he hp)
  have hsep : Disjoint (closure e.val) (frontier Δ) := by
    refine Set.disjoint_left.2 ?_
    intro z hzE hzF
    have hzJ : z ∈ J.U := hfront ▸ hzF
    rw [J.U_eq] at hzJ
    have hzV : z ∈ D.drawing.V := by
      rcases hzJ with hz | hz
      · exact hJ.1 hz
      · obtain ⟨f, hf, hzf⟩ := mem_iUnion₂.1 hz
        exact GM11.closure_inter_subset_V e.property (hJ.2 hf) (fun h => heNot (h.symm ▸ hf)) ⟨hzE, hzf⟩
    rcases (show z ∈ ({D.vertexPoint x, D.vertexPoint y} : Set X) from hlink ▸ ⟨hzE, hzV⟩) with h | h
    · exact hxF (h ▸ hzF)
    · exact hyF (h ▸ hzF)
  have hline := GM11.isLine_closure e.property (D.vertexPoint_injective.ne hxy.ne) hlink
  rcases GM11.subset_or_disjoint_of_frontier hΔ hline.isPreconnected_self hsep with h | h
  · exact hy (h hq)
  · exact Set.disjoint_left.1 h hp (interior_subset hx)

attribute [local instance] wallVertexOrder

/-- One of more closed guards than specified deletion vertices avoids the
vertices completely, and no strict interior vertex of that guard sees any
of them in the induced sphere graph. -/
theorem SphericalCut.CleanWallSystem.guard_avoiding {cut : SphericalCut T A₀ a₁ u₁ b₁ h}
    {b rings guards width : ℕ} {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
    (W : cut.CleanWallSystem C rings guards width) (H : Finset cut.vertices) (hH : H.card < guards) :
    ∃ j : Fin guards, (∀ y ∈ H, cut.drawing.vertexPoint y ∉ (W.guardDisc j).disc) ∧
      ∀ x : cut.vertices, cut.drawing.vertexPoint x ∈ interior (W.guardDisc j).disc →
        ∀ y ∈ H, ¬ G.Adj x.val y.val := by
  classical
  have hChoose : ∃ j : Fin guards, ∀ y ∈ H, cut.drawing.vertexPoint y ∉ (W.guardDisc j).disc := by
    by_contra! h
    choose y hy hdisc using h
    let f (j : Fin guards) : H := ⟨y j, hy j⟩
    have hf : Function.Injective f := by
      intro i j he
      by_contra hn
      have he' : y i = y j := congrArg Subtype.val he
      exact Set.disjoint_left.1 (W.guardsDisjoint hn) (hdisc i) (he'.symm ▸ hdisc j)
    exact hH.not_ge (by simpa using Nat.card_le_card_of_injective f hf)
  obtain ⟨j, hj⟩ := hChoose
  refine ⟨j, hj, fun x hx y hy => ?_⟩
  let D := cut.coreDrawing.restrictDrawing C.subdrawing
  let J := W.subdivision.drawnWalk D (W.guardDisc j).circuit
  have hJ₀ : J.IsSubdrawing C.drawing := by
    change (GM11.walkDrawing D.drawing (D.walk (W.subdivision.liftWalk (W.guardDisc j).circuit))).IsSubdrawing
      D.drawing
    exact GM11.walkDrawing_isSubdrawing _ _
  have hJ := hJ₀.trans (C.subdrawing.trans cut.core_isSubdrawing)
  exact cut.drawing.no_adj_across_frontier hJ (W.guardDisc j).isClosedDisc.isClosed
    (W.guardDisc j).frontier_eq hx (hj y hy)

end Paper2.HighTangle
