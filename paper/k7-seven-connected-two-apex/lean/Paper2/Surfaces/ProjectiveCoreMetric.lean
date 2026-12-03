module

public import Paper2.Surfaces.RetainedDrawing
public import GraphMinor.GM14.Defs
import GraphMinor.GM10.TangleLemmas
import GraphMinor.GM12.Section79
import GraphMinor.GM14.Section5
import GraphMinor.GM14.Section7a
import GraphMinor.GM11.GlueFaces
import GraphMinor.GM11.RadialTwoCell
import GraphMinor.GM11.RadialBasics

/-! The respectful metric on the retained induced component. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface GM11 GM12 GM14 Set SimpleGraph

/-- Connectivity of the labelled graph implies preconnectedness of its
drawing's carrier. -/
theorem SimpleDrawing.isPreconnected_carrier {s : SurfaceKind} [T2Space s.Space]
    {V : Type} {G : SimpleGraph V} (D : SimpleDrawing s G) (hG : G.Connected) :
    IsPreconnected D.drawing.U := by
  rw [isPreconnected_iff_subset_of_fully_disjoint_closed D.drawing.isClosed_U]
  intro A B hA hB hCover hDisjoint
  let p (x : V) := (D.vertex x).val
  have hPoint (x : V) : p x ∈ D.drawing.U := D.drawing.V_subset_U (D.vertex x).property
  have hEdge (e : G.edgeSet) : closure (D.edge e).val ⊆ A ∨ closure (D.edge e).val ⊆ B := by
    have hSub : closure (D.edge e).val ⊆ D.drawing.U :=
      D.drawing.closure_subset_U (D.edge e).property
    have hPre := (D.edge e).property.2.2.1.isConnected.isPreconnected.closure
    exact (isPreconnected_iff_subset_of_fully_disjoint_closed isClosed_closure).mp
      hPre A B hA hB (hSub.trans hCover) hDisjoint
  have hAll (X Y : Set s.Space)
      (hX : ∀ e : G.edgeSet, closure (D.edge e).val ⊆ X ∨ closure (D.edge e).val ⊆ Y)
      (hXY : Disjoint X Y)
      (x : V) (hx : p x ∈ X) : D.drawing.U ⊆ X := by
    have hStep {y z : V} (hy : p y ∈ X) (h : G.Adj y z) : p z ∈ X := by
      let e : G.edgeSet := ⟨s(y,z),h⟩
      have hy' := (D.incident y e).mpr (Sym2.mem_mk_left y z)
      have hz' := (D.incident z e).mpr (Sym2.mem_mk_right y z)
      rcases hX e with hE | hE
      · exact hE hz'
      · exact (Set.disjoint_left.mp hXY hy (hE hy')).elim
    have hWalk {y z : V} (w : G.Walk y z) : p y ∈ X → p z ∈ X := by
      induction w with
      | nil => exact id
      | cons h _ ih => exact fun hy => ih (hStep hy h)
    have hVertex (y : V) : p y ∈ X := (hG.preconnected x y).elim fun w => hWalk w hx
    intro q hq
    rw [D.drawing.U_eq] at hq
    rcases hq with hq | hq
    · obtain ⟨y,he⟩ := D.vertex.surjective ⟨q,hq⟩
      have he' : p y = q := congrArg Subtype.val he
      exact he' ▸ hVertex y
    · obtain ⟨f,hf,hqf⟩ := mem_iUnion₂.mp hq
      obtain ⟨e,he⟩ := D.edge.surjective ⟨f,hf⟩
      have he' : (D.edge e).val = f := congrArg Subtype.val he
      obtain ⟨⟨y,z⟩,hyz⟩ := Sym2.mk_surjective e.val
      have hy := (D.incident y e).mpr (hyz ▸ Sym2.mem_mk_left y z)
      rcases hX e with hE | hE
      · exact hE (he'.symm ▸ hqf)
      · exact (Set.disjoint_left.mp hXY (hVertex y) (hE hy)).elim
  let x : V := hG.nonempty.some
  rcases hCover (hPoint x) with hx | hx
  · exact Or.inl (hAll A B hEdge hDisjoint x hx)
  · exact Or.inr (hAll B A (fun e => (hEdge e).symm) hDisjoint.symm x hx)

private theorem cellular_of_connected_extension {X : Type} [TopologicalSpace X] [T2Space X]
    [ConnectedSpace X] (hS : IsClosedSurface X) {P Q : Drawing X}
    (hP : P.IsTwoCell) (hV : P.V.Nonempty) (hSub : P.IsSubdrawing Q)
    (hQ : IsPreconnected Q.U) : Q.IsTwoCell := by
  have : LocallyConnectedSpace X := IsClosedSurface.locallyConnectedSpace hS
  obtain ⟨v,hv⟩ := hV
  have hvP := P.V_subset_U hv
  have hvQ := hSub.U_subset hvP
  refine ⟨inferInstance,fun q hq => ?_⟩
  obtain ⟨y,hy⟩ := region_nonempty hq
  obtain ⟨r,hr,hyr⟩ := exists_region_of_notMem (Γ := P)
    (fun h => region_subset hq hy (hSub.U_subset h))
  have hqr : q ⊆ r :=
    subset_region hr (region_isPreconnected hq)
      (Set.disjoint_left.mpr fun _ hxq hxP => region_subset hq hxq (hSub.U_subset hxP))
      hy hyr
  have hne : q ≠ univ := fun e => region_subset hq (e.symm ▸ mem_univ v) hvQ
  refine isOpenDisc_of_bound hS (region_isOpen hq) ⟨⟨y,hy⟩,region_isPreconnected hq⟩
    hne fun C hCq hC => ?_
  obtain ⟨B,hBr,hB,hCB⟩ := exists_disc_in_openDisc (hP.2 r hr) hC (hCq.trans hqr)
  have hDisj : Disjoint Q.U (discBd B) := by
    rw [hCB]
    exact Set.disjoint_right.mpr fun _ hxC hxQ => region_subset hq (hCq hxC) hxQ
  have hDisj' : Disjoint B Q.U :=
    (disjoint_disc_of_outside (fun x => (hS.2.2 x).isManifoldPoint) hB hQ hDisj hvQ
      (fun h => region_subset hr (hBr h) hvP)).symm
  obtain ⟨x,hx⟩ := GM14.IsOArc.nonempty hC
  have hxB : x ∈ B := Surface.discBd_subset B (hCB.symm ▸ hx)
  exact ⟨B,subset_region hq (GM14.IsClosedDisc.isPreconnected hB) hDisj' hxB (hCq hx),hB,hCB⟩

/-- Transfer the respectful tangle of the core to the retained drawing, where
all edges between retained host vertices are present. -/
theorem VortexCutResult.exists_retained_metric {V : Type} [Finite V]
    {G : SimpleGraph V} {T : HostTangle G} {s : SurfaceKind} [T2Space s.Space]
    [ConnectedSpace s.Space] (hS : IsClosedSurface s.Space) {A₀ : Set V}
    {a u b h : ℕ} (D : VortexCutResult T s A₀ a u b h) :
    ∃ (S : Set V) (F : SimpleDrawing s (G.induce S))
      (orientation : Set (Hypergraph s.Space (Set s.Space) × Hypergraph s.Space (Set s.Space)))
      (d : Set s.Space → Set s.Space → ℕ),
      (G.induce S).Connected ∧ Disjoint D.A₁ S ∧ HasTangleMetric F.drawing D.respectful.order orientation d ∧
      ∀ x ∈ S, x ∉ D.contacts → ∀ y, G.Adj x y → y ∈ S ∪ D.A₁ := by
  obtain ⟨S,F,_,_,hConn,hDisjoint,hSub,_,hNeighbours⟩ := D.exists_retained_drawing
  have hNonempty : D.core.drawing.drawing.V.Nonempty := by
    obtain ⟨x⟩ := D.connected.nonempty
    exact ⟨_,(D.core.drawing.vertex x).property⟩
  have hCell := cellular_of_connected_extension hS D.cellular hNonempty hSub
    (F.isPreconnected_carrier hConn)
  let orientation := inducedBySubgraph F.drawing.toHypergraph D.core.drawing.drawing.toHypergraph
    D.respectful.order D.respectful.orientation
  have hT : IsRespectfulDrawingTangle F.drawing D.respectful.order orientation :=
    ⟨hCell,inducedBySubgraph_isTangle (toHypergraph_le_of_isSubdrawing hSub) D.respectful.tangle,
      isRespectful_inducedBySubgraph hSub D.respectful.respectful⟩
  obtain ⟨d,hd⟩ := exists_hasTangleMetric hS hT
  exact ⟨S,F,orientation,d,hConn,hDisjoint,hd,hNeighbours⟩

end Paper2.Surfaces
