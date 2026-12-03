module

public import Paper2.Surfaces.CoreSeparation
public import Paper2.Surfaces.VortexClearedCore
import GraphMinor.GM15.Section3
import GraphMinor.GM10.TangleLemmas

/-! Restriction of the respectful tangle preserves conformality with the
host for literal drawings. -/

@[expose] public section

namespace Paper2.Surfaces.LiteralDrawing

open GraphMinor GM10 GM15 Surface Set SimpleGraph Hypergraph

variable {V : Type} [Finite V] {G : SimpleGraph V} {s : SurfaceKind} [T1Space s.Space]

/-- Pull a separation of the host back along the literal drawing. Each
shore has precisely the original host vertex and edge labels, restricted
to the elements in the drawing. -/
theorem separation_of_host (Q : LiteralDrawing G s) {A₀ : Set V}
    (hA₀ : Disjoint Q.vertices A₀) {A B : Hypergraph V (Sym2 V)}
    (hSep : ((asHypergraph G).deleteVertices A₀).IsSeparation A B) :
    ∃ L R, Q.drawing.drawing.toHypergraph.IsSeparation L R ∧
      separationOrder L R ≤ separationOrder A B ∧
      ∀ e : Q.graph.edgeSet,
        ((Q.drawing.edge e).val ∈ L.edgeSet ↔ Sym2.map Subtype.val e.val ∈ A.edgeSet) ∧
        ((Q.drawing.edge e).val ∈ R.edgeSet ↔ Sym2.map Subtype.val e.val ∈ B.edgeSet) := by
  let D := Q.drawing.drawing
  let G₀ := (asHypergraph G).deleteVertices A₀
  let P (X : Hypergraph V (Sym2 V)) : Set s.Space :=
    (fun x : Q.vertices => (Q.drawing.vertex x).val) '' (Subtype.val ⁻¹' X.vertexSet)
  let E (X : Hypergraph V (Sym2 V)) : Set (Set s.Space) :=
    (fun e : Q.graph.edgeSet => (Q.drawing.edge e).val) ''
      ((fun e => Sym2.map Subtype.val e.val) ⁻¹' X.edgeSet)
  let H (X : Hypergraph V (Sym2 V)) := D.span (P X) (E X)
  have hPoint (X : Hypergraph V (Sym2 V)) : P X ⊆ D.V := by
    rintro _ ⟨x,_,rfl⟩
    exact (Q.drawing.vertex x).property
  have hLine (X : Hypergraph V (Sym2 V)) : E X ⊆ D.E := by
    rintro _ ⟨e,_,rfl⟩
    exact (Q.drawing.edge e).property
  have hHostVertex (x : Q.vertices) : x.val ∈ G₀.vertexSet := by
    exact ⟨mem_univ _,fun h => Set.disjoint_left.mp hA₀ x.property h⟩
  have hHostEdge (e : Q.graph.edgeSet) : Sym2.map Subtype.val e.val ∈ G₀.edgeSet := by
    have ha : Sym2.map Subtype.val e.val ∈ (asHypergraph G).edgeSet := by
      obtain ⟨⟨x,y⟩,h⟩ := e
      exact Q.literal h
    refine ⟨ha,?_⟩
    intro v hv hInc
    obtain ⟨x,_,rfl⟩ := Sym2.mem_map.mp (asHypergraph_incidence_iff.mp hInc).2
    exact (hHostVertex x).2 hv
  have hVerts (X : Hypergraph V (Sym2 V)) (hX : X ≤ G₀) : (H X).V = P X := by
    change (P X ∩ D.V) ∪ (⋃ f ∈ E X ∩ D.E, closure f ∩ D.V) = P X
    refine subset_antisymm (union_subset inter_subset_left ?_) (fun x hx => Or.inl ⟨hx,hPoint _ hx⟩)
    rintro p hp
    obtain ⟨f, hf, hpf, hpD⟩ := mem_iUnion₂.mp hp
    obtain ⟨e,he,rfl⟩ := hf.1
    let x := Q.drawing.vertex.symm ⟨p,hpD⟩
    have hx : (Q.drawing.vertex x).val = p := congrArg Subtype.val (Q.drawing.vertex.apply_symm_apply _)
    have hxMem : x ∈ e.val := (Q.drawing.incident x e).mp (hx.symm ▸ hpf)
    have hInc : G₀.Inc (Sym2.map Subtype.val e.val) x.val :=
      ⟨asHypergraph_incidence_iff.mpr ⟨(hHostEdge e).1,Sym2.mem_map.mpr ⟨x,hxMem,rfl⟩⟩,
        (hHostEdge e).2⟩
    exact ⟨x,X.vertex_mem_of_inc ((inc_iff_of_le hX he).mpr hInc),hx⟩
  have hEdges (X : Hypergraph V (Sym2 V)) : (H X).E = E X := by
    exact (D.span_E _ _).trans (inter_eq_left.mpr (hLine X))
  have hEdgeLabel (X : Hypergraph V (Sym2 V)) (e : Q.graph.edgeSet) :
      (Q.drawing.edge e).val ∈ (H X).E ↔ Sym2.map Subtype.val e.val ∈ X.edgeSet := by
    rw [hEdges]
    exact ⟨fun ⟨f,hf,hfe⟩ =>
      (Q.drawing.edge.injective (Subtype.ext hfe) : f = e) ▸ hf,fun h => ⟨e,h,rfl⟩⟩
  let L := (H A).toHypergraph
  let R := (H B).toHypergraph
  refine ⟨L,R,?_,?_,fun e => ⟨hEdgeLabel A e,hEdgeLabel B e⟩⟩
  · apply (isSeparation_iff_of_le
      (toHypergraph_le_of_isSubdrawing (D.span_isSubdrawing (P A) (E A)))
      (toHypergraph_le_of_isSubdrawing (D.span_isSubdrawing (P B) (E B)))).mpr
    constructor
    · change (H A).V ∪ (H B).V = D.V
      rw [hVerts A hSep.left_le,hVerts B hSep.right_le]
      refine subset_antisymm (union_subset (hPoint A) (hPoint B)) ?_
      intro p hp
      let x := Q.drawing.vertex.symm ⟨p,hp⟩
      have hx : (Q.drawing.vertex x).val = p := congrArg Subtype.val (Q.drawing.vertex.apply_symm_apply _)
      rcases hSep.vertexSet_union.symm ▸ hHostVertex x with h | h
      · exact Or.inl ⟨x,h,hx⟩
      · exact Or.inr ⟨x,h,hx⟩
    constructor
    · change (H A).E ∪ (H B).E = D.E
      rw [hEdges A,hEdges B]
      refine subset_antisymm (union_subset (hLine A) (hLine B)) ?_
      intro f hf
      let e := Q.drawing.edge.symm ⟨f,hf⟩
      have he : (Q.drawing.edge e).val = f := congrArg Subtype.val (Q.drawing.edge.apply_symm_apply _)
      rcases hSep.edgeSet_union.symm ▸ hHostEdge e with h | h
      · exact Or.inl ⟨e,h,he⟩
      · exact Or.inr ⟨e,h,he⟩
    · change (H A).E ∩ (H B).E = ∅
      rw [hEdges A,hEdges B]
      exact Set.disjoint_iff_inter_eq_empty.mp (Set.disjoint_left.mpr (by
        rintro f ⟨ea,ha,rfl⟩ ⟨eb,hb,he⟩
        have hEq : eb = ea := Q.drawing.edge.injective (Subtype.ext he)
        exact hSep.notMem_edgeSet_right ha (hEq ▸ hb)))
  · change ((H A).V ∩ (H B).V).ncard ≤ (A.vertexSet ∩ B.vertexSet).ncard
    rw [hVerts A hSep.left_le,hVerts B hSep.right_le]
    have hIn : Function.Injective (fun x : Q.vertices => (Q.drawing.vertex x).val) :=
      fun _ _ h => Q.drawing.vertex.injective (Subtype.ext h)
    rw [← image_inter hIn, ncard_image_of_injective _ hIn]
    let J := (Subtype.val : Q.vertices → V) ⁻¹' A.vertexSet ∩ Subtype.val ⁻¹' B.vertexSet
    have hSub : (Subtype.val : Q.vertices → V) '' J ⊆ A.vertexSet ∩ B.vertexSet := by
      rintro p ⟨x, ⟨ha,hb⟩, rfl⟩
      exact ⟨ha,hb⟩
    have h := ncard_le_ncard hSub (A ∩ B).vertexSet_finite
    rw [ncard_image_of_injective _ Subtype.val_injective] at h
    exact h

/-- The restricted drawing inherits conformity when the smaller
tangle contains the restrictions of the low-order old separations. -/
theorem conformal_restrictToSubdrawing (Q : LiteralDrawing G s)
    {Γ : Drawing s.Space} (hΓ : Γ.IsSubdrawing Q.drawing.drawing)
    {T : HostTangle G} {A₀ : Set V} (hA₀ : Disjoint Q.vertices A₀)
    (τ : RespectfulTangle Q.drawing.drawing) (τ' : RespectfulTangle Γ)
    (hConformal : Q.Conformal T A₀ τ) (hOrder : τ'.order ≤ τ.order)
    (hTwo : 2 ≤ τ'.order)
    (hRestrict : ∀ L R, (L,R) ∈ τ.orientation → separationOrder L R < τ'.order →
      (L ∩ Γ.toHypergraph,R ∩ Γ.toHypergraph) ∈ τ'.orientation) :
    (Q.restrictToSubdrawing Γ hΓ).Conformal T A₀ τ' := by
  intro A B hSep hSmall hLift
  obtain ⟨L,R,hLR,hOrderLR,hEdges⟩ := Q.separation_of_host hA₀ hSep
  have hlt : separationOrder L R < τ'.order := hOrderLR.trans_lt hSmall
  rcases τ.tangle.axiom1 hLR (hlt.trans_le hOrder) with hLRsmall | hRLsmall
  · exact hConformal A B hSep (hSmall.trans_le hOrder) ⟨L,R,hLRsmall,fun e => (hEdges e).1⟩
  obtain ⟨X,Y,hXY,hX⟩ := hLift
  have hRX := hRestrict R L hRLsmall (by rwa [separationOrder_comm])
  exfalso
  apply theorem_2_3_proof τ'.tangle hTwo hRX hXY hXY
  simp only [union_edgeSet,inter_edgeSet,Set.union_assoc,Set.union_self]
  refine subset_antisymm
    (union_subset inter_subset_right (τ'.tangle.isSeparation hXY).left_le.edgeSet_subset) ?_
  intro a ha
  let Q' := Q.restrictToSubdrawing Γ hΓ
  let e' : Q'.graph.edgeSet := Q'.drawing.edge.symm ⟨a,ha⟩
  have hae : (Q'.drawing.edge e').val = a := congrArg Subtype.val (Q'.drawing.edge.apply_symm_apply _)
  by_cases haX : a ∈ X.edgeSet
  · exact Or.inr haX
  have haA : Sym2.map Subtype.val e'.val ∉ A.edgeSet := by
    intro he'
    exact haX (hae ▸ (hX e').mpr he')
  have hOld : ∃ e : Q.graph.edgeSet, (Q.drawing.edge e).val = a ∧
      Sym2.map Subtype.val e.val = Sym2.map Subtype.val e'.val := by
    rcases hOld : e' with ⟨⟨u,v⟩,h⟩
    obtain ⟨hAdj,_⟩ := (Q.restrictToSubdrawing_adj Γ hΓ u v).mp h
    let eu := (Q.restrictVertex Γ hΓ u).val
    let ev := (Q.restrictVertex Γ hΓ v).val
    refine ⟨⟨s(eu,ev),hAdj⟩,?_,?_⟩
    · change (Q'.drawing.edge ⟨s(u,v),h⟩).val = a
      rw [← hOld]
      exact hae
    · rfl
  obtain ⟨e,he,hLabel⟩ := hOld
  have heOut : a ∉ L.edgeSet := fun haL => haA (hLabel ▸ (hEdges e).1.mp (he.symm ▸ haL))
  have haD : a ∈ Q.drawing.drawing.toHypergraph.edgeSet := hΓ.2 ha
  have haLR : a ∈ L.edgeSet ∪ R.edgeSet := hLR.edgeSet_union.symm ▸ haD
  exact Or.inl ⟨haLR.resolve_left heOut,ha⟩

end Paper2.Surfaces.LiteralDrawing
