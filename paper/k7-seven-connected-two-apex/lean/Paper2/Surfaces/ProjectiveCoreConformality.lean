module

public import Paper2.Surfaces.VortexCoreConformality
public import Paper2.Surfaces.ArrangementDiscs
public import Paper2.Surfaces.VortexZoneMetric
import GraphMinor.GM10.TangleLemmas
import GraphMinor.GM11.Section810Connected

/-! Conformality of a cleared drawing whose surviving edges have literal
host representatives. The original drawing may model nontrivial cell
interiors by contractions. -/

@[expose] public section

namespace Paper2.Surfaces

open Set SimpleGraph GraphMinor GM10 GM11 GM14 Surface Hypergraph

section

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z]

/-- A minor representation with one host edge for each edge of the
drawing. The graph of the drawing may have parallel edges. -/
structure HostDrawingRepresentatives (G : Hypergraph V E) (D : Drawing Z) where
  bag : D.V → Set V
  bag_inside : ∀ v, bag v ⊆ G.vertexSet
  connected : ∀ v, (G.skeleton.induce (bag v)).Connected
  disjoint : Pairwise fun u v => Disjoint (bag u) (bag v)
  edge : D.E → E
  mem_edges : ∀ e, edge e ∈ G.edgeSet
  incidence : ∀ (e : D.E) (v : D.V), v.val ∈ closure e.val →
    ∃ x ∈ bag v, G.Inc (edge e) x

namespace HostDrawingRepresentatives

/-- The subhypergraph with the given vertex and edge sets and inherited
incidence. Every retained edge has all its ends in the vertex set. -/
private def hypergraphPart {V E : Type} (G : Hypergraph V E)
    (U : Set V) (F : Set E) (hU : U ⊆ G.vertexSet) (hF : F ⊆ G.edgeSet)
    (hends : ∀ e ∈ F, G.ends e ⊆ U) : Hypergraph V E where
  vertexSet := U
  edgeSet := F
  Inc e v := e ∈ F ∧ G.Inc e v
  vertex_mem_of_inc e _ h := hends e h.1 h.2
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := G.vertexSet_finite.subset hU
  edgeSet_finite := G.edgeSet_finite.subset hF

/-- The incidence inherited by the specified part agrees with the host. -/
private theorem hypergraphPart_le {V E : Type} (G : Hypergraph V E)
    (U : Set V) (F : Set E) (hU : U ⊆ G.vertexSet) (hF : F ⊆ G.edgeSet)
    (hends : ∀ e ∈ F, G.ends e ⊆ U) : hypergraphPart G U F hU hF hends ≤ G :=
  ⟨hU, hF, fun e he => by ext v; exact ⟨fun h => ⟨he, h⟩, fun h => h.2⟩⟩

/-- A walk in `H.skeleton` from `G₁.vertexSet` to `G₂.vertexSet` for a separation `(G₁, G₂)` of `H`
meets `(G₁ ∩ G₂).vertexSet`. -/
private theorem walk_meets_separation {α β : Type} {H G₁ G₂ : Hypergraph α β}
    (hsep : H.IsSeparation G₁ G₂) {u₀ v₀ : α} (w : H.skeleton.Walk u₀ v₀)
    (hu : u₀ ∈ G₁.vertexSet) (hv : v₀ ∈ G₂.vertexSet) :
    ∃ z ∈ w.support, z ∈ (G₁ ∩ G₂).vertexSet := by
  induction w with
  | nil =>
    exact ⟨_, SimpleGraph.Walk.start_mem_support _, hu, hv⟩
  | @cons u u' v hadj w' ih =>
    by_cases hu' : u' ∈ G₁.vertexSet
    · obtain ⟨z, hz_sup, hz_inter⟩ := ih hu' hv
      exact ⟨z, SimpleGraph.Walk.support_cons hadj w' ▸ List.mem_cons_of_mem u hz_sup, hz_inter⟩
    · rcases hadj with ⟨_, e, heu, heu'⟩
      have heH : e ∈ H.edgeSet := H.edge_mem_of_inc heu
      have he_union : e ∈ G₁.edgeSet ∪ G₂.edgeSet := by
        have := congrArg (e ∈ ·.edgeSet) hsep.union_eq
        exact this.mpr heH
      rcases he_union with he₁ | he₂
      · exfalso
        have hends := hsep.left_le.ends_eq e he₁
        have hu'_G₁ : G₁.Inc e u' := by
          change u' ∈ G₁.ends e
          rw [← hends]
          exact heu'
        exact hu' (G₁.vertex_mem_of_inc hu'_G₁)
      · have hends := hsep.right_le.ends_eq e he₂
        have hu_G₂ : G₂.Inc e u := by
          change u ∈ G₂.ends e
          rw [← hends]
          exact heu
        exact ⟨u, SimpleGraph.Walk.start_mem_support _, hu, G₂.vertex_mem_of_inc hu_G₂⟩

/-- The drawn vertices whose branch sets meet a chosen host side. -/
private def drawingMinorBagSide {D : Drawing Z} (M : HostDrawingRepresentatives G D)
    (A : Hypergraph V E) : Set Z :=
  {v | ∃ hv : v ∈ D.V, (M.bag ⟨v, hv⟩ ∩ A.vertexSet).Nonempty}

/-- The edge signature of a host separation can be expressed on a drawing
using the vertices whose branch sets meet each side. The order cannot
increase, because each shared branch set meets the host separator. -/
theorem exists_separation_of_drawing_edge_signature {D : Drawing Z}
    (M : HostDrawingRepresentatives G D)
    {A B : Hypergraph V E} (hAB : G.IsSeparation A B) :
    ∃ C F : Hypergraph Z (Set Z), D.toHypergraph.IsSeparation C F ∧
      (∀ e : D.E, e.val ∈ C.edgeSet ↔ M.edge e ∈ A.edgeSet) ∧
      separationOrder C F ≤ separationOrder A B := by
  let XC := drawingMinorBagSide M A
  let XF := drawingMinorBagSide M B
  let EC := {e | ∃ h : e ∈ D.E, M.edge ⟨e, h⟩ ∈ A.edgeSet}
  let EF := {e | ∃ h : e ∈ D.E, M.edge ⟨e, h⟩ ∈ B.edgeSet}
  have hvC : XC ⊆ D.toHypergraph.vertexSet := fun _ h => h.1
  have hvF : XF ⊆ D.toHypergraph.vertexSet := fun _ h => h.1
  have heC : EC ⊆ D.toHypergraph.edgeSet := fun _ h => h.1
  have heF : EF ⊆ D.toHypergraph.edgeSet := fun _ h => h.1
  have hEC (e : Set Z) (he : e ∈ EC) : D.toHypergraph.ends e ⊆ XC := by
    obtain ⟨hm, hμ⟩ := he
    rintro v ⟨_, hv, hve⟩
    obtain ⟨x, hx, hi⟩ := M.incidence ⟨e, hm⟩ ⟨v, hv⟩ hve
    exact ⟨hv, x, hx, A.vertex_mem_of_inc ((inc_iff_of_le hAB.left_le hμ).mpr hi)⟩
  have hEF (e : Set Z) (he : e ∈ EF) : D.toHypergraph.ends e ⊆ XF := by
    obtain ⟨hm, hμ⟩ := he
    rintro v ⟨_, hv, hve⟩
    obtain ⟨x, hx, hi⟩ := M.incidence ⟨e, hm⟩ ⟨v, hv⟩ hve
    exact ⟨hv, x, hx, B.vertex_mem_of_inc ((inc_iff_of_le hAB.right_le hμ).mpr hi)⟩
  let C := hypergraphPart D.toHypergraph XC EC hvC heC hEC
  let F := hypergraphPart D.toHypergraph XF EF hvF heF hEF
  refine ⟨C,F,?_,?_,?_⟩
  · apply (isSeparation_iff_of_le (hypergraphPart_le _ _ _ hvC heC hEC)
      (hypergraphPart_le _ _ _ hvF heF hEF)).mpr
    refine ⟨(union_subset hvC hvF).antisymm ?_, (union_subset heC heF).antisymm ?_, ?_⟩
    · intro v hv
      obtain ⟨x⟩ := (M.connected ⟨v,hv⟩).nonempty
      have hxM := x.property
      have hxG := M.bag_inside _ hxM
      exact (hAB.vertexSet_union.symm ▸ hxG : x.val ∈ A.vertexSet ∪ B.vertexSet).elim
        (fun h => Or.inl ⟨hv, x.val, hxM, h⟩) (fun h => Or.inr ⟨hv, x.val, hxM, h⟩)
    · intro e he
      have h := M.mem_edges ⟨e, he⟩
      exact (hAB.edgeSet_union.symm ▸ h : M.edge ⟨e, he⟩ ∈ A.edgeSet ∪ B.edgeSet).elim
        (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩)
    · apply disjoint_iff_inter_eq_empty.mp
      refine Set.disjoint_left.mpr ?_
      rintro e ⟨he, hA⟩ ⟨_, hB⟩
      exact Set.disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hAB.edgeSet_inter_eq) hA hB
  · intro e
    exact ⟨fun h => h.2, fun h => ⟨e.2, h⟩⟩
  · let S := C.vertexSet ∩ F.vertexSet
    change S.ncard ≤ (A ∩ B).vertexSet.ncard
    have hMeet (v : S) : ∃ x ∈ (A ∩ B).vertexSet, x ∈ M.bag ⟨v.val, hvC v.2.1⟩ := by
      obtain ⟨_, x, hxM, hxA⟩ := v.2.1
      obtain ⟨_, y, hyM, hyB⟩ := v.2.2
      let b := M.bag ⟨v.val, hvC v.2.1⟩
      obtain ⟨w⟩ := (M.connected _).preconnected (⟨x, hxM⟩ : b) ⟨y, hyM⟩
      let f : G.skeleton.induce b →g G.skeleton := ⟨Subtype.val, fun h => h⟩
      obtain ⟨z, hz, hzS⟩ := walk_meets_separation hAB (w.map f) hxA hyB
      rw [SimpleGraph.Walk.support_map] at hz
      obtain ⟨w', _, rfl⟩ := List.mem_map.mp hz
      exact ⟨w'.val, hzS, w'.2⟩
    choose f hf hfM using hMeet
    have hfInj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      by_contra hne
      have hb : (⟨a.val, hvC a.2.1⟩ : D.V) ≠ ⟨b.val, hvC b.2.1⟩ :=
        fun h => hne (congrArg (fun z : D.V => z.val) h)
      exact Set.disjoint_left.mp (M.disjoint hb) (hfM a) (hab.symm ▸ hfM b)
    have hc := ncard_le_ncard_of_injOn (s := (univ : Set S)) f (fun v _ => hf v)
      hfInj.injOn (A ∩ B).vertexSet_finite
    rwa [ncard_univ, Nat.card_coe_set_eq] at hc

variable [Finite V] {G₀ : SimpleGraph V} {A₀ : Set V} {s : SurfaceKind}
    {D : Drawing s.Space}

/-- Conformality for the linked-cell model, before the nonliteral edges
have been cleared. Each edge is read through its host representative. -/
def ConformalWithHost
    (M : HostDrawingRepresentatives ((asHypergraph G₀).deleteVertices A₀) D)
    (T : HostTangle G₀) (τ : RespectfulTangle D) : Prop :=
  ∀ A B : Hypergraph V (Sym2 V), ((asHypergraph G₀).deleteVertices A₀).IsSeparation A B →
    separationOrder A B < τ.order →
    (∃ L R, (L,R) ∈ τ.orientation ∧ ∀ e : D.E, e.val ∈ L.edgeSet ↔ M.edge e ∈ A.edgeSet) →
    ∃ A' B', (A',B') ∈ T.orientation ∧ A'.deleteVertices A₀ = A ∧ B'.deleteVertices A₀ = B

/-- Restrict a conformal orientation from a linked-cell model to its
cleared exterior. Only the surviving drawing edges need to have literal
representatives in the host. -/
theorem conformal_of_literal_subdrawing [T1Space s.Space]
    (M : HostDrawingRepresentatives ((asHypergraph G₀).deleteVertices A₀) D)
    (Q : LiteralDrawing G₀ s) (hSub : Q.drawing.drawing.IsSubdrawing D)
    {T : HostTangle G₀} (τ : RespectfulTangle D) (τ' : RespectfulTangle Q.drawing.drawing)
    (hConformal : M.ConformalWithHost T τ) (hOrder : τ'.order ≤ τ.order) (hTwo : 2 ≤ τ'.order)
    (hLiteral : ∀ e : Q.graph.edgeSet,
      M.edge ⟨(Q.drawing.edge e).val,hSub.2 (Q.drawing.edge e).property⟩ =
        Sym2.map Subtype.val e.val)
    (hRestrict : ∀ L R, (L,R) ∈ τ.orientation → separationOrder L R < τ'.order →
      (L ∩ Q.drawing.drawing.toHypergraph,R ∩ Q.drawing.drawing.toHypergraph) ∈ τ'.orientation) :
    Q.Conformal T A₀ τ' := by
  intro A B hSep hSmall hLift
  obtain ⟨L,R,hLR,hEdges,hCard⟩ := M.exists_separation_of_drawing_edge_signature hSep
  have hlt : separationOrder L R < τ'.order := hCard.trans_lt hSmall
  rcases τ.tangle.axiom1 hLR (hlt.trans_le hOrder) with hL | hR
  · exact hConformal A B hSep (hSmall.trans_le hOrder) ⟨L,R,hL,hEdges⟩
  obtain ⟨X,Y,hXY,hX⟩ := hLift
  have hRX := hRestrict R L hR (by rwa [separationOrder_comm])
  exfalso
  apply theorem_2_3_proof τ'.tangle hTwo hRX hXY hXY
  simp only [union_edgeSet,inter_edgeSet,Set.union_assoc,Set.union_self]
  refine subset_antisymm
    (union_subset inter_subset_right (τ'.tangle.isSeparation hXY).left_le.edgeSet_subset) ?_
  intro f hf
  by_cases hXf : f ∈ X.edgeSet
  · exact Or.inr hXf
  let e := Q.drawing.edge.symm ⟨f,hf⟩
  have he : (Q.drawing.edge e).val = f := congrArg Subtype.val (Q.drawing.edge.apply_symm_apply _)
  have hfL : f ∉ L.edgeSet := by
    intro hfL
    have heA := (hEdges ⟨(Q.drawing.edge e).val,hSub.2 (Q.drawing.edge e).property⟩).mp (he.symm ▸ hfL)
    rw [hLiteral e] at heA
    exact hXf (he ▸ (hX e).mpr heA)
  have hfD : f ∈ D.toHypergraph.edgeSet := hSub.2 hf
  have hfLR : f ∈ L.edgeSet ∪ R.edgeSet := hLR.edgeSet_union.symm ▸ hfD
  exact Or.inl ⟨hfLR.resolve_left hfL,hf⟩

end HostDrawingRepresentatives

end

namespace ApexSegregation.LinkedDrawing

variable {I : Type} {V : Type} [Finite V] {G : SimpleGraph V} {A₀ : Set V}
    {S : ApexSegregation G A₀ I} {ordinary : Set I} {s : SurfaceKind}

/-- In an empty-interior linked cell the model edge is the literal edge
between its original boundary labels. -/
theorem edge_rep_eq_literal (P : S.LinkedDrawing ordinary s)
    (M : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A₀) P.drawing.drawing)
    (hRoot : ∀ x : P.vertices, x.val ∈ M.bag (P.drawing.vertex x))
    (hOwner : ∀ e : P.Edge, M.edge (P.drawing.edge e) ∈ (S.society (P.owner e)).edgeSet)
    (e : P.Edge) (hCell : (S.society (P.owner e)).verts = S.boundary (P.owner e)) :
    M.edge (P.drawing.edge e) = s((P.graph.left e).val,(P.graph.right e).val) := by
  let a := P.graph.left e
  let b := P.graph.right e
  let f := P.drawing.edge e
  obtain ⟨x,hx,hIncX⟩ := M.incidence f (P.drawing.vertex a)
    ((P.drawing.incident a e).mpr (Or.inl rfl))
  obtain ⟨y,hy,hIncY⟩ := M.incidence f (P.drawing.vertex b)
    ((P.drawing.incident b e).mpr (Or.inr rfl))
  have hxEdge : x ∈ M.edge f := (asHypergraph_incidence_iff.mp hIncX.1).2
  have hyEdge : y ∈ M.edge f := (asHypergraph_incidence_iff.mp hIncY.1).2
  have inOriginal (z : V) (hz : z ∈ M.edge f) : z ∈ P.vertices :=
    (P.vertex_mem z).mpr ⟨P.owner e,P.ordinary_owner e,
      hCell ▸ (S.society (P.owner e)).mem_verts_of_mem_edge (hOwner e) hz⟩
  have hxEq : x = a.val := by
    by_contra hn
    let x' : P.vertices := ⟨x,inOriginal x hxEdge⟩
    have hne : P.drawing.vertex a ≠ P.drawing.vertex x' :=
      fun h => hn (congrArg Subtype.val (P.drawing.vertex.injective h).symm)
    exact Set.disjoint_left.mp (M.disjoint hne) hx (hRoot x')
  have hyEq : y = b.val := by
    by_contra hn
    let y' : P.vertices := ⟨y,inOriginal y hyEdge⟩
    have hne : P.drawing.vertex b ≠ P.drawing.vertex y' :=
      fun h => hn (congrArg Subtype.val (P.drawing.vertex.injective h).symm)
    exact Set.disjoint_left.mp (M.disjoint hne) hy (hRoot y')
  have hne : a.val ≠ b.val := fun h => P.graph.loopless e (Subtype.ext h)
  exact (Sym2.mem_and_mem_iff hne).mp ⟨hxEq ▸ hxEdge,hyEq ▸ hyEdge⟩

/-- The literal edge labels of the cleared core identify them with the
surviving representative edges of the linked-cell model. -/
theorem conformal_of_surviving_labels [T1Space s.Space]
    (P : S.LinkedDrawing ordinary s)
    (M : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A₀) P.drawing.drawing)
    (Q : LiteralDrawing G s) (hSub : Q.drawing.drawing.IsSubdrawing P.drawing.drawing)
    {T : HostTangle G} (τ : RespectfulTangle P.drawing.drawing) (τ' : RespectfulTangle Q.drawing.drawing)
    (hConformal : M.ConformalWithHost T τ) (hOrder : τ'.order ≤ τ.order) (hTwo : 2 ≤ τ'.order)
    (hLabels : ∀ e : Q.graph.edgeSet, ∃ f : P.Edge,
      (P.drawing.edge f).val = (Q.drawing.edge e).val ∧
        Sym2.map Subtype.val e.val = s((P.graph.left f).val,(P.graph.right f).val))
    (hRep : ∀ f : P.Edge, (P.drawing.edge f).val ∈ Q.drawing.drawing.E →
      M.edge (P.drawing.edge f) = s((P.graph.left f).val,(P.graph.right f).val))
    (hRestrict : ∀ L R, (L,R) ∈ τ.orientation → separationOrder L R < τ'.order →
      (L ∩ Q.drawing.drawing.toHypergraph,R ∩ Q.drawing.drawing.toHypergraph) ∈ τ'.orientation) :
    Q.Conformal T A₀ τ' := by
  refine M.conformal_of_literal_subdrawing Q hSub τ τ' hConformal hOrder hTwo ?_ hRestrict
  intro e
  obtain ⟨f,hf,hEnds⟩ := hLabels e
  have hEq : P.drawing.edge f = ⟨(Q.drawing.edge e).val,hSub.2 (Q.drawing.edge e).property⟩ :=
    Subtype.ext hf
  exact hEq ▸ ((hRep f (hf.symm ▸ (Q.drawing.edge e).property)).trans hEnds.symm)

end ApexSegregation.LinkedDrawing

namespace ApexSegregation.Placed

variable {I V : Type} [Finite V] {G : SimpleGraph V} {A₀ : Set V}
    {S : ApexSegregation G A₀ I} {ordinary : Set I} {s : SurfaceKind}

/-- A surviving edge is owned by an ordinary cell outside the cleared
zones, so its chosen model representative is literal. -/
theorem literal_representatives_outside_localisation [T2Space s.Space]
    (P : S.Placed ordinary s)
    (M : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A₀) P.drawing.drawing)
    (hRoot : ∀ x : P.vertices, x.val ∈ M.bag (P.drawing.vertex x))
    (hOwner : ∀ e : P.Edge, M.edge (P.drawing.edge e) ∈ (S.society (P.owner e)).edgeSet)
    (hConn : IsSevenConnected G) {major : Set V} (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A₀)
    (τ : RespectfulTangle P.drawing.drawing) (hτ : 4 ≤ τ.order)
    {J : Type} (j : Finset J) (Λ : J → Set s.Space)
    (hFit : ∀ a ∈ A₀ \ major, ∀ i, (∃ x ∈ (S.society i).verts, G.Adj x a) →
      ∃ k ∈ j, P.disc i ⊆ Λ k)
    (e : P.Edge) (he : (P.drawing.edge e).val ∈ (drawingOutsideZones P.drawing.drawing Λ j).E) :
    M.edge (P.drawing.edge e) = s((P.graph.left e).val,(P.graph.right e).val) := by
  have hOut (k : {i // i ∈ j}) : ¬ P.disc (P.owner e) ⊆ Λ k.val := by
    intro h
    obtain ⟨p,hp⟩ := (P.drawing.edge e).property.1
    have hep := (mem_interSet_E_iff.mp he).2 hp
    exact hep.2 (mem_iUnion₂.mpr ⟨k.val,k.property,h (P.edge_inside e (subset_closure hp))⟩)
  exact P.toLinkedDrawing.edge_rep_eq_literal M hRoot hOwner e
    (P.ordinary_verts_eq_boundary_of_uncovered hConn hMajor hMajorA τ hτ
      (fun k : {i // i ∈ j} => Λ k.val)
      (fun a ha i h => let ⟨k,hk,hki⟩ := hFit a ha i h; ⟨⟨k,hk⟩,hki⟩)
      (P.ordinary_owner e) hOut)

end ApexSegregation.Placed

end Paper2.Surfaces
