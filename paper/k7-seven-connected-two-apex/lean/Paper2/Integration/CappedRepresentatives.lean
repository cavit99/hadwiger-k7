module

public import Paper2.Integration.LinkedCappedDrawing
public import Paper2.Integration.ConformalRepresentatives
public import Paper2.Surfaces.ProjectiveCoreLinkedModel
import GraphMinor.GM10.TangleLemmas

@[expose] public section

namespace Paper2.Integration.CappedArrangement

open GraphMinor GM07 GM10 GM14 GM16 Surface Set SimpleGraph Surfaces

variable {V : Type} [Finite V] {G : SimpleGraph V} {η T} (A : CappedArrangement G η T)

attribute [local instance] CappedArrangement.topology

theorem retains_label (x : A.boundaryLabels) : x.val ∈ A.minor.bag (A.vertexLabelEquiv x) := by
  obtain ⟨n, hn, he⟩ := A.boundaryLabels_subset_nodeLabels x.property
  have hv : (⟨A.cap.emb n, A.vertices.symm ▸ mem_image_of_mem _ hn⟩ : A.drawing.V) =
      A.vertexLabelEquiv x := Subtype.ext (by rw [A.vertexLabelEquiv_val, ← he,
        A.segregation.point_eq _ hn])
  exact he ▸ hv ▸ A.retains n hn

theorem originalBag_inside (v : A.drawing.V) :
    A.minor.bag v ⊆ ((asHypergraph G).deleteVertices A.apices).vertexSet := by
  intro x hx
  let H := (asHypergraph G).deleteVertices A.apices
  let y := A.vertexLabelEquiv.symm v
  have hv : A.vertexLabelEquiv y = v := A.vertexLabelEquiv.apply_symm_apply v
  have hy := hv ▸ A.retains_label y
  obtain ⟨i, _, hyS⟩ := (A.boundaryLabels_iff _).mp y.property
  have hyH : y.val ∈ H.vertexSet :=
    (A.segregation.graph_le i.val).vertexSet_subset (A.segregation.boundary_subset i.val hyS)
  by_cases hxy : x = y.val
  · exact hxy.symm ▸ hyH
  · obtain ⟨P⟩ := (A.minor.connected v).preconnected ⟨x, hx⟩ ⟨y.val, hy⟩
    have hn : (⟨x, hx⟩ : A.minor.bag v) ≠ ⟨y.val, hy⟩ :=
      fun h => hxy (congrArg Subtype.val h)
    obtain ⟨_, _, hI, _⟩ := P.adj_snd (Walk.not_nil_of_ne hn)
    exact H.vertex_mem_of_inc hI

/-- The original conformal representatives, transported with the drawing. -/
noncomputable def originalModel (s : SurfaceKind) (ψ : A.Space ≃ₜ s.Space) :
    HostDrawingRepresentatives ((asHypergraph G).deleteVertices A.apices)
      (A.linkedDrawing s ψ).drawing.drawing := by
  let v := drawingVertexImage ψ A.drawing
  let e := drawingEdgeImage ψ A.drawing
  exact {
    bag := fun x => A.minor.bag (v.symm x)
    bag_inside := fun x => A.originalBag_inside (v.symm x)
    connected := fun x => A.minor.connected (v.symm x)
    disjoint := fun _ _ h => A.minor.disjoint (v.symm.injective.ne h)
    edge := fun f => A.representatives.edge (e.symm f)
    mem_edges := fun f => A.representatives.mem_edges (e.symm f)
    incidence := by
      intro f x h
      have hv : v (v.symm x) = x := v.apply_symm_apply x
      have he : e (e.symm f) = f := e.apply_symm_apply f
      have hMap : (v (v.symm x)).val ∈ closure (e (e.symm f)).val :=
        hv.symm ▸ he.symm ▸ h
      have hIx := (drawingImage_incident ψ A.drawing (v.symm x) (e.symm f)).mp hMap
      exact A.representatives.incidence _ _ hIx }

theorem originalModel_root (s : SurfaceKind) (ψ : A.Space ≃ₜ s.Space) (x : A.boundaryLabels) :
    x.val ∈ (A.originalModel s ψ).bag ((A.linkedDrawing s ψ).drawing.vertex x) := by
  change x.val ∈ A.minor.bag
    ((drawingVertexImage ψ A.drawing).symm (drawingVertexImage ψ A.drawing (A.vertexLabelEquiv x)))
  simpa only [Equiv.symm_apply_apply] using A.retains_label x

/-- The respectful tangle on the transported drawing. -/
def linkedRespectful (s : SurfaceKind) (ψ : A.Space ≃ₜ s.Space) :
    RespectfulTangle (A.linkedDrawing s ψ).drawing.drawing := by
  letI := A.hausdorff
  letI : T2Space s.Space := ψ.symm.isEmbedding.t2Space
  refine ⟨A.order, mapT ψ A.orientation, ?_, isRespectful_map ψ A.metric.1.2.2⟩
  change IsTangle (mapDrawingHomeo ψ A.drawing).toHypergraph A.order (mapT ψ A.orientation)
  rw [toHypergraph_map]
  exact isTangle_mapT ψ A.metric.1.2.1

theorem originalModel_conformal {τ : HostTangle G}
    (A : CappedArrangement G τ.order τ.orientation) (s : SurfaceKind)
    (ψ : A.Space ≃ₜ s.Space) :
    (A.originalModel s ψ).ConformalWithHost τ (A.linkedRespectful s ψ) := by
  intro L R hLR hlt h
  obtain ⟨P, Q, hPQ, hSig⟩ := h
  change (P, Q) ∈ mapT ψ A.orientation at hPQ
  obtain ⟨⟨P, Q⟩, hPQ, he⟩ := hPQ
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp he
  have hSig' (e : A.drawing.E) : A.representatives.edge e ∈ L.edgeSet ↔ e.val ∈ P.edgeSet := by
    have hs := (hSig (drawingEdgeImage ψ A.drawing e)).symm
    change A.representatives.edge
        ((drawingEdgeImage ψ A.drawing).symm (drawingEdgeImage ψ A.drawing e)) ∈ L.edgeSet ↔
      (drawingEdgeImage ψ A.drawing e).val ∈ (mapH ψ P).edgeSet at hs
    rw [Equiv.symm_apply_apply, drawingEdgeImage_val] at hs
    exact hs.trans (image_injective.mpr ψ.injective).mem_set_image
  obtain ⟨_, _, ⟨P', Q'⟩, hp, _, hpL, hpR⟩ := A.conformal L R hLR hlt ⟨P, Q, hPQ, hSig'⟩
  exact ⟨P', Q', hp, hpL, hpR⟩

theorem exists_owned_conformalModel {τ : HostTangle G}
    (A : CappedArrangement G τ.order τ.orientation) (s : SurfaceKind) (ψ : A.Space ≃ₜ s.Space)
    (σ : RespectfulTangle (A.linkedDrawing s ψ).drawing.drawing)
    (hOrder : 2 * σ.order ≤ A.order) (hSub : σ.orientation ⊆ (A.linkedRespectful s ψ).orientation) :
    ∃ M : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A.apices)
        (A.linkedDrawing s ψ).drawing.drawing,
      (∀ x : A.boundaryLabels, x.val ∈ M.bag ((A.linkedDrawing s ψ).drawing.vertex x)) ∧
      (∀ e : A.drawing.E, M.edge ((A.linkedDrawing s ψ).drawing.edge e) ∈
        (A.apexSegregation.society ((A.linkedDrawing s ψ).owner e)).edgeSet) ∧
      M.ConformalWithHost τ σ := by
  let D := A.linkedDrawing s ψ
  obtain ⟨M, hRoot, hOwner, _⟩ := D.exists_linked_cell_representatives
    (fun i hi => (A.ordinaryParts_linked i hi).2)
  have hCommon (v : D.drawing.drawing.V) :
      ((A.originalModel s ψ).bag v ∩ M.bag v).Nonempty := by
    let x := D.drawing.vertex.symm v
    have he : D.drawing.vertex x = v := D.drawing.vertex.apply_symm_apply v
    exact ⟨x.val, he ▸ A.originalModel_root s ψ x, he ▸ hRoot x⟩
  exact ⟨M, hRoot, hOwner, conformalWithHost_of_common_roots _ _ hCommon
    (A.originalModel_conformal s ψ) hOrder hSub⟩

end Paper2.Integration.CappedArrangement
