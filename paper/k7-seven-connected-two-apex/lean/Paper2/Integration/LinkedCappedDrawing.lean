module

public import Paper2.Integration.CappedSegregation
public import Paper2.Integration.SectionThreeSkeleton
public import Paper2.Surfaces.ArrangementLocalisation
public import GraphMinor.GM17.CellPartitionChord

@[expose] public section

namespace Paper2.Integration.CappedArrangement

open GraphMinor GM07 GM16 GM17 Surface Set SimpleGraph Surfaces ExtDT2014

variable {V : Type} [Finite V] {G : SimpleGraph V} {η T} (A : CappedArrangement G η T)

attribute [local instance] CappedArrangement.topology

def boundaryLabels : Set V := ⋃ c : InternalPortrayalCell A.portrayal,
  portrayalPartBoundary A.portrayal (.inl c)

theorem boundaryLabels_iff (x : V) :
    x ∈ A.boundaryLabels ↔ ∃ i ∈ A.ordinaryParts, x ∈ A.apexSegregation.boundary i := by
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := mem_iUnion.mp hx
    exact ⟨⟨some (.inl c), Or.inl ⟨_, rfl⟩⟩, ⟨c, rfl⟩, hc⟩
  · rintro ⟨_, ⟨c, rfl⟩, hc⟩
    exact mem_iUnion.mpr ⟨c, hc⟩

theorem boundary_subset_nodeLabels (i : A.ActivePart) :
    A.apexSegregation.boundary i ⊆ A.portrayal.nodeVertex '' A.portrayal.Γ.N := by
  cases hi : i.val with
  | none =>
    change linkedPartBoundary A.portrayal i.val ⊆ _
    simp [hi, linkedPartBoundary]
  | some j =>
    intro x hx
    change x ∈ linkedPartBoundary A.portrayal i.val at hx
    rw [hi] at hx
    obtain ⟨n, hn, rfl⟩ := A.portrayal.mem_gammaImage_iff.mp hx
    exact ⟨n, portrayalPartNodes_subset A.portrayal j hn.1, rfl⟩

theorem boundaryLabels_subset_nodeLabels :
    A.boundaryLabels ⊆ A.portrayal.nodeVertex '' A.portrayal.Γ.N := by
  intro x hx
  obtain ⟨i, _, hi⟩ := (A.boundaryLabels_iff x).mp hx
  exact A.boundary_subset_nodeLabels i hi

theorem ordinaryVertexImage : A.segregation.point '' A.boundaryLabels = A.drawing.V := by
  rw [A.ordinaryVertices, boundaryLabels, image_iUnion]

theorem domGamma_eq_nodes : A.portrayal.domγ = A.portrayal.Γ.N := by
  apply Subset.antisymm A.portrayal.domγ_subset
  intro n hn
  have hDraw : A.cap.emb n ∈ A.drawing.V :=
    A.vertices.symm ▸ mem_image_of_mem A.cap.emb hn
  obtain ⟨x, hx, hxPoint⟩ := A.ordinaryVertexImage.symm ▸ hDraw
  obtain ⟨c, hc⟩ := mem_iUnion.mp hx
  obtain ⟨m, hm, rfl⟩ := A.portrayal.mem_gammaImage_iff.mp hc
  have hmN := portrayalPartNodes_subset A.portrayal (.inl c) hm.1
  rw [A.segregation.point_eq m hmN] at hxPoint
  exact A.cap.isEmbedding.injective hxPoint ▸ hm.2

/-- Node labels, with their original positions in the capped drawing. -/
noncomputable def vertexLabelEquiv : A.boundaryLabels ≃ A.drawing.V :=
  (Equiv.Set.imageOfInjOn A.segregation.point A.boundaryLabels
    (A.segregation.point_injective.mono A.boundaryLabels_subset_nodeLabels)).trans
    (Equiv.subtypeEquivRight fun _ => by rw [A.ordinaryVertexImage])

theorem vertexLabelEquiv_val (x : A.boundaryLabels) :
    (A.vertexLabelEquiv x).val = A.segregation.point x.val := rfl

theorem label_mem_cell (c : InternalPortrayalCell A.portrayal)
    (u : A.portrayal.S) (hu : u ∈ tilde c.val) :
    A.portrayal.nodeVertex u ∈ portrayalPartBoundary A.portrayal (.inl c) :=
  A.portrayal.mem_gammaImage_iff.mpr
    ⟨u, ⟨hu, A.domGamma_eq_nodes.symm ▸ portrayalPartNodes_subset A.portrayal (.inl c) hu⟩, rfl⟩

/-- The geometric data of a retained gap. The cell, rather than its two
ends, distinguishes edges that are parallel in the drawing. -/
structure OrdinaryEdge (e : A.drawing.E) where
  cell : InternalPortrayalCell A.portrayal
  arc : Set A.portrayal.S
  first : A.portrayal.S
  last : A.portrayal.S
  gap : A.portrayal.Γ.IsGap cell.val arc first last
  edge_eq : e.val = A.cap.emb '' (arc \ A.portrayal.Γ.N)
  ends : closure e.val ∩ A.drawing.V =
    {A.segregation.point (A.portrayal.nodeVertex first),
      A.segregation.point (A.portrayal.nodeVertex last)}
  inside : e.val ⊆ A.segregation.disc (some (.inl cell))

noncomputable def ordinaryEdge (e : A.drawing.E) : A.OrdinaryEdge e :=
  Classical.choice (by
    obtain ⟨c, L, u, v, hG, hE, hV, hI⟩ := A.ordinaryEdges e.val e.property
    exact ⟨⟨c, L, u, v, hG, hE, hV, hI⟩⟩)

namespace OrdinaryEdge

variable {A} {e : A.drawing.E} (F : A.OrdinaryEdge e)

theorem nodes (L : Set A.portrayal.S) (c : InternalPortrayalCell A.portrayal)
    (u v : A.portrayal.S) (hL : A.portrayal.Γ.IsGap c.val L u v)
    (hE : e.val = A.cap.emb '' (L \ A.portrayal.Γ.N)) :
    F.cell = c ∧ F.arc = L ∧ ({F.first, F.last} : Set A.portrayal.S) = {u, v} := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  obtain ⟨z, hz⟩ := line_inner_nonempty F.gap.2.1
  have hzN := F.gap.not_mem_N hz.1 (fun h => hz.2 (Or.inl h)) (fun h => hz.2 (Or.inr h))
  have hzImg : A.cap.emb z ∈ e.val := F.edge_eq.symm ▸ mem_image_of_mem _ ⟨hz.1, hzN⟩
  have hzL : z ∈ L := ((A.cap.isEmbedding.injective.mem_set_image.mp (hE ▸ hzImg)) :
    z ∈ L \ A.portrayal.Γ.N).1
  obtain ⟨hc, hE⟩ := F.gap.unique hL hz.1 hzL hzN
  exact ⟨Subtype.ext hc, hE, F.gap.2.2.2.symm.trans (hE ▸ hL.2.2.2)⟩

def owner : A.ActivePart := ⟨some (.inl F.cell), Or.inl ⟨_, rfl⟩⟩

def left : A.boundaryLabels := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  exact ⟨A.portrayal.nodeVertex F.first, mem_iUnion.mpr
    ⟨F.cell, A.label_mem_cell F.cell F.first (Painting.IsGap.left_mem_tilde F.gap)⟩⟩

def right : A.boundaryLabels := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  exact ⟨A.portrayal.nodeVertex F.last, mem_iUnion.mpr
    ⟨F.cell, A.label_mem_cell F.cell F.last (Painting.IsGap.right_mem_tilde F.gap)⟩⟩

theorem left_ne_right : F.left ≠ F.right := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  intro h
  have he : A.portrayal.nodeVertex F.first = A.portrayal.nodeVertex F.last := congrArg Subtype.val h
  exact F.gap.2.1.ne' (A.cap.isEmbedding.injective
    ((A.segregation.point_eq F.first F.gap.left_mem_N).symm.trans
      ((congrArg A.segregation.point he).trans (A.segregation.point_eq F.last F.gap.right_mem_N))))

theorem ends_in_boundary :
    F.left.val ∈ A.apexSegregation.boundary F.owner ∧
      F.right.val ∈ A.apexSegregation.boundary F.owner := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  exact ⟨A.label_mem_cell F.cell F.first F.gap.left_mem_tilde,
    A.label_mem_cell F.cell F.last F.gap.right_mem_tilde⟩

end OrdinaryEdge

/-- The same drawing with original host labels and with a label for each
ordinary gap, including parallel edges. -/
noncomputable def linkedDrawing (s : SurfaceKind)
    (ψ : A.Space ≃ₜ s.Space) : A.apexSegregation.LinkedDrawing A.ordinaryParts s := by
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  classical
  let C : LooplessMultigraph A.boundaryLabels A.drawing.E :=
    ⟨fun e => (A.ordinaryEdge e).left, fun e => (A.ordinaryEdge e).right,
      fun e => (A.ordinaryEdge e).left_ne_right⟩
  refine {
    vertices := A.boundaryLabels
    vertex_mem := A.boundaryLabels_iff
    Edge := A.drawing.E
    graph := C
    drawing := {
      drawing := mapDrawingHomeo ψ A.drawing
      vertex := A.vertexLabelEquiv.trans (drawingVertexImage ψ A.drawing)
      edge := drawingEdgeImage ψ A.drawing
      incident := ?_ }
    owner := fun e => (A.ordinaryEdge e).owner
    ordinary_owner := fun e => ⟨(A.ordinaryEdge e).cell, rfl⟩
    ends := fun e => (A.ordinaryEdge e).ends_in_boundary
    each_pair := ?_ }
  · intro x e
    change (drawingVertexImage ψ A.drawing (A.vertexLabelEquiv x)).val ∈
      closure (drawingEdgeImage ψ A.drawing e).val ↔ x = C.left e ∨ x = C.right e
    rw [drawingImage_incident]
    have hmem : (A.vertexLabelEquiv x).val ∈ closure e.val ↔
        (A.vertexLabelEquiv x).val ∈ closure e.val ∩ A.drawing.V :=
      ⟨fun h => ⟨h, (A.vertexLabelEquiv x).property⟩, fun h => h.1⟩
    rw [hmem, (A.ordinaryEdge e).ends, A.vertexLabelEquiv_val]
    have hEq (y : A.boundaryLabels) : A.segregation.point x.val = A.segregation.point y.val ↔ x = y :=
      ⟨fun h => Subtype.ext (A.segregation.point_injective
        (A.boundaryLabels_subset_nodeLabels x.property)
        (A.boundaryLabels_subset_nodeLabels y.property) h),
        congrArg (fun z : A.boundaryLabels => A.segregation.point z.val)⟩
    exact or_congr (hEq (C.left e)) (hEq (C.right e))
  · rintro i x y ⟨c, rfl⟩ hx hy hxy
    obtain ⟨u, hu, hux⟩ := A.portrayal.mem_gammaImage_iff.mp hx
    obtain ⟨v, hv, hvy⟩ := A.portrayal.mem_gammaImage_iff.mp hy
    have huv : u ≠ v := fun h => hxy (Subtype.ext (hux.symm.trans (h ▸ hvy)))
    obtain ⟨L, ⟨hGap, hDraw⟩, hUnique⟩ := A.ordinaryGaps c u hu.1 v hv.1 huv
    let e : A.drawing.E := ⟨A.cap.emb '' (L \ A.portrayal.Γ.N), hDraw⟩
    have owned (f : A.drawing.E) :
        (A.ordinaryEdge f).owner = (⟨some (.inl c), Or.inl ⟨_, rfl⟩⟩ : A.ActivePart) →
        s(C.left f, C.right f) = s(x,y) → f = e := by
      intro hOwner hEnds
      let F := A.ordinaryEdge f
      have hc : F.cell = c := Sum.inl.inj (Option.some.inj (congrArg Subtype.val hOwner))
      have hNode (a b : A.portrayal.S) (ha : a ∈ A.portrayal.Γ.N) (hb : b ∈ A.portrayal.Γ.N)
          (h : A.portrayal.nodeVertex a = A.portrayal.nodeVertex b) : a = b :=
        A.portrayal.nodeVertex_injOn (A.domGamma_eq_nodes.symm ▸ ha)
          (A.domGamma_eq_nodes.symm ▸ hb) h
      have huN := portrayalPartNodes_subset A.portrayal (.inl c) hu.1
      have hvN := portrayalPartNodes_subset A.portrayal (.inl c) hv.1
      have hfGap : A.portrayal.Γ.IsGap c.val F.arc u v := by
        rcases Sym2.eq_iff.mp hEnds with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
        · have he₁ := hNode _ _ F.gap.left_mem_N huN ((congrArg Subtype.val h₁).trans hux.symm)
          have he₂ := hNode _ _ F.gap.right_mem_N hvN ((congrArg Subtype.val h₂).trans hvy.symm)
          exact hc ▸ he₁ ▸ he₂ ▸ F.gap
        · have he₁ := hNode _ _ F.gap.left_mem_N hvN ((congrArg Subtype.val h₁).trans hvy.symm)
          have he₂ := hNode _ _ F.gap.right_mem_N huN ((congrArg Subtype.val h₂).trans hux.symm)
          exact hc ▸ he₂ ▸ he₁ ▸ F.gap.symm
      have heq := hUnique F.arc ⟨hfGap, F.edge_eq ▸ f.property⟩
      exact Subtype.ext (F.edge_eq.trans (congrArg (fun L' => A.cap.emb '' (L' \ A.portrayal.Γ.N)) heq))
    refine ⟨e, ?_, fun f hf => owned f hf.1 hf.2⟩
    obtain ⟨hc, _, hend⟩ := (A.ordinaryEdge e).nodes L c u v hGap rfl
    refine ⟨Subtype.ext (congrArg
      (fun d : InternalPortrayalCell A.portrayal => some (Sum.inl d : PortrayalPart A.portrayal))
      hc), ?_⟩
    rcases pair_eq_pair_iff.mp hend with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact Sym2.eq_iff.mpr (Or.inl
        ⟨Subtype.ext ((congrArg A.portrayal.nodeVertex h₁).trans hux),
          Subtype.ext ((congrArg A.portrayal.nodeVertex h₂).trans hvy)⟩)
    · exact Sym2.eq_iff.mpr (Or.inr
        ⟨Subtype.ext ((congrArg A.portrayal.nodeVertex h₁).trans hvy),
          Subtype.ext ((congrArg A.portrayal.nodeVertex h₂).trans hux)⟩)

end Paper2.Integration.CappedArrangement
