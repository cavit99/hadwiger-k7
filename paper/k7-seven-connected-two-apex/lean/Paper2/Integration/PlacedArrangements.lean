module

public import Paper2.Integration.CappedRepresentatives
public import Paper2.Integration.CuffDepth
public import Paper2.Integration.PlacedCellRegions
public import Paper2.Integration.SurfaceMetricTransport
public import Paper2.Integration.ProjectiveModel
public import Paper2.Surfaces.ArrangementDT28
import GraphMinor.GM09.Section10f
import GraphMinor.GM09.Section11d
import GraphMinor.GM12.Section79

@[expose] public section

namespace Paper2.Integration

open GraphMinor GM07 GM09 GM10 GM11 GM14 GM16 GM17 Surface Set SimpleGraph Surfaces ExtDT2014

namespace CappedArrangement

variable {V : Type} [Finite V] {G : SimpleGraph V} {η T} (A : CappedArrangement G η T)

attribute [local instance] CappedArrangement.topology

theorem point_drawn (s : SurfaceKind) (ψ : A.Space ≃ₜ s.Space) (x : A.boundaryLabels) :
    ψ (A.segregation.point x.val) = ((A.linkedDrawing s ψ).drawing.vertex x).val := rfl

private theorem exists_natural_placedOrder (s : SurfaceKind) (ψ : A.Space ≃ₜ s.Space)
    (i : A.ActivePart) :
    ∃ Ω : CyclicPerm V, Ω.bar = A.apexSegregation.boundary i ∧
      IsNaturalOrderFrom (ψ ∘ A.segregation.point) Ω (subBd (ψ '' A.segregation.disc i.val)) := by
  let : T2Space A.Space := A.hausdorff
  let : T2Space A.portrayal.S := A.portrayal.isSurface.2.1
  let : T2Space s.Space := ψ.symm.isEmbedding.t2Space
  have hDisc := isClosedDisc_image ψ (A.segregation.disc_closed i.val i.property)
  have hBd : IsOArc (subBd (ψ '' A.segregation.disc i.val)) := by
    rw [subBd_eq_frontier, GM11.IsClosedDisc.frontier_eq_discBd (surfaceKind_closed s) hDisc]
    exact hDisc.isOArc_discBd
  obtain ⟨e⟩ := hBd
  have hInj : InjOn (ψ ∘ A.segregation.point) (A.apexSegregation.boundary i) :=
    ψ.injective.injOn.comp (A.segregation.point_injective.mono (A.boundary_subset_nodeLabels i))
      (mapsTo_image _ _)
  have hPoints (x : V) (hx : x ∈ A.apexSegregation.boundary i) :
      (ψ ∘ A.segregation.point) x ∈ subBd (ψ '' A.segregation.disc i.val) := by
    rw [subBd_image]
    apply mem_image_of_mem
    cases hi : i.val with
    | none =>
      change x ∈ linkedPartBoundary A.portrayal i.val at hx
      simp [hi, linkedPartBoundary] at hx
    | some j =>
      change x ∈ linkedPartBoundary A.portrayal i.val at hx
      rw [hi] at hx
      obtain ⟨n, hn, rfl⟩ := A.portrayal.mem_gammaImage_iff.mp hx
      have hN := portrayalPartNodes_subset A.portrayal j hn.1
      have hD := portrayalPartDisc_isClosedDisc A.portrayal A.cap j
      rw [A.segregation.disc_eq, A.segregation.point_eq _ hN, subBd_eq_frontier,
        GM11.IsClosedDisc.frontier_eq_discBd A.cap.isClosedSurface hD.1]
      exact hD.2.2 (mem_image_of_mem _ hn.1)
  by_cases hB : (A.apexSegregation.boundary i).Nonempty
  · obtain ⟨Ω, he, hAgree⟩ := exists_cyclicPerm_agrees_of_injOn e
      (ψ ∘ A.segregation.point) (toFinite _) hB hInj hPoints
    exact ⟨Ω, he, ⟨⟨e⟩, e, hAgree⟩⟩
  · have hempty := not_nonempty_iff_eq_empty.mp hB
    have hΩ : (GM09.emptyCyclicPerm : CyclicPerm V).bar = A.apexSegregation.boundary i := hempty.symm
    refine ⟨GM09.emptyCyclicPerm, hΩ, ⟨⟨e⟩, e, fun _ hx => hx.elim, ?_⟩⟩
    intro x y z h
    exact ((CyclicPerm.isClockwise3_iff.mp h).2.2.2.1 : x ∈ (∅ : Set V)).elim

private theorem mapped_discInt (s : SurfaceKind) (ψ : A.Space ≃ₜ s.Space) (B : Set A.Space) :
    discInt (ψ '' B) = ψ '' discInt B := by
  rw [discInt, discBd_image ψ.isEmbedding, ← image_sdiff ψ.injective]
  rfl

private theorem exists_ordinary_repr (s : SurfaceKind) (ψ : A.Space ≃ₜ s.Space)
    (i : A.ActivePart) (hi : i ∈ A.ordinaryParts) :
    let P := A.linkedDrawing s ψ
    let B := A.apexSegregation.boundary i
    ∃ r ∈ P.drawing.drawing.A,
      (∃ x, B = {x} ∧ r = {ψ (A.segregation.point x)}) ∨
      (B.ncard = 2 ∧ ∀ e, P.owner e = i → r = (P.drawing.edge e).val) ∨
      (B.ncard = 3 ∧ r ∈ P.drawing.drawing.R ∧
        r ⊆ ψ '' A.segregation.disc i.val ∧
        frontier r = ⋃ e, ⋃ (_ : P.owner e = i), closure (P.drawing.edge e).val) := by
  classical
  let P := A.linkedDrawing s ψ
  obtain ⟨c, rfl⟩ := hi
  let i : A.ActivePart := ⟨some (.inl c), Or.inl ⟨_, rfl⟩⟩
  let B := A.apexSegregation.boundary i
  have hB := A.segregation.ordinary c
  have hBig : B.ncard ≤ 3 := hB.2.1
  have hSmall : 1 ≤ B.ncard := (ncard_pos (toFinite _)).mpr hB.1
  by_cases hOne : B.ncard = 1
  · obtain ⟨x, hx⟩ := ncard_eq_one.mp hOne
    have hx' : x ∈ B := hx.symm ▸ mem_singleton x
    let xv : A.boundaryLabels := ⟨x, (A.boundaryLabels_iff x).mpr
      ⟨i, ⟨c, rfl⟩, hx'⟩⟩
    refine ⟨{ψ (A.segregation.point x)}, Or.inl (Or.inl ⟨_, ?_, rfl⟩), Or.inl ⟨x, hx, rfl⟩⟩
    exact (A.point_drawn s ψ xv).symm ▸ (P.drawing.vertex xv).property
  by_cases hTwo : B.ncard = 2
  · obtain ⟨x, y, hxy, hBxy⟩ := ncard_eq_two.mp hTwo
    have hx : x ∈ B := hBxy.symm ▸ mem_insert _ _
    have hy : y ∈ B := hBxy.symm ▸ mem_insert_of_mem _ rfl
    let xv : P.vertices := ⟨x, (P.vertex_mem x).mpr ⟨i, ⟨c, rfl⟩, hx⟩⟩
    let yv : P.vertices := ⟨y, (P.vertex_mem y).mpr ⟨i, ⟨c, rfl⟩, hy⟩⟩
    have hne : xv ≠ yv := fun h => hxy (congrArg Subtype.val h)
    obtain ⟨e, he, hUnique⟩ := P.each_pair xv yv (show i ∈ A.ordinaryParts from ⟨c, rfl⟩) hx hy hne
    refine ⟨(P.drawing.edge e).val, Or.inl (Or.inr (P.drawing.edge e).property),
      Or.inr (Or.inl ⟨hTwo, ?_⟩)⟩
    intro f hf
    change P.owner f = i at hf
    have hu : (P.graph.left f).val ∈ ({x, y} : Set V) := by
      rw [← hBxy]
      change (P.graph.left f).val ∈ A.apexSegregation.boundary i
      rw [← hf]
      exact (P.ends f).1
    have hv : (P.graph.right f).val ∈ ({x, y} : Set V) := by
      rw [← hBxy]
      change (P.graph.right f).val ∈ A.apexSegregation.boundary i
      rw [← hf]
      exact (P.ends f).2
    have hPair : s(P.graph.left f, P.graph.right f) = s(xv,yv) := by
      rcases hu with h₁ | h₁ <;> rcases hv with h₂ | h₂
      · exact (P.graph.loopless f (Subtype.ext (h₁.trans h₂.symm))).elim
      · exact Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext h₁, Subtype.ext h₂⟩)
      · exact (P.graph.loopless f (Subtype.ext (h₁.trans h₂.symm))).elim
    rw [hUnique f ⟨hf, hPair⟩]
  have hThree : B.ncard = 3 := by omega
  let Δ := A.segregation.disc i.val
  obtain ⟨hR, hFront⟩ := A.ordinaryCellRegion c (ge_of_eq hThree)
  let r := ψ '' discInt Δ
  have hr : r ∈ P.drawing.drawing.R := by
    change r ∈ (mapDrawingHomeo ψ A.drawing).R
    rw [map_R]
    exact mem_image_of_mem _ hR
  refine ⟨r, Or.inr hr, Or.inr (Or.inr ⟨hThree, hr, image_mono (discInt_subset _), ?_⟩)⟩
  change frontier (ψ '' discInt Δ) = _
  rw [← ψ.image_frontier, hFront, image_iUnion]
  congr 1
  funext e
  rw [image_iUnion]
  have hOwner : ((A.ordinaryEdge e).cell = c) ↔ P.owner e = i := by
    constructor
    · intro h
      change (A.ordinaryEdge e).owner = i
      apply Subtype.ext
      change some (Sum.inl (A.ordinaryEdge e).cell) = some (Sum.inl c)
      rw [h]
    · intro h
      exact Sum.inl.inj (Option.some.inj (congrArg Subtype.val h))
  rw [iUnion_congr_Prop hOwner]
  intro _
  change ψ '' closure e.val = closure (ψ '' e.val)
  exact ψ.image_closure _

/-- Geometric placement of all ordinary and exceptional societies of
the capped arrangement, with independent geometric witnesses for each part. -/
theorem exists_placed (s : SurfaceKind) (ψ : A.Space ≃ₜ s.Space) :
    ∃ P : A.apexSegregation.Placed A.ordinaryParts s,
      P.toLinkedDrawing = A.linkedDrawing s ψ ∧
      (∀ i, P.disc i = ψ '' A.segregation.disc i.val) ∧
      P.point = ψ ∘ A.segregation.point ∧
      ∀ i (hi : i ∉ A.ordinaryParts), P.repr i = ψ '' (A.vortexFace ⟨i.val,
        (A.nonordinary_iff_exceptional i).mp hi⟩).val := by
  classical
  let : T2Space A.Space := A.hausdorff
  let P := A.linkedDrawing s ψ
  choose Ω hΩ hOrders using exists_natural_placedOrder A s ψ
  have repr (i : A.ActivePart) : ∃ r ∈ P.drawing.drawing.A,
      (i ∈ A.ordinaryParts →
        (∃ x, A.apexSegregation.boundary i = {x} ∧ r = {ψ (A.segregation.point x)}) ∨
        ((A.apexSegregation.boundary i).ncard = 2 ∧ ∀ e, P.owner e = i → r = (P.drawing.edge e).val) ∨
        ((A.apexSegregation.boundary i).ncard = 3 ∧ r ∈ P.drawing.drawing.R ∧
          r ⊆ ψ '' A.segregation.disc i.val ∧
          frontier r = ⋃ e, ⋃ (_ : P.owner e = i), closure (P.drawing.edge e).val)) ∧
      (∀ hi : i ∉ A.ordinaryParts, r = ψ '' (A.vortexFace ⟨i.val,
        (A.nonordinary_iff_exceptional i).mp hi⟩).val) := by
    by_cases hi : i ∈ A.ordinaryParts
    · obtain ⟨r, hr, h⟩ := exists_ordinary_repr A s ψ i hi
      exact ⟨r, hr, fun _ => h, fun h' => (h' hi).elim⟩
    · let F := A.vortexFace ⟨i.val, (A.nonordinary_iff_exceptional i).mp hi⟩
      have hR : ψ '' F.val ∈ P.drawing.drawing.R := by
        change ψ '' F.val ∈ (mapDrawingHomeo ψ A.drawing).R
        rw [map_R]
        exact mem_image_of_mem _ F.property
      exact ⟨_, Or.inr hR, fun h => (hi h).elim, fun _ => rfl⟩
  choose r hr hOrd hVortex using repr
  refine ⟨{
    toLinkedDrawing := P
    disc := fun i => ψ '' A.segregation.disc i.val
    point := ψ ∘ A.segregation.point
    order := Ω
    covers_vertices := A.apexSegregation_covers_vertices
    disc_closed := fun i => isClosedDisc_image ψ (A.segregation.disc_closed i.val i.property)
    boundary_eq := hΩ
    boundary_points := ?_
    natural_order := hOrders
    disc_inter := ?_
    point_injective := ?_
    point_drawn := A.point_drawn s ψ
    edge_inside := ?_
    linked_connected := fun i hi => (A.ordinaryParts_linked i hi).1
    linked := fun i hi => (A.ordinaryParts_linked i hi).2
    repr := r
    atom := hr
    repr_ordinary := hOrd
    repr_distinguished := ?_ }, rfl, fun _ => rfl, rfl, hVortex⟩
  · intro i
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨_, _, h⟩ := hOrders i
    exact h.1 x ((hΩ i).symm ▸ hx)
  · intro i j hij
    rw [← image_inter ψ.injective, A.segregation.disc_inter _ _
      (fun h => hij (Subtype.ext h)), image_image]
    exact Subset.rfl
  · intro x hx y hy he
    obtain ⟨i, hxi⟩ := mem_iUnion.mp hx
    obtain ⟨j, hyj⟩ := mem_iUnion.mp hy
    exact A.segregation.point_injective (A.boundary_subset_nodeLabels i hxi)
      (A.boundary_subset_nodeLabels j hyj) (ψ.injective he)
  · intro e
    change closure (ψ '' e.val) ⊆
      ψ '' A.segregation.disc (some (.inl (A.ordinaryEdge e).cell))
    rw [← ψ.image_closure]
    exact image_mono (closure_minimal (A.ordinaryEdge e).inside
      (A.segregation.disc_closed _ (Or.inl ⟨_, rfl⟩)).isClosed)
  · intro i hi
    let j : exceptionalPortrayalParts A.portrayal :=
      ⟨i.val, (A.nonordinary_iff_exceptional i).mp hi⟩
    let F := A.vortexFace j
    rw [hVortex i hi, mapped_discInt]
    have hR : ψ '' F.val ∈ (mapDrawingHomeo ψ A.drawing).R := by
      rw [map_R]
      exact mem_image_of_mem _ F.property
    exact ⟨hR, image_mono (A.vortexInterior j)⟩

end CappedArrangement

/-- In the placed version of Theorem 28 the input order is doubled so
that conformality is preserved by replacing the edge representatives. -/
theorem dt2014_28Placed : DT2014_28Placed := by
  obtain ⟨p, k, h⟩ := exists_cappedArrangement
  refine ⟨k, 2 * (2 * p + 2), ?_⟩
  intro φ _ hφPos
  obtain ⟨Θ, α, hΘ, h⟩ := h (fun a => 2 * φ a)
  refine ⟨Θ, α, hΘ, ?_⟩
  intro V _ G T hOrder hNo
  obtain ⟨A, hWidth, hNum, hApices, hDouble, hSpacing⟩ :=
    h G T.order T.orientation T.tangle hOrder hNo
  let : TopologicalSpace A.Space := A.topology
  let : T2Space A.Space := A.hausdorff
  obtain ⟨s, ⟨ψ⟩⟩ := surfaceKind_of_model A.surfaceModel
  let : T2Space s.Space := ψ.symm.isEmbedding.t2Space
  have hPart : Finite A.ActivePart := by
    let : Finite (Option (PortrayalPart A.portrayal)) := A.segregation.finite_parts
    infer_instance
  obtain ⟨P, hDraw, hDisc, hPoint, hRepr⟩ := A.exists_placed s ψ
  let n := φ A.apices.ncard
  have hPos : 1 ≤ n := hφPos _
  have hOrder' : n ≤ A.order := by omega
  let m := fun a b : Set s.Space => A.dist (ψ.symm '' a) (ψ.symm '' b)
  have hMapped : HasTangleMetric (A.linkedDrawing s ψ).drawing.drawing A.order
      (A.linkedRespectful s ψ).orientation m := hasTangleMetric_map ψ A.drawing A.metric
  have hMetric := GM12.HasTangleMetric.truncation hMapped hPos hOrder'
  let τ : RespectfulTangle (A.linkedDrawing s ψ).drawing.drawing :=
    ⟨n, truncation (A.linkedRespectful s ψ).orientation n, hMetric.1.2.1, hMetric.1.2.2⟩
  obtain ⟨M, hRoot, hOwn, hConformal⟩ := A.exists_owned_conformalModel s ψ τ hDouble
    (fun _ h => h.1)
  have hMin : MinorModel (A.linkedDrawing s ψ).graph.underlying (delete G A.apices) := by
    let D := A.linkedDrawing s ψ
    let H := A.minorAfterDeletingApices
    refine ⟨H.bag ∘ A.vertexLabelEquiv, fun _ => H.connected _, fun _ _ h =>
      H.disjoint (A.vertexLabelEquiv.injective.ne h), ?_⟩
    intro x y hAdj
    apply H.contact
    have hCases : x ≠ y ∧ ((∃ e, D.graph.left e = x ∧ D.graph.right e = y) ∨
      (∃ e, D.graph.left e = y ∧ D.graph.right e = x)) := hAdj
    have hEnds (e : D.Edge) :
        closure e.val ∩ A.drawing.V =
          {(A.vertexLabelEquiv (D.graph.left e)).val, (A.vertexLabelEquiv (D.graph.right e)).val} :=
      (A.ordinaryEdge e).ends
    rcases hCases with ⟨hne, ⟨e, he₁, he₂⟩ | ⟨e, he₁, he₂⟩⟩
    · exact ⟨A.vertexLabelEquiv.injective.ne hne, e.val, e.property,
        (A.vertexLabelEquiv x).property, (A.vertexLabelEquiv y).property, by rw [hEnds, he₁, he₂]⟩
    · exact ⟨A.vertexLabelEquiv.injective.ne hne, e.val, e.property,
        (A.vertexLabelEquiv x).property, (A.vertexLabelEquiv y).property, by rw [hEnds, he₁, he₂, pair_comm]⟩
  have pack (D : A.apexSegregation.LinkedDrawing A.ordinaryParts s)
      (P : A.apexSegregation.Placed A.ordinaryParts s)
      (he : P.toLinkedDrawing = D)
      (hDisc : ∀ i, P.disc i = ψ '' A.segregation.disc i.val)
      (hPoint : P.point = ψ ∘ A.segregation.point)
      (hRepr : ∀ i (hi : i ∉ A.ordinaryParts),
        P.repr i = ψ '' (A.vortexFace ⟨i.val, (A.nonordinary_iff_exceptional i).mp hi⟩).val)
      (τ : RespectfulTangle D.drawing.drawing)
      (hτ : τ.order = n)
      (hMet : HasTangleMetric D.drawing.drawing τ.order τ.orientation
        (fun a b => min (m a b) n))
      (M : HostDrawingRepresentatives ((asHypergraph G).deleteVertices A.apices) D.drawing.drawing)
      (hRoot : ∀ x : D.vertices, x.val ∈ M.bag (D.drawing.vertex x))
      (hOwn : ∀ e : D.Edge, M.edge (D.drawing.edge e) ∈
        (A.apexSegregation.society (D.owner e)).edgeSet)
      (hConformal : M.ConformalWithHost T τ)
      (hMin : MinorModel D.graph.underlying (delete G A.apices)) :
      ∃ C : DT2014PlacedArrangement G T k (2 * (2 * p + 2)), C.apices.ncard ≤ α ∧
        φ C.apices.ncard ≤ C.respectful.order ∧ φ C.apices.ncard ≤ C.spacing := by
    subst D
    refine ⟨{
        surface := s
        t2 := inferInstance
        connected := surfaceKind_connected s
        closed_surface := surfaceKind_closed s
        apices := A.apices
        Index := A.ActivePart
        finiteIndex := hPart
        segregation := A.apexSegregation
        ordinary := A.ordinaryParts
        placed := P
        distinguished_bound := A.ncard_nonordinary.trans_le hNum
        cellular := hMet.1.1
        respectful := τ
        metric := fun a b => min (m a b) n
        has_metric := hMet
        spacing := n
        separated := ?_
        depth := ?_
        model := M
        model_root := hRoot
        model_owner := hOwn
        conformal := hConformal
        minor := hMin }, hApices, hτ.ge, le_rfl⟩
    · intro i hi j hj hij
      let i' : exceptionalPortrayalParts A.portrayal := ⟨i.val, (A.nonordinary_iff_exceptional i).mp hi⟩
      let j' : exceptionalPortrayalParts A.portrayal := ⟨j.val, (A.nonordinary_iff_exceptional j).mp hj⟩
      have hne : i' ≠ j' := fun he => hij (Subtype.ext
        (congrArg (fun u : exceptionalPortrayalParts A.portrayal => u.val) he))
      change n ≤ min (m (P.repr i) (P.repr j)) n
      apply le_min _ le_rfl
      rw [hRepr i hi, hRepr j hj]
      change n ≤ A.dist (ψ.symm '' (ψ '' (A.vortexFace i').val))
        (ψ.symm '' (ψ '' (A.vortexFace j').val))
      rw [symm_image_image, symm_image_image]
      exact hOrder'.trans (hSpacing i' j' hne)
    · intro i hi
      obtain ⟨Ω, hΩ, hNatural, hBound⟩ := A.cuffDepth ψ i hi
      refine ⟨Ω, hΩ, ?_, ?_⟩
      · rwa [hPoint, hDisc]
      · intro B C hB hC hBC l L hL
        exact (hBound B C hB hC hBC l L hL).trans (by omega)
  exact pack _ P hDraw hDisc hPoint hRepr τ rfl hMetric M hRoot hOwn hConformal hMin

end Paper2.Integration
