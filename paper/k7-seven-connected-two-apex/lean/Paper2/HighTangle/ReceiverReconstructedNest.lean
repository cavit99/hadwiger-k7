module

public import Paper2.HighTangle.Society
public import Paper2.HighTangle.CleanDiscWalks
public import GraphMinor.GM09.RuralClean
public import GraphMinor.Planar.Defs
import GraphMinor.GM09.CircleCut
import GraphMinor.GM09.Basic
import GraphMinor.GM16.AnnulusPresentation
import GraphMinor.GM16.DiscPlaneCoordinates
import GraphMinor.GM16.DrawingTransportIso

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface SimpleGraph

variable {V E : Type}

private theorem receiver_labelled_walk {H : SimpleGraph V} {K : Graph V (Sym2 V)} {x y : V}
    (W : H.Walk x y) (vertices : ∀ v ∈ W.support, v ∈ K.vertexSet)
    (edges : ∀ ⦃u v : V⦄, s(u, v) ∈ W.edges → H.Adj u v → K.IsLink s(u, v) u v) :
    ∃ P : GraphWalk K x y, P.support = W.support ∧ P.edges = W.edges := by
  induction W with
  | nil => exact ⟨.nil (vertices _ (List.mem_singleton_self _)), rfl, rfl⟩
  | @cons u v _ h tail ih =>
    obtain ⟨P, hp, he⟩ := ih
      (fun w hw => vertices w (List.mem_cons_of_mem _ hw))
      (by intro a b e h'; exact edges (List.mem_cons_of_mem _ e) h')
    exact ⟨.cons (edges (List.mem_cons_self ..) h) P,
      congrArg (List.cons u) hp, congrArg (List.cons (s(u, v))) he⟩

/-- A simple walk transfers to a labelled path with the same vertex and
edge sets in any multigraph containing its vertices and links. -/
theorem receiver_path_of_walk {H : SimpleGraph V} {K : Graph V (Sym2 V)} {x y : V}
    (W : H.Walk x y) (path : W.IsPath) (vertices : ∀ v ∈ W.support, v ∈ K.vertexSet)
    (edges : ∀ ⦃u v : V⦄, s(u, v) ∈ W.edges → H.Adj u v → K.IsLink s(u, v) u v) :
    ∃ P : Graph V (Sym2 V), IsGraphPathWithEnds K P x y ∧
      P.vertexSet = {v | v ∈ W.support} ∧ P.edgeSet = {e | e ∈ W.edges} := by
  obtain ⟨P, pV, pE⟩ := receiver_labelled_walk W vertices edges
  have simple : P.IsSimple := by
    rw [GraphWalk.IsSimple, pV]
    exact path.support_nodup
  exact ⟨walkSubgraph P, isGraphPathWithEnds_walkSubgraph simple,
    (vertexSet_walkSubgraph P).trans (by rw [pV]), (edgeSet_walkSubgraph P).trans (by rw [pE])⟩

/-- A simple cycle gives a circuit with the original vertex and edge
labels in any multigraph containing those same links. -/
theorem receiver_circuit_of_cycle {H : SimpleGraph V} {K : Graph V (Sym2 V)} {x : V}
    (W : H.Walk x x) (cycle : W.IsCycle) (vertices : ∀ v ∈ W.support, v ∈ K.vertexSet)
    (edges : ∀ ⦃u v : V⦄, s(u, v) ∈ W.edges → H.Adj u v → K.IsLink s(u, v) u v) :
    ∃ C : Graph V (Sym2 V), IsGraphCircuit K C ∧
      C.vertexSet = {v | v ∈ W.support} ∧ C.edgeSet = {e | e ∈ W.edges} := by
  obtain ⟨P, pV, pE⟩ := receiver_labelled_walk W vertices edges
  obtain ⟨Q, qV, qE⟩ := exists_walk_walkSubgraph P
  have simple : Q.IsSimpleClosed := by
    rw [GraphWalk.IsSimpleClosed, qV, qE, pV, pE]
    exact ⟨cycle.support_nodup, cycle.isTrail.edges_nodup⟩
  have length : 0 < Q.length := by
    rw [GraphWalk.length, qE, pE, Walk.length_edges]
    exact (by decide : 0 < 3).trans_le cycle.three_le_length
  have ve : (walkSubgraph P).vertexSet = {v | v ∈ P.support} := vertexSet_walkSubgraph P
  have ee : (walkSubgraph P).edgeSet = {e | e ∈ P.edges} := edgeSet_walkSubgraph P
  exact ⟨walkSubgraph P, ⟨walkSubgraph_le P, x, Q, simple, length, qV.symm ▸ ve, qE.symm ▸ ee⟩,
    pV ▸ ve, pE ▸ ee⟩

/-- A relabelled walk subgraph has exactly the original walk trace when
the vertices and closed edge arcs have their original positions. -/
theorem receiver_exact_walk_trace {X U : Type} [TopologicalSpace X] [T1Space X]
    {H : SimpleGraph U} (D : SurfaceGraphDrawing X H) (f : U ↪ V)
    {K C : Graph V (Sym2 V)} (Γ : GraphDrawing K X) (below : C ≤ K) {x y : U} (W : H.Walk x y)
    (vertices : C.vertexSet = f '' {v | v ∈ W.support})
    (edges : C.edgeSet = Sym2.map f '' {e | e ∈ W.edges})
    (points : ∀ v : K.vertexSet, ∃ u, f u = v.val ∧ (Γ.iso.vertexEquiv v).val = D.vertexPoint u)
    (arcs : ∀ e : K.edgeSet, ∃ t : H.edgeSet, Sym2.map f t.val = e.val ∧
      closure (Γ.iso.edgeEquiv e).val = closure (D.edge t).val) :
    graphDrawingSubgraphU Γ C = (GM11.walkDrawing D.drawing (D.walk W)).U := by
  classical
  have registerV (u : U) (hu : u ∈ W.support) : graphDrawingVertexSet Γ (f u) = {D.vertexPoint u} := by
    have hv : f u ∈ K.vertexSet := below.vertexSet_mono (vertices.symm ▸ mem_image_of_mem f hu)
    obtain ⟨w, eq, point⟩ := points ⟨f u, hv⟩
    rw [graphDrawingVertexSet_eq_singleton Γ hv, point, f.injective eq]
  have registerE (e : Sym2 U) (he : e ∈ W.edges) :
      closure (graphDrawingEdgeSet Γ (Sym2.map f e)) = closure (D.edgePoint e) := by
    have hf : Sym2.map f e ∈ K.edgeSet := below.edgeSet_mono (edges.symm ▸ mem_image_of_mem _ he)
    obtain ⟨t, eq, arc⟩ := arcs ⟨Sym2.map f e, hf⟩
    have hte : t = ⟨e, W.edges_subset_edgeSet he⟩ := Subtype.ext (Sym2.map.injective f.injective eq)
    rw [graphDrawingEdgeSet_eq Γ hf, arc, hte, SurfaceGraphDrawing.edgePoint,
      dite_eq_left (W.edges_subset_edgeSet he)]
  ext z
  rw [GM11.mem_walkDrawing_U, D.walk_support, D.walk_edges]
  simp only [graphDrawingSubgraphU, mem_union, mem_iUnion]
  constructor
  · rintro (⟨v, hv, hz⟩ | ⟨e, he, hz⟩)
    · obtain ⟨u, hu, rfl⟩ := vertices ▸ hv
      exact Or.inl (List.mem_map.2 ⟨u, hu, (mem_singleton_iff.1 (registerV u hu ▸ hz)).symm⟩)
    · obtain ⟨t, ht, rfl⟩ := edges ▸ he
      exact Or.inr ⟨D.edgePoint t, List.mem_map.2 ⟨t, ht, rfl⟩, registerE t ht ▸ hz⟩
  · rintro (hv | ⟨e, he, hz⟩)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact Or.inl ⟨f u, vertices.symm ▸ mem_image_of_mem f hu, (registerV u hu).symm ▸ mem_singleton _⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      exact Or.inr ⟨Sym2.map f t, edges.symm ▸ mem_image_of_mem _ ht, (registerE t ht).symm ▸ hz⟩

/-- Register all the graph vertices on a disc boundary in the clockwise
order of that boundary. -/
theorem receiver_clockwise_boundary_order {K : Graph V E}
    (Γ : GraphDrawing K EuclideanPlane) (finite : K.vertexSet.Finite)
    {A : Set EuclideanPlane} (disc : IsClosedDisc A) :
    ∃ Ω : CyclicPerm V, Ω.bar = {v ∈ K.vertexSet | vertexPt Γ v ∈ subBd A} ∧
      ∃ φ : Circle ≃ₜ subBd A, IsClockwiseDiscHomeo A φ ∧
        DrawingAgreesWithOArcHomeo Γ Ω (subBd A) φ := by
  obtain ⟨φ, clockwise⟩ := exists_isClockwiseDiscHomeo disc
  let rim := {v ∈ K.vertexSet | vertexPt Γ v ∈ subBd A}
  have sub : rim ⊆ K.vertexSet := inter_subset_left
  obtain ⟨Ω, bar, agree, _⟩ := exists_cyclicPerm_of_oArc Γ φ sub
    (finite.subset sub) (fun _ h => h.2)
  exact ⟨Ω, bar, φ, clockwise, agree⟩

/-- The exact drawn annulus determines both cyclic orders and gives a
rural presentation with the original drawing and discs. -/
theorem receiver_registered_presentation {K : Graph V E}
    (Γ : GraphDrawing K EuclideanPlane) (finiteV : K.vertexSet.Finite) (finiteE : K.edgeSet.Finite)
    {A B : Set EuclideanPlane} (outer : IsClosedDisc A) (inner : IsClosedDisc B)
    (contained : B ⊆ A) (drawing : Γ.drawing.U ⊆ A \ interior B) :
    ∃ (Ω Ω₀ : CyclicPerm V)
      (h : Ω.bar ⊆ K.vertexSet) (h₀ : Ω₀.bar ⊆ K.vertexSet),
      Ω.bar = {v ∈ K.vertexSet | vertexPt Γ v ∈ subBd A} ∧
      Ω₀.bar = {v ∈ K.vertexSet | vertexPt Γ v ∈ subBd B} ∧
      ∃ P : Presentation (⟨K, Ω, Ω₀, finiteV, finiteE, h, h₀⟩ : Neighborhood V E),
        P.Γ = Γ ∧ P.Δ = A ∧ P.Δ₀ = B := by
  obtain ⟨Ω, bar, chart⟩ := receiver_clockwise_boundary_order Γ finiteV outer
  obtain ⟨Ω₀, bar₀, chart₀⟩ := receiver_clockwise_boundary_order Γ finiteV inner
  refine ⟨Ω, Ω₀, bar.symm ▸ inter_subset_left, bar₀.symm ▸ inter_subset_left, bar, bar₀, ?_⟩
  refine ⟨⟨Γ, A, B, outer, contained, drawing, ?_, ?_, chart, Or.inr ⟨inner, chart₀⟩⟩,
    rfl, rfl, rfl⟩
  · intro v hv
    rw [vertexSet_eq_vertexPt Γ hv, singleton_subset_iff, bar]
    exact ⟨fun h => ⟨hv, h⟩, And.right⟩
  · intro v hv
    rw [vertexSet_eq_vertexPt Γ hv, singleton_subset_iff, bar₀]
    exact ⟨fun h => ⟨hv, h⟩, And.right⟩

/-- The plane presentation of a drawn annulus retains the vertex and edge
labels, as well as the exact images of the selected circuits. -/
theorem receiver_annular_presentation {X : Type} [TopologicalSpace X] [T2Space X]
    [CompactSpace X] [Nonempty X] {K : Graph V E} (Γ : GraphDrawing K X)
    {A B : Set X} (outer : IsClosedDisc A) (inner : IsClosedDisc B)
    (contained : B ⊆ A) (drawing : Γ.drawing.U ⊆ A \ discInt B) :
    ∃ (Ω Ω₀ : CyclicPerm V) (h : Ω.bar ⊆ K.vertexSet) (h₀ : Ω₀.bar ⊆ K.vertexSet)
      (P : Presentation (⟨K, Ω, Ω₀, Γ.finite_V, Γ.finite_E, h, h₀⟩ : Neighborhood V E))
      (f : X → EuclideanPlane) (g : EuclideanPlane → X),
      Ω.bar = {v | ∃ hv : v ∈ K.vertexSet, (Γ.iso.vertexEquiv ⟨v, hv⟩).val ∈ discBd A} ∧
      Ω₀.bar = {v | ∃ hv : v ∈ K.vertexSet, (Γ.iso.vertexEquiv ⟨v, hv⟩).val ∈ discBd B} ∧
      Continuous f ∧ InjOn f A ∧ ContinuousOn g (f '' A) ∧ LeftInvOn g f A ∧
      P.Δ = f '' A ∧ P.Δ₀ = f '' B ∧
      (∀ v : K.vertexSet, (P.Γ.iso.vertexEquiv v).val = f (Γ.iso.vertexEquiv v).val) ∧
      (∀ C ⊆ A, IsClosedDisc C → IsClosedDisc (f '' C) ∧ subBd (f '' C) = f '' discBd C) ∧
      ∀ C ≤ K, graphDrawingSubgraphU P.Γ C = f '' graphDrawingSubgraphU Γ C := by
  obtain ⟨f, g, hf, hi, hg, hgf, discs⟩ := GM16.exists_plane_disc_coordinates outer
  have inside : Γ.drawing.U ⊆ A := drawing.trans sdiff_subset
  obtain ⟨Γ', support, _, pts, edges⟩ := GM16.exists_graphDrawing_transport Γ.drawing hf (hi.mono inside)
  let Δ := GraphDrawing.ofIso Γ.iso Γ'
  have dp (v : K.vertexSet) : (Δ.iso.vertexEquiv v).val = f (Γ.iso.vertexEquiv v).val :=
    pts (Γ.iso.vertexEquiv v)
  have de (e : K.edgeSet) : (Δ.iso.edgeEquiv e).val = f '' (Γ.iso.edgeEquiv e).val :=
    edges (Γ.iso.edgeEquiv e)
  obtain ⟨aDisc, aBd⟩ := discs A Subset.rfl outer
  obtain ⟨bDisc, bBd⟩ := discs B contained inner
  have drawn : Δ.drawing.U ⊆ f '' A \ interior (f '' B) := by
    change Γ'.drawing.U ⊆ _
    rw [support]
    rintro _ ⟨z, hz, rfl⟩
    refine ⟨mem_image_of_mem f (inside hz), ?_⟩
    intro h
    obtain ⟨w, hw, he⟩ := interior_subset h
    have eq := hi (contained hw) (inside hz) he
    have zB : z ∈ B := eq ▸ hw
    apply (drawing hz).2
    refine ⟨zB, ?_⟩
    intro hzBd
    have bd : f z ∈ frontier (f '' B) :=
      GraphMinor.GM11.subBd_eq_frontier (f '' B) ▸ bBd.symm ▸ mem_image_of_mem f hzBd
    exact bd.2 h
  obtain ⟨Ω, Ω₀, h, h₀, bar, bar₀, P, hΓ, hA, hB⟩ :=
    receiver_registered_presentation Δ Γ.finite_V Γ.finite_E aDisc bDisc (image_mono contained) drawn
  have boundary {D : Set X} (sub : D ⊆ A) (hd : subBd (f '' D) = f '' discBd D) :
      {v ∈ K.vertexSet | vertexPt Δ v ∈ subBd (f '' D)} =
        {v | ∃ hv : v ∈ K.vertexSet, (Γ.iso.vertexEquiv ⟨v, hv⟩).val ∈ discBd D} := by
    ext v
    constructor
    · rintro ⟨hv, hb⟩
      rw [← vertexEquiv_eq_vertexPt Δ ⟨v, hv⟩, dp, hd] at hb
      obtain ⟨w, hw, eq⟩ := hb
      have same := hi (sub (discBd_subset D hw))
        (inside (Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v, hv⟩).2)) eq
      exact ⟨hv, same ▸ hw⟩
    · rintro ⟨hv, hb⟩
      refine ⟨hv, ?_⟩
      rw [← vertexEquiv_eq_vertexPt Δ ⟨v, hv⟩, dp, hd]
      exact mem_image_of_mem f hb
  refine ⟨Ω, Ω₀, h, h₀, P, f, g, bar.trans (boundary Subset.rfl aBd),
    bar₀.trans (boundary contained bBd), hf, hi, hg, hgf, hA, hB, ?_, discs, ?_⟩
  · rw [hΓ]
    exact dp
  · intro C hC
    rw [hΓ]
    have vImage (v : V) (hv : v ∈ C.vertexSet) :
        graphDrawingVertexSet Δ v = f '' graphDrawingVertexSet Γ v := by
      have h := hC.vertexSet_mono hv
      rw [graphDrawingVertexSet_eq_singleton Δ h, graphDrawingVertexSet_eq_singleton Γ h, dp,
        image_singleton]
    have eImage (e : E) (he : e ∈ C.edgeSet) :
        closure (graphDrawingEdgeSet Δ e) = f '' closure (graphDrawingEdgeSet Γ e) := by
      have h := hC.edgeSet_mono he
      rw [graphDrawingEdgeSet_eq Δ h, graphDrawingEdgeSet_eq Γ h, de]
      exact subset_antisymm (closure_minimal (image_mono subset_closure)
        (isClosed_closure.isCompact.image hf).isClosed) (image_closure_subset_closure_image hf)
    simp only [graphDrawingSubgraphU, image_union, image_iUnion]
    exact congrArg₂ (· ∪ ·) (iUnion_congr (fun v => iUnion_congr (vImage v)))
      (iUnion_congr (fun e => iUnion_congr (eImage e)))

/-- Pull the outer order of the plane annulus presentation back to the
same on-surface boundary labels, without choosing a new orientation. -/
theorem receiver_pull_back_outer_order {X : Type} [TopologicalSpace X]
    {N : Neighborhood V E} (P : Presentation N) {A : Set X}
    {f : X → EuclideanPlane} {g : EuclideanPlane → X}
    (hf : Continuous f) (hg : ContinuousOn g (f '' A)) (hgf : LeftInvOn g f A)
    (boundary : subBd P.Δ = f '' discBd A)
    (ν : V → X) (registered : ∀ v (hv : v ∈ N.Ω.bar), ν v ∈ A ∧
      (P.Γ.iso.vertexEquiv ⟨v, N.bar_subset hv⟩).val = f (ν v)) :
    ∃ ψ : Circle ≃ₜ discBd A, AgreesWithOArcHomeo ν N.Ω (discBd A) ψ := by
  have left : LeftInvOn f g (f '' A) := by
    rintro _ ⟨x, hx, rfl⟩
    exact congrArg f (hgf hx)
  have pulled : discBd A = g '' subBd P.Δ := by
    rw [boundary]
    apply subset_antisymm
    · intro x hx
      exact ⟨f x, mem_image_of_mem f hx, hgf (discBd_subset A hx)⟩
    · rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
      exact (hgf (discBd_subset A hx)).symm ▸ hx
  have contained : subBd P.Δ ⊆ f '' A := by
    rw [boundary]
    exact image_mono (discBd_subset A)
  obtain ⟨φ, _, agree⟩ := P.agrees_Δ
  obtain ⟨ψ, param⟩ := GM16.transport_circle_parametrization (D := f '' A) (F := subBd P.Δ)
    (F' := discBd A) hg hf.continuousOn left contained pulled φ
  have locate (v : V) (hv : v ∈ N.Ω.bar) {t : Circle}
      (pos : (φ t).val ∈ graphDrawingVertexSet P.Γ v) : (ψ t).val = ν v := by
    have pos' := mem_singleton_iff.1 (graphDrawingVertexSet_eq_singleton P.Γ (N.bar_subset hv) ▸ pos)
    exact (param t).trans ((congrArg g (pos'.trans (registered v hv).2)).trans (hgf (registered v hv).1))
  refine ⟨ψ, ?_, ?_⟩
  · intro v hv
    let pt := (P.Γ.iso.vertexEquiv ⟨v, N.bar_subset hv⟩).val
    have mem : pt ∈ graphDrawingVertexSet P.Γ v := ⟨N.bar_subset hv, rfl⟩
    let t := φ.symm ⟨pt, agree.1 v hv mem⟩
    have ht : (φ t).val = pt := congrArg Subtype.val (φ.apply_symm_apply _)
    exact locate v hv (ht.symm ▸ mem) ▸ (ψ t).prop
  · intro x y z h
    obtain ⟨a, b, c, hab, hbc, hca, hx, hy, hz⟩ := agree.2 x y z h
    have bars := (CyclicPerm.isClockwise3_iff.mp h).2.2.2
    exact ⟨a, b, c, hab, hbc, hca, locate x bars.1 hx, locate y bars.2.1 hy, locate z bars.2.2.1 hz⟩

/-- Under annular coordinates, exact circuit boundaries and inclusions
give a nest of the same labelled circuits. -/
theorem receiver_nest_of_disc_coordinates {X : Type} [TopologicalSpace X]
    {N : Neighborhood V E} (P : Presentation N) (Γ : GraphDrawing N.G X)
    {A B : Set X} (f : X → EuclideanPlane) (outer : P.Δ = f '' A) (inner : P.Δ₀ = f '' B)
    (coordinates : ∀ D ⊆ A, IsClosedDisc D → IsClosedDisc (f '' D) ∧ subBd (f '' D) = f '' discBd D)
    (trace : ∀ C ≤ N.G, graphDrawingSubgraphU P.Γ C = f '' graphDrawingSubgraphU Γ C)
    {r : ℕ} (C : Fin r → Graph V E) (D : Fin r → Set X)
    (circuits : ∀ i, IsGraphCircuit N.G (C i)) (apart : Pairwise fun i j => Disjoint (C i).vertexSet (C j).vertexSet)
    (closed : ∀ i, IsClosedDisc (D i)) (boundaries : ∀ i, discBd (D i) = graphDrawingSubgraphU Γ (C i))
    (between : ∀ i, B ⊆ D i ∧ D i ⊆ A) (nested : Monotone D) : N.IsNest P C := by
  refine ⟨circuits, apart, (fun i => f '' D i), ?_, ?_, fun i j h => image_mono (nested h)⟩
  · intro i
    obtain ⟨hd, hb⟩ := coordinates (D i) (between i).2 (closed i)
    exact ⟨hd, hb.trans ((congrArg (image f) (boundaries i)).trans (trace (C i) (circuits i).1).symm)⟩
  · intro i
    rw [outer, inner]
    exact ⟨image_mono (between i).1, image_mono (between i).2⟩

/-- A rural presentation of the retained part of an exterior cut gives
the required nested society when its circuits bound the stated discs. -/
theorem receiver_nested_of_exact_presentation {S T : Society V E} {N : Neighborhood V E}
    (P : Presentation N) (inner : IsClosedDisc P.Δ₀)
    (left : T.G ≤ S.G) (right : N.G ≤ S.G) (union : subgraphUnion S.G T.G N.G = S.G)
    (outerOrder : N.Ω = S.Ω) (innerOrder : N.Ω₀ = T.Ω)
    (shared : T.G.vertexSet ∩ N.G.vertexSet = T.Ω.bar)
    {r : ℕ} (C : Fin r → Graph V E) (nest : N.IsNest P C) : IsNestedSociety S r := by
  have rural : N.IsRural := ⟨P.Γ, P.Δ, P.Δ₀, P.isClosedDisc_Δ, P.Δ₀_subset_Δ, P.U_subset,
    P.mem_bd_Δ_iff, P.mem_bd_Δ₀_iff, P.agrees_Δ, P.agrees_Δ₀⟩
  exact ⟨T, N, ⟨left, right, union, outerOrder, innerOrder, shared, rural⟩, P, C, inner, nest⟩

end Paper2.HighTangle
