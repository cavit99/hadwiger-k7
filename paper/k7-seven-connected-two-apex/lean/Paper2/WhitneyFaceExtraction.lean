module

public import Paper2.SurfaceDrawingAdapter
public import Paper2.WhitneyConnectivity
public import Paper2.WhitneyCircuit
public import Paper2.RuralDrawnWalk
public import GraphMinor.GM14.WhitneyFaces
public import GraphMinor.GM11.PerimeterPull
public import GraphMinor.GM11.Walks

/-! Identify the circuit of the chosen face of the actual plane drawing. -/

@[expose] public section

namespace Paper2.WhitneyFaceExtraction

open Set Topology SimpleGraph GraphMinor Surface GM14.Whitney

abbrev Sphere := OnePoint EuclideanPlane

noncomputable def toSphere (z : ℂ) : Sphere := (complexPlane z : EuclideanPlane)

theorem toSphere_injective : Function.Injective toSphere :=
  OnePoint.coe_injective.comp complexPlane.injective

theorem toSphere_continuous : Continuous toSphere :=
  OnePoint.continuous_coe.comp complexPlane.continuous

theorem sphere_closed : IsClosedSurface Sphere :=
  (GM11.IsSphere.isClosedSurface ⟨Homeomorph.refl _⟩).1

variable {V : Type} [Finite V] {G : SimpleGraph V} {X : Set V}
variable (E : HP25.PlaneEmbedding G X)

noncomputable abbrev drawing : Drawing Sphere :=
  SurfaceDrawingAdapter.drawing E toSphere toSphere_injective toSphere_continuous

omit [Finite V] in
theorem plane_face_connected {f : Set ℂ} (hf : f ∈ E.faces) :
    IsConnected f ∧ f ⊆ E.Uᶜ := by
  obtain ⟨z, hz, rfl⟩ := hf
  exact ⟨isConnected_connectedComponentIn_iff.mpr hz, fun _ h =>
    (connectedComponentIn_subset _ _ h).2⟩

omit [Finite V] in
theorem subsets_of_same_face {f A : Set ℂ} (hf : f ∈ E.faces)
    (hA : IsPreconnected A) (hAU : A ⊆ E.Uᶜ) {z : ℂ} (hz : z ∈ f) (hzA : z ∈ A) :
    A ⊆ f := by
  obtain ⟨w, _, rfl⟩ := hf
  rw [connectedComponentIn_eq hz, ← compl_eq_univ_sdiff]
  exact hA.subset_connectedComponentIn hzA hAU

theorem exists_facial_circuit (conn : IsKConnected 4 (G.induce X)) {f : Set ℂ} (hf : f ∈ E.faces) :
    ∃ (Δ : Set Sphere) (C : Drawing Sphere), IsClosedDisc Δ ∧ C.IsCircuit ∧
      C.IsSubdrawing (drawing E) ∧ C.U = discBd Δ ∧
      Disjoint (discInt Δ) (drawing E).U ∧ toSphere '' f ⊆ discInt Δ := by
  let Γ := drawing E
  let point := SurfaceDrawingAdapter.point E toSphere toSphere_injective
  have cover := SurfaceDrawingAdapter.range_point E toSphere toSphere_injective toSphere_continuous
  have adj (x y : X) : (G.induce X).Adj x y ↔ ∃ e, Γ.toGraph.IsLink e (point x) (point y) :=
    ⟨fun a => ⟨_, SurfaceDrawingAdapter.link_of_adj E toSphere toSphere_injective toSphere_continuous x y a⟩,
      fun ⟨_, e⟩ => (SurfaceDrawingAdapter.adj_of_link E toSphere toSphere_injective
        toSphere_continuous x y e).1⟩
  obtain ⟨faces, hfaces⟩ := exists_faces (J := Γ) ⟨Homeomorph.refl _⟩
    (WhitneyConnectivity.subdivision_of_incidence conn point cover adj
      (fun _ _ _ _ a b => SurfaceDrawingAdapter.unique_link E toSphere
        toSphere_injective toSphere_continuous a b))
  obtain ⟨hc, hUf⟩ := plane_face_connected E hf
  obtain ⟨z, hz⟩ := hc.nonempty
  have hzu : toSphere z ∈ ⋃₀ faces := hfaces.cover.symm ▸ mem_univ _
  obtain ⟨Δ, hΔ, hzΔ⟩ := mem_sUnion.mp hzu
  obtain ⟨C, cyc, sub, bd⟩ := hfaces.circuit Δ hΔ
  have hbd : discBd Δ ⊆ Γ.U := bd ▸ sub.U_subset
  have avoiding : Disjoint (toSphere '' f) Γ.U := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨a, ha, rfl⟩ ⟨b, hb, hba⟩
    exact hUf ha (toSphere_injective hba ▸ hb)
  have side := (hfaces.disc Δ hΔ).side (fun v => (sphere_closed.2.2 v).isManifoldPoint)
    (hc.isPreconnected.image _ toSphere_continuous.continuousOn)
    (avoiding.mono_right hbd)
  have into := side.resolve_right (fun h => Set.disjoint_left.mp h (mem_image_of_mem _ hz) hzΔ)
  exact ⟨Δ, C, hfaces.disc Δ hΔ, cyc, sub, bd, hfaces.free Δ hΔ, into⟩

/-- A circuit of the sphere drawing around the chosen face gives
exactly the frontier of that face back in the plane. -/
theorem frontier_of_disc {Δ : Set Sphere} {K f : Set ℂ} (hf : f ∈ E.faces)
    (hΔ : IsClosedDisc Δ) (hK : IsOArc K)
    (hbound : discBd Δ = toSphere '' K) (hKU : K ⊆ E.U)
    (free : Disjoint (discInt Δ) (drawing E).U) (into : toSphere '' f ⊆ discInt Δ) :
    frontier f = K := by
  obtain ⟨φ⟩ := hK
  let J := isJordanParts φ
  obtain ⟨hc, hUf⟩ := plane_face_connected E hf
  obtain ⟨z, hz⟩ := hc.nonempty
  have hzo : z ∈ inner K ∪ outer K := J.union_eq.symm ▸ fun e => hUf hz (hKU e)
  have compare {A : Set ℂ} (hA : IsConnected A) (hKoff : Disjoint A K)
      (takeFace : f ⊆ A) (hzA : z ∈ A) : f = A := by
    have side := hΔ.side (fun v => (sphere_closed.2.2 v).isManifoldPoint)
      (hA.isPreconnected.image _ toSphere_continuous.continuousOn)
      (hbound.symm ▸ hKoff.image (toSphere_injective.injOn : InjOn toSphere univ)
        (subset_univ _) (subset_univ _))
    have hin := side.resolve_right (fun h => Set.disjoint_left.mp h (mem_image_of_mem _ hzA)
      (into (mem_image_of_mem _ hz)).1)
    have clean : A ⊆ E.Uᶜ := fun w hw hwu =>
      Set.disjoint_left.mp free (hin (mem_image_of_mem _ hw)) (mem_image_of_mem _ hwu)
    exact takeFace.antisymm (subsets_of_same_face E hf hA.isPreconnected clean hz hzA)
  have off : Disjoint f K := Set.disjoint_left.mpr fun _ ha hb => hUf ha (hKU hb)
  rcases hzo with hi | ho
  · rw [compare J.isConnected_inner
      (Set.disjoint_left.mpr fun _ h hz => J.inner_subset_compl h hz)
      (J.subset_inner hc.isPreconnected off ⟨z, hz, hi⟩) hi,
      J.frontier_inner]
  · rw [compare J.isConnected_outer
      (Set.disjoint_left.mpr fun _ h hz => J.outer_subset_compl h hz)
      (J.subset_outer hc.isPreconnected off ⟨z, hz, ho⟩) ho,
      J.frontier_outer]

theorem image_frontier_subset_discBd {Δ : Set Sphere} {f : Set ℂ}
    (hΔ : IsClosedDisc Δ) (free : Disjoint (discInt Δ) (drawing E).U)
    (into : toSphere '' f ⊆ discInt Δ) :
    toSphere '' (frontier f ∩ E.U) ⊆ discBd Δ := by
  rintro _ ⟨z, ⟨hz, hzU⟩, rfl⟩
  have inDisc : toSphere z ∈ Δ := closure_minimal (into.trans (discInt_subset Δ)) hΔ.isClosed
    (image_closure_subset_closure_image toSphere_continuous (mem_image_of_mem _ hz.1))
  by_contra off
  exact Set.disjoint_left.mp free ⟨inDisc, off⟩ (mem_image_of_mem _ hzU)

/-- A circuit of the transported drawing goes back to the same
literal support and edge curves of the original graph. -/
theorem cycle_of_sphere_circuit (C : Drawing Sphere) (cyc : C.IsCircuit)
    (sub : C.IsSubdrawing (drawing E)) :
    ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ walkVertices c ⊆ X ∧
      toSphere '' DrawnPath.lines E c c.length = C.U := by
  let Γ := drawing E
  let point := SurfaceDrawingAdapter.point E toSphere toSphere_injective
  let line (u v : X) := toSphere '' E.line u.val v.val
  have adj (x y : X) : (G.induce X).Adj x y ↔ ∃ e, Γ.toGraph.IsLink e (point x) (point y) :=
    ⟨fun a => ⟨_, SurfaceDrawingAdapter.link_of_adj E toSphere toSphere_injective toSphere_continuous x y a⟩,
      fun ⟨_, e⟩ => (SurfaceDrawingAdapter.adj_of_link E toSphere toSphere_injective
        toSphere_continuous x y e).1⟩
  obtain ⟨u, p, hp, _, geometry⟩ := WhitneyCircuit.cycle_of_subdrawing_lines
    (SurfaceDrawingAdapter.range_point E toSphere toSphere_injective toSphere_continuous) adj
    (fun _ _ _ _ a b => SurfaceDrawingAdapter.unique_link E toSphere
      toSphere_injective toSphere_continuous a b) line
    (fun x y _ he => (SurfaceDrawingAdapter.adj_of_link E toSphere toSphere_injective
      toSphere_continuous x y he).2.symm) cyc sub
  let incl : G.induce X →g G := (Embedding.induce X).toHom
  let c : G.Walk u.val u.val := p.map incl
  refine ⟨u.val, c, hp.map Subtype.val_injective, ?_, ?_⟩
  · intro x hx
    change x ∈ (p.map incl).support at hx
    rw [Walk.support_map, List.mem_map] at hx
    obtain ⟨y, _, rfl⟩ := hx
    exact y.property
  · rw [← geometry, DrawnPath.lines_eq_edges]
    ext z
    constructor
    · rintro ⟨w, ⟨x, y, edge, hw⟩, rfl⟩
      change s(x, y) ∈ (p.map incl).edgeSet at edge
      rw [Walk.edgeSet_map] at edge
      obtain ⟨a, ha, he⟩ := edge
      induction a using Sym2.ind with
      | h a b =>
        change s(a.val, b.val) = s(x, y) at he
        rcases Sym2.eq_iff.mp he with ⟨hx, hy⟩ | ⟨hx, hy⟩
        · refine ⟨a, b, ha, w, ?_, rfl⟩
          rwa [hx, hy]
        · refine ⟨a, b, ha, w, ?_, rfl⟩
          rwa [hx, hy, E.line_comm]
    · rintro ⟨x, y, e, w, hw, rfl⟩
      refine ⟨w, ⟨x.val, y.val, ?_, hw⟩, rfl⟩
      change s(x.val, y.val) ∈ (p.map incl).edgeSet
      rw [Walk.edgeSet_map]
      exact ⟨s(x, y), e, rfl⟩

omit [Finite V] in
/-- A drawn edge contained in another walk's drawing belongs to that
walk. The interior of an edge cannot coincide with a different edge. -/
theorem edges_of_lines_subset {a b u v : V} (p : G.Walk a b) (c : G.Walk u v)
    (pX : walkVertices p ⊆ X) (cX : walkVertices c ⊆ X)
    (sub : DrawnPath.lines E p p.length ⊆ DrawnPath.lines E c c.length) :
    p.edgeSet ⊆ c.edgeSet := by
  intro e hp
  induction e using Sym2.ind with
  | h x y =>
    have hx := pX (p.fst_mem_support_of_mem_edges hp)
    have hy := pX (p.snd_mem_support_of_mem_edges hp)
    have adj := p.adj_of_mem_edges hp
    obtain ⟨g, left, right⟩ := E.isLine x hx y hy adj
    let middle : unitInterval := ⟨1 / 2, by constructor <;> norm_num⟩
    let z := (g middle).val
    have on : z ∈ E.line x y := (g middle).property
    have away_left : z ≠ E.pt x := by
      intro he
      have e := g.injective (Subtype.ext (he.trans left.symm))
      have he' := congrArg Subtype.val e
      change (1 / 2 : ℝ) = 0 at he'
      norm_num at he'
    have away_right : z ≠ E.pt y := by
      intro he
      have e := g.injective (Subtype.ext (he.trans right.symm))
      have he' := congrArg Subtype.val e
      change (1 / 2 : ℝ) = 1 at he'
      norm_num at he'
    have onPath : z ∈ DrawnPath.lines E p p.length :=
      (DrawnPath.lines_eq_edges E p).symm ▸
        (show ∃ x y, s(x, y) ∈ p.edgeSet ∧ z ∈ E.line x y from ⟨x, y, hp, on⟩)
    obtain ⟨x', y', hxy', on'⟩ := (DrawnPath.lines_eq_edges E c) ▸ sub onPath
    by_cases same : s(x, y) = s(x', y')
    · exact same.symm ▸ hxy'
    · obtain ⟨w, hw, hwp⟩ := E.inter x hx y hy x' (cX (c.fst_mem_support_of_mem_edges hxy'))
        y' (cX (c.snd_mem_support_of_mem_edges hxy')) adj (c.adj_of_mem_edges hxy') same ⟨on, on'⟩
      rcases hw.1 with rfl | rfl
      · exact (away_left hwp.symm).elim
      · exact (away_right hwp.symm).elim

end Paper2.WhitneyFaceExtraction
