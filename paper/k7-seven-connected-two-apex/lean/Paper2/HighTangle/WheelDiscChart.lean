module

public import Paper2.HighTangle.CleanDiscPlane
public import Paper2.HighTangle.CleanDiscMetric
public import Paper2.HighTangle.CleanDiscEnclosures
public import Paper2.HighTangle.PlaneFaceCycles
public import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM11.Section4c
import GraphMinor.Surface.PlaneOrientation

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface Topology

variable {U V : Type} {Q : SimpleGraph U} {G : SimpleGraph V}

/-- A sphere disc in the labelled core, pulled into a plane chart with
all retained graph vertices on their original host labels. -/
structure LiteralPlaneDisc (D : SurfaceGraphDrawing SphereSpace Q) (f : U ↪ V)
    (Δ : Set SphereSpace) where
  graph : SimpleGraph V
  vertices : Set V
  drawing : PlaneEmbedding graph vertices
  chart : ℂ → SphereSpace
  chart_open : IsOpenEmbedding chart
  disc_in_range : Δ ⊆ range chart
  disc_isClosedDisc : IsClosedDisc (chart ⁻¹' Δ)
  drawing_inside : drawing.U ⊆ chart ⁻¹' Δ
  vertices_eq : vertices = f '' {u | D.vertexPoint u ∈ Δ}
  vertex_position : ∀ u, chart (drawing.pt (f u)) = D.vertexPoint u
  line_position : ∀ u v (e : Q.Adj u v),
    drawing.line (f u) (f v) = chart ⁻¹' closure (D.edge ⟨s(u, v), e⟩).val
  edge_eq : ∀ x y, graph.Adj x y ↔ ∃ (u v : U) (e : Q.Adj u v),
    f u = x ∧ f v = y ∧ closure (D.edge ⟨s(u, v), e⟩).val ⊆ Δ

private theorem core_line_swap (D : SurfaceGraphDrawing SphereSpace Q) {u v : U} (e : Q.Adj u v) :
    (D.edge ⟨s(u, v), e⟩).val = (D.edge ⟨s(v, u), e.symm⟩).val :=
  congrArg (fun x : Q.edgeSet => (D.edge x).val) (Subtype.ext (Sym2.eq_swap ..))

/-- Pull the entire core into the same plane chart, keep just the lines in
the closed disc, and transport those lines to their literal host labels. -/
theorem literal_plane_disc [Finite U] [Nonempty U]
    (D : SurfaceGraphDrawing SphereSpace Q) (f : U ↪ V)
    {Δ : Set SphereSpace} (hΔ : IsClosedDisc Δ) (hExit : Δᶜ.Nonempty) :
    Nonempty (LiteralPlaneDisc D f Δ) := by
  classical
  let : ConnectedSpace SphereSpace := (GM11.IsSphere.isClosedSurface sphereSpace_isSphere).2
  obtain ⟨z, hz, hzD⟩ := GM11.exists_notMem_U (Γ := D.drawing) sphereSpace_isClosedSurface
    hΔ.isClosed.isOpen_compl hExit
  obtain ⟨j, hj, hJ⟩ := exists_plane_chart_omitting sphereSpace_isSphere z
  have hRange : ∀ {A : Set SphereSpace}, z ∉ A → A ⊆ range j := by
    intro A hA x hx
    rw [hJ]
    exact fun h => hA ((mem_singleton_iff.1 h) ▸ hx)
  have hRΔ := hRange (show z ∉ Δ from hz)
  obtain ⟨φ, hPt, hLine⟩ := D.plane_embedding_in_chart j hj.isEmbedding (hRange hzD)
  let A := j ⁻¹' Δ
  have hA : IsClosedDisc A := by
    obtain ⟨E⟩ := hΔ
    let Q := (hj.isEmbedding.homeomorphImage A).trans
      (Homeomorph.setCongr (Set.image_preimage_eq_of_subset hRΔ))
    exact ⟨E.trans Q.symm⟩
  let R := f '' {u | D.vertexPoint u ∈ Δ}
  let inv : V → U := Function.invFun f
  have hInv : ∀ u, inv (f u) = u := Function.leftInverse_invFun f.injective
  let H : SimpleGraph V := {
    Adj x y := ∃ (u v : U) (e : Q.Adj u v), f u = x ∧ f v = y ∧ closure (D.edge ⟨s(u, v), e⟩).val ⊆ Δ
    symm := ⟨by
      rintro x y ⟨u, v, e, hu, hv, hcl⟩
      exact ⟨v, u, e.symm, hv, hu, core_line_swap D e ▸ hcl⟩⟩
    loopless := ⟨by
      rintro x ⟨u, v, e, hu, hv, _⟩
      exact e.ne (f.injective (hu.trans hv.symm))⟩ }
  have hRecover {v : V} (hv : v ∈ R) : f (inv v) = v := by
    obtain ⟨u, _, rfl⟩ := hv
    rw [hInv]
  have hAdj {x y : V} (e : H.Adj x y) : Q.Adj (inv x) (inv y) := by
    obtain ⟨u, v, he, rfl, rfl, _⟩ := e
    simpa only [hInv] using he
  let d : PlaneEmbedding H R := {
    pt := φ.pt ∘ inv
    line x y := φ.line (inv x) (inv y)
    finite := (Set.toFinite _).image f
    injOn := by
      intro x hx y hy h
      have hi := φ.injOn (mem_univ _) (mem_univ _) h
      exact (hRecover hx).symm.trans ((congrArg f hi).trans (hRecover hy))
    line_comm x y := φ.line_comm (inv x) (inv y)
    isLine x _ y _ e := φ.isLine _ (mem_univ _) _ (mem_univ _) (hAdj e)
    inter x hx y hy u hu v hv e s hne z hz := by
      have hne' : s(inv x, inv y) ≠ s(inv u, inv v) := by
        intro h
        apply hne
        have hi := congrArg (Sym2.map f) h
        simpa only [Sym2.map_mk, hRecover hx, hRecover hy, hRecover hu, hRecover hv] using hi
      obtain ⟨w, hw, hpt⟩ := φ.inter (inv x) (mem_univ _) (inv y) (mem_univ _)
        (inv u) (mem_univ _) (inv v) (mem_univ _) (hAdj e) (hAdj s) hne' hz
      refine ⟨f w, ⟨hw.1.imp (fun h => (congrArg f h).trans (hRecover hx))
        (fun h => (congrArg f h).trans (hRecover hy)),
        hw.2.imp (fun h => (congrArg f h).trans (hRecover hu))
          (fun h => (congrArg f h).trans (hRecover hv))⟩, ?_⟩
      change φ.pt (inv (f w)) = z
      rwa [hInv]
    avoid x hx y hy e z hzR hz := by
      have h := φ.avoid (inv x) (mem_univ _) (inv y) (mem_univ _) (hAdj e) (inv z) (mem_univ _) hz
      exact h.imp (fun h => (hRecover hzR).symm.trans ((congrArg f h).trans (hRecover hx)))
        (fun h => (hRecover hzR).symm.trans ((congrArg f h).trans (hRecover hy))) }
  refine ⟨⟨H, R, d, j, hj, hRΔ, hA, ?_, rfl, ?_, ?_, fun _ _ => Iff.rfl⟩⟩
  · rintro x (⟨v, ⟨u, hu, rfl⟩, rfl⟩ | hx)
    · change j (φ.pt (inv (f u))) ∈ Δ
      rw [hInv, hPt]
      exact hu
    · obtain ⟨u, _, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨v, _, hx⟩ := mem_iUnion₂.1 hx
      obtain ⟨e, hx⟩ := mem_iUnion.1 hx
      obtain ⟨a, b, e', ea, eb, hcl⟩ := e
      subst u; subst v
      change x ∈ φ.line (inv (f a)) (inv (f b)) at hx
      rw [hInv, hInv, hLine a b e', mem_preimage] at hx
      exact hcl hx
  · intro u
    change j (φ.pt (inv (f u))) = D.vertexPoint u
    rw [hInv, hPt]
  · intro u v e
    change φ.line (inv (f u)) (inv (f v)) = _
    rw [hInv, hInv, hLine]

/-- The trace of a walk in the given literal surface drawing. -/
noncomputable abbrev SurfaceGraphDrawing.walkTrace (D : SurfaceGraphDrawing SphereSpace Q)
    {u v : U} (P : Q.Walk u v) : Set SphereSpace :=
  (GM11.walkDrawing D.drawing (D.walk P)).U

theorem SurfaceGraphDrawing.vertex_mem_walkTrace (D : SurfaceGraphDrawing SphereSpace Q)
    {u v x : U} (P : Q.Walk u v) (hx : x ∈ P.support) : D.vertexPoint x ∈ D.walkTrace P := by
  apply (GM11.mem_walkDrawing_U _ _).2
  left
  rw [D.walk_support]
  exact List.mem_map.2 ⟨_, hx, rfl⟩

theorem SurfaceGraphDrawing.edge_subset_walkTrace (D : SurfaceGraphDrawing SphereSpace Q)
    {u v x y : U} (P : Q.Walk u v) (e : Q.Adj x y) (he : s(x, y) ∈ P.edges) :
    closure (D.edge ⟨s(x, y), e⟩).val ⊆ D.walkTrace P := by
  intro z hz
  apply (GM11.mem_walkDrawing_U _ _).2
  right
  refine ⟨(D.edge ⟨s(x, y), e⟩).val, ?_, hz⟩
  rw [D.walk_edges]
  exact List.mem_map.2 ⟨_, he, by simp only [SurfaceGraphDrawing.edgePoint, dite_eq_left (Q.mem_edgeSet.2 e)]⟩

namespace LiteralPlaneDisc

variable {D : SurfaceGraphDrawing SphereSpace Q} {f : U ↪ V} {Δ : Set SphereSpace}
  (L : LiteralPlaneDisc D f Δ)

private theorem edge_retained {u v x y : U} (P : Q.Walk u v) (hP : D.walkTrace P ⊆ Δ)
    (he : s(x, y) ∈ P.edges) : (Q ⊓ L.graph.comap f).Adj x y := by
  have e := Q.mem_edgeSet.1 (P.edges_subset_edgeSet he)
  exact ⟨e, (L.edge_eq _ _).2 ⟨x, y, e, rfl, rfl, (D.edge_subset_walkTrace P e he).trans hP⟩⟩

/-- Clip a walk already contained in the closed disc and carry its
literal labels into the plane portion of the host graph. -/
def liftWalk {u v : U} (P : Q.Walk u v) (hP : D.walkTrace P ⊆ Δ) : L.graph.Walk (f u) (f v) := by
  let g : (Q ⊓ L.graph.comap f) →g L.graph := ⟨f, fun {x y} h =>
    (show Q.Adj x y ∧ L.graph.Adj (f x) (f y) from h).2⟩
  exact (P.transfer (Q ⊓ L.graph.comap f) (fun e he => by
    induction e using Sym2.inductionOn with
    | _ x y => exact (Q ⊓ L.graph.comap f).mem_edgeSet.2 (L.edge_retained P hP he))).map g

theorem liftWalk_support {u v : U} (P : Q.Walk u v) (hP : D.walkTrace P ⊆ Δ) :
    (L.liftWalk P hP).support = P.support.map f := by
  simp [liftWalk]

theorem liftWalk_edges {u v : U} (P : Q.Walk u v) (hP : D.walkTrace P ⊆ Δ) :
    (L.liftWalk P hP).edges = P.edges.map (Sym2.map f) := by
  simp [liftWalk]

theorem liftWalk_length {u v : U} (P : Q.Walk u v) (hP : D.walkTrace P ⊆ Δ) :
    (L.liftWalk P hP).length = P.length := by simp [liftWalk]

theorem liftWalk_vertices {u v : U} (P : Q.Walk u v) (hP : D.walkTrace P ⊆ Δ) :
    walkVertices (L.liftWalk P hP) ⊆ L.vertices := by
  intro x hx
  change x ∈ (L.liftWalk P hP).support at hx
  rw [L.liftWalk_support, List.mem_map] at hx
  obtain ⟨u, hu, rfl⟩ := hx
  rw [L.vertices_eq]
  exact ⟨u, hP (D.vertex_mem_walkTrace P hu), rfl⟩

theorem liftWalk_isCycle {u : U} (P : Q.Walk u u) (hP : D.walkTrace P ⊆ Δ) (hC : P.IsCycle) :
    (L.liftWalk P hP).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def, L.liftWalk_edges, L.liftWalk_support, ← List.map_tail]
  refine ⟨hC.isTrail.edges_nodup.map (Sym2.map.injective f.injective), ?_,
    hC.support_nodup.map f.injective⟩
  intro hnil
  have hlen := L.liftWalk_length P hP
  rw [hnil, Walk.length_nil] at hlen
  have hh := hC.three_le_length
  omega

private theorem cycle_image_iff_edges {W : Type} {K : SimpleGraph W} {R : Set W}
    (d : PlaneEmbedding K R) {a : W} (P : K.Walk a a) (hP : P.IsCycle) {z : ℂ} :
    z ∈ d.cycleImage P.support.dropLast ↔ ∃ u v, s(u, v) ∈ P.edges ∧ z ∈ d.line u v := by
  let C := P.support.dropLast
  have he := cycle_edges_of_walk P hP
  change z ∈ ⋃ p ∈ C.zip (C.rotate 1), d.line p.1 p.2 ↔ _
  constructor
  · intro hz
    obtain ⟨⟨u, v⟩, hm, hl⟩ := mem_iUnion₂.1 hz
    exact ⟨u, v, he ▸ List.mem_map.2 ⟨(u, v), hm, rfl⟩, hl⟩
  · rintro ⟨u, v, hm, hl⟩
    rw [← he, List.mem_map] at hm
    obtain ⟨⟨u', v'⟩, he', hs⟩ := hm
    rcases Sym2.eq_iff.1 hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact mem_iUnion₂.2 ⟨(u', v'), he', hl⟩
    · exact mem_iUnion₂.2 ⟨(u', v'), he', d.line_comm v' u' ▸ hl⟩

private theorem drawn_cycle_isCircuit {a : U} (P : Q.Walk a a) (hC : P.IsCycle) :
    (GM11.walkDrawing D.drawing (D.walk P)).IsCircuit := by
  obtain ⟨K, _, hK, hV, hE⟩ := D.circuit_subdrawing hC
  have heq : K = GM11.walkDrawing D.drawing (D.walk P) := by
    apply Drawing.ext_of_V_E
    · rw [hV, GM11.walkDrawing_V, D.walk_support]
      ext x
      exact List.mem_map.symm
    · rw [hE, GM11.walkDrawing_E, D.walk_edges]
      ext e
      exact List.mem_map.symm
  exact heq ▸ hK

/-- The plane cycle equals the pullback of the literal spherical circuit. -/
theorem liftWalk_cycle_image {a : U} (P : Q.Walk a a) (hP : D.walkTrace P ⊆ Δ) (hC : P.IsCycle) :
    L.drawing.cycleImage (L.liftWalk P hP).support.dropLast = L.chart ⁻¹' D.walkTrace P := by
  classical
  ext z
  rw [cycle_image_iff_edges L.drawing _ (L.liftWalk_isCycle P hP hC), mem_preimage]
  rw [show D.walkTrace P = ⋃ e ∈ {e | e ∈ (D.walk P).edges}, closure e from
    (circuit_eq_union_edgeClosures (drawn_cycle_isCircuit P hC)).trans (by rw [GM11.walkDrawing_E])]
  simp only [L.liftWalk_edges, D.walk_edges]
  constructor
  · rintro ⟨u, v, he, hl⟩
    obtain ⟨e, heP, hEq⟩ := List.mem_map.1 he
    induction e using Sym2.inductionOn with
    | _ x y =>
      have exy := Q.mem_edgeSet.1 (P.edges_subset_edgeSet heP)
      rcases Sym2.eq_iff.1 hEq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · rw [L.line_position _ _ exy] at hl
        refine mem_iUnion₂.2 ⟨_, List.mem_map.2 ⟨s(x, y), heP, rfl⟩, ?_⟩
        simpa only [mem_preimage, SurfaceGraphDrawing.edgePoint, dite_eq_left (Q.mem_edgeSet.2 exy)] using hl
      · rw [L.drawing.line_comm, L.line_position _ _ exy] at hl
        refine mem_iUnion₂.2 ⟨_, List.mem_map.2 ⟨s(x, y), heP, rfl⟩, ?_⟩
        simpa only [mem_preimage, SurfaceGraphDrawing.edgePoint, dite_eq_left (Q.mem_edgeSet.2 exy)] using hl
  · intro hz
    obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    obtain ⟨E, hE, rfl⟩ := List.mem_map.1 he
    induction E using Sym2.inductionOn with
    | _ x y =>
      have exy := Q.mem_edgeSet.1 (P.edges_subset_edgeSet hE)
      refine ⟨f x, f y, List.mem_map.2 ⟨_, hE, rfl⟩, ?_⟩
      rw [L.line_position _ _ exy]
      simpa only [mem_preimage, SurfaceGraphDrawing.edgePoint, dite_eq_left (Q.mem_edgeSet.2 exy)] using hze

/-- The plane inner domain agrees, point for point, with the chosen side
of a literal spherical circuit. -/
theorem liftWalk_cycle_domains {a : U} (P : Q.Walk a a) (hP : D.walkTrace P ⊆ Δ) (hC : P.IsCycle)
    {B : Set SphereSpace} (hB : IsClosedDisc B) (hBΔ : B ⊆ Δ) (hFront : frontier B = D.walkTrace P) :
    let F := L.drawing.cycleImage (L.liftWalk P hP).support.dropLast
    discBd (L.chart ⁻¹' B) = F ∧ closedInner F = L.chart ⁻¹' B ∧ inner F = L.chart ⁻¹' interior B := by
  let F := L.drawing.cycleImage (L.liftWalk P hP).support.dropLast
  let A := L.chart ⁻¹' B
  have hRange := hBΔ.trans L.disc_in_range
  have hA : IsClosedDisc A := by
    obtain ⟨E⟩ := hB
    let F := (L.chart_open.isEmbedding.homeomorphImage A).trans
      (Homeomorph.setCongr (Set.image_preimage_eq_of_subset hRange))
    exact ⟨E.trans F.symm⟩
  have hFr : frontier A = F := by
    change frontier (L.chart ⁻¹' B) = F
    rw [← L.chart_open.isOpenMap.preimage_frontier_eq_frontier_preimage L.chart_open.continuous B,
      hFront]
    exact (L.liftWalk_cycle_image P hP hC).symm
  have hBd : discBd A = F := (subBd_eq_discBd_complex hA).symm.trans
    ((Surface.subBd_eq_frontier A).trans hFr)
  let P' := L.liftWalk P hP
  have hP' := L.liftWalk_isCycle P hP hC
  have hO : IsOArc F := L.drawing.isOArc_cycleImage (cycle_list_of_walk P' hP')
    (fun _ h => L.liftWalk_vertices P hP (List.mem_of_mem_dropLast h))
  have hClosed : A = closedInner F := eq_closedInner_of_discBd hO hA hBd
  refine ⟨hBd, hClosed.symm, ?_⟩
  rw [L.chart_open.isOpenMap.preimage_interior_eq_interior_preimage L.chart_open.continuous,
    interior_eq_discInt_complex hA]
  change inner F = A \ discBd A
  rw [hBd, hClosed]
  ext z
  exact ⟨fun hz => ⟨Or.inl hz, (isJordanParts hO.some).inner_subset_compl hz⟩,
    fun hz => hz.1.resolve_right hz.2⟩

end LiteralPlaneDisc

end Paper2.HighTangle
