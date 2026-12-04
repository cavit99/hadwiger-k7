module

public import Paper2.Basic
public import Mathlib.Topology.Compactification.OnePoint.Basic
import GraphMinor.GM01.Basic
import GraphMinor.HP25.Embedding
import GraphMinor.GM05.GraphDrawingMinor
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM11.Section4c
public import GraphMinor.GM16.EmbeddedLineGraphDrawing
import GraphMinor.LRPlanarity.ExteriorK5
import GraphMinor.Surface.Jordan
import GraphMinor.Surface.SurfacePull

public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.HP25 GraphMinor.Surface SimpleGraph Set Topology

theorem minor_of_model {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (M : MinorModel H G) :
    IsIsoMinor (Graph.ofSimpleGraph H) (Graph.ofSimpleGraph G) := by
  classical
  rw [GM01.ofSimpleGraph_eq_toGraph H, GM01.ofSimpleGraph_eq_toGraph G]
  let B (i : W) : (⊤ : SimpleGraph V).Subgraph :=
    { verts := M.bag i
      Adj := fun x y => x ∈ M.bag i ∧ y ∈ M.bag i ∧ G.Adj x y
      adj_sub := fun h => h.2.2.ne
      edge_vert := fun h => h.1
      symm := ⟨fun _ _ h => ⟨h.2.1, h.1, h.2.2.symm⟩⟩ }
  apply GM01.isIsoMinor_toGraph_of_connected_subgraphs (toFinite _) (toFinite _) B
  · exact fun _ _ => ⟨fun _ _ => mem_univ _, fun _ _ h => by simpa using h.2.2⟩
  · intro i _
    rw [Subgraph.connected_iff_forall_exists_walk_subgraph]
    refine ⟨nonempty_coe_sort.mp (M.connected i).nonempty, fun {x y} hx hy => ?_⟩
    obtain ⟨w⟩ := (M.connected i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    have lift {a b : M.bag i} (p : (G.induce (M.bag i)).Walk a b) :
        ∃ q : (⊤ : SimpleGraph V).Walk a.val b.val, q.toSubgraph ≤ B i := by
      induction p with
      | @nil a =>
        refine ⟨.nil, ?_⟩
        rw [Walk.toSubgraph, singletonSubgraph_le_iff]
        exact a.property
      | @cons a b c hab _ ih =>
        obtain ⟨q, hq⟩ := ih
        have h : G.Adj a.val b.val := hab
        refine ⟨.cons ((top_adj _ _).mpr h.ne) q, ?_⟩
        rw [Walk.toSubgraph, sup_le_iff, subgraphOfAdj_le_iff]
        exact ⟨⟨a.property, b.property, h⟩, hq⟩
    exact lift w
  · exact fun _ _ _ _ hij => M.disjoint hij
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := M.contact (show H.Adj i j from hij)
    exact ⟨x, hx, y, hy, by simpa using hxy⟩

abbrev PlaneSphere := OnePoint EuclideanPlane

/-- The standard open chart of the one-point compactification of the plane. -/
noncomputable def planeToSphere (z : ℂ) : PlaneSphere := (complexPlane z : PlaneSphere)

theorem planeToSphere_isOpenEmbedding : IsOpenEmbedding planeToSphere :=
  OnePoint.isOpenEmbedding_coe.comp complexPlane.toHomeomorph.isOpenEmbedding

theorem range_planeToSphere : range planeToSphere = ({OnePoint.infty} : Set PlaneSphere)ᶜ := by
  refine Subset.antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    simp [planeToSphere]
  · intro z hz
    rcases z with _ | p
    · exact (hz rfl).elim
    · refine ⟨complexPlane.symm p, ?_⟩
      change (complexPlane (complexPlane.symm p) : OnePoint EuclideanPlane) = (p : OnePoint EuclideanPlane)
      rw [complexPlane.apply_symm_apply]

private abbrev Sphere := PlaneSphere

private theorem sphere_surface : IsClosedSurface Sphere ∧ ConnectedSpace Sphere :=
  GM11.IsSphere.isClosedSurface ⟨Homeomorph.refl _⟩

/-- Place a plane embedding on the sphere, retaining its drawn set and
the positions of its named vertices. -/
theorem sphereDrawing_of_plane_on {V : Type} [Finite V]
    {G : SimpleGraph V} (φ : PlaneEmbedding G univ) :
    ∃ Γ : GraphDrawing (Graph.ofSimpleGraph G) PlaneSphere,
      Γ.drawing.U = planeToSphere '' φ.U ∧
      ∀ v : (Graph.ofSimpleGraph G).vertexSet,
        (Γ.iso.vertexEquiv v).val = planeToSphere (φ.pt v.val) := by
  classical
  let L : Sym2 V → Set ℂ := Sym2.lift ⟨φ.line, φ.line_comm⟩
  let j := planeToSphere
  have hj : IsEmbedding j := planeToSphere_isOpenEmbedding.isEmbedding
  have hNoLoop : ∀ e u, ¬ (Graph.ofSimpleGraph G).IsLoopAt e u := by
    rintro e u ⟨he, h⟩
    rw [he] at h
    exact G.loopless.irrefl u h
  obtain ⟨Γ, hV, hpt, hE⟩ := GM16.exists_graphDrawing_of_embedded_lines (Graph.ofSimpleGraph G)
    (toFinite _) (toFinite _) φ.pt φ.injOn L hNoLoop
    (by
      rintro e _ u v ⟨he, huv⟩
      subst e
      exact φ.isLine u (mem_univ _) v (mem_univ _) huv)
    (by
      intro e he x _ hx
      induction e using Sym2.ind with
      | _ u v =>
        have huv : G.Adj u v := he
        have hLink : (Graph.ofSimpleGraph G).IsLink s(u, v) u v := ⟨rfl, he⟩
        rcases φ.avoid u (mem_univ _) v (mem_univ _) huv x (mem_univ _) hx with h | h
        · exact h.symm ▸ hLink.inc_left
        · exact h.symm ▸ hLink.inc_right)
    (by
      intro e he d hd hne
      induction e using Sym2.ind with
      | _ u v =>
        induction d using Sym2.ind with
        | _ a b =>
          intro z hz
          obtain ⟨x, _, hzx⟩ := φ.inter u (mem_univ _) v (mem_univ _) a (mem_univ _) b
            (mem_univ _) (show G.Adj u v from he) (show G.Adj a b from hd) hne hz
          exact ⟨x, mem_univ _, hzx⟩) j hj
  refine ⟨Γ, ?_, hpt⟩
  apply Subset.antisymm
  · rw [Γ.drawing.U_eq]
    rintro z (hv | hz)
    · rw [hV] at hv
      obtain ⟨u, hu, rfl⟩ := hv
      exact mem_image_of_mem _ (φ.pt_mem_U hu)
    · simp only [mem_iUnion] at hz
      obtain ⟨e, he, hz⟩ := hz
      let e' := Γ.iso.edgeEquiv.symm ⟨e, he⟩
      have hcl : closure e = j '' L e'.val := by
        simpa [e'] using hE e'
      obtain ⟨u, v, hl⟩ := (Graph.ofSimpleGraph G).exists_isLink_of_mem_edgeSet e'.property
      have hline : L e'.val = φ.line u v := by rw [hl.1]; rfl
      rw [hcl, hline] at hz
      have hadj : G.Adj u v := (Graph.ofSimpleGraph_adj_iff _ _).mp hl.adj
      exact image_mono (φ.line_subset_U (mem_univ _) (mem_univ _) hadj) hz
  · rintro _ ⟨z, hz, rfl⟩
    rcases hz with ⟨u, hu, rfl⟩ | hz
    · apply Γ.drawing.V_subset_U
      rw [hV]
      exact ⟨u, hu, rfl⟩
    · simp only [mem_iUnion] at hz
      obtain ⟨u, _, v, _, e, hz⟩ := hz
      let e' : (Graph.ofSimpleGraph G).edgeSet := ⟨s(u, v), e⟩
      have hmem : j z ∈ closure (Γ.iso.edgeEquiv e').val := hE e' ▸ ⟨z, hz, rfl⟩
      exact Γ.drawing.closure_subset_U (Γ.iso.edgeEquiv e').property hmem

private theorem sphereDrawing_of_plane {V : Type} [Finite V]
    {G : SimpleGraph V} (φ : PlaneEmbedding G univ) :
    Nonempty (GraphDrawing (Graph.ofSimpleGraph G) Sphere) :=
  ⟨(sphereDrawing_of_plane_on φ).choose⟩

private theorem plane_of_sphereDrawing {V : Type} [Finite V] {G : SimpleGraph V}
    (Γ : GraphDrawing (Graph.ofSimpleGraph G) Sphere) : Nonempty (PlaneEmbedding G univ) := by
  classical
  obtain ⟨z₀, _, hz₀⟩ := GM11.exists_notMem_U (Γ := Γ.drawing) sphere_surface.1 isOpen_univ univ_nonempty
  obtain ⟨e, he⟩ := exists_homeomorph_onePoint z₀
  let j : ℂ → Sphere := fun z => e.symm (complexPlane z : Sphere)
  have hj : IsEmbedding j := e.symm.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp complexPlane.toHomeomorph.isEmbedding)
  have hRange : Γ.drawing.U ⊆ range j := by
    intro z hz
    have hne : e z ≠ OnePoint.infty := fun h => hz₀ (e.injective (h.trans he.symm) ▸ hz)
    rcases hz' : e z with _ | p
    · exact (hne hz').elim
    · refine ⟨complexPlane.symm p, ?_⟩
      dsimp only [j]
      rw [complexPlane.apply_symm_apply]
      exact e.symm_apply_eq.mpr hz'.symm
  let P (u : V) := Γ.iso.vertexEquiv ⟨u, mem_univ _⟩
  let pt (u : V) := (hRange (Γ.drawing.V_subset_U (P u).property)).choose
  have hpt (u : V) : j (pt u) = (P u).val :=
    (hRange (Γ.drawing.V_subset_U (P u).property)).choose_spec
  have hinj : Function.Injective pt := by
    intro u v huv
    have hp : (P u).val = (P v).val := (hpt u).symm.trans (huv ▸ hpt v)
    exact congrArg Subtype.val (Γ.iso.vertexEquiv.injective (Subtype.ext hp))
  let E {u v : V} (h : G.Adj u v) := Γ.iso.edgeEquiv ⟨s(u, v), h⟩
  let line (u v : V) := if h : G.Adj u v then j ⁻¹' closure (E h).val else ∅
  have hLine {u v : V} (h : G.Adj u v) : line u v = j ⁻¹' closure (E h).val := by simp [line, h]
  have hEnds {u v : V} (h : G.Adj u v) :
      closure (E h).val ∩ Γ.drawing.V = {j (pt u), j (pt v)} := by
    rw [hpt u, hpt v]
    exact ((Γ.iso.isLink_iff ⟨s(u, v), h⟩ (⟨u, mem_univ _⟩) (⟨v, mem_univ _⟩)).mp
      ⟨rfl, h⟩).2.2.2
  refine ⟨{
    pt := pt
    line := line
    finite := toFinite _
    injOn := hinj.injOn
    line_comm := ?_
    isLine := ?_
    inter := ?_
    avoid := ?_ }⟩
  · intro u v
    by_cases h : G.Adj u v
    · rw [hLine h, hLine h.symm]
      congr 2
      exact congrArg (fun p => (Γ.iso.edgeEquiv p).val) (Subtype.ext (Sym2.eq_swap))
    · have hn : ¬ G.Adj v u := fun hh => h hh.symm
      simp [line, h, hn]
  · intro u _ v _ h
    rw [hLine h]
    have hArc : IsLineWithEnds (closure (E h).val) (j (pt u)) (j (pt v)) := by
      rcases Γ.drawing.edge_cond (E h).val (E h).property with ⟨a, b, _, hab, hArc⟩ | ⟨a, ha, _⟩
      · rcases pair_eq_pair_iff.mp (hab.symm.trans (hEnds h)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hArc
        · exact hArc.symm
      · have hPair := (hEnds h).symm.trans ha
        have h₁ : j (pt u) = a := mem_singleton_iff.mp (hPair ▸ mem_insert _ _)
        have h₂ : j (pt v) = a := mem_singleton_iff.mp (hPair ▸ mem_insert_of_mem _ rfl)
        exact (h.ne (hinj (hj.injective (h₁.trans h₂.symm)))).elim
    obtain ⟨u', v', hu', hv', hArc'⟩ := hArc.pull hj
      ((Γ.drawing.closure_subset_U (E h).property).trans hRange)
    rwa [hj.injective hu', hj.injective hv'] at hArc'
  · intro u _ v _ a _ b _ h h' he z hz
    rw [hLine h, hLine h'] at hz
    have hzV : j z ∈ Γ.drawing.V := by
      by_contra hn
      have h₁ : j z ∈ (E h).val := (Γ.drawing.closure_diff_V (E h).property) ▸ ⟨hz.1, hn⟩
      have h₂ : j z ∈ (E h').val := (Γ.drawing.closure_diff_V (E h').property) ▸ ⟨hz.2, hn⟩
      have hEq := Γ.drawing.edge_eq_of_mem (E h).property (E h').property h₁ h₂
      exact he (congrArg Subtype.val (Γ.iso.edgeEquiv.injective (Subtype.ext hEq)))
    have h₁ : j z ∈ ({j (pt u), j (pt v)} : Set Sphere) := hEnds h ▸ ⟨hz.1, hzV⟩
    have h₂ : j z ∈ ({j (pt a), j (pt b)} : Set Sphere) := hEnds h' ▸ ⟨hz.2, hzV⟩
    have hPair {x y : V} (hxy : j z ∈ ({j (pt x), j (pt y)} : Set Sphere)) :
        ∃ w ∈ ({x, y} : Set V), z = pt w := by
      rcases hxy with hx | hy
      · exact ⟨x, by simp, hj.injective hx⟩
      · exact ⟨y, by simp, hj.injective hy⟩
    obtain ⟨x, hx, hzx⟩ := hPair h₁
    obtain ⟨y, hy, hzy⟩ := hPair h₂
    exact ⟨x, ⟨hx, (hinj (hzx.symm.trans hzy)).symm ▸ hy⟩, hzx.symm⟩
  · intro u _ v _ h x _ hx
    rw [hLine h] at hx
    have hxV : j (pt x) ∈ Γ.drawing.V := hpt x ▸ (P x).property
    have hx' : j (pt x) ∈ ({j (pt u), j (pt v)} : Set Sphere) := hEnds h ▸ ⟨hx, hxV⟩
    exact hx'.elim (fun he => Or.inl (hinj (hj.injective he)))
      (fun he => Or.inr (hinj (hj.injective he)))

/-- Passing to a minor preserves planarity for finite simple graphs. -/
theorem planar_of_minor {V W : Type} [Finite V] [Finite W]
    {G : SimpleGraph V} {H : SimpleGraph W} (hG : IsPlanar G) (hM : IsMinor H G) :
    IsPlanar H := by
  obtain ⟨φ⟩ := hG
  obtain ⟨M⟩ := hM
  obtain ⟨Γ⟩ := sphereDrawing_of_plane φ
  obtain ⟨Δ⟩ := GM05.graphDrawing_isIsoMinor sphere_surface.1 Γ (minor_of_model M)
  exact plane_of_sphereDrawing Δ

/-- The planar exclusion of a complete minor of order five. -/
theorem wagner1937 {V : Type} [Finite V] (G : SimpleGraph V) (hG : IsPlanar G) :
    ¬ IsMinor (clique 5) G := by
  intro hM
  exact LRPlanarity.not_planeEmbedding_K5 (planar_of_minor hG hM)

end Paper2.ExtBridges
