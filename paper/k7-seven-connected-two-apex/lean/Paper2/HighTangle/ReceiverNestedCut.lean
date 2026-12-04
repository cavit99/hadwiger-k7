module

public import Paper2.HighTangle.ReceiverDiscDrawing
public import Paper2.HighTangle.ReceiverReconstructedNest
public import Paper2.HighTangle.AnnulusComplement
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section11b
import GraphMinor.GM14.Section3

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph Graph GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface

variable {U V : Type} {Q : SimpleGraph U} {G : SimpleGraph V}
  {D : SurfaceGraphDrawing SphereSpace Q} {f : U ↪ V}

/-- The part of the host whose vertices and closed edge arcs lie in the
specified drawn disc. -/
def LiteralPlaneDisc.portion {A : Set SphereSpace} (L : LiteralPlaneDisc D f A) : Graph V (Sym2 V) :=
  (Graph.ofSimpleGraph L.graph).induce L.vertices

theorem LiteralPlaneDisc.portion_link {A : Set SphereSpace} (L : LiteralPlaneDisc D f A)
    {x y : U} (e : Q.Adj x y) (inside : closure (D.edge ⟨s(x, y), e⟩).val ⊆ A) :
    L.portion.IsLink s(f x, f y) (f x) (f y) := by
  have adj := (L.edge_eq _ _).2 ⟨x, y, e, rfl, rfl, inside⟩
  have vertex (u : U) (hu : u ∈ s(x, y)) : f u ∈ L.vertices :=
    L.vertices_eq.symm ▸ mem_image_of_mem f (inside ((D.incident u ⟨s(x, y), e⟩).2 hu))
  exact ⟨⟨rfl, L.graph.mem_edgeSet.2 adj⟩, vertex x (Sym2.mem_mk_left _ _),
    vertex y (Sym2.mem_mk_right _ _)⟩

theorem LiteralPlaneDisc.portion_mono {A B : Set SphereSpace} (L : LiteralPlaneDisc D f A)
    (R : LiteralPlaneDisc D f B) (h : A ⊆ B) : L.portion ≤ R.portion := by
  have vertices : L.vertices ⊆ R.vertices := by
    rw [L.vertices_eq, R.vertices_eq]
    exact image_mono (fun _ hx => h hx)
  refine ⟨vertices, ?_⟩
  rintro e x y ⟨⟨rfl, edge⟩, hx, hy⟩
  obtain ⟨u, v, huv, rfl, rfl, line⟩ := (L.edge_eq x y).1 (L.graph.mem_edgeSet.1 edge)
  have adj := (R.edge_eq (f u) (f v)).2 ⟨u, v, huv, rfl, rfl, line.trans h⟩
  exact ⟨⟨rfl, R.graph.mem_edgeSet.2 adj⟩, vertices hx, vertices hy⟩

/-- The collar keeps the actual arcs of the surviving core. An edge in
the outer disc that is absent from the inner disc cannot enter its
interior, since its open arc cannot cross the drawn cycle. -/
theorem LiteralPlaneDisc.draw_cut_collar [Finite V]
    {A B : Set SphereSpace} (L : LiteralPlaneDisc D f A) (R : LiteralPlaneDisc D f B)
    (host : R.graph ≤ G) (closed : IsClosed A) (circle : IsOArc (frontier A))
    (boundary : frontier A ⊆ D.drawing.U)
    (I : Set V) (strict : ∀ x, x ∈ I ↔ ∃ u, f u = x ∧ D.vertexPoint u ∈ interior A) :
    let N := receiverCutCollar L.portion R.portion I
    ∃ Γ : GraphDrawing N SphereSpace,
      Γ.drawing.U ⊆ B \ interior A ∧
      (∀ x : N.vertexSet, ∃ u, f u = x.val ∧ (Γ.iso.vertexEquiv x).val = D.vertexPoint u) ∧
      ∀ e : N.edgeSet, ∃ t : Q.edgeSet, Sym2.map f t.val = e.val ∧
        closure (Γ.iso.edgeEquiv e).val = closure (D.edge t).val := by
  intro N
  classical
  have below : N ≤ R.portion := Graph.restrict_le.trans (Graph.induce_le inter_subset_left)
  obtain ⟨_, Γ₀, support₀, vertex₀, edge₀⟩ :=
    draw_receiver_disc_portion R.drawing host R.chart R.chart_open.isEmbedding
  obtain ⟨Γ, support, _, _, vertex, _, edge, _⟩ := GM09.GraphDrawing.ofSubgraph Γ₀ below
  have points (x : N.vertexSet) : ∃ u, f u = x.val ∧ (Γ.iso.vertexEquiv x).val = D.vertexPoint u := by
    have here : x.val ∈ R.vertices := below.vertexSet_mono x.2
    rw [R.vertices_eq] at here
    obtain ⟨u, _, hu⟩ := here
    exact ⟨u, hu, (vertex x).trans ((vertex₀ ⟨x.val, below.vertexSet_mono x.2⟩).trans
      (hu ▸ R.vertex_position u))⟩
  have arcs (e : N.edgeSet) : ∃ t : Q.edgeSet, Sym2.map f t.val = e.val ∧
      closure (Γ.iso.edgeEquiv e).val = closure (D.edge t).val ∧
      closure (D.edge t).val ⊆ B \ interior A := by
    obtain ⟨x, y, link⟩ := N.exists_isLink_of_mem_edgeSet e.2
    obtain ⟨⟨same, adj⟩, _, _⟩ := below.isLink_mono link
    obtain ⟨u, v, h, rfl, rfl, place⟩ := (R.edge_eq x y).1 (R.graph.mem_edgeSet.1 (same ▸ adj))
    let t : Q.edgeSet := ⟨s(u, v), h⟩
    have noInner : ¬ closure (D.edge t).val ⊆ A := by
      intro hA
      have insideU : f u ∈ L.vertices := L.vertices_eq.symm ▸
        mem_image_of_mem f (hA ((D.incident u t).2 (Sym2.mem_mk_left _ _)))
      have insideV : f v ∈ L.vertices := L.vertices_eq.symm ▸
        mem_image_of_mem f (hA ((D.incident v t).2 (Sym2.mem_mk_right _ _)))
      have eL : L.graph.Adj (f u) (f v) := (L.edge_eq _ _).2 ⟨u, v, h, rfl, rfl, hA⟩
      have left : L.portion.IsLink e.val (f u) (f v) :=
        ⟨⟨same, same.symm ▸ L.graph.mem_edgeSet.2 eL⟩, insideU, insideV⟩
      exact (show e.val ∉ L.portion.edgeSet from link.1) left.edge_mem
    have disjFront := (GM14.edge_subset_or_disjoint_of_isOArc circle boundary (D.edge t).2).resolve_left
      (fun hsub => noInner (closure_minimal (hsub.trans closed.frontier_subset) closed))
    have disj := (GM14.subset_or_disjoint_of_frontier closed
      (D.edge t).2.2.2.1.isConnected.isPreconnected disjFront).resolve_left
        (fun hsub => noInner (closure_minimal hsub closed))
    have clear : closure (D.edge t).val ⊆ (interior A)ᶜ :=
      closure_minimal (fun _ hz hi => disjoint_left.1 disj hz (interior_subset hi)) isOpen_interior.isClosed_compl
    have register : closure (Γ₀.iso.edgeEquiv ⟨e.val, below.edgeSet_mono e.2⟩).val =
        closure (D.edge t).val := by
      have link₀ : R.portion.IsLink s(f u, f v) (f u) (f v) := same ▸ below.isLink_mono link
      have eq := edge₀ (f u) (f v) link₀
      rw [R.line_position u v h, image_preimage_eq_of_subset (place.trans R.disc_in_range)] at eq
      have hlabel : (⟨e.val, below.edgeSet_mono e.2⟩ :
          ((Graph.ofSimpleGraph R.graph).induce R.vertices).edgeSet) =
          ⟨s(f u, f v), link₀.edge_mem⟩ := Subtype.ext same
      rw [hlabel]
      exact eq
    have anchored := congrArg closure (edge e.val e.2)
    rw [graphDrawingEdgeSet_eq Γ e.2, graphDrawingEdgeSet_eq Γ₀ (below.edgeSet_mono e.2)] at anchored
    exact ⟨t, same.symm, anchored.trans register, fun _ hz => ⟨place hz, clear hz⟩⟩
  refine ⟨Γ, ?_, points, fun e => let ⟨t, h, eq, _⟩ := arcs e; ⟨t, h, eq⟩⟩
  rw [support]
  rintro z (hz | hz)
  · obtain ⟨x, hx, hx₀, rfl⟩ := mem_iUnion₂.1 hz
    obtain ⟨u, hu, eq⟩ := points ⟨x, hx⟩
    have hzΓ : (Γ₀.iso.vertexEquiv ⟨x, hx₀⟩).val ∈ Γ₀.drawing.U :=
      Γ₀.drawing.V_subset_U (Γ₀.iso.vertexEquiv ⟨x, hx₀⟩).2
    rw [support₀] at hzΓ
    obtain ⟨w, hw, hzw⟩ := hzΓ
    exact ⟨hzw ▸ R.drawing_inside hw, fun hi => (show x ∉ I from hx.2)
      ((strict x).2 ⟨u, hu, eq ▸ (vertex ⟨x, hx⟩).symm ▸ hi⟩)⟩
  · obtain ⟨e, he, hz⟩ := mem_iUnion₂.1 hz
    rw [← edge e he, graphDrawingEdgeSet_eq Γ he] at hz
    obtain ⟨t, _, eq, place⟩ := arcs ⟨e, he⟩
    exact place (eq ▸ hz)

private theorem receiver_mapped_core_circuit (f : U ↪ V) {N : Graph V (Sym2 V)}
    {z : U} (P : Q.Walk z z) (cycle : P.IsCycle)
    (vertices : ∀ u ∈ P.support, f u ∈ N.vertexSet)
    (links : ∀ ⦃u v⦄, s(u, v) ∈ P.edges → Q.Adj u v → N.IsLink s(f u, f v) (f u) (f v)) :
    ∃ C : Graph V (Sym2 V), IsGraphCircuit N C ∧
      C.vertexSet = f '' {v | v ∈ P.support} ∧ C.edgeSet = Sym2.map f '' {e | e ∈ P.edges} := by
  let incl : Q →g Q.map f := ⟨f, fun h => map_adj_apply.2 h⟩
  let W := P.map incl
  have verts (v : V) (hv : v ∈ W.support) : v ∈ N.vertexSet := by
    rw [Walk.support_map, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    exact vertices u hu
  have edges {x y : V} (he : s(x, y) ∈ W.edges) (e : (Q.map f).Adj x y) : N.IsLink s(x, y) x y := by
    obtain ⟨u, v, huv, rfl, rfl⟩ := (SimpleGraph.map_adj f Q x y).1 e
    rw [Walk.edges_map, List.mem_map] at he
    obtain ⟨a, ha, eq⟩ := he
    change Sym2.map f a = Sym2.map f s(u, v) at eq
    exact links (Sym2.map.injective f.injective eq ▸ ha) huv
  obtain ⟨C, hC, vC, eC⟩ := receiver_circuit_of_cycle W (cycle.map f.injective) verts (@edges)
  refine ⟨C, hC, ?_, ?_⟩
  · rw [vC]
    ext x
    change x ∈ (P.map incl).support ↔ _
    rw [Walk.support_map, List.mem_map]
    rfl
  · rw [eC]
    ext e
    change e ∈ (P.map incl).edges ↔ _
    rw [Walk.edges_map, List.mem_map]
    rfl

/-- Every ring strictly between the cut rims is a circuit of the collar
on the original host labels. -/
theorem LiteralPlaneDisc.cut_collar_circuit {A B : Set SphereSpace}
    (L : LiteralPlaneDisc D f A) (R : LiteralPlaneDisc D f B) (I : Set V)
    (strict : ∀ x, x ∈ I ↔ ∃ u, f u = x ∧ D.vertexPoint u ∈ interior A)
    {z : U} (P : Q.Walk z z) (cycle : P.IsCycle) (between : D.walkTrace P ⊆ B \ A) :
    let N := receiverCutCollar L.portion R.portion I
    ∃ C : Graph V (Sym2 V), IsGraphCircuit N C ∧
      C.vertexSet = f '' {v | v ∈ P.support} ∧ C.edgeSet = Sym2.map f '' {e | e ∈ P.edges} := by
  intro N
  have outside {u : U} (hu : D.vertexPoint u ∈ D.walkTrace P) : f u ∈ Iᶜ := by
    intro hx
    obtain ⟨v, he, hv⟩ := (strict (f u)).1 hx
    exact (between hu).2 (interior_subset (f.injective he ▸ hv))
  refine receiver_mapped_core_circuit f P cycle ?_ ?_
  · intro u hu
    have hp := D.vertex_mem_walkTrace P hu
    have hv : f u ∈ R.vertices := R.vertices_eq.symm ▸ mem_image_of_mem f (between hp).1
    exact ⟨hv, outside hp⟩
  · intro u v original huv
    have trace := D.edge_subset_walkTrace P huv original
    have link := R.portion_link huv (trace.trans (between.trans sdiff_subset))
    have noInner : s(f u, f v) ∉ L.portion.edgeSet := by
      intro h
      have hL : L.portion ≤ Graph.ofSimpleGraph L.graph := Graph.induce_le (subset_univ _)
      obtain ⟨u', v', _, hu, hv, place⟩ := (L.edge_eq _ _).1 (L.graph.mem_edgeSet.1 (hL.edgeSet_mono h))
      have eu := f.injective hu
      have ev := f.injective hv
      subst u' v'
      let t : Q.edgeSet := ⟨s(u, v), huv⟩
      have p := (D.incident u t).2 (Sym2.mem_mk_left _ _)
      exact (between (trace p)).2 (place p)
    have point (a : U) (h : a ∈ s(u, v)) := outside (trace ((D.incident a ⟨s(u, v), huv⟩).2 h))
    exact ⟨noInner, link, ⟨link.left_mem, point u (Sym2.mem_mk_left _ _)⟩,
      ⟨link.right_mem, point v (Sym2.mem_mk_right _ _)⟩⟩

/-- Two strictly nested literal cuts and the drawn rings between them
give a nested exterior society of the host. The two boundary orders
come from the same presentation of the exact collar. -/
theorem LiteralPlaneDisc.nested_exterior [Nonempty U] [Finite V] {A B : Set SphereSpace}
    (L : LiteralPlaneDisc D f A) (R : LiteralPlaneDisc D f B)
    (host : R.graph ≤ G) (hA : IsClosedDisc A) (hB : IsClosedDisc B) (inside : A ⊆ interior B)
    (boundary : frontier A ⊆ D.drawing.U) (I J X Y : Set V)
    (left : L.vertices = I ∪ X) (right : R.vertices = J ∪ Y)
    (ix : X ⊆ Iᶜ) (jy : Y ⊆ Jᶜ)
    (locI : ∀ x, x ∈ I ↔ ∃ u, f u = x ∧ D.vertexPoint u ∈ interior A)
    (locJ : ∀ x, x ∈ J ↔ ∃ u, f u = x ∧ D.vertexPoint u ∈ interior B)
    (locX : ∀ x, x ∈ X ↔ ∃ u, f u = x ∧ D.vertexPoint u ∈ frontier A)
    (locY : ∀ x, x ∈ Y ↔ ∃ u, f u = x ∧ D.vertexPoint u ∈ frontier B)
    (incident : ∀ ⦃e x y⦄, (Graph.ofSimpleGraph G).IsLink e x y →
      x ∈ J ∨ y ∈ J → e ∈ R.portion.edgeSet)
    {r : ℕ} (Δ : Fin r → Set SphereSpace) (z : Fin r → U)
    (W : ∀ i, Q.Walk (z i) (z i)) (cycle : ∀ i, (W i).IsCycle)
    (disc : ∀ i, IsClosedDisc (Δ i)) (rim : ∀ i, frontier (Δ i) = D.walkTrace (W i))
    (between : ∀ i, A ⊆ interior (Δ i) ∧ Δ i ⊆ interior B)
    (nested : ∀ i j, i < j → Δ j ⊆ interior (Δ i)) :
    ∃ (Ω Φ : CyclicPerm V) (hΩ : Ω.bar ⊆ Iᶜ) (_hΦ : Φ.bar ⊆ Jᶜ),
      Ω.bar = X ∧ Φ.bar = Y ∧ IsNestedSociety (receiverCutSociety G L.portion I Ω hΩ) r ∧
      ∃ φ : Circle ≃ₜ discBd (interior A)ᶜ,
        AgreesWithOArcHomeo (D.vertexPoint ∘ Function.invFun f) Ω (discBd (interior A)ᶜ) φ := by
  classical
  let A' := (interior A)ᶜ
  let B' := (interior B)ᶜ
  let N := receiverCutCollar L.portion R.portion I
  obtain ⟨hA', bdA⟩ := sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere hA
  obtain ⟨hB', bdB⟩ := sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere hB
  have frontA : discBd A' = frontier A :=
    bdA.trans (GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hA).symm
  have frontB : discBd B' = frontier B :=
    bdB.trans (GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hB).symm
  have collarSub : B' ⊆ A' := compl_subset_compl.2 (interior_subset.trans inside)
  obtain ⟨Γ, supp, points, arcs⟩ := L.draw_cut_collar R host hA.isClosed
    (frontA ▸ hA'.isOArc_discBd) boundary I locI
  have onAnnulus : Γ.drawing.U ⊆ A' \ discInt B' := by
    intro x hx
    refine ⟨(supp hx).2, ?_⟩
    rintro ⟨hout, noRim⟩
    exact noRim (frontB.symm ▸ (show x ∈ frontier B from ⟨subset_closure (supp hx).1, hout⟩))
  have strict : L.vertices ⊆ J := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := L.vertices_eq ▸ hx
    exact (locJ _).2 ⟨u, rfl, inside hu⟩
  have loc {H : Set V} {F : Set SphereSpace} (h : H ⊆ N.vertexSet)
      (iffPoint : ∀ x, x ∈ H ↔ ∃ u, f u = x ∧ D.vertexPoint u ∈ F) :
      {v | ∃ hv : v ∈ N.vertexSet, (Γ.iso.vertexEquiv ⟨v, hv⟩).val ∈ F} = H := by
    ext v
    constructor
    · rintro ⟨hv, hp⟩
      obtain ⟨u, eq, pt⟩ := points ⟨v, hv⟩
      exact (iffPoint v).2 ⟨u, eq, pt ▸ hp⟩
    · intro hv
      obtain ⟨u, eq, hp⟩ := (iffPoint v).1 hv
      obtain ⟨w, ew, pt⟩ := points ⟨v, h hv⟩
      exact ⟨h hv, pt.symm ▸ f.injective (eq.trans ew.symm) ▸ hp⟩
  have hLR := L.portion_mono R (inside.trans interior_subset)
  have hX : X ⊆ N.vertexSet := by
    intro x hx
    have hL : x ∈ L.vertices := left.symm ▸ Or.inr hx
    exact ⟨hLR.vertexSet_mono hL, ix hx⟩
  have hY : Y ⊆ N.vertexSet := by
    intro x hy
    have hR : x ∈ R.vertices := right.symm ▸ Or.inr hy
    exact ⟨hR, fun hi => jy hy (strict (left.symm ▸ Or.inl hi))⟩
  let : Nonempty SphereSpace := ⟨(hA.isOArc_discBd.some (1 : Circle)).val⟩
  obtain ⟨Ω, Φ, h₁, _, P, c, g, orderA, orderB, hc, _, hg, hgc, eqA, eqB, pos, coordinates, trace⟩ :=
    receiver_annular_presentation Γ hA' hB' collarSub onAnnulus
  have barA : Ω.bar = X := orderA.trans (frontA.symm ▸ loc hX locX)
  have barB : Φ.bar = Y := orderB.trans (frontB.symm ▸ loc hY locY)
  have hΩ : Ω.bar ⊆ Iᶜ := barA.symm ▸ ix
  have hΦ : Φ.bar ⊆ Jᶜ := barB.symm ▸ jy
  refine ⟨Ω, Φ, hΩ, hΦ, barA, barB, ?_, ?_⟩
  swap
  · have bd : subBd P.Δ = c '' discBd A' := eqA.symm ▸ (coordinates A' Subset.rfl hA').2
    apply receiver_pull_back_outer_order P hc hg hgc bd
    intro v hv
    obtain ⟨u, e, pt⟩ := points ⟨v, h₁ hv⟩
    change f u = v at e
    have hv' := orderA ▸ hv
    have loc : (Γ.iso.vertexEquiv ⟨v, h₁ hv⟩).val ∈ discBd A' := hv'.2
    have same : Function.invFun f v = u := e ▸ (Function.leftInverse_invFun f.injective u)
    refine ⟨discBd_subset _ ?_, ?_⟩
    · change D.vertexPoint (Function.invFun f v) ∈ discBd A'
      rwa [same, ← pt]
    · change (P.Γ.iso.vertexEquiv ⟨v, h₁ hv⟩).val = c (D.vertexPoint (Function.invFun f v))
      rw [pos, pt, same]
  have hR := (draw_receiver_disc_portion R.drawing host R.chart R.chart_open.isEmbedding).1
  obtain ⟨hU, hN, cover, overlap, _, _⟩ := receiver_nested_cut_decomposition hR hLR
    (barA.symm ▸ left) hΩ hΦ (barB.symm ▸ right) strict incident
  have fits (i : Fin r) : D.walkTrace (W i) ⊆ B \ A := by
    rw [← rim i]
    exact fun _ hx => ⟨interior_subset ((between i).2 ((disc i).isClosed.frontier_subset hx)),
      fun h => hx.2 ((between i).1 h)⟩
  choose C circuits cV cE using fun i => L.cut_collar_circuit R I locI (W i) (cycle i) (fits i)
  have opposite (i : Fin r) := sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere (disc i)
  have front (i : Fin r) : discBd (interior (Δ i))ᶜ = graphDrawingSubgraphU Γ (C i) := by
    rw [receiver_exact_walk_trace D f Γ (circuits i).1 (W i) (cV i) (cE i) points arcs]
    change discBd (interior (Δ i))ᶜ = D.walkTrace (W i)
    rw [← rim i, (opposite i).2, GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface (disc i)]
  have apart : Pairwise fun i j => Disjoint (C i).vertexSet (C j).vertexSet := by
    suffices step : ∀ ⦃i j⦄, i < j → Disjoint (C i).vertexSet (C j).vertexSet by
      intro i j h
      exact (lt_or_gt_of_ne h).elim (fun e => step e) (fun e => (step e).symm)
    intro i j hij
    rw [cV, cV]
    refine disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ ⟨v, hv, eq⟩
    have hi : D.vertexPoint u ∈ frontier (Δ i) := (rim i).symm ▸ D.vertex_mem_walkTrace _ hu
    have hj : D.vertexPoint v ∈ frontier (Δ j) := (rim j).symm ▸ D.vertex_mem_walkTrace _ hv
    exact hi.2 (f.injective eq ▸ nested i j hij ((disc j).isClosed.frontier_subset hj))
  have sets (i : Fin r) : B' ⊆ (interior (Δ i))ᶜ ∧ (interior (Δ i))ᶜ ⊆ A' :=
    ⟨compl_subset_compl.2 (interior_subset.trans (between i).2),
      compl_subset_compl.2 (interior_subset.trans (between i).1)⟩
  have mono : Monotone (fun i => (interior (Δ i))ᶜ) := by
    intro i j h
    rcases h.lt_or_eq with hlt | rfl
    · exact compl_subset_compl.2 (interior_subset.trans (nested i j hlt))
    · exact Subset.rfl
  have hnest := receiver_nest_of_disc_coordinates P Γ c eqA eqB coordinates trace C
    (fun i => (interior (Δ i))ᶜ) circuits apart (fun i => (opposite i).1) front sets mono
  exact receiver_nested_of_exact_presentation P (eqB.symm ▸ (coordinates B' collarSub hB').1)
    hU hN cover rfl rfl overlap C hnest

/-- Build the nested exterior at the inner rim of a clean surviving
receiver collar in the apex-deleted host. The inner drawing keeps the
original vertex positions and every edge at a strict interior vertex. -/
theorem SphericalCut.receiver_nested_exterior_after_clearing
    {n a₁ u₁ b₁ h b r : ℕ} {H : SimpleGraph (Fin n)} {T : HostTangle H} {A₀ : Set (Fin n)}
    (cut : SphericalCut T A₀ a₁ u₁ b₁ h) (C : TrackedClearing cut.coreDrawing.drawing cut.designated b)
    (a : Fin n) (ha : a ∈ cut.major)
    (cleared : ∀ c ∈ cut.major, c ≠ a → cut.apexNeighbours C.drawing c = ∅)
    {A B : Set SphereSpace} (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    (outside : Bᶜ.Nonempty) (clean : ∀ p ∈ C.designated, Disjoint B p) (inside : A ⊆ interior B)
    {x y : cut.coreVertices} (P : cut.coreGraph.Walk x x) (Q : cut.coreGraph.Walk y y)
    (hP : P.IsCycle) (hQ : Q.IsCycle)
    (frontP : frontier A = cut.coreDrawing.walkTrace P) (frontQ : frontier B = cut.coreDrawing.walkTrace Q)
    (Δ : Fin r → Set SphereSpace) (z : Fin r → cut.coreVertices)
    (W : ∀ i, cut.coreGraph.Walk (z i) (z i)) (cycle : ∀ i, (W i).IsCycle)
    (disc : ∀ i, IsClosedDisc (Δ i)) (rim : ∀ i, frontier (Δ i) = cut.coreDrawing.walkTrace (W i))
    (between : ∀ i, A ⊆ interior (Δ i) ∧ Δ i ⊆ interior B)
    (nested : ∀ i j, i < j → Δ j ⊆ interior (Δ i)) :
    let V := ↥({a}ᶜ : Set (Fin n))
    let G := delete H {a}
    let O := (interior A)ᶜ
    ∃ (K : Graph V (Sym2 V)) (E : Society V (Sym2 V)) (Γ : GraphDrawing K SphereSpace)
      (ν : V → SphereSpace) (φ : Circle ≃ₜ discBd O) (f : cut.coreVertices ↪ V),
      K ≤ Graph.ofSimpleGraph G ∧ E.G ≤ Graph.ofSimpleGraph G ∧
      K.vertexSet ∩ E.G.vertexSet = E.Ω.bar ∧ K.vertexSet ∪ E.G.vertexSet = univ ∧
      K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet ∧
      Disjoint K.edgeSet E.G.edgeSet ∧ IsClosedDisc O ∧ Γ.drawing.U ⊆ A ∧
      A ∩ O ⊆ discBd O ∧ (∀ v : K.vertexSet, (Γ.iso.vertexEquiv v).val = ν v.val) ∧
      AgreesWithOArcHomeo ν E.Ω (discBd O) φ ∧ IsNestedSociety E r ∧
      (∀ u, (f u).val = u.val) ∧ (∀ u, cut.coreDrawing.vertexPoint u ∈ interior A →
        f u ∈ K.vertexSet \ E.G.vertexSet) ∧
      (∀ u (hu : f u ∈ K.vertexSet), (Γ.iso.vertexEquiv ⟨f u, hu⟩).val = cut.coreDrawing.vertexPoint u) ∧
      (∀ ⦃e u v⦄, u ∈ K.vertexSet \ E.G.vertexSet → (Graph.ofSimpleGraph G).IsLink e u v → K.IsLink e u v) ∧
      (∀ {u : cut.coreVertices} (W : cut.coreGraph.Walk u u), W.IsCycle → cut.coreDrawing.walkTrace W ⊆ A →
        ∃ R, IsGraphCircuit K R ∧ graphDrawingSubgraphU Γ R = cut.coreDrawing.walkTrace W ∧
          R.vertexSet = f '' {v | v ∈ W.support}) ∧
      ∀ ⦃u v : cut.coreVertices⦄ (e : cut.coreGraph.Adj u v),
        closure (cut.coreDrawing.edge ⟨s(u, v), e⟩).val ⊆ A →
        ∃ h : K.IsLink s(f u, f v) (f u) (f v),
          closure (Γ.iso.edgeEquiv ⟨s(f u, f v), h.edge_mem⟩).val =
            closure (cut.coreDrawing.edge ⟨s(u, v), e⟩).val := by
  intro V G O
  let : Nonempty cut.coreVertices := ⟨x⟩
  have sub := inside.trans interior_subset
  obtain ⟨f, L, P', hf, _, _, left, apartL, hostL, incidenceL, locI, locX⟩ :=
    cut.literal_receiver_disc C a ha cleared hA (outside.mono (compl_subset_compl.2 sub))
      (fun p hp => (clean p hp).mono_left sub) P hP frontP
  obtain ⟨g, R, Q', hg, _, _, right, apartR, hostR, incidenceR, locJ, locY⟩ :=
    cut.literal_receiver_disc C a ha cleared hB outside clean Q hQ frontQ
  have same : g = f := Function.Embedding.ext (fun u => Subtype.ext ((hg u).trans (hf u).symm))
  subst g
  let I := strictCycleVertices L.drawing P'.support.dropLast
  let J := strictCycleVertices R.drawing Q'.support.dropLast
  let X : Set V := {v | v ∈ P'.support.dropLast}
  let Y : Set V := {v | v ∈ Q'.support.dropLast}
  have ix : X ⊆ Iᶜ := fun _ hv hi => disjoint_left.1 apartL hi hv
  have jy : Y ⊆ Jᶜ := fun _ hv hj => disjoint_left.1 apartR hj hv
  have boundary : frontier A ⊆ cut.coreDrawing.drawing.U := frontP ▸
    (GM11.walkDrawing_isSubdrawing cut.coreDrawing.drawing (cut.coreDrawing.walk P)).U_subset
  have incident {A' : Set SphereSpace} (L' : LiteralPlaneDisc cut.coreDrawing f A')
      {I' : Set V} (hI' : I' ⊆ L'.vertices)
      (keep : ∀ x ∈ I', ∀ y, G.Adj x y → y ∈ L'.vertices ∧ L'.graph.Adj x y)
      ⦃e x y⦄ (link : (Graph.ofSimpleGraph G).IsLink e x y) (strict : x ∈ I' ∨ y ∈ I') :
      e ∈ L'.portion.edgeSet := by
    obtain ⟨rfl, adj⟩ := link
    have edge := G.mem_edgeSet.1 adj
    rcases strict with hx | hy
    · obtain ⟨hy, he⟩ := keep x hx y edge
      exact (show L'.portion.IsLink s(x, y) x y from
        ⟨⟨rfl, L'.graph.mem_edgeSet.2 he⟩, hI' hx, hy⟩).edge_mem
    · obtain ⟨hx, he⟩ := keep y hy x edge.symm
      exact (show L'.portion.IsLink s(x, y) x y from
        ⟨⟨rfl, L'.graph.mem_edgeSet.2 he.symm⟩, hx, hI' hy⟩).edge_mem
  have strictL : I ⊆ L.vertices := fun _ hx => left.symm ▸ Or.inl hx
  have strictR : J ⊆ R.vertices := fun _ hx => right.symm ▸ Or.inl hx
  obtain ⟨Ω, _, hΩ, _, bar, _, nest, φ, order⟩ := L.nested_exterior R hostR hA hB inside
    boundary I J X Y left right ix jy locI locJ locX locY (incident R strictR incidenceR)
    Δ z W cycle disc rim between nested
  let E := receiverCutSociety G L.portion I Ω hΩ
  obtain ⟨hK, Γ, supp, point, edge⟩ := draw_receiver_disc_portion L.drawing hostL L.chart L.chart_open.isEmbedding
  obtain ⟨eHost, meetV, allV, allE, apart⟩ := receiver_cut_decomposition hK I Ω hΩ
    (bar.symm ▸ left) (incident L strictL incidenceL)
  obtain ⟨discO, bdO⟩ := sphere_exterior_disc sphereSpace_isClosedSurface sphereSpace_isSphere hA
  let ν := cut.coreDrawing.vertexPoint ∘ Function.invFun f
  refine ⟨L.portion, E, Γ, ν, φ, f, hK, eHost, meetV, allV, allE, apart, discO, ?_, ?_, ?_, order, nest, hf,
    ?_, ?_, ?_, ?_, ?_⟩
  · rw [supp]
    rintro _ ⟨w, hw, rfl⟩
    exact L.drawing_inside hw
  · rintro w ⟨hw, hn⟩
    rw [bdO, ← GM14.IsClosedDisc.frontier_eq_discBd sphereSpace_isClosedSurface hA]
    exact ⟨subset_closure hw, hn⟩
  · intro v
    have hv : v.val ∈ L.vertices := v.2
    obtain ⟨u, _, hu⟩ := L.vertices_eq ▸ hv
    have inv : Function.invFun f v.val = u := hu ▸ Function.leftInverse_invFun f.injective u
    refine (point v).trans ?_
    change L.chart (L.drawing.pt v.val) = cut.coreDrawing.vertexPoint (Function.invFun f v.val)
    rw [inv, ← hu, L.vertex_position]
  · intro u hu
    have hi : f u ∈ I := (locI _).2 ⟨u, rfl, hu⟩
    exact ⟨strictL hi, fun h => h hi⟩
  · intro u hu
    exact (point ⟨f u, hu⟩).trans (L.vertex_position u)
  · intro e u v hu link
    have hi : u ∈ I := by
      by_contra hn
      have rim : u ∈ Ω.bar := bar.symm ▸ (show u ∈ X from (left ▸ hu.1 : u ∈ I ∪ X).resolve_left hn)
      exact hu.2 (meetV.symm ▸ rim : u ∈ L.portion.vertexSet ∩ E.G.vertexSet).2
    exact (hK.isLink_iff (incident L strictL incidenceL link (Or.inl hi))).2 link
  · intro u W hw hTrace
    obtain ⟨C', hC', hV, hE⟩ := receiver_mapped_core_circuit f W hw
      (N := L.portion) (fun v hv => show f v ∈ L.vertices from
        L.vertices_eq.symm ▸ mem_image_of_mem f (hTrace (cut.coreDrawing.vertex_mem_walkTrace W hv)))
      (fun _ _ he adj => L.portion_link adj ((cut.coreDrawing.edge_subset_walkTrace W adj he).trans hTrace))
    refine ⟨C', hC', receiver_exact_walk_trace cut.coreDrawing f Γ hC'.1 W hV hE ?_ ?_, hV⟩
    · intro v
      have hv : v.val ∈ L.vertices := v.2
      have hw : v.val ∈ f '' (cut.coreDrawing.vertexPoint ⁻¹' A) := L.vertices_eq ▸ hv
      obtain ⟨w, _, eq⟩ := hw
      exact ⟨w, eq, (point v).trans (by rw [← eq, L.vertex_position])⟩
    · intro e
      obtain ⟨v, w, link⟩ := L.portion.exists_isLink_of_mem_edgeSet e.2
      have same : e.val = s(v, w) := link.1.1
      have adj : e.val ∈ L.graph.edgeSet := link.1.2
      obtain ⟨v', w', original, rfl, rfl, place⟩ :=
        (L.edge_eq v w).1 (L.graph.mem_edgeSet.1 (same ▸ adj))
      let t : cut.coreGraph.edgeSet := ⟨s(v', w'), original⟩
      have h' : L.portion.IsLink s(f v', f w') (f v') (f w') := same ▸ link
      have eq := edge (f v') (f w') h'
      rw [L.line_position v' w' original, image_preimage_eq_of_subset (place.trans L.disc_in_range)] at eq
      have label : (⟨e.val, e.2⟩ : ((Graph.ofSimpleGraph L.graph).induce L.vertices).edgeSet) =
        ⟨s(f v', f w'), h'.edge_mem⟩ := Subtype.ext same
      exact ⟨t, same.symm, (congrArg (fun z => closure (Γ.iso.edgeEquiv z).val) label).trans eq⟩

  · intro u v e stay
    let link := L.portion_link e stay
    refine ⟨link, ?_⟩
    have registered := edge _ _ link
    rw [L.line_position u v e, image_preimage_eq_of_subset (stay.trans L.disc_in_range)] at registered
    exact registered

end Paper2.HighTangle
