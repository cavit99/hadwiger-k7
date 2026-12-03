module

public import Paper2.Basic
public import GraphMinor.GM07.Defs
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.Surface
open GraphMinor.GM07 (SurfaceDigraph IsBoundaryRootedMinor)

variable {S : Type} [TopologicalSpace S]

private theorem edgeEnds_eq (D : Drawing S) {e : Set S} (he : e ∈ D.E) :
    tilde e = closure e ∩ D.V := by
  change closure e \ e = closure e ∩ D.V
  conv_lhs => arg 2; rw [← D.closure_diff_V he]
  ext x
  by_cases hx : x ∈ D.V <;> simp [hx]

private theorem link_of_directed_ends (D : SurfaceDigraph S) {e : Set S} (he : e ∈ D.G.E) :
    D.G.toGraph.IsLink e (D.plus e) (D.minus e) :=
  ⟨he, D.plus_mem e he, D.minus_mem e he,
    (edgeEnds_eq D.G he).symm.trans (D.ends_eq e he).symm⟩

noncomputable def orientDrawing [Nonempty S] (D : Drawing S) : SurfaceDigraph S := by
  classical
  have hends (e : Set S) (he : e ∈ D.E) := D.toGraph.exists_isLink_of_mem_edgeSet he
  let plus (e : Set S) := if he : e ∈ D.E then (hends e he).choose else Classical.arbitrary S
  let minus (e : Set S) :=
    if he : e ∈ D.E then (hends e he).choose_spec.choose else Classical.arbitrary S
  -- Off the edge set the endpoint functions impose no conditions.
  exact {
    G := D
    plus := plus
    minus := minus
    plus_mem := fun e he => by
      simpa only [plus, dite_eq_left he] using (hends e he).choose_spec.choose_spec.2.1
    minus_mem := fun e he => by
      simpa only [minus, dite_eq_left he] using (hends e he).choose_spec.choose_spec.2.2.1
    ends_eq := fun e he => by
      simp only [plus, minus, dite_eq_left he]
      exact (hends e he).choose_spec.choose_spec.2.2.2.symm.trans
        (edgeEnds_eq D he).symm
  }

private theorem connected_induce_of_subdrawing {D B : Drawing S} (hBD : B.IsSubdrawing D)
    (hB : B.IsConnected) :
    (D.toGraph.toSimpleGraph.induce {x | x.val ∈ B.V}).Connected := by
  let Q := D.toGraph.toSimpleGraph.induce {x | x.val ∈ B.V}
  let lift (x : S) (hx : x ∈ B.V) : {x : D.V // x.val ∈ B.V} := ⟨⟨x, hBD.1 hx⟩, hx⟩
  have hwalk {x y : S} (w : GraphWalk B.toGraph x y) :
      Q.Reachable (lift x (w.mem_vertexSet_of_mem_support w.start_mem_support))
        (lift y (w.mem_vertexSet_of_mem_support w.end_mem_support)) := by
    induction w with
    | nil _ => exact SimpleGraph.Reachable.rfl
    | @cons x z y e he w ih =>
      by_cases hxz : x = z
      · subst x
        exact ih
      · refine SimpleGraph.Reachable.trans ?_ ih
        apply SimpleGraph.Adj.reachable
        refine ⟨fun heq => hxz (congrArg Subtype.val heq),
          e, (hBD.isLink_iff he.1).mp he⟩
  refine Q.connected_iff.mpr ⟨?_, ?_⟩
  · intro x y
    obtain ⟨w⟩ := hB.2 x.val x.2 y.val y.2
    exact hwalk w
  · obtain ⟨x, hx⟩ := hB.1
    exact ⟨lift x hx⟩

theorem isMinor_of_directed_drawing_minor {W : Type} {F : SimpleGraph W}
    {H G : SurfaceDigraph S} (he : Iso (Graph.ofSimpleGraph F) H.G.toGraph)
    (h : IsBoundaryRootedMinor H G) :
    IsMinor F G.G.toGraph.toSimpleGraph := by
  obtain ⟨_, branch, edge, hbranch, hedge, hdis, _, _, hinc, _⟩ := h
  let vertex (v : W) : H.G.V := he.vertexEquiv ⟨v, mem_univ v⟩
  have hv : Function.Injective vertex := fun _ _ h => congrArg Subtype.val (he.vertexEquiv.injective h)
  refine ⟨⟨fun v => {x | x.val ∈ (branch (vertex v)).V}, ?_, ?_, ?_⟩⟩
  · intro i
    have hb := hbranch _ (vertex i).2
    exact connected_induce_of_subdrawing hb.1 hb.2.2
  · intro i j hij
    exact Set.disjoint_left.mpr fun x hi hj => Set.disjoint_left.mp
      (hdis _ (vertex i).2 _ (vertex j).2 (fun h => hij (hv (Subtype.ext h)))) hi hj
  · intro i j hij
    let e : (Graph.ofSimpleGraph F).edgeSet := ⟨s(i, j), F.mem_edgeSet.mpr hij⟩
    let f := he.edgeEquiv e
    have hf : H.G.toGraph.IsLink f (vertex i) (vertex j) :=
      (he.isLink_iff e ⟨i, mem_univ i⟩ ⟨j, mem_univ j⟩).mp ⟨rfl, e.2⟩
    have hw := hedge f f.2
    have hc := hinc f f.2
    let x : G.G.V := ⟨G.plus (edge f), G.plus_mem _ hw⟩
    let y : G.G.V := ⟨G.minus (edge f), G.minus_mem _ hw⟩
    have hlink : G.G.toGraph.Adj x y := ⟨edge f, link_of_directed_ends G hw⟩
    have hcontact (a b : W) (hab : a ≠ b)
        (hx : x.val ∈ (branch (vertex a)).V) (hy : y.val ∈ (branch (vertex b)).V) :
        x ≠ y := by
      intro hxy
      exact Set.disjoint_left.mp
        (hdis _ (vertex a).2 _ (vertex b).2 (fun h => hab (hv (Subtype.ext h))))
        hx (by rwa [← hxy] at hy)
    rcases (link_of_directed_ends H f.2).eq_and_eq_or_eq_and_eq hf with
      ⟨hi, hj⟩ | ⟨hj, hi⟩
    · have hx : x.val ∈ (branch (vertex i)).V := hi ▸ hc.1
      have hy : y.val ∈ (branch (vertex j)).V := hj ▸ hc.2
      exact ⟨x, hx, y, hy, hcontact i j hij.ne hx hy, hlink⟩
    · have hx : x.val ∈ (branch (vertex j)).V := hj ▸ hc.1
      have hy : y.val ∈ (branch (vertex i)).V := hi ▸ hc.2
      exact ⟨y, hy, x, hx, (hcontact j i hij.ne.symm hx hy).symm, hlink.symm⟩

/-- A relabelling of the vertices and edges of a multigraph induces a
relabelling of its underlying simple graph. -/
def simpleIsoOfGraphIso {V W E F : Type} {G : Graph V E} {H : Graph W F}
    (e : Iso G H) : G.toSimpleGraph ≃g H.toSimpleGraph where
  __ := e.vertexEquiv
  map_rel_iff' := by
    intro x y
    constructor
    · rintro ⟨hne, f, hf⟩
      let f' := e.edgeEquiv.symm ⟨f, hf.edge_mem⟩
      have hf' : H.IsLink (e.edgeEquiv f') (e.vertexEquiv x) (e.vertexEquiv y) := by
        simpa only [f', Equiv.apply_symm_apply] using hf
      exact ⟨fun h => hne (congrArg e.vertexEquiv h), f', (e.isLink_iff f' x y).mpr hf'⟩
    · rintro ⟨hne, f, hf⟩
      let f' : G.edgeSet := ⟨f, hf.edge_mem⟩
      exact ⟨fun h => hne (e.vertexEquiv.injective h), e.edgeEquiv f',
        (e.isLink_iff f' x y).mp hf⟩

/-- Transport Paper 2's branch sets along an isomorphism of the host. -/
theorem isMinor_of_hostIso {U V W : Type} {F : SimpleGraph U} {G : SimpleGraph V}
    {H : SimpleGraph W} (e : G ≃g H) (h : IsMinor F G) : IsMinor F H := by
  obtain ⟨M⟩ := h
  let bag (i : U) : Set W := e '' M.bag i
  refine ⟨⟨bag, ?_, ?_, ?_⟩⟩
  · intro i
    let b : G.induce (M.bag i) ≃g H.induce (bag i) := {
      __ := e.toEquiv.image (M.bag i)
      map_rel_iff' := by intro x y; exact e.map_rel_iff
    }
    exact b.connected_iff.mp (M.connected i)
  · intro i j hij
    rw [Set.disjoint_left]
    rintro w ⟨x, hx, rfl⟩ ⟨y, hy, hey⟩
    exact Set.disjoint_left.mp (M.disjoint hij) hx (e.injective hey ▸ hy)
  · intro i j hij
    obtain ⟨x, hx, y, hy, hxy⟩ := M.contact hij
    exact ⟨e x, mem_image_of_mem _ hx, e y, mem_image_of_mem _ hy, e.map_rel_iff.mpr hxy⟩

end Paper2.ExtDT2014
