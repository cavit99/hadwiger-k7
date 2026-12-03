module

public import Paper2.Surfaces.KleinSplitEdges
public import Paper2.Surfaces.KleinSplitAmbient
public import Paper2.Surfaces.ArcDrawing

/-! A split drawing assembled by lifting the original arcs through a
collapse. Disjointness follows from the original drawing. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Split

open Filter Set Topology SimpleGraph
open scoped Classical

variable {s : SurfaceKind} [T2Space s.Space] {V : Type} [Finite V]
  {G : SimpleGraph V} {v : V} (S : Split G v)

/-- Continuous lifts of the old arcs, together with the split segment,
give a drawing with exactly the required edge endpoints. The collapse
itself is used for graph ownership and disjointness. -/
theorem exists_drawing_of_lifted_arcs
    (A : ArcLayout s (fun (x : V) (e : G.edgeSet) => x ∈ e.val))
    (collapse : s.Space → s.Space) (point : Option V → s.Space)
    (hPoint : ∀ x, collapse (point x) = A.point (x.getD v))
    (segment : unitInterval → s.Space) (hSegment : Continuous segment)
    (hSegmentInj : Function.Injective segment)
    (hSegmentFirst : segment 0 = point (some v)) (hSegmentLast : segment 1 = point none)
    (hSegmentCollapse : ∀ t, collapse (segment t) = A.point v)
    (lift : G.edgeSet → unitInterval → s.Space) (hLift : ∀ e, Continuous (lift e))
    (hLiftFirst : ∀ e, lift e 0 = point (S.endpoint (A.first e) (A.last e)))
    (hLiftLast : ∀ e, lift e 1 = point (S.endpoint (A.last e) (A.first e)))
    (hLiftCollapse : ∀ e t, collapse (lift e t) = A.arc e t) :
    ∃ D : SimpleDrawing s S.graph, (∀ x, (D.vertex x).val = point x) ∧
      ∀ e : Option G.edgeSet, closure (D.edge (S.labelledEdge e)).val =
        range (match e with | none => segment | some e => lift e) := by
  have hPointDistinct : point (some v) ≠ point none := by
    intro he
    have he' : segment 0 = segment 1 := hSegmentFirst.trans (he.trans hSegmentLast.symm)
    exact (by norm_num : (0 : unitInterval) ≠ 1) (hSegmentInj he')
  have hPointInj : Function.Injective point := by
    intro x y h
    have he : x.getD v = y.getD v := A.point.injective
      ((hPoint x).symm.trans ((congrArg collapse h).trans (hPoint y)))
    cases x with
    | none =>
      cases y with
      | none => rfl
      | some b =>
        change v = b at he
        subst b
        exact (hPointDistinct h.symm).elim
    | some a =>
      cases y with
      | none =>
        change a = v at he
        subst a
        exact (hPointDistinct h).elim
      | some b => exact congrArg some he
  have hEnds (e : G.edgeSet) : e.val = s(A.first e,A.last e) :=
    Sym2.ext fun x => (A.incident x e).trans Sym2.mem_iff.symm
  let first : Option G.edgeSet → Option V
    | none => some v
    | some e => S.endpoint (A.first e) (A.last e)
  let last : Option G.edgeSet → Option V
    | none => none
    | some e => S.endpoint (A.last e) (A.first e)
  let arc : Option G.edgeSet → unitInterval → s.Space
    | none => segment
    | some e => lift e
  have hCross (e : G.edgeSet) (t u : unitInterval) (ht : t ∈ arcInterior) :
      lift e t ≠ segment u := by
    intro he
    have h := (hLiftCollapse e t).symm.trans
      ((congrArg collapse he).trans (hSegmentCollapse u))
    exact Set.disjoint_left.mp (A.avoids_vertices e) ⟨t,ht,h⟩ (mem_range_self v)
  let B : ArcLayout s (fun x e => x ∈ (S.labelledEdge e).val) := {
    point := ⟨point,hPointInj⟩
    first := first
    last := last
    incident := by
      intro x e
      cases e with
      | none => exact Sym2.mem_iff
      | some e =>
        change x ∈ S.liftEnds e.val ↔ _
        rw [hEnds e, S.liftEnds_mk]
        exact Sym2.mem_iff
    arc := arc
    continuous := fun e => match e with
      | none => hSegment
      | some e => hLift e
    injective := fun e => match e with
      | none => hSegmentInj
      | some e => fun t u h => A.injective e
        ((hLiftCollapse e t).symm.trans ((congrArg collapse h).trans (hLiftCollapse e u)))
    at_first := fun e => match e with
      | none => hSegmentFirst
      | some e => hLiftFirst e
    at_last := fun e => match e with
      | none => hSegmentLast
      | some e => hLiftLast e
    avoids_vertices := by
      intro e
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,rfl⟩ ⟨x,hx⟩
      cases e with
      | none =>
        have he : x.getD v = v := A.point.injective
          ((hPoint x).symm.trans ((congrArg collapse hx).trans (hSegmentCollapse t)))
        cases x with
        | none =>
          have he' : t = 1 := hSegmentInj (hx.symm.trans hSegmentLast.symm)
          subst t
          exact (lt_irrefl (1 : ℝ)) ht.2
        | some x =>
          change x = v at he
          subst x
          have he' : t = 0 := hSegmentInj (hx.symm.trans hSegmentFirst.symm)
          subst t
          exact (lt_irrefl (0 : ℝ)) ht.1
      | some e =>
        have he : A.point (x.getD v) = A.arc e t :=
          (hPoint x).symm.trans ((congrArg collapse hx).trans (hLiftCollapse e t))
        exact Set.disjoint_left.mp (A.avoids_vertices e) ⟨t,ht,rfl⟩ ⟨x.getD v,he⟩
    disjoint := by
      intro e f hne
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨t,ht,rfl⟩ ⟨u,hu,he⟩
      cases e with
      | none =>
        cases f with
        | none => exact hne rfl
        | some f => exact hCross f u t hu he
      | some e =>
        cases f with
        | none => exact hCross e t u ht he.symm
        | some f =>
          have h : e ≠ f := fun h => hne (congrArg some h)
          have he' := (hLiftCollapse f u).symm.trans
            ((congrArg collapse he).trans (hLiftCollapse e t))
          exact Set.disjoint_left.mp (A.disjoint h) ⟨t,ht,rfl⟩ ⟨u,hu,he'⟩ }
  let L := B.toLabelledDrawing
  let D : SimpleDrawing s S.graph := {
    drawing := L.drawing
    vertex := L.vertex
    edge := S.labelledEdgeEquiv.symm.trans L.edge
    incident := by
      intro x e
      refine (L.incident x (S.labelledEdgeEquiv.symm e)).trans ?_
      rw [show S.labelledEdge (S.labelledEdgeEquiv.symm e) = e from
        S.labelledEdgeEquiv.apply_symm_apply e] }
  refine ⟨D,fun _ => rfl,fun e => ?_⟩
  change closure (B.openEdge (S.labelledEdgeEquiv.symm (S.labelledEdge e))) = range (B.arc e)
  rw [show S.labelledEdgeEquiv.symm (S.labelledEdge e) = e from
    S.labelledEdgeEquiv.symm_apply_apply e]
  exact closure_arcInterior_image (B.continuous e)

/-- A star chart with the designated neighbours on their respective
sides gives the split drawing. The side hypotheses concern only
initial portions of the incident arcs. -/
theorem exists_drawing_of_chart_sides [CompactSpace s.Space]
    (A : ArcLayout s (fun (x : V) (e : G.edgeSet) => x ∈ e.val))
    {D : Set s.Space} (hD : IsClosed D) (chart : KleinSplitChart.Box ≃ₜ D)
    (hRim : ∀ x : D, x.val ∈ frontier D →
      |(chart.symm x).1.val| = 1 ∨ |(chart.symm x).2.val| = 1)
    (hCentre : (chart KleinSplitChart.point).val = A.point v)
    (hFirst : ∀ e : G.edgeSet, A.first e = v →
      ∀ᶠ t in 𝓝[≠] (0 : unitInterval), ∃ p : KleinSplitChart.Box,
        A.arc e t = (chart p).val ∧
          if A.last e ∈ S.first then p.2.val ^ 2 < p.1.val else p.1.val < -p.2.val ^ 2)
    (hLast : ∀ e : G.edgeSet, A.last e = v →
      ∀ᶠ t in 𝓝[≠] (1 : unitInterval), ∃ p : KleinSplitChart.Box,
        A.arc e t = (chart p).val ∧
          if A.first e ∈ S.first then p.2.val ^ 2 < p.1.val else p.1.val < -p.2.val ^ 2) :
    ∃ (f : s.Space → s.Space)
      (L : ↥(({(chart KleinSplitChart.point).val} : Set s.Space)ᶜ) ≃ₜ
        ↥(((Subtype.val ∘ chart) '' KleinSplitChart.splitEdge)ᶜ))
      (B : SimpleDrawing s S.graph) (γ : G.edgeSet → unitInterval → s.Space),
      Continuous f ∧ (∀ x ∉ D, f x = x) ∧
      (∀ p : KleinSplitChart.Box, f (chart p).val = (chart (KleinSplitChart.collapse p)).val) ∧
      (∀ x, f (L x).val = x.val) ∧
      (∀ x, f x = (chart KleinSplitChart.point).val ↔
        x ∈ (Subtype.val ∘ chart) '' KleinSplitChart.splitEdge) ∧
      (∀ x, f (B.vertex x).val = A.point (x.getD v)) ∧
      ((B.vertex (some v)).val = (chart (KleinSplitChart.segmentPoint 0)).val) ∧
      ((B.vertex none).val = (chart (KleinSplitChart.segmentPoint 1)).val) ∧
      (∀ e t, f (γ e t) = A.arc e t) ∧
      (∀ e, γ e 0 = (B.vertex (S.endpoint (A.first e) (A.last e))).val) ∧
      (∀ e, γ e 1 = (B.vertex (S.endpoint (A.last e) (A.first e))).val) ∧
      (∀ e : G.edgeSet, closure (B.edge (S.labelledEdge (some e))).val = range (γ e)) ∧
      closure (B.edge (S.labelledEdge none)).val =
        range (fun t => (chart (KleinSplitChart.segmentPoint t)).val) := by
  classical
  obtain ⟨f,L,hContinuous,hOutside,hInside,hL,hFibre⟩ :=
    KleinSplitChart.exists_collapse_and_lift hD chart hRim
  let χ : KleinSplitChart.Box → s.Space := Subtype.val ∘ chart
  let c := χ KleinSplitChart.point
  let move (x : s.Space) (r : Bool) : s.Space :=
    if hx : x = c then χ (KleinSplitChart.sideLift r KleinSplitChart.point)
    else (L ⟨x,hx⟩).val
  have hMove (x : s.Space) (r : Bool) : f (move x r) = x := by
    by_cases h : x = c
    · subst x
      simp only [move,dite_eq_left rfl]
      change f (chart (KleinSplitChart.sideLift r KleinSplitChart.point)).val =
        (chart KleinSplitChart.point).val
      cases r
      · rw [← KleinSplitChart.segmentPoint_last, hInside, KleinSplitChart.collapse_segmentPoint]
      · rw [← KleinSplitChart.segmentPoint_first, hInside, KleinSplitChart.collapse_segmentPoint]
    · simpa only [move,dite_eq_right h] using hL ⟨x,h⟩
  let pt (x : Option V) : s.Space := move (A.point (x.getD v)) x.isSome
  let seg : unitInterval → s.Space := χ ∘ KleinSplitChart.segmentPoint
  have hSegCollapse (t : unitInterval) : f (seg t) = A.point v := by
    change f (chart (KleinSplitChart.segmentPoint t)).val = _
    rw [hInside,KleinSplitChart.collapse_segmentPoint,hCentre]
  have hSegFirst : seg 0 = pt (some v) := by
    change χ (KleinSplitChart.segmentPoint 0) = move (A.point v) true
    rw [KleinSplitChart.segmentPoint_first, ← hCentre]
    have he : (chart KleinSplitChart.point).val = c := rfl
    simp only [move,dite_eq_left he]
  have hSegLast : seg 1 = pt none := by
    change χ (KleinSplitChart.segmentPoint 1) = move (A.point v) false
    rw [KleinSplitChart.segmentPoint_last, ← hCentre]
    have he : (chart KleinSplitChart.point).val = c := rfl
    simp only [move,dite_eq_left he]
  have hAssign (x y : V) : move (A.point x) (decide (y ∈ S.first)) = pt (S.endpoint x y) := by
    by_cases hx : x = v
    · subst x
      by_cases hy : y ∈ S.first
      · simp [Split.endpoint,hy,pt]
      · simp [Split.endpoint,hy,pt]
    · rw [S.endpoint_of_ne hx]
      have hne : A.point x ≠ c := fun he => hx (A.point.injective (he.trans hCentre))
      simp [pt,move,hne]
  let side (e : G.edgeSet) (t : unitInterval) : Bool :=
    if t = 0 then decide (A.last e ∈ S.first) else decide (A.first e ∈ S.first)
  let γ (e : G.edgeSet) (t : unitInterval) := move (A.arc e t) (side e t)
  have hγMap (e : G.edgeSet) (t : unitInterval) : f (γ e t) = A.arc e t := hMove _ _
  have hγFirst (e : G.edgeSet) : γ e 0 = pt (S.endpoint (A.first e) (A.last e)) := by
    simpa only [γ,side,ite_true,A.at_first] using hAssign (A.first e) (A.last e)
  have h01 : (1 : unitInterval) ≠ 0 := by norm_num
  have hγLast (e : G.edgeSet) : γ e 1 = pt (S.endpoint (A.last e) (A.first e)) := by
    simpa only [γ,side,h01,ite_false,A.at_last] using hAssign (A.last e) (A.first e)
  have hχ : Continuous χ := continuous_subtype_val.comp chart.continuous
  have hχInj : Function.Injective χ := Subtype.val_injective.comp chart.injective
  have hγCont : ∀ e, Continuous (γ e) := by
    intro e
    apply continuous_iff_continuousAt.mpr
    intro t
    by_cases ht : A.arc e t = c
    · have hAt (u : unitInterval) (hu : A.arc e u = c) (hSide :
          ∀ᶠ a in 𝓝[≠] u, ∃ p : KleinSplitChart.Box, A.arc e a = χ p ∧
            if side e u then p.2.val ^ 2 < p.1.val else p.1.val < -p.2.val ^ 2) :
          ContinuousAt (γ e) u := by
        rw [continuousAt_iff_punctured_nhds]
        have hOrig : Tendsto (A.arc e) (𝓝[≠] u) (𝓝 c) :=
          hu ▸ ((A.continuous e).continuousAt.tendsto.mono_left nhdsWithin_le_nhds)
        have hNew := KleinSplitChart.tendsto_ambient_lift_on_side chart (side e u) f
          hInside hOutside hOrig hSide (Filter.Eventually.of_forall (hγMap e))
        simpa only [γ,move,hu,dite_eq_left,χ,Function.comp_apply] using hNew
      rcases ArcLayout.endpoint_or_interior t with rfl | rfl | htInt
      · have hv : A.first e = v := A.point.injective ((A.at_first e).symm.trans (ht.trans hCentre))
        apply hAt 0 ht
        simpa [side,χ] using hFirst e hv
      · have hv : A.last e = v := A.point.injective ((A.at_last e).symm.trans (ht.trans hCentre))
        apply hAt 1 ht
        simpa [side,χ,h01] using hLast e hv
      · exact (Set.disjoint_left.mp (A.avoids_vertices e) ⟨t,htInt,ht⟩ ⟨v,hCentre.symm⟩).elim
    · have hn : ∀ᶠ u in 𝓝 t, A.arc e u ≠ c :=
        (A.continuous e).continuousAt.eventually_ne ht
      let ag (u : unitInterval) : ({c}ᶜ : Set s.Space) :=
        if hu : A.arc e u = c then ⟨A.arc e t,ht⟩ else ⟨A.arc e u,hu⟩
      have hT : Tendsto ag (𝓝 t) (𝓝 ⟨A.arc e t,ht⟩) := by
        apply IsEmbedding.subtypeVal.tendsto_nhds_iff.mpr
        apply (A.continuous e).continuousAt.tendsto.congr'
        filter_upwards [hn] with u hu
        simp [ag,hu]
      have hg := ((continuous_subtype_val.comp L.continuous).tendsto ⟨A.arc e t,ht⟩).comp hT
      have hEq : Subtype.val ∘ L ∘ ag =ᶠ[𝓝 t] γ e := by
        filter_upwards [hn] with u hu
        simp [ag,γ,move,hu,Function.comp_def]
      have hVal : γ e t = (L ⟨A.arc e t,ht⟩).val := dite_eq_right ht
      change Tendsto (γ e) (𝓝 t) (𝓝 (γ e t))
      rw [hVal]
      exact hg.congr' hEq
  obtain ⟨B,hVertices,hEdges⟩ := S.exists_drawing_of_lifted_arcs A f pt
    (fun x => hMove _ _) seg (hχ.comp KleinSplitChart.continuous_segmentPoint)
    (hχInj.comp KleinSplitChart.segmentPoint_injective)
    hSegFirst hSegLast hSegCollapse γ hγCont hγFirst hγLast hγMap
  refine ⟨f,L,B,γ,hContinuous,hOutside,hInside,hL,hFibre,?_,?_,?_,hγMap,?_,?_,
    fun e => hEdges (some e),hEdges none⟩
  · intro x
    rw [hVertices x]
    exact hMove _ _
  · exact (hVertices (some v)).trans hSegFirst.symm
  · exact (hVertices none).trans hSegLast.symm
  · intro e
    rw [hVertices]
    exact hγFirst e
  · intro e
    rw [hVertices]
    exact hγLast e

end Paper2.Surfaces.HegdeThomas.Split
