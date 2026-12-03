module

public import Paper2.Surfaces.KleinSplitDrawing

/-! The support of the lifted split drawing is the exact inverse image
of the original drawing, including the new split segment. -/

public section

namespace Paper2.Surfaces.HegdeThomas.Split

open GraphMinor Surface SimpleGraph Set Topology

theorem drawing_support_of_chart_sides {s : SurfaceKind} {V : Type}
    {G : SimpleGraph V} {v : V} (S : Split G v)
    (A : ArcLayout s (fun (x : V) (e : G.edgeSet) => x ∈ e.val))
    {D : Set s.Space} (chart : KleinSplitChart.Box ≃ₜ D)
    (hCentre : (chart KleinSplitChart.point).val = A.point v)
    (f : s.Space → s.Space)
    (lift : ↥(({(chart KleinSplitChart.point).val} : Set s.Space)ᶜ) ≃ₜ
      ↥(((Subtype.val ∘ chart) '' KleinSplitChart.splitEdge)ᶜ))
    (B : SimpleDrawing s S.graph) (γ : G.edgeSet → unitInterval → s.Space)
    (hInside : ∀ p : KleinSplitChart.Box, f (chart p).val = (chart (KleinSplitChart.collapse p)).val)
    (hLift : ∀ x, f (lift x).val = x.val)
    (hFibre : ∀ x, f x = (chart KleinSplitChart.point).val ↔
      x ∈ (Subtype.val ∘ chart) '' KleinSplitChart.splitEdge)
    (hPoint : ∀ x, f (B.vertex x).val = A.point (x.getD v))
    (hArc : ∀ e t, f (γ e t) = A.arc e t)
    (hOld : ∀ e : G.edgeSet, closure (B.edge (S.labelledEdge (some e))).val = range (γ e))
    (hNew : closure (B.edge (S.labelledEdge none)).val =
      range (fun t => (chart (KleinSplitChart.segmentPoint t)).val)) :
    B.drawing.U = f ⁻¹' A.support := by
  let c := (chart KleinSplitChart.point).val
  have recover {x y : s.Space} (he : f x = f y) (hn : f x ≠ c) : x = y := by
    have hx : x ∉ (Subtype.val ∘ chart) '' KleinSplitChart.splitEdge :=
      fun h => hn ((hFibre x).mpr h)
    have hy : y ∉ (Subtype.val ∘ chart) '' KleinSplitChart.splitEdge :=
      fun h => hn (he.trans ((hFibre y).mpr h))
    obtain ⟨a,ha⟩ := lift.surjective ⟨x,hx⟩
    obtain ⟨b,hb⟩ := lift.surjective ⟨y,hy⟩
    have ha' : (lift a).val = x := congrArg Subtype.val ha
    have hb' : (lift b).val = y := congrArg Subtype.val hb
    have hab : a = b := Subtype.ext ((hLift a).symm.trans
      ((congrArg f ha').trans (he.trans ((congrArg f hb').symm.trans (hLift b)))))
    exact ha'.symm.trans ((congrArg (fun z => (lift z).val) hab).trans hb')
  have hU (x : s.Space) : x ∈ B.drawing.U ↔
      (∃ w, (B.vertex w).val = x) ∨ ∃ e : S.graph.edgeSet, x ∈ closure (B.edge e).val := by
    rw [B.drawing.U_eq]
    simp only [mem_union,mem_iUnion]
    constructor
    · rintro (hx | ⟨e,he,hxe⟩)
      · obtain ⟨w,hw⟩ := B.vertex.surjective ⟨x,hx⟩
        exact Or.inl ⟨w,congrArg Subtype.val hw⟩
      · obtain ⟨a,ha⟩ := B.edge.surjective ⟨e,he⟩
        exact Or.inr ⟨a,(congrArg Subtype.val ha).symm ▸ hxe⟩
    · rintro (⟨w,rfl⟩ | ⟨e,he⟩)
      · exact Or.inl (B.vertex w).property
      · exact Or.inr ⟨(B.edge e).val,(B.edge e).property,he⟩
  ext x
  rw [hU]
  change _ ↔ f x ∈ A.support
  constructor
  · rintro (⟨w,rfl⟩ | ⟨e,he⟩)
    · exact Or.inl ⟨w.getD v,(hPoint w).symm⟩
    · obtain ⟨label,rfl⟩ := S.labelledEdge_bijective.2 e
      cases label with
      | none =>
        rw [hNew] at he
        obtain ⟨t,rfl⟩ := he
        rw [hInside,KleinSplitChart.collapse_segmentPoint,hCentre]
        exact Or.inl (mem_range_self _)
      | some a =>
        rw [hOld] at he
        obtain ⟨t,rfl⟩ := he
        exact Or.inr (mem_iUnion.mpr ⟨a,t,(hArc a t).symm⟩)
  · intro hx
    by_cases h : f x = c
    · obtain ⟨p,hp,rfl⟩ := (hFibre x).mp h
      obtain ⟨t,ht⟩ := KleinSplitChart.range_segmentPoint.symm ▸ hp
      exact Or.inr ⟨S.labelledEdge none,hNew.symm ▸ ⟨t,congrArg (fun z => (chart z).val) ht⟩⟩
    · rcases hx with ⟨w,hw⟩ | hx
      · exact Or.inl ⟨some w,(recover (hw.symm.trans (hPoint (some w)).symm) h).symm⟩
      · obtain ⟨e,t,ht⟩ := mem_iUnion.mp hx
        have hEq : x = γ e t := recover (ht.symm.trans (hArc e t).symm) h
        exact Or.inr ⟨S.labelledEdge (some e),(hOld e).symm ▸ ⟨t,hEq.symm⟩⟩

/-- Off the collapsed segment, the lifted rim is the inverse image of
the old rim. Both sides retain the literal labels of its edges. -/
theorem lifted_rim_off_fibre {s : SurfaceKind} {V : Type}
    {G : SimpleGraph V} {v : V} (S : Split G v)
    (B : SimpleDrawing s S.graph) (f : s.Space → s.Space) {K : Set s.Space} {c : s.Space}
    (hFibre : ∀ x, f x = c ↔ x ∈ K) (hInj : InjOn f Kᶜ)
    (oldTrace : G.edgeSet → Set s.Space)
    (hOld : ∀ e, f '' closure (B.edge (S.labelledEdge (some e))).val = oldTrace e)
    (hNew : closure (B.edge (S.labelledEdge none)).val ⊆ K) (C : G.Subgraph) :
    (f ⁻¹' (⋃ e : G.edgeSet, ⋃ (_ : e.val ∈ C.edgeSet), oldTrace e)) \ K =
      (⋃ e : S.graph.edgeSet, ⋃ (_ : e.val ∈ (S.lift C).edgeSet), closure (B.edge e).val) \ K := by
  ext x
  constructor
  · rintro ⟨hx,hK⟩
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
    rw [← hOld] at hx
    obtain ⟨y,hy,hf⟩ := hx
    have hyK : y ∉ K := fun hk => hK ((hFibre x).mp (hf.symm.trans ((hFibre y).mpr hk)))
    have hEq := hInj hyK hK hf
    exact ⟨mem_iUnion₂.mpr ⟨S.labelledEdge (some e),
      (S.labelledEdge_some_mem_lift C e).mpr he,hEq ▸ hy⟩,hK⟩
  · rintro ⟨hx,hK⟩
    obtain ⟨e,he,hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨a,rfl⟩ := S.labelledEdge_bijective.2 e
    cases a with
    | none => exact (hK (hNew hx)).elim
    | some a =>
      refine ⟨mem_iUnion₂.mpr ⟨a,(S.labelledEdge_some_mem_lift C a).mp he,?_⟩,hK⟩
      rw [← hOld]
      exact mem_image_of_mem f hx

/-- An old edge can meet the collapsed fibre only at one of its
assigned ends. The whole fibre is reserved for the added edge. -/
theorem old_edge_inter_fibre {s : SurfaceKind} {V : Type} {G : SimpleGraph V} {v : V}
    (S : Split G v) (A : ArcLayout s (fun (x : V) (e : G.edgeSet) => x ∈ e.val))
    (B : SimpleDrawing s S.graph) {K : Set s.Space} (f : s.Space → s.Space)
    (hFibre : ∀ x ∈ K, f x = A.point v) (e : G.edgeSet)
    (γ : unitInterval → s.Space) (hArc : ∀ t, f (γ t) = A.arc e t)
    (hFirst : γ 0 = (B.vertex (S.endpoint (A.first e) (A.last e))).val)
    (hLast : γ 1 = (B.vertex (S.endpoint (A.last e) (A.first e))).val)
    (hOld : closure (B.edge (S.labelledEdge (some e))).val = range γ) :
    closure (B.edge (S.labelledEdge (some e))).val ∩ K =
      {(B.vertex (S.endpoint (A.first e) (A.last e))).val,
        (B.vertex (S.endpoint (A.last e) (A.first e))).val} ∩ K := by
  rw [hOld]
  ext x
  constructor
  · rintro ⟨⟨t,rfl⟩,hK⟩
    refine ⟨?_,hK⟩
    rcases ArcLayout.endpoint_or_interior t with rfl | rfl | ht
    · exact Or.inl hFirst
    · exact Or.inr hLast
    · have hEq : A.arc e t = A.point v := (hArc t).symm.trans (hFibre _ hK)
      exact (Set.disjoint_left.mp (A.avoids_vertices e) ⟨t,ht,hEq⟩ (mem_range_self v)).elim
  · rintro ⟨rfl | rfl,hK⟩
    · exact ⟨⟨0,hFirst⟩,hK⟩
    · exact ⟨⟨1,hLast⟩,hK⟩

end Paper2.Surfaces.HegdeThomas.Split
