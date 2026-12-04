module

public import Paper2.RuralFaceApex

/-! A marked rung leaves the shared outer rail into the inner side of its returned rim. -/

public section

namespace Paper2.RuralStrip

open Set Metric SimpleGraph GraphMinor Topology DrawnPath

private theorem closedInner_compl {F : Set ℂ} (J : Surface.IsJordanParts F) :
    (Surface.closedInner F)ᶜ = Surface.outer F := by
  ext x
  constructor
  · intro hx
    have hx' : x ∈ Surface.inner F ∪ Surface.outer F := by
      rw [J.union_eq]
      exact fun h => hx (Or.inr h)
    exact hx'.resolve_left (fun h => hx (Or.inl h))
  · rintro hx (h | h)
    · exact Set.disjoint_left.mp J.disjoint h hx
    · exact J.outer_subset_compl hx h

private theorem interior_closedInner {F : Set ℂ} (J : Surface.IsJordanParts F) :
    interior (Surface.closedInner F) = Surface.inner F := by
  rw [interior_eq_compl_closure_compl, closedInner_compl J, J.closure_outer]
  ext z
  constructor
  · intro hz
    have h : z ∈ Surface.inner F ∪ Surface.outer F := by
      rw [J.union_eq]
      exact fun h => hz (Or.inr h)
    exact h.resolve_right (fun h => hz (Or.inl h))
  · rintro hz (h | h)
    · exact Set.disjoint_left.mp J.disjoint hz h
    · exact J.inner_subset_compl hz h

private theorem nested_inner {A B : Set ℂ} (JA : Surface.IsJordanParts A) (JB : Surface.IsJordanParts B)
    (h : A ⊆ Surface.closedInner B) : Surface.inner A ⊆ Surface.inner B := by
  have disj : Disjoint (Surface.outer B) A := Set.disjoint_left.mpr fun _ h₁ h₂ => by
    have ho : (Surface.closedInner B)ᶜ = Surface.outer B := closedInner_compl JB
    exact (ho.symm ▸ h₁) (h h₂)
  have hOut : Surface.outer B ⊆ Surface.outer A := by
    have hx : ∃ x ∈ Surface.outer B, x ∉ Surface.inner A :=
      Set.not_subset.mp (fun h => JB.not_isBounded_outer (JA.isBounded_inner.subset h))
    obtain ⟨x, hx, hn⟩ := hx
    have hx' : x ∈ Surface.inner A ∪ Surface.outer A := by
      rw [JA.union_eq]
      exact fun h => Set.disjoint_left.mp disj hx h
    exact JA.subset_outer JB.isConnected_outer.isPreconnected disj ⟨x, hx, hx'.resolve_left hn⟩
  have hIn : Surface.inner A ⊆ Surface.closedInner B := by
    intro x hx
    by_contra hn
    exact Set.disjoint_left.mp JA.disjoint hx (hOut ((closedInner_compl JB) ▸ hn))
  rw [← interior_closedInner JB]
  exact interior_maximal hIn JA.isOpen_inner

theorem map_circle_disc {F : Set ℂ} (hF : Surface.IsOArc F) :
    ∃ H : ℂ ≃ₜ ℂ, H '' sphere 0 1 = F ∧ H '' ball 0 1 = Surface.inner F := by
  obtain ⟨e⟩ := hF
  obtain ⟨o⟩ := Surface.oArc_sphere
  obtain ⟨f, g, map, _⟩ := Surface.exists_bdMatch (o.symm.trans e)
  obtain ⟨H, hH⟩ := Surface.exists_homeomorph_of_bdMatch ⟨e⟩ map
  have boundary : H '' sphere 0 1 = F := (image_congr hH).trans map.image_eq
  obtain ⟨disc, hdisc⟩ := Surface.isClosedDisc_closedBall.1.image
    (f := H) (f' := H.symm) H.continuous.continuousOn H.symm.continuous.continuousOn
    (fun z _ => H.symm_apply_apply z)
  rw [Surface.isClosedDisc_closedBall.2, boundary] at hdisc
  have whole := Surface.eq_closedInner_of_discBd ⟨e⟩ disc hdisc
  refine ⟨H, boundary, ?_⟩
  rw [← interior_closedBall _ one_ne_zero, H.image_interior, whole, interior_closedInner (Surface.isJordanParts e)]

/-- Near a common boundary interval, the bounded side of the outer
curve is also the bounded side of the nested curve. -/
theorem nested_near_shared_arc {A B : Set ℂ} (JA : Surface.IsJordanParts A) (hB : Surface.IsOArc B)
    (nested : A ⊆ Surface.closedInner B) {p : ℂ} (hp : p ∈ A) {U : Set ℂ} (hU : IsOpen U)
    (hpU : p ∈ U) (common : A ∩ U ⊆ B) :
    ∃ W : Set ℂ, IsOpen W ∧ p ∈ W ∧ W ⊆ U ∧ Surface.inner B ∩ W ⊆ Surface.inner A := by
  obtain ⟨b⟩ := hB
  have JB := Surface.isJordanParts b
  obtain ⟨H, _, inner_image⟩ := map_circle_disc ⟨b⟩
  have hpInv : H.symm p ∈ H ⁻¹' U := by simpa using hpU
  obtain ⟨ε, hε, subU⟩ := Metric.isOpen_iff.mp (hU.preimage H.continuous) _ hpInv
  let W := H.symm ⁻¹' ball (H.symm p) ε
  have hW : IsOpen W := isOpen_ball.preimage H.symm.continuous
  have hpW : p ∈ W := mem_ball_self hε
  have WU : W ⊆ U := by
    intro x hx
    have h := subU (show H.symm x ∈ ball (H.symm p) ε from hx)
    simpa using h
  have shape : Surface.inner B ∩ W = H '' (ball 0 1 ∩ ball (H.symm p) ε) := by
    rw [← inner_image]
    ext x
    constructor
    · rintro ⟨⟨y, hy, rfl⟩, hx⟩
      refine ⟨y, ⟨hy, ?_⟩, rfl⟩
      simpa [W] using hx
    · rintro ⟨y, ⟨hy, hz⟩, rfl⟩
      exact ⟨⟨y, hy, rfl⟩, by simpa [W] using hz⟩
  have pre : IsPreconnected (Surface.inner B ∩ W) := by
    rw [shape]
    exact ((convex_ball _ _).inter (convex_ball _ _)).isPreconnected.image _ H.continuous.continuousOn
  have disj : Disjoint (Surface.inner B ∩ W) A := Set.disjoint_left.mpr fun _ ⟨hx, hw⟩ ha =>
    JB.inner_subset_compl hx (common ⟨ha, WU hw⟩)
  have close : p ∈ closure (Surface.inner A) := JA.closure_inner.symm ▸ Or.inr hp
  obtain ⟨x, hxW, hxA⟩ := mem_closure_iff.mp close W hW hpW
  have hxB : x ∈ Surface.inner B := nested_inner JA JB nested hxA
  exact ⟨W, hW, hpW, WU, JA.subset_inner pre disj ⟨x, ⟨hxB, hxW⟩, hxA⟩⟩

/-- A rung starting on the shared arc and otherwise avoiding the
nested curve runs inside the nested curve. -/
theorem line_enters_nested_side {A B L : Set ℂ} (JA : Surface.IsJordanParts A) (hB : Surface.IsOArc B)
    (nested : A ⊆ Surface.closedInner B) {p q : ℂ} (hp : p ∈ A) {U : Set ℂ}
    (hU : IsOpen U) (hpU : p ∈ U) (common : A ∩ U = B ∩ U)
    (arc : Surface.IsLineWithEnds L p q) (contained : L ⊆ Surface.closedInner B)
    (meets : L ∩ A ⊆ {p}) : L \ {p} ⊆ Surface.inner A := by
  obtain ⟨W, hW, hpW, WU, hWU⟩ := nested_near_shared_arc JA hB nested hp hU hpU
    (common ▸ inter_subset_left)
  have pre : IsPreconnected (L \ {p}) :=
    ClawDrawing.line_sdiff_ends_preconnected arc (singleton_subset_iff.mpr (Or.inl rfl))
  have disj : Disjoint (L \ {p}) A := Set.disjoint_left.mpr fun _ ⟨hx, hn⟩ ha => hn (meets ⟨hx, ha⟩)
  have p_close : p ∈ closure (L \ {p}) := by
    obtain ⟨f, f₀, _⟩ := arc
    let g : unitInterval → ℂ := fun t => (f t).val
    have hcont : Continuous g := continuous_subtype_val.comp f.continuous
    have hpos : (0 : unitInterval) < 1 := by change (0 : ℝ) < 1; norm_num
    have hlim : (0 : unitInterval) ∈ closure (Ioi (0 : unitInterval)) := by
      rw [closure_Ioi' (show (Ioi (0 : unitInterval)).Nonempty from ⟨1, hpos⟩)]
      exact le_rfl
    have img : g '' Ioi (0 : unitInterval) ⊆ L \ {p} := by
      rintro _ ⟨t, ht, rfl⟩
      exact ⟨(f t).property, fun h => ht.ne' (congrArg Subtype.val (f.injective (Subtype.ext (h.trans f₀.symm))))⟩
    exact f₀ ▸ closure_mono img (image_closure_subset_closure_image hcont ⟨0, hlim, rfl⟩)
  obtain ⟨x, hxW, hx⟩ := mem_closure_iff.mp p_close W hW hpW
  have hxA : x ∉ A := Set.disjoint_left.mp disj hx
  have hxB : x ∉ B := fun h => hxA ((common.symm ▸ ⟨h, WU hxW⟩ : x ∈ A ∩ U).1)
  exact JA.subset_inner pre disj ⟨x, hx, hWU ⟨(contained hx.1).resolve_right hxB, hxW⟩⟩

section GraphDrawing

variable {V : Type} {G : SimpleGraph V} {X : Set V}
variable (E : HP25.PlaneEmbedding G X)
variable {u v : V}

/-- The drawing of a cycle is a Jordan curve, using its two actual arcs. -/
theorem cycle_append_geometry (p : G.Walk u v) (q : G.Walk v u) (hc : (p.append q).IsCycle)
    (huv : u ≠ v) (hl : 1 < p.length) (hX : walkVertices (p.append q) ⊆ X) :
    let K := lines E (p.append q) (p.append q).length
    Surface.IsOArc K ∧ IsPreconnected K := by
  have hpX (x : V) (hx : x ∈ walkVertices p) : x ∈ X :=
    hX (Walk.support_subset_support_append_left p q hx)
  have hqX (x : V) (hx : x ∈ walkVertices q.reverse) : x ∈ X := by
    change x ∈ q.reverse.support at hx
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact hX (Walk.support_subset_support_append_right p q hx)
  have hp : p.IsPath := hc.isPath_of_append_left (fun h => huv h.eq.symm)
  have hq : q.reverse.IsPath := (hc.isPath_of_append_right (fun h => huv h.eq)).reverse
  have lenQ := Walk.not_nil_iff_lt_length.mp (show ¬ q.reverse.Nil from fun h => huv h.eq)
  obtain ⟨a, ha, a0, a1, haR⟩ := exists_arcMap_of_walk (E := E) p hp hpX (by omega)
  obtain ⟨b, hb, b0, b1, hbR⟩ := exists_arcMap_of_walk (E := E) q.reverse hq hqX lenQ
  have common : walkVertices p ∩ walkVertices q.reverse ⊆ {u, v} := by
    rintro x ⟨hx, hx'⟩
    change x ∈ q.reverse.support at hx'
    rw [Walk.support_reverse, List.mem_reverse] at hx'
    exact cycle_arcs_meet_at_ends huv hc hx hx'
  have same : ∀ s t, a s = b t → (s = 0 ∧ t = 0) ∨ (s = 1 ∧ t = 1) := by
    intro s t e
    have h : a s ∈ lines E p p.length ∩ lines E q.reverse q.reverse.length :=
      ⟨haR ▸ mem_range_self s, hbR ▸ e.symm ▸ mem_range_self t⟩
    rcases mem_insert_iff.mp (lines_common_ends hp hpX hqX hl common h) with h₀ | h₁
    · exact Or.inl ⟨ha.2 (h₀.trans a0.symm), hb.2 (e.symm.trans (h₀.trans b0.symm))⟩
    · have h₁ := mem_singleton_iff.mp h₁
      exact Or.inr ⟨ha.2 (h₁.trans a1.symm), hb.2 (e.symm.trans (h₁.trans b1.symm))⟩
  have cover : range a ∪ range b = lines E (p.append q) (p.append q).length := by
    rw [haR, hbR, lines_reverse, lines_append]
  refine ⟨cover ▸ Surface.oArc_of_two_arcs ha hb (a0.trans b0.symm) (a1.trans b1.symm) same, ?_⟩
  rw [← cover]
  exact IsPreconnected.union' ⟨a 0, mem_range_self _, ⟨0, b0.trans a0.symm⟩⟩
    (isPreconnected_range ha.1) (isPreconnected_range hb.1)

/-- Two cycles containing a common path coincide locally at any internal
vertex of that path. -/
private theorem shared_section (p : G.Walk u v) (q r : G.Walk v u)
    (hpq : (p.append q).IsCycle) (hpr : (p.append r).IsCycle) (huv : u ≠ v)
    (hX : walkVertices (p.append q) ⊆ X) (hY : walkVertices (p.append r) ⊆ X)
    {x : V} (hx : x ∈ walkVertices p) (hxu : x ≠ u) (hxv : x ≠ v) :
    ∃ U : Set ℂ, IsOpen U ∧ E.pt x ∈ U ∧
      lines E (p.append q) (p.append q).length ∩ U = lines E (p.append r) (p.append r).length ∩ U := by
  let A := lines E q q.length
  let B := lines E r r.length
  have hqX : walkVertices q ⊆ X := fun _ hx => hX (Walk.support_subset_support_append_right p q hx)
  have hrX : walkVertices r ⊆ X := fun _ hx => hY (Walk.support_subset_support_append_right p r hx)
  have hxX := hX (Walk.support_subset_support_append_left p q hx)
  have hq : q.IsPath := hpq.isPath_of_append_right (fun h => huv h.eq)
  have hr : r.IsPath := hpr.isPath_of_append_right (fun h => huv h.eq)
  have lenQ := Walk.not_nil_iff_lt_length.mp (show ¬ q.Nil from fun h => huv h.eq.symm)
  have lenR := Walk.not_nil_iff_lt_length.mp (show ¬ r.Nil from fun h => huv h.eq.symm)
  obtain ⟨a, ha, _, _, hA⟩ := exists_arcMap_of_walk (E := E) q hq hqX lenQ
  obtain ⟨b, hb, _, _, hB⟩ := exists_arcMap_of_walk (E := E) r hr hrX lenR
  have closed : IsClosed (A ∪ B) := by
    change IsClosed (lines E q q.length ∪ lines E r r.length)
    rw [← hA, ← hB]
    exact (isCompact_range ha.1).isClosed.union (isCompact_range hb.1).isClosed
  let U := (A ∪ B)ᶜ
  have hxU : E.pt x ∈ U := by
    rintro (h | h)
    · exact (cycle_arcs_meet_at_ends huv hpq hx (vertex_on_lines E q hqX hxX h)).elim hxu hxv
    · exact (cycle_arcs_meet_at_ends huv hpr hx (vertex_on_lines E r hrX hxX h)).elim hxu hxv
  refine ⟨U, closed.isOpen_compl, hxU, ?_⟩
  rw [lines_append, lines_append]
  ext z
  change ((z ∈ lines E p p.length ∨ z ∈ A) ∧ ¬ (z ∈ A ∨ z ∈ B)) ↔
    ((z ∈ lines E p p.length ∨ z ∈ B) ∧ ¬ (z ∈ A ∨ z ∈ B))
  tauto

end GraphDrawing

namespace MarkedRimPair

open OffsidePinwheel

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}
variable (P : MarkedRimPair D)

private theorem rungFoot_mem (j : Fin 154) (s : Fin 2) :
    (P.rung j).foot s ∈ P.F.middleRail D (P.rails s) :=
  D.route_support_mono P.F.middleOrder (P.width j).le (P.after_inner j).le (P.before_inner j).le
    (P.rails s) ((P.rung j).foot_mem s)

private theorem rungFoot_ne (j : Fin 154) : (P.rung j).foot 0 ≠ (P.rung j).foot 1 := by
  intro h
  exact Set.disjoint_left.mp (D.route_disjoint P.F.middleOrder P.F.middleOrder
    (P.rails.injective.ne (by decide : (0 : Fin 2) ≠ 1))) (P.rungFoot_mem j 0)
    (h.symm ▸ P.rungFoot_mem j 1)

private theorem rung_contact_returned_outer (hom : D.Homogeneous) (j : Fin 154) (x : V)
    (hx : x ∈ walkVertices (P.rung j).walk)
    (hd : x ∈ P.F.middleRail D (P.rails 0) ∪ walkVertices (P.returns.path 0)) :
    x = (P.rung j).foot 0 := by
  by_contra! h
  rcases hd with hl | hr
  · by_cases h₁ : x = (P.rung j).foot 1
    · exact Set.disjoint_left.mp (D.route_disjoint P.F.middleOrder P.F.middleOrder
        (P.rails.injective.ne (by decide : (0 : Fin 2) ≠ 1))) hl (h₁.symm ▸ P.rungFoot_mem j 1)
    · have hm : x ∈ walkVertices (D.route (P.width j).le (P.rails 0)) := by
        change x ∈ {z | z ∈ (D.route _ _).support}
        rw [← D.route_support_restrict P.F.middleOrder (P.width j).le
          (P.after_inner j).le (P.before_inner j).le]
        exact ⟨hl, (P.rung j).in_slab hx⟩
      exact (P.rung j).clean x hx h h₁ (P.rails 0) (by simp) hm
  · exact Set.disjoint_left.mp (P.rung_avoids_returns hom j 0) hx hr

theorem middleRail_advances (hom : D.Homogeneous) (s : Fin 2) :
    D.contact P.F.innerLeft (P.rails s) ≠ D.contact P.F.innerRight (P.rails s) :=
  RailDecomp.neq_of_not_stationary hom (P.F.before_middle.trans P.F.after_middle) (P.moving s)

theorem middleRail_length (hom : D.Homogeneous) (s : Fin 2) :
    1 < (D.route P.F.middleOrder (P.rails s)).length := by
  classical
  have strict {a b : Fin (n + 1)} (h : a < b) : D.position (P.rails s) a < D.position (P.rails s) b := by
    refine (D.ordered _ h.le).lt_of_ne (fun he => RailDecomp.neq_of_not_stationary hom h (P.moving s) ?_)
    change D.position (P.rails s) a = D.position (P.rails s) b at he
    rw [← D.getVert_position, ← D.getVert_position, he]
  have h₁ := strict P.F.before_middle
  have h₂ := strict P.F.after_middle
  rw [RailDecomp.route_length]
  omega

/-- In the drawing inside the facial cycle, the returned inner rim and
the interiors of the marked rungs are strictly inside the returned outer
rim. Consequently no inner-rim vertex or non-outer rung vertex lies on
the facial cycle. -/
theorem facial_nesting (hom : D.Homogeneous) (straight : P.returns.crossed = false)
    (E : HP25.PlaneEmbedding G (range P.apices)ᶜ)
    (back : G.Walk (D.contact P.F.innerRight (P.rails 0)) (D.contact P.F.innerLeft (P.rails 0))) :
    let c := (D.route P.F.middleOrder (P.rails 0)).append back
    c.IsCycle → walkVertices c ⊆ (range P.apices)ᶜ →
    E.U ⊆ Surface.closedInner (lines E c c.length) →
    Disjoint (walkVertices c) (P.F.middleRail D (P.rails 1) ∪ walkVertices (P.returns.path 1)) ∧
      ∀ j x, x ∈ walkVertices (P.rung j).walk → x ∈ walkVertices c → x = (P.rung j).foot 0 := by
  classical
  let rail (s : Fin 2) := D.route P.F.middleOrder (P.rails s)
  let c := (rail 0).append back
  dsimp only
  intro cycle cX inside
  obtain ⟨back', cyc, supp, disjoint, retained⟩ := RuralStrip.ReturnFrame.straight_cycles_with_returns
    P.F P.rails (range P.apices) hom P.returns straight P.moving P.apices_stationary
  let ret (s : Fin 2) := (rail s).append (back' s)
  let A := lines E (ret 0) (ret 0).length
  let B := lines E c c.length
  let Y := lines E (ret 1) (ret 1).length
  have retX (s : Fin 2) : walkVertices (ret s) ⊆ (range P.apices)ᶜ :=
    fun _ hx => Set.disjoint_left.mp (retained s) hx
  obtain ⟨a, _⟩ := cycle_append_geometry E (rail 0) (back' 0) (cyc 0)
    (P.middleRail_advances hom 0) (P.middleRail_length hom 0) (retX 0)
  have JA : Surface.IsJordanParts A := Surface.isJordanParts a.some
  obtain ⟨b, _⟩ := cycle_append_geometry E (rail 0) back cycle
    (P.middleRail_advances hom 0) (P.middleRail_length hom 0) cX
  have JB : Surface.IsJordanParts B := Surface.isJordanParts b.some
  have nest : A ⊆ Surface.closedInner B := (lines_subset_drawing E (ret 0) (retX 0)).trans inside
  have rungX (j : Fin 154) : walkVertices (P.rung j).walk ⊆ (range P.apices)ᶜ :=
    fun _ hx hA => Set.disjoint_left.mp ((P.rung j).avoids_stationary P.moving (empty_subset _))
      hx (P.apices_stationary hA)
  have rungLen (j : Fin 154) : 0 < (P.rung j).walk.length :=
    Walk.not_nil_iff_lt_length.mp (fun h => P.rungFoot_ne j h.eq)
  have foot_inner (j : Fin 154) (x : V) (hx : x ∈ walkVertices (P.rung j).walk)
      (hne : x ≠ (P.rung j).foot 0) : E.pt x ∈ Surface.inner A := by
    let p := (P.rung j).walk
    let x₀ := (P.rung j).foot 0
    have left : x₀ ≠ D.contact P.F.innerLeft (P.rails 0) := by
      intro he
      have hm : x₀ ∈ walkVertices (P.returns.path 0) := he.symm ▸ (P.returns.path 0).start_mem_support
      exact Set.disjoint_left.mp (P.rung_avoids_returns hom j 0) p.start_mem_support hm
    have right : x₀ ≠ D.contact P.F.innerRight (P.rails 0) := by
      intro he
      have end_ret : D.contact P.F.innerRight (P.rails 0) ∈ walkVertices (P.returns.path 0) := by
        have e : D.contact P.F.innerRight (P.rails 0) =
            D.contact P.F.innerRight (P.rails (Handoff.returnSide P.returns.crossed 0)) := by
          rw [straight]
          rfl
        exact e.symm ▸ (P.returns.path 0).end_mem_support
      have hm : x₀ ∈ walkVertices (P.returns.path 0) := he.symm ▸ end_ret
      exact Set.disjoint_left.mp (P.rung_avoids_returns hom j 0) p.start_mem_support hm
    obtain ⟨U, uOpen, uFoot, uEq⟩ := shared_section E (rail 0) (back' 0) back (cyc 0) cycle
      (P.middleRail_advances hom 0) (retX 0) cX (P.rungFoot_mem j 0) left right
    have start : E.pt x₀ ∈ A := pt_mem_lines E (ret 0)
      (Walk.not_nil_iff_lt_length.mp (cyc 0).not_nil) (retX 0)
      (Walk.support_subset_support_append_left (rail 0) (back' 0) (P.rungFoot_mem j 0))
    have strip : Surface.IsLineWithEnds (lines E p p.length) (E.pt x₀) (E.pt ((P.rung j).foot 1)) := by
      have len : 0 < p.length := rungLen j
      have h := isLine_lines E p (P.rung j).path (rungX j) (m := p.length) len le_rfl
      rw [Walk.getVert_length] at h
      exact h
    have meet : lines E p p.length ∩ A ⊆ {E.pt x₀} := by
      apply lines_inter_single_vertex E p (ret 0) (rungX j) (retX 0)
      rintro w ⟨hw, hw'⟩
      exact P.rung_contact_returned_outer hom j w hw (supp 0 ▸ hw')
    have inA := line_enters_nested_side JA b nest start uOpen uFoot uEq strip
      ((lines_subset_drawing E p (rungX j)).trans inside) meet
    exact inA ⟨pt_mem_lines E p (rungLen j) (rungX j) hx, fun h =>
      hne (E.injOn (rungX j hx) (rungX j p.start_mem_support) h)⟩
  have yInside : Y ⊆ Surface.inner A := by
    have pre := (cycle_append_geometry E (rail 1) (back' 1) (cyc 1)
      (P.middleRail_advances hom 1) (P.middleRail_length hom 1) (retX 1)).2
    have noCross : Disjoint Y A := lines_disjoint E (ret 1) (ret 0) (retX 1) (retX 0)
      (disjoint (by decide : (1 : Fin 2) ≠ 0))
    let j : Fin 154 := 0
    let y := (P.rung j).foot 1
    have ry : y ∈ walkVertices (ret 1) := Walk.support_subset_support_append_left (rail 1)
      (back' 1) (P.rungFoot_mem j 1)
    have py : E.pt y ∈ Y := pt_mem_lines E (ret 1)
      (Walk.not_nil_iff_lt_length.mp (cyc 1).not_nil) (retX 1) ry
    exact JA.subset_inner pre noCross ⟨E.pt y, py,
      foot_inner j y (P.rung j).walk.end_mem_support (P.rungFoot_ne j).symm⟩
  have onB (x : V) (hx : x ∈ walkVertices c) : E.pt x ∈ B :=
    pt_mem_lines E c (Walk.not_nil_iff_lt_length.mp cycle.not_nil) cX hx
  refine ⟨Set.disjoint_left.mpr (fun x hc hy => ?_), ?_⟩
  · have hx := (supp 1).symm ▸ hy
    have hInk : E.pt x ∈ Y := pt_mem_lines E (ret 1) (Walk.not_nil_iff_lt_length.mp (cyc 1).not_nil) (retX 1) hx
    exact JB.inner_subset_compl (nested_inner JA JB nest (yInside hInk)) (onB x hc)
  · intro j x hx hc
    by_contra hne
    exact JB.inner_subset_compl (nested_inner JA JB nest (foot_inner j x hx hne)) (onB x hc)

/-- The rural case closes from the outer facial cycle containing the
marked rail and connectedness after removing its boundary. -/
theorem two_apex_of_outer_facial_cycle [Finite V] (hom : D.Homogeneous)
    (euler : BipartiteEulerBound) (E : HP25.PlaneEmbedding G (range P.apices)ᶜ)
    (back : G.Walk (D.contact P.F.innerRight (P.rails 0)) (D.contact P.F.innerLeft (P.rails 0))) :
    let c := (D.route P.F.middleOrder (P.rails 0)).append back
    c.IsCycle → walkVertices c ⊆ (range P.apices)ᶜ →
    E.U ⊆ Surface.closedInner (lines E c c.length) →
    (G.induce (walkVertices c ∪ range P.apices)ᶜ).Connected → (¬ HasK7Minor G) → IsTwoApex G := by
  dsimp only
  intro cycle cX inside conn noMinor
  let incl : ↥(univ : Set ↥(range P.apices)ᶜ) → V := fun x => x.val.val
  have planar : IsPlanar (delete G (range P.apices)) :=
    ⟨PlaneEmbeddingTransport.onSupport E incl (fun _ _ h => Subtype.ext (Subtype.ext h))
      (fun x => x.val.property) (fun _ _ h => h)⟩
  obtain ⟨hd, hc⟩ := P.facial_nesting hom (P.returns_straight hom euler planar) E back cycle cX inside
  exact P.two_apex_of_facial_cycle hom euler E back cycle inside
    (Set.disjoint_left.mpr fun _ hx ha => cX hx ha) hd hc conn noMinor

end MarkedRimPair

end Paper2.RuralStrip
