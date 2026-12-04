module

public import Paper2.RestoredStripFan
public import Paper2.ExtremeStationaryCap
public import Paper2.ExtremeCapReindex
public import Paper2.ExposedStripFace
public import Paper2.RuralMarkedRims
public import Paper2.RuralDrawnWalk

@[expose] public section

namespace Paper2.RailDecomp

open Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ} {D : RailDecomp G q (n + 1)}

/-- A stationary vertex outside a marked triple on the first rail can
attach to the strip only on its last rail. -/
theorem Homogeneous.only_far_of_marked_triple [Finite V] (hom : D.Homogeneous)
    (hfree : ¬ HasK7Minor G) (hn : 11 ≤ n) (ht : 2 ≤ t)
    (ρ : Fin t ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i)) (j : Fin n)
    (path : ∀ i l, railLinearNext i l → D.BridgeAdjacent j.castSucc_le_succ (ρ i) (ρ l))
    {a b : Fin (n + 1)} (hab : a < b)
    (stable : (hom.boundary ρ ρ.injective moving hab).inducedLinkage.StableBridges)
    {x : V} (hx : x ∈ (D.route hab.le (ρ (sideRail ht 0))).support)
    (A : Fin 3 ↪ Fin q) (stationary : ∀ i, D.Stationary (A i))
    (sees : ∀ i, G.Adj x (D.contact 0 (A i)))
    {r : Fin q} (rstationary : D.Stationary r) (rnotA : D.contact 0 r ∉ range (D.contact 0 ∘ A))
    {v : V} (hv : v ∈ D.advancingSectionVertices hab.le ρ) (hAdj : G.Adj v (D.contact 0 r)) :
    v ∈ (D.route hab.le (ρ (sideRail ht 1))).support := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  have left : sideRail ht 0 = (0 : Fin (k + 2)) := Fin.ext (by simp [sideRail])
  have right : sideRail ht 1 = Fin.last (k + 1) := Fin.ext (by simp [sideRail])
  rw [left] at hx
  rw [right]
  exact hom.extra_stationary_only_far ρ moving j
    (hom.prefix_stationary_eq_triple hfree hn ρ moving j path hab hx A stationary sees)
    rstationary rnotA hab stable hv hAdj

end Paper2.RailDecomp

namespace Paper2.GroupedRailSections.RepeatedExtremeTriple

open Set SimpleGraph SectionRailBoundary Topology

variable {V : Type} {G : SimpleGraph V} {q n groups g w : ℕ}
variable {D : GroupedRailSections G q n groups g} {j : Fin n}
variable (T : RepeatedExtremeTriple D j w)

/-- The two-apex strip exterior has at most one stationary attachment
left after deleting the three marked vertices. -/
theorem surviving_stationary_ncard_le_one [Finite V] (hn : 11 ≤ groups)
    (hfree : ¬ HasK7Minor G) :
    (D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple).ncard ≤ 1 := by
  let J := orderedPath T.t
  have hJ : J.Connected := path_connected (by have := T.width; omega) J (fun _ _ h => Or.inl h)
  have hS := D.grouped_homogeneous.component_stationary_ncard_le_four hn hfree T.capReference
    T.rail J hJ T.moving (by
      intro i k h
      rcases h with h | h
      · exact T.cap_adjacent i k h
      · exact D.grouped.bridgeAdjacent_symm _ (T.cap_adjacent k i h))
  apply D.grouped.strip_extra_stationary_ncard_le_one T.rail T.triple T.triple_actual.1 T.triple_subset_attachments
  rw [D.grouped.advancingSectionStationary_eq_fine T.first_lt_last.le T.rail
    D.grouped_homogeneous T.first_lt_last T.capReference]
  exact hS

theorem extra_attachment_only_far_from_zero [Finite V] (hn : 11 ≤ groups)
    (hfree : ¬ HasK7Minor G) (side : T.side = 0) {d : V}
    (extra : d ∈ D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple)
    {v : V} (hv : v ∈ D.grouped.advancingSectionVertices T.first_lt_last.le T.rail) (hAdj : G.Adj d v) :
    v ∈ (D.grouped.route T.first_lt_last.le (T.rail (sideRail T.width 1))).support := by
  obtain ⟨r, rstationary, rfl⟩ := D.grouped.advancingSectionStationary_subset
    T.first_lt_last.le T.rail extra.1
  obtain ⟨i, hi⟩ := T.active_nonempty
  obtain ⟨x, hx, sees⟩ := T.triple_actual.2.2 i hi
  rw [side] at hx
  obtain ⟨_, _, _, hab, hac, hbc, ha, hb, hc, _⟩ := T.marked i hi (T.block_nonempty i)
  let slots : Fin 3 → Fin q := ![T.a, T.b, T.c]
  have injective : Function.Injective slots := by
    intro i j he
    fin_cases i <;> fin_cases j <;> simp_all [slots]
  let A : Fin 3 ↪ Fin q := ⟨slots, injective⟩
  have hA (s : Fin 3) : D.grouped.Stationary (A s) := by
    fin_cases s <;> first | exact ha | exact hb | exact hc
  have hAt (s : Fin 3) : D.grouped.contact 0 (A s) ∈ T.triple := by
    fin_cases s <;> simp [triple, A, slots]
  have stable := D.grouped_homogeneous.section_stable T.first_lt_last T.rail T.rail.injective
    T.moving T.closed_grouped (D.grouped_stable T.first_lt_last)
  exact D.grouped_homogeneous.only_far_of_marked_triple hfree hn T.width T.rail T.moving
    T.capReference T.cap_adjacent T.first_lt_last stable hx A hA (fun s => sees _ (hAt s))
    rstationary (fun ⟨s, hs⟩ => extra.2 (hs ▸ hAt s)) hv hAdj.symm

/-- The actual exterior is rural in the normalized marked order.
The optional stationary endpoint is covered by the same cap model
after moving it through the far rail in an unused collar. -/
theorem rural_from_zero [Finite V] (input : BoundedTwExternalInputs) (hn : 11 ≤ groups)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hqw : q ≤ w) (side : T.side = 0) :
    T.society.Rural := by
  rcases T.rural_or_cross input hG with rural | cross
  · exact rural
  obtain ⟨X⟩ := D.grouped.host_cross_of_stripSociety T.rail T.triple T.moving T.advances
    T.triple_actual.2.1 cross
  exact (hfree (T.k7_of_exterior_cross_from_zero hqw side
    (T.surviving_stationary_ncard_le_one hn hfree)
    (fun _ hd _ hx hAdj => T.extra_attachment_only_far_from_zero hn hfree side hd hx hAdj) X)).elim

/-- With no additional stationary attachment, the actual exterior is
rural. Every cross would have four ordinary portal ends and give one
of the cap models of Figure 4. -/
theorem rural_without_extra_stationary_from_zero [Finite V] (input : BoundedTwExternalInputs)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hqw : q ≤ w) (side : T.side = 0)
    (extra : D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple = ∅) :
    T.society.Rural := by
  rcases T.rural_or_cross input hG with rural | cross
  · exact rural
  obtain ⟨X⟩ := D.grouped.host_cross_of_stripSociety T.rail T.triple T.moving T.advances T.triple_actual.2.1 cross
  have ordinary (i : Fin 4) : (X.ends i).val < T.t + T.t := by
    have h := (X.ends i).isLt
    change (X.ends i).val <
      T.t + T.t + (D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple).ncard at h
    simpa only [extra, ncard_empty, Nat.add_zero] using h
  exact (hfree (T.k7_of_ordinary_cross_from_zero hqw side X ordinary)).elim

/-- When the triple has no fourth stationary attachment, the graph
after deleting the triple has the glued planar embedding. -/
theorem planar_extreme_without_extra_from_zero [Finite V] (input : BoundedTwExternalInputs)
    (hq : 7 ≤ q) (hm : 11 ≤ n) (hg : 7 ≤ g) (hlen : 1000 * (q + 2) < groups)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hqw : q ≤ w) (side : T.side = 0)
    (extra : D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple = ∅) :
    IsPlanar (delete G T.triple) :=
  T.planar_without_extra_stationary input hq hm hg hlen hG hfree
    (T.rural_without_extra_stationary_from_zero input hG hfree hqw side extra) extra

/-- Both stationary attachment cases preserve the marked rail's
points and edges under reflection of the disc strip. -/
theorem draw_reflected_extreme_from_zero [Finite V] (hn : 11 ≤ groups)
    (hfree : ¬ HasK7Minor G) (side : T.side = 0)
    (E : (D.grouped.asSectionRailBoundary T.first_lt_last.le T.rail T.rail.injective T.advances).DiscDrawing) :
    let R := D.grouped.asSectionRailBoundary T.first_lt_last.le T.rail T.rail.injective T.advances
    let route := R.walk (sideRail T.width 0)
    ∃ F : GraphMinor.HP25.PlaneEmbedding (delete G T.triple)
        (D.grouped.stripSupport T.first_lt_last.le T.rail T.triple),
      F.U ⊆ {z : ℂ | ‖z‖ ≤ 1} ∧ ClockwiseCircleOrder 1 (fun i => F.pt (T.society.boundary i).val) ∧
      (∀ x : ↥T.tripleᶜ, x.val ∈ route.support → F.pt x = star (E.embedding.pt x.val)) ∧
      ∀ x y : ↥T.tripleᶜ, s(x.val, y.val) ∈ route.edgeSet →
        F.line x y = (starRingEnd ℂ) '' E.embedding.line x.val y.val := by
  let R := D.grouped.asSectionRailBoundary T.first_lt_last.le T.rail T.rail.injective T.advances
  let p := R.walk (sideRail T.width 0)
  let W := D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple
  by_cases h : W = ∅
  · obtain ⟨F, inside, order, points, lines⟩ :=
      D.grouped.draw_reflected_strip_without_extra_stationary T.rail T.width T.triple
        T.moving T.advances T.triple_actual.2.1 h E
    exact ⟨F, inside, order, fun x hx => points x (Or.inl (R.within _ hx)),
      fun x y he => lines x (Or.inl (R.within _ (p.fst_mem_support_of_mem_edges he)))
        y (Or.inl (R.within _ (p.snd_mem_support_of_mem_edges he)))⟩
  · obtain ⟨d, hd⟩ := Set.nonempty_iff_ne_empty.mpr h
    have card := T.surviving_stationary_ncard_le_one hn hfree
    have extra : W = {d} := (Set.eq_of_subset_of_ncard_le
      (singleton_subset_iff.mpr hd) (ncard_singleton d ▸ card)).symm
    exact D.grouped.draw_reflected_strip_with_extra_stationary T.rail T.width T.triple T.moving T.advances
      T.triple_actual.2.1 d extra
      (fun _ hx hadj => T.extra_attachment_only_far_from_zero hn hfree side hd hx hadj) E

/-- A rural exterior yields the planar graph after deleting the
triple, with a full drawing of the marked rail preserved. -/
theorem planar_extreme_of_rural_from_zero [Finite V] (input : BoundedTwExternalInputs)
    (hq : 7 ≤ q) (hm : 11 ≤ n) (hg : 7 ≤ g) (hlen : 1000 * (q + 2) < groups)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (side : T.side = 0)
    (rural : T.society.Rural) :
    ∃ E : (D.grouped.asSectionRailBoundary T.first_lt_last.le T.rail
        T.rail.injective T.advances).DiscDrawing,
      ∃ F : GraphMinor.HP25.PlaneEmbedding (delete G T.triple) univ,
        ∀ x : ↥T.tripleᶜ, x.val ∈
          (D.grouped.route T.first_lt_last.le (T.rail (sideRail T.width 0))).support →
          F.pt x = star (E.embedding.pt x.val) := by
  obtain ⟨E⟩ := T.draw_strip input hq hm hg hlen hG hfree
  obtain ⟨F, inside, order, points, _⟩ :=
    T.draw_reflected_extreme_from_zero (by omega) hfree side E
  obtain ⟨P, same⟩ := D.grouped.strip_glue_rural T.rail T.width T.triple T.moving T.advances
    T.triple_actual.2.1 T.closed_grouped rural F inside order
  let R := D.grouped.asSectionRailBoundary T.first_lt_last.le T.rail T.rail.injective T.advances
  exact ⟨E, P, fun x hx => (same x (Or.inl (R.within _ hx))).trans (points x hx)⟩

/-- In the actual glued drawing the entire marked extreme rail
belongs to the frontier of one face. -/
theorem exposed_extreme_of_rural_from_zero [Finite V] (input : BoundedTwExternalInputs)
    (hq : 7 ≤ q) (hm : 11 ≤ n) (hg : 7 ≤ g) (hlen : 1000 * (q + 2) < groups)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (side : T.side = 0)
    (rural : T.society.Rural) :
    let R := D.grouped.asSectionRailBoundary T.first_lt_last.le T.rail T.rail.injective T.advances
    let p := R.walk (sideRail T.width 0)
    ∃ F : GraphMinor.HP25.PlaneEmbedding G T.tripleᶜ,
      ∃ f ∈ F.faces, DrawnPath.lines F p p.length ⊆ frontier f := by
  classical
  obtain ⟨E⟩ := T.draw_strip input hq hm hg hlen hG hfree
  obtain ⟨F, inside, order, points, lines⟩ :=
    T.draw_reflected_extreme_from_zero (by omega) hfree side E
  obtain ⟨i, _⟩ := T.active_nonempty
  let r := T.rail (sideRail T.width 0)
  have hl : T.first < T.left i := by
    change T.start + 1 < (T.left i).val
    have h := (T.collars i).1
    have hp : 0 < sectionGroupSize w := by unfold sectionGroupSize; positivity
    omega
  have hr : T.left i < T.last := (T.block_nonempty i).trans_le (T.block_inside i).2
  have step {a b : Fin (groups + 1)} (hab : a < b) :
      D.grouped.position r a < D.grouped.position r b := by
    apply lt_of_le_of_ne (D.grouped.ordered r hab.le)
    intro e
    apply RailDecomp.neq_of_not_stationary D.grouped_homogeneous hab (T.moving _)
    exact ((D.grouped.getVert_position r a).symm.trans
      (congrArg (D.grouped.rail r).walk.getVert e)).trans (D.grouped.getVert_position r b)
  have long : 1 < (D.grouped.route T.first_lt_last.le r).length := by
    have := step hl
    have := step hr
    rw [D.grouped.route_length]
    omega
  obtain ⟨P, same, f, hf, exposed⟩ :=
    D.grouped.strip_glue_rural_exposes_rail T.rail T.width T.triple T.moving T.advances
      T.triple_actual.2.1 T.closed_grouped rural F inside order 0 E long points lines
  let W := PlaneEmbeddingTransport.onSupport P id Function.injective_id
    (fun _ => mem_univ _) (fun _ _ e => e)
  have carrier : W.U = P.U :=
    PlaneEmbeddingTransport.onSupport_U P id Function.injective_id
      (fun _ => mem_univ _) (fun _ _ e => e) (fun x _ => ⟨x, rfl⟩) (fun _ _ e => e)
  let R := D.grouped.asSectionRailBoundary T.first_lt_last.le T.rail T.rail.injective T.advances
  let p := R.walk (sideRail T.width 0)
  refine ⟨W, f, ?_, ?_⟩
  · change f ∈ GraphMinor.Surface.componentsIn (univ \ W.U)
    rw [carrier]
    exact hf
  · intro z hz
    obtain ⟨x, y, he, hz⟩ := (DrawnPath.lines_eq_edges W p) ▸ hz
    have off {v : V} (hv : v ∈ p.support) : v ∈ T.tripleᶜ := fun h =>
      Set.disjoint_left.1 (D.grouped.advancingSectionVertices_avoids_stationary
        T.first_lt_last.le T.rail T.moving) (R.within _ hv) (T.triple_actual.2.1 h)
    have hx := off (p.fst_mem_support_of_mem_edges he)
    have hy := off (p.snd_mem_support_of_mem_edges he)
    have line : W.line x y = P.line ⟨x, hx⟩ ⟨y, hy⟩ :=
      PlaneEmbeddingTransport.line_eq P id x y hx hy
    rw [line, same ⟨x, hx⟩ ⟨y, hy⟩ he] at hz
    obtain ⟨u, hu, rfl⟩ := hz
    have hu' : u ∈ DrawnPath.lines E.embedding p p.length :=
      (DrawnPath.lines_eq_edges E.embedding p).symm ▸
        (show ∃ x y, s(x, y) ∈ p.edgeSet ∧ u ∈ E.embedding.line x y from ⟨x, y, he, hu⟩)
    exact exposed (mem_image_of_mem _ hu')

/-- The actual marked return frame is inside the same exposed strip.
Its first rail uses the marked extreme rail and the deleted vertices
are exactly its marked triple. -/
theorem rural_rims [Finite V] (hG : IsSevenConnected G) (hqw : q ≤ w) :
    let P := D.grouped.route T.first_lt_last.le (T.rail (sideRail T.width T.side))
    ∃ M : RuralStrip.MarkedRimPair D.grouped,
      range M.apices = T.triple ∧
      (D.grouped.route M.F.middleOrder (M.rails 0)).edgeSet ⊆ P.edgeSet := by
  obtain ⟨M, rail0, a₀, a₁, a₂, left, right⟩ :=
    D.marked_rim_pair_of_frequent_triple hG hqw T.width T.rail T.advancing j
      (fun _ _ h => (T.path _ _).mpr (Or.inl h)) T.start T.length
      T.side T.a T.b T.c T.left T.right T.active T.frequency T.collars T.block_width
      (fun _ _ h => T.separation h) T.marked
  have hleft : M.F.outerLeft = T.first := Fin.ext left
  have hright : M.F.outerRight = T.last := Fin.ext right
  refine ⟨M, ?_, ?_⟩
  · ext v
    change v ∈ range M.apices ↔ v ∈
      ({D.grouped.contact 0 T.a, D.grouped.contact 0 T.b, D.grouped.contact 0 T.c} : Set V)
    constructor
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp [a₀, a₁, a₂]
    · rintro (rfl | rfl | rfl)
      · exact ⟨0, a₀⟩
      · exact ⟨1, a₁⟩
      · exact ⟨2, a₂⟩
  · rw [rail0]
    exact D.grouped.route_edgeSet_mono T.first_lt_last.le M.F.middleOrder
      (hleft ▸ M.F.left_order.le) (hright ▸ M.F.right_order.le) _

include T in
/-- The extreme-triple branch gives an actual four-connected planar
deletion and its marked return frame, with the outer rim segment in
the frontier of one face. The cap cross is excluded in either order. -/
theorem exposed_rural_configuration [Finite V] (input : BoundedTwExternalInputs)
    (hq : 7 ≤ q) (hm : 11 ≤ n) (hg : 7 ≤ g) (hlen : 1000 * (q + 2) < groups)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hqw : q ≤ w) :
    ∃ M : RuralStrip.MarkedRimPair D.grouped,
      IsKConnected 4 (delete G (range M.apices)) ∧
      ∃ E : GraphMinor.HP25.PlaneEmbedding G (range M.apices)ᶜ,
        ∃ f ∈ E.faces, let p := D.grouped.route M.F.middleOrder (M.rails 0)
          DrawnPath.lines E p p.length ⊆ frontier f := by
  classical
  have normalized (U : RepeatedExtremeTriple D j w) (side : U.side = 0) :
      ∃ M : RuralStrip.MarkedRimPair D.grouped,
        IsKConnected 4 (delete G (range M.apices)) ∧
        ∃ E : GraphMinor.HP25.PlaneEmbedding G (range M.apices)ᶜ,
          ∃ f ∈ E.faces, let p := D.grouped.route M.F.middleOrder (M.rails 0)
            DrawnPath.lines E p p.length ⊆ frontier f := by
    have rural := U.rural_from_zero input (by omega) hG hfree hqw side
    obtain ⟨E, f, hf, exposed⟩ := U.exposed_extreme_of_rural_from_zero input hq hm hg hlen
      hG hfree side rural
    obtain ⟨M, apices, sub⟩ := U.rural_rims hG hqw
    rw [side] at sub
    refine ⟨M, ?_, ?_⟩
    · rw [apices]
      have hS : U.triple.ncard ≤ 7 := by rw [U.triple_actual.1]; decide
      simpa only [U.triple_actual.1, Nat.reduceSub] using
        (IsKConnected.delete (show IsKConnected 7 G from hG) hS)
    · rw [apices]
      refine ⟨E, f, hf, ?_⟩
      let p := D.grouped.route M.F.middleOrder (M.rails 0)
      change DrawnPath.lines E p p.length ⊆ frontier f
      intro z hz
      rw [DrawnPath.lines_eq_edges] at hz
      obtain ⟨x, y, he, hz⟩ := hz
      apply exposed
      exact (DrawnPath.lines_eq_edges E _).symm ▸
        (show ∃ x y, s(x, y) ∈
          (D.grouped.route U.first_lt_last.le (U.rail (sideRail U.width 0))).edgeSet ∧
            z ∈ E.line x y from ⟨x, y, sub he, hz⟩)
  by_cases side : T.side = 0
  · exact normalized T side
  · exact normalized T.reverseOrder (T.reverseOrder_side side)

end Paper2.GroupedRailSections.RepeatedExtremeTriple
