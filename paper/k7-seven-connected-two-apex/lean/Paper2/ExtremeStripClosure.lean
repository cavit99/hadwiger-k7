module

public import Paper2.RestoredStripFan
public import Paper2.ExtremeCapCross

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

open Set SimpleGraph SectionRailBoundary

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

/-- With no additional stationary attachment, the actual exterior is
rural. Every cross would have four ordinary portal ends and give one
of the cap models of Figure 4. -/
theorem rural_without_extra_stationary_from_zero [Finite V] (input : ExternalInputs)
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
theorem planar_extreme_without_extra_from_zero [Finite V] (input : ExternalInputs)
    (hq : 7 ≤ q) (hm : 11 ≤ n) (hg : 7 ≤ g) (hlen : 1000 * (q + 2) < groups)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hqw : q ≤ w) (side : T.side = 0)
    (extra : D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple = ∅) :
    IsPlanar (delete G T.triple) :=
  T.planar_without_extra_stationary input hq hm hg hlen hG hfree
    (T.rural_without_extra_stationary_from_zero input hG hfree hqw side extra) extra

/-- A rural extreme-rail exterior yields the actual planar drawing
after deleting the triple, preserving the reflected marked rail in
both possible stationary attachment cases. -/
theorem planar_extreme_of_rural_from_zero [Finite V] (input : ExternalInputs)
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
  refine ⟨E, ?_⟩
  have hn : 11 ≤ groups := by omega
  let W := D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple
  by_cases h : W = ∅
  · obtain ⟨F, same⟩ := D.grouped.strip_glue_without_extra_stationary T.rail T.width T.triple
      T.moving T.advances T.triple_actual.2.1 T.closed_grouped h rural E
    exact ⟨F, fun x hx => same x (Or.inl ((D.grouped.asSectionRailBoundary
      T.first_lt_last.le T.rail T.rail.injective T.advances).within _ hx))⟩
  · obtain ⟨d, hd⟩ := Set.nonempty_iff_ne_empty.mpr h
    have card := T.surviving_stationary_ncard_le_one hn hfree
    have extra : W = {d} := (Set.eq_of_subset_of_ncard_le
      (singleton_subset_iff.mpr hd) (ncard_singleton d ▸ card)).symm
    exact D.grouped.strip_glue_with_extra_stationary T.rail T.width T.triple T.moving T.advances
      T.triple_actual.2.1 T.closed_grouped d extra
      (fun _ hx hadj => T.extra_attachment_only_far_from_zero hn hfree side hd hx hadj) rural E

end Paper2.GroupedRailSections.RepeatedExtremeTriple
