module

public import Paper2.BoundedWidthReduction

@[expose] public section

namespace Paper2.GroupedRailSections

open Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q n groups g w : ℕ}
variable {D : GroupedRailSections G q n groups g} {j : Fin n}
variable (T : RepeatedExtremeTriple D j w)

namespace RepeatedExtremeTriple

def triple : Set V :=
  {D.grouped.contact 0 T.a, D.grouped.contact 0 T.b, D.grouped.contact 0 T.c}

def first : Fin (groups + 1) := ⟨T.start + 1, by
  have := T.length
  have := cleanSectionCount_ge_three w
  omega⟩

def last : Fin (groups + 1) := ⟨T.start + cleanSectionCount w - 1, by
  have := T.length
  omega⟩

theorem first_lt_last : T.first < T.last := by
  have := cleanSectionCount_ge_three w
  change T.start + 1 < T.start + cleanSectionCount w - 1
  omega

theorem active_nonempty : T.active.Nonempty :=
  Finset.card_pos.mp (Nat.zero_lt_of_lt T.frequency)

theorem block_nonempty (i : Fin T.blocks) : T.left i < T.right i := by
  have h := T.block_width i
  have hp : 0 < pathBlockLength T.t := by unfold pathBlockLength; positivity
  change (T.left i).val < (T.right i).val
  omega

theorem block_inside (i : Fin T.blocks) : T.first ≤ T.left i ∧ T.right i ≤ T.last := by
  have h := T.collars i
  exact ⟨show T.start + 1 ≤ (T.left i).val from by omega,
    show (T.right i).val ≤ T.start + cleanSectionCount w - 1 from by omega⟩

/-- The literal triple from a marked block also has a common neighbour
on the actual extreme rail of the whole strip. -/
theorem triple_actual :
    T.triple.ncard = 3 ∧ T.triple ⊆ D.grouped.stationaryVertices ∧
      ∀ i ∈ T.active, ∃ x ∈ (D.grouped.route T.first_lt_last.le (T.rail (sideRail T.width T.side))).support,
        ∀ a ∈ T.triple, G.Adj x a := by
  classical
  have actual (i : Fin T.blocks) (hi : i ∈ T.active) :
      T.a ≠ T.b ∧ T.a ≠ T.c ∧ T.b ≠ T.c ∧
        D.grouped.Stationary T.a ∧ D.grouped.Stationary T.b ∧ D.grouped.Stationary T.c ∧
        ∃ x ∈ (D.grouped.route T.first_lt_last.le (T.rail (sideRail T.width T.side))).support,
          ∀ a ∈ T.triple, G.Adj x a := by
    let h := T.block_nonempty i
    obtain ⟨x, _, _, neab, neac, nebc, ha, hb, hc, exa, exb, exc, hx⟩ := T.marked i hi h
    refine ⟨neab, neac, nebc, ha, hb, hc, x, D.grouped.route_support_mono
      T.first_lt_last.le h.le (T.block_inside i).1 (T.block_inside i).2 _ hx, ?_⟩
    rintro _ (rfl | rfl | rfl)
    · exact exa
    · exact exb
    · exact exc
  obtain ⟨i, hi⟩ := T.active_nonempty
  obtain ⟨ab, ac, bc, ha, hb, hc, _⟩ := actual i hi
  have inj := D.grouped.contact_injective 0
  have hcard : T.triple.ncard = 3 := by
    unfold triple
    rw [Set.ncard_insert_of_notMem (by simp [inj.ne ab, inj.ne ac]),
      Set.ncard_pair (inj.ne bc)]
  refine ⟨hcard, ?_, fun i hi => (actual i hi).2.2.2.2.2.2⟩
  rintro _ (rfl | rfl | rfl)
  · exact ⟨T.a, ha, rfl⟩
  · exact ⟨T.b, hb, rfl⟩
  · exact ⟨T.c, hc, rfl⟩

theorem moving (i : Fin T.t) : ¬ D.grouped.Stationary (T.rail i) :=
  D.grouped_moving T.first_lt_last (T.advancing i)

theorem advances (i : Fin T.t) : D.grouped.contact T.first (T.rail i) ≠
    D.grouped.contact T.last (T.rail i) :=
  RailDecomp.neq_of_not_stationary D.grouped_homogeneous T.first_lt_last (T.moving i)

theorem closed_grouped (i : Fin T.t) (s : Fin q)
    (adj : D.grouped.BridgeAdjacent T.first_lt_last.le (T.rail i) s) :
    s ∈ range T.rail ∨ D.grouped.Stationary s := by
  have h := D.increasing T.first_lt_last
  change D.fine.BridgeAdjacent h.le (T.rail i) s at adj
  obtain ⟨i', _, _, adj⟩ := (D.fine.bridgeAdjacent_iff_exists_fine h).mp adj
  exact (T.closed i s ((D.homogeneous.bridgeAdjacent i' j (T.rail i) s).mp adj)).imp_right
    (fun hs f => (hs (D.cuts f)).trans (hs (D.cuts 0)).symm)

theorem triple_subset_attachments :
    T.triple ⊆ D.grouped.advancingSectionStationary T.first_lt_last.le T.rail := by
  obtain ⟨i, hi⟩ := T.active_nonempty
  obtain ⟨x, hx, hedges⟩ := T.triple_actual.2.2 i hi
  intro y hy
  obtain ⟨s, hs, rfl⟩ := T.triple_actual.2.1 hy
  let rail := sideRail T.width T.side
  have hne : T.rail rail ≠ s := fun he => T.moving rail (he.symm ▸ hs)
  have hm : D.grouped.contact 0 s ∈ (D.grouped.route T.first_lt_last.le s).support :=
    (hs T.first) ▸ (D.grouped.route T.first_lt_last.le s).start_mem_support
  exact ⟨s, hs, rfl, rail, D.grouped.bridgeAdjacent_of_rail_edge T.first_lt_last.le hne hx hm (hedges _ hy)⟩

noncomputable def society [Finite V] :
    DiscSociety ((delete G T.triple).induce
      (D.grouped.stripOutside T.first_lt_last.le T.rail T.triple))
      (T.t + T.t + (D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple).ncard) :=
  D.grouped.stripSociety T.first_lt_last.le T.rail T.triple T.moving T.advances T.triple_actual.2.1

/-- The cap theorem applies to the actual exterior left by the marked
triple. Every boundary vertex is an actual end contact or a remaining
stationary attachment of the strip. -/
theorem rural_or_cross [Finite V] (input : BoundedTwExternalInputs) (hG : IsSevenConnected G) :
    T.society.Rural ∨ T.society.HasCross :=
  D.grouped.stripSociety_rural_or_cross input.KNTWbdtw_2_5 T.rail T.width T.triple hG
    T.triple_actual.1 T.moving T.advances T.triple_actual.2.1 T.closed_grouped

end RepeatedExtremeTriple


namespace RepeatedExtremeTriple

/-- The two flanking groups and the clean interval give the actual disc
strip for the recurring extreme triple. -/
theorem draw_strip [Finite V] (input : BoundedTwExternalInputs) (hq : 7 ≤ q) (hm : 11 ≤ n) (hg : 7 ≤ g)
    (hlen : 1000 * (q + 2) < groups) (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) :
    Nonempty ((D.grouped.asSectionRailBoundary T.first_lt_last.le T.rail T.rail.injective T.advances).DiscDrawing) := by
  let a := T.first
  let b := T.last
  let l : Fin (groups + 1) := ⟨T.start, by have := T.length; have := cleanSectionCount_ge_three w; omega⟩
  let d : Fin (groups + 1) := ⟨T.start + cleanSectionCount w, by have := T.length; omega⟩
  have hla : l < a := Nat.lt_succ_self _
  have hbd : b < d := by
    have := cleanSectionCount_ge_three w
    change T.start + cleanSectionCount w - 1 < T.start + cleanSectionCount w
    omega
  let graph := orderedPath T.t
  have hgraph : graph.Connected :=
    path_connected (by have := T.width; omega) graph (fun _ _ h => Or.inl h)
  have edges {r s : Fin T.t} (h : graph.Adj r s) :
      D.fine.BridgeAdjacent j.castSucc_le_succ (T.rail r) (T.rail s) :=
    (T.path r s).mpr h
  have groupedEdge {r s : Fin T.t} (h : D.grouped.BridgeAdjacent T.first_lt_last.le (T.rail r) (T.rail s)) :
      railLinearNext r s ∨ railLinearNext s r := by
    have hab := D.increasing T.first_lt_last
    change D.fine.BridgeAdjacent hab.le (T.rail r) (T.rail s) at h
    obtain ⟨l, _, _, hl⟩ := (D.fine.bridgeAdjacent_iff_exists_fine hab).mp h
    exact (T.path r s).mp ((D.homogeneous.bridgeAdjacent l j _ _).mp hl)
  have clean (i : Fin groups) (ha : a ≤ i.castSucc) (hb : i.succ ≤ b) :
      ∀ e, ¬ Handoff.sectionObstruction D.grouped i e := by
    have ha' : T.start + 1 ≤ i.val := Fin.le_def.mp ha
    have hb' : i.val + 1 ≤ T.start + cleanSectionCount w - 1 := Fin.le_def.mp hb
    exact T.clean i (by omega) (by omega)
  have data := D.draw_grouped_interval input.KNTWbdtw_2_3 input.KNTWbdtw_2_4 hm hg hG hfree T.width
    hla T.first_lt_last hbd T.rail T.rail.injective T.advancing graph hgraph j
    (by intro r s h; exact edges h)
    (fun i r h => (T.closed_grouped i r h).imp_right (fun hstat =>
      Classical.byContradiction (fun hmove => D.grouped_moving T.first_lt_last hmove hstat)))
    (fun i _ _ C hC => D.two_selected_rails hG hfree hq hlen T.width T.rail T.advancing i C hC)
  have draw := data.1 (fun _ _ h => groupedEdge h)
    (fun i ha hb => Handoff.no_twist_of_clean_advancing_interval D.grouped_homogeneous
      i.castSucc_lt_succ T.rail T.rail.injective T.moving railLinearNext
      (by intro r s h he; subst s; exact Nat.succ_ne_self _ h)
      (fun k h₀ h₁ => clean k (ha.trans h₀) (h₁.trans hb)))
    (fun i ha hb => Handoff.no_tunnel_of_clean_advancing_interval D.grouped_homogeneous
      i.castSucc_lt_succ T.rail T.rail.injective T.moving railLinearNext
      (by intro r s u h₁ h₂; exact linearNext_distinct h₁ h₂)
      (fun k h₀ h₁ => clean k (ha.trans h₀) (h₁.trans hb)))
  exact draw

end RepeatedExtremeTriple

end Paper2.GroupedRailSections
