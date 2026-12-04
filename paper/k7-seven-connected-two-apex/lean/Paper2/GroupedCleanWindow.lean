module

public import Paper2.AdvancingComponents
public import Paper2.GroupedCyclicClosure

@[expose] public section

namespace Paper2

open Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q m w : ℕ}

theorem long_groupedSectionCount (hqw : q ≤ w) : 1000 * (q + 2) < groupedSectionCount w := by
  have hpow : w + 2 ≤ (w + 2) ^ 8 := Nat.le_pow (by decide)
  have h₁ : 10 ^ 9 * (w + 2) ≤ cleanSectionCount w :=
    (Nat.mul_le_mul_left _ hpow).trans
      (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have h₂ : cleanSectionCount w ≤ groupedSectionCount w :=
    (Nat.le_add_right _ _).trans (Nat.le_mul_of_pos_left _ (Nat.succ_pos _))
  omega

theorem cleanSectionCount_ge_three (w : ℕ) : 3 ≤ cleanSectionCount w := by
  have hp : 1 ≤ (w + 2) ^ 8 := Nat.one_le_pow _ _ (by omega)
  have hc : 10 ^ 9 ≤ 10 ^ 9 * (w + 2) ^ 8 := by omega
  have h : 10 ^ 9 * (w + 2) ^ 8 ≤ cleanSectionCount w :=
    Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  omega

namespace GroupedRailSections

/-- The retained clean interval discards one clean grouped section at
each end, leaving precisely the interior section count of Theorem 5.7. -/
theorem clean_interior_window [Finite V]
    (D : GroupedRailSections G q m (groupedSectionCount w) (sectionGroupSize w))
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hq : 7 ≤ q) (hqw : q ≤ w) :
    ∃ first, 0 < first ∧ first + (cleanSectionCount w - 2) < groupedSectionCount w ∧
      ∀ i : Fin (groupedSectionCount w), first ≤ i.val → i.val < first + (cleanSectionCount w - 2) →
        ∀ e, ¬ Handoff.sectionObstruction D.grouped i e := by
  obtain ⟨a, ha, clean⟩ :=
    Handoff.exists_clean_advancing_interval D.grouped_homogeneous hG hfree hq hqw
  have hl := cleanSectionCount_ge_three w
  refine ⟨a + 1, by omega, by omega, fun i hi hj => clean i (by omega) (by omega)⟩

variable {groups g : ℕ} (D : GroupedRailSections G q m groups g)

theorem fine_twist_absent {t : ℕ} {i : Fin groups}
    (ρ : Fin t ↪ Fin q) (moving : ∀ r, ¬ D.fine.Stationary (ρ r))
    (next : Fin t → Fin t → Prop) (distinct : ∀ ⦃r s⦄, next r s → r ≠ s)
    (clean : ∀ e, ¬ Handoff.sectionObstruction D.grouped i e) :
    ¬ (D.homogeneous.boundary ρ ρ.injective moving (D.increasing i.castSucc_lt_succ)).HasTwist next := by
  rw [← D.boundary_eq_fine i.castSucc_lt_succ ρ ρ.injective moving]
  apply Handoff.no_twist_of_clean_advancing_interval D.grouped_homogeneous i.castSucc_lt_succ ρ
    ρ.injective (fun r => D.grouped_moving i.castSucc_lt_succ (moving r)) next distinct
  intro j ha hb
  have he : j = i := Fin.ext (by
    change i.val ≤ j.val at ha
    change j.val + 1 ≤ i.val + 1 at hb
    omega)
  subst j
  exact clean

theorem linearNext_distinct {t : ℕ} {r s u : Fin t}
    (h₁ : railLinearNext r s) (h₂ : railLinearNext s u) :
    r ≠ u ∧ r ≠ s ∧ u ≠ s := by
  unfold railLinearNext at h₁ h₂
  refine ⟨?_, ?_, ?_⟩ <;> intro he <;> have he' := congrArg Fin.val he <;> omega

theorem cyclicNext_distinct {t : ℕ} (ht : 3 ≤ t) {r s u : Fin t}
    (h₁ : railCyclicNext r s) (h₂ : railCyclicNext s u) :
    r ≠ u ∧ r ≠ s ∧ u ≠ s := by
  have hr := r.isLt
  have hs := s.isLt
  have hu := u.isLt
  rcases h₁ with h₁ | ⟨h₁, h₁'⟩ <;> rcases h₂ with h₂ | ⟨h₂, h₂'⟩ <;>
    (try simp only [railLinearNext] at *) <;> refine ⟨?_, ?_, ?_⟩ <;>
    intro he <;> (have he' := congrArg Fin.val he; omega)

theorem fine_tunnel_absent {t : ℕ} {i : Fin groups}
    (ρ : Fin t ↪ Fin q) (moving : ∀ r, ¬ D.fine.Stationary (ρ r))
    (next : Fin t → Fin t → Prop)
    (dist : ∀ ⦃r s u⦄, next r s → next s u → r ≠ u ∧ r ≠ s ∧ u ≠ s)
    (clean : ∀ e, ¬ Handoff.sectionObstruction D.grouped i e) :
    ¬ (D.homogeneous.boundary ρ ρ.injective moving (D.increasing i.castSucc_lt_succ)).HasTunnel next := by
  rw [← D.boundary_eq_fine i.castSucc_lt_succ ρ ρ.injective moving]
  apply Handoff.no_tunnel_of_clean_advancing_interval D.grouped_homogeneous i.castSucc_lt_succ ρ
    ρ.injective (fun r => D.grouped_moving i.castSucc_lt_succ (moving r)) next dist
  intro j ha hb
  have he : j = i := Fin.ext (by
    change i.val ≤ j.val at ha
    change j.val + 1 ≤ i.val + 1 at hb
    omega)
  subst j
  exact clean

/-- Every bridge of a grouped interval meets at most two selected
advancing rails, including groups touching the extremal portals. -/
theorem two_selected_rails [Finite V] (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hq : 7 ≤ q) (hlen : 1000 * (q + 2) < groups) {t : ℕ} (ht : 2 ≤ t) (ρ : Fin t ↪ Fin q)
    (moving : ∀ r, ¬ D.fine.Stationary (ρ r)) (i : Fin groups)
    (C : D.grouped.SlabBridge i.castSucc_le_succ) (hC : ∃ r, C.attaches (ρ r)) :
    ∃ r s : Fin t, r ≠ s ∧ ∀ v : Fin t, C.attaches (ρ v) → v = r ∨ v = s := by
  classical
  obtain ⟨r, hr⟩ := hC
  by_cases second : ∃ s : Fin t, s ≠ r ∧ C.attaches (ρ s)
  · obtain ⟨s, hsr, hs⟩ := second
    refine ⟨r, s, hsr.symm, fun u hu => ?_⟩
    by_contra! h
    let name : Fin 3 → Fin t := Fin.cases r (Fin.cases s (fun _ => u))
    have inj : Function.Injective name := by
      intro i j he
      fin_cases i <;> fin_cases j
      · rfl
      · exact (hsr he.symm).elim
      · exact (h.1 he.symm).elim
      · exact (hsr he).elim
      · rfl
      · exact (h.2 he.symm).elim
      · exact (h.1 he).elim
      · exact (h.2 he).elim
      · rfl
    let σ : Fin 3 ↪ Fin q := ⟨fun i => ρ (name i), ρ.injective.comp inj⟩
    exact Handoff.no_advancing_triple_bridge D.grouped_homogeneous hG hfree hq
      hlen i i.castSucc_lt_succ C σ
      (fun j => D.grouped_moving i.castSucc_lt_succ (moving (name j)))
      (fun j => by fin_cases j; exact hr; exact hs; exact hu)
  · let s : Fin t := if r.val = 0 then ⟨1, by omega⟩ else ⟨0, by omega⟩
    have hne : r ≠ s := by
      intro he
      by_cases h : r.val = 0
      · have hv : s.val = 1 := by simp [s, h]
        exact Nat.zero_ne_one (h.symm.trans ((congrArg Fin.val he).trans hv))
      · have hv : s.val = 0 := by simp [s, h]
        exact h ((congrArg Fin.val he).trans hv)
    exact ⟨r, s, hne, fun u hu => Or.inl (by_contra (fun h => second ⟨u, h, hu⟩))⟩

end GroupedRailSections

namespace GroupedRailSections

/-- The cyclic branch needs no separate local drawing or obstruction
hypotheses once the clean grouped interval has been selected. -/
theorem two_apex_of_recurrent_cycle [Finite V]
    (D : GroupedRailSections G q m (groupedSectionCount w) (sectionGroupSize w))
    (input : BoundedTwExternalInputs) (close : DrawnCylinderConclusion) (hm : 11 ≤ m)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q) (hqw : q ≤ w)
    {t : ℕ} (ht : 3 ≤ t) (ρ : Fin t ↪ Fin q) (moving : ∀ r, ¬ D.fine.Stationary (ρ r))
    (j : Fin m) (cycle : ∀ r s, (railCycle t).Adj r s ↔
      D.fine.BridgeAdjacent j.castSucc_le_succ (ρ r) (ρ s))
    (closed : ∀ r s, D.fine.BridgeAdjacent j.castSucc_le_succ (ρ r) s →
      s ∈ range ρ ∨ D.fine.Stationary s) : IsTwoApex G := by
  obtain ⟨first, hfirst, hend, clean⟩ := D.clean_interior_window hG hfree hq hqw
  have htq : t ≤ q := by simpa using Fintype.card_le_of_injective ρ ρ.injective
  have htw := htq.trans hqw
  have hpow : w + 2 ≤ (w + 2) ^ 2 := Nat.le_pow (by decide)
  have hg : 7 ≤ sectionGroupSize w := by unfold sectionGroupSize; omega
  have hguard : 1 + 2 * t ≤ sectionGroupSize w := by unfold sectionGroupSize; omega
  have hcount : 0 < cleanSectionCount w - 2 := by
    have := cleanSectionCount_ge_three w
    omega
  have draw := D.draw_cyclic_portion input.KNTWbdtw_2_3 input.KNTWbdtw_2_4 hm hg hguard
    hG hfree ht first (cleanSectionCount w - 2) hfirst hcount hend ρ moving j cycle closed
    (fun i _ _ C hC => D.two_selected_rails hG hfree hq (long_groupedSectionCount hqw)
      (by omega) ρ moving i C hC)
    (fun i hL hR => D.fine_twist_absent ρ moving railCyclicNext
      (by
        intro r s h he
        subst s
        rcases h with h | ⟨h, h0⟩
        · exact Nat.succ_ne_self _ h
        · omega)
      (clean i hL hR))
    (fun i hL hR => D.fine_tunnel_absent ρ moving railCyclicNext
      (by intro r s u a b; exact cyclicNext_distinct ht a b) (clean i hL hR))
  exact D.two_apex_of_cyclic_portion close hG hfree hqw htw le_rfl ρ j draw

end GroupedRailSections

end Paper2
