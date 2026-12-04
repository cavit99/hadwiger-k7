module

public import Paper2.TunnelCrossing
public import Paper2.CleanInterval

@[expose] public section

namespace Paper2.Handoff

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n k : ℕ} {D : RailDecomp G q (n + 1)}

private def pairLabels (r s : Fin q) (h : r ≠ s) : Fin 2 ↪ Fin q :=
  ⟨Fin.cases r (fun _ => s), by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (h he).elim
    · exact (h he.symm).elim
    · rfl⟩

private def tripleLabels (r s t : Fin q) (hrs : r ≠ s) (hrt : r ≠ t) (hst : s ≠ t) :
    Fin 3 ↪ Fin q :=
  ⟨Fin.cases r (Fin.cases s (fun _ => t)), by
    intro i j he
    fin_cases i <;> fin_cases j
    · rfl
    · exact (hrs he).elim
    · exact (hrt he).elim
    · exact (hrs he.symm).elim
    · rfl
    · exact (hst he).elim
    · exact (hrt he.symm).elim
    · exact (hst he.symm).elim
    · rfl⟩

def twistLabel (r s : Fin q) : SectionObstructionIndex q :=
  (0, r.castSucc, s.castSucc, Fin.last q)

def tunnelLabel (r t s : Fin q) : SectionObstructionIndex q :=
  (1, r.castSucc, t.castSucc, s.castSucc)

private theorem twistLabel_injective {r s r' s' : Fin q} (h : twistLabel r s = twistLabel r' s') :
    r = r' ∧ s = s' :=
  ⟨Fin.castSucc_inj.mp (congrArg (fun z => z.2.1) h),
    Fin.castSucc_inj.mp (congrArg (fun z => z.2.2.1) h)⟩

private theorem tunnelLabel_injective {r t s r' t' s' : Fin q}
    (h : tunnelLabel r t s = tunnelLabel r' t' s') : r = r' ∧ t = t' ∧ s = s' :=
  ⟨Fin.castSucc_inj.mp (congrArg (fun z => z.2.1) h),
    Fin.castSucc_inj.mp (congrArg (fun z => z.2.2.1) h),
    Fin.castSucc_inj.mp (congrArg (fun z => z.2.2.2) h)⟩

private theorem twistLabel_ne_tunnelLabel (r s r' t' s' : Fin q) :
    twistLabel r s ≠ tunnelLabel r' t' s' := fun h =>
  (by decide : (0 : Fin 4) ≠ 1) (congrArg Prod.fst h)

/-- Indexed obstruction occurrences in the actual grouped sections.
Advancing triangles and triple bridges have already been excluded
globally by the three-handoff argument. -/
def sectionObstruction (D : RailDecomp G q (n + 1)) (i : Fin n) (e : SectionObstructionIndex q) : Prop :=
  (∃ r s, e = twistLabel r s ∧ r ≠ s ∧ ¬ D.Stationary r ∧ ¬ D.Stationary s ∧
    Nonempty (D.OrderedTwist i.castSucc_le_succ r s (D.slabRails i.castSucc_le_succ))) ∨
  ∃ r t s, e = tunnelLabel r t s ∧ r ≠ s ∧ r ≠ t ∧ s ≠ t ∧
    ¬ D.Stationary r ∧ ¬ D.Stationary t ∧ ¬ D.Stationary s ∧
    Nonempty (NamedTunnel D i.castSucc_le_succ r t s)

theorem sectionObstruction_bound [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q) (e : SectionObstructionIndex q) :
    (obstructionOccurrences (sectionObstruction D) e).card ≤ 1000 * (q + 2) := by
  classical
  let bad := obstructionOccurrences (sectionObstruction D) e
  have kind {i : Fin n} (hi : i ∈ bad) : sectionObstruction D i e :=
    (Finset.mem_filter.1 hi).2
  by_cases hb : bad.Nonempty
  · obtain ⟨i, hi⟩ := hb
    rcases kind hi with ⟨r, s, he, hrs, hr, hs, _⟩ | ⟨r, t, s, he, hrs, hrt, hst, hr, ht, hs, _⟩
    · let ρ := pairLabels r s hrs
      refine recurring_twist_bound hom hG hfree hq ρ (fun i => ?_) bad (fun i hi => ?_)
      · fin_cases i
        · exact hr
        · exact hs
      · rcases kind hi with ⟨r', s', he', _, _, _, h⟩ | ⟨r', t', s', he', _⟩
        · obtain ⟨rfl, rfl⟩ := twistLabel_injective (he'.symm.trans he)
          exact h
        · exact (twistLabel_ne_tunnelLabel r s r' t' s' (he.symm.trans he')).elim
    · let σ := tripleLabels r s t hrs hrt hst
      refine recurring_tunnel_bound hom hG hfree hq σ (fun i => ?_) bad (fun i hi => ?_)
      · fin_cases i
        · exact hr
        · exact hs
        · exact ht
      · rcases kind hi with ⟨r', s', he', _⟩ | ⟨r', t', s', he', _, _, _, _, _, _, h⟩
        · exact (twistLabel_ne_tunnelLabel r' s' r t s (he'.symm.trans he)).elim
        · obtain ⟨rfl, rfl, rfl⟩ := tunnelLabel_injective (he'.symm.trans he)
          exact h
  · simp [(Finset.not_nonempty_iff_eq_empty.mp hb), bad]

/-- The clean consecutive run in Lemma 5.6. -/
theorem exists_clean_advancing_interval [Finite V] {w : ℕ}
    {D : RailDecomp G q (groupedSectionCount w + 1)}
    (hom : D.Homogeneous) (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hq : 7 ≤ q) (hqw : q ≤ w) :
    ∃ a, a + cleanSectionCount w ≤ groupedSectionCount w ∧
      ∀ i : Fin (groupedSectionCount w), a ≤ i.val → i.val < a + cleanSectionCount w →
        ∀ e, ¬ sectionObstruction D i e :=
  clean_interval_of_bounded_occurrences hqw (sectionObstruction D) (sectionObstruction_bound hom hG hfree hq)

/-- Localisation transfers the lack of a twist from constituent clean
sections to any advancing carrier over their union. -/
theorem no_twist_of_clean_advancing_interval (hom : D.Homogeneous)
    {a b : Fin (n + 1)} (hab : a < b)
    (ρ : Fin k → Fin q) (inj : Function.Injective ρ) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (next : Fin k → Fin k → Prop) (hne : ∀ ⦃r s⦄, next r s → r ≠ s)
    (clean : ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → ∀ e, ¬ sectionObstruction D i e) :
    ¬ (hom.boundary ρ inj moving hab).HasTwist next := by
  intro h
  obtain ⟨i, ha, hb, r, s, hrs, P, Q, disj, hx, hy⟩ := hom.twist_local ρ inj moving hab next h
  exact clean i ha hb (twistLabel (ρ r) (ρ s)) (Or.inl ⟨ρ r, ρ s, rfl,
    fun he => hne hrs (inj he), moving r, moving s,
    ⟨RailDecomp.orderedTwist_of_boundary_paths hom i.castSucc_lt_succ ρ inj moving P Q disj hx hy⟩⟩)

/-- Localisation transfers the lack of a tunnel to the entire advancing
carrier, including tunnels whose three paths touch a bounding portal. -/
theorem no_tunnel_of_clean_advancing_interval (hom : D.Homogeneous)
    {a b : Fin (n + 1)} (hab : a < b)
    (ρ : Fin k → Fin q) (inj : Function.Injective ρ) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (next : Fin k → Fin k → Prop)
    (hne : ∀ ⦃r t s⦄, next r t → next t s → r ≠ s ∧ r ≠ t ∧ s ≠ t)
    (clean : ∀ i : Fin n, a ≤ i.castSucc → i.succ ≤ b → ∀ e, ¬ sectionObstruction D i e) :
    ¬ (hom.boundary ρ inj moving hab).HasTunnel next := by
  intro h
  obtain ⟨i, ha, hb, r, t, s, hrt, hts, P, Q, T, hq₀, hq₁, ht₀, ht₁, hpq, hpt, _⟩ :=
    hom.tunnel_local ρ inj moving hab next h
  obtain ⟨hrs, hrt', hst⟩ := hne hrt hts
  exact clean i ha hb (tunnelLabel (ρ r) (ρ t) (ρ s))
    (Or.inr ⟨ρ r, ρ t, ρ s, rfl, fun he => hrs (inj he), fun he => hrt' (inj he), fun he => hst (inj he),
      moving r, moving t, moving s, ⟨NamedTunnel.ofBoundary hom i.castSucc_lt_succ ρ inj moving
        P Q T hq₀ hq₁ ht₀ ht₁ hpq hpt⟩⟩)

end Paper2.Handoff
