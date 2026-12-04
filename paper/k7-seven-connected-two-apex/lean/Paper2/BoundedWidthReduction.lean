module

public import Paper2.RecurrentComponent
public import Paper2.InternalRailLadder
public import Paper2.StripExterior

@[expose] public section

namespace Paper2

open Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q m w : ℕ}

namespace GroupedRailSections

/-- The remaining path configuration after the two off-side pair cases
have closed. All marks are on the actual selected grouped rails. -/
structure RepeatedExtremeTriple
    {groups g : ℕ} (D : GroupedRailSections G q m groups g) (j : Fin m) (w : ℕ) where
  start : ℕ
  length : start + cleanSectionCount w ≤ groups
  clean : ∀ i : Fin groups, start ≤ i.val → i.val < start + cleanSectionCount w →
    ∀ e, ¬ Handoff.sectionObstruction D.grouped i e
  t : ℕ
  width : 2 ≤ t
  rail : Fin t ↪ Fin q
  advancing : ∀ i, ¬ D.fine.Stationary (rail i)
  path : ∀ i l, D.fine.BridgeAdjacent j.castSucc_le_succ (rail i) (rail l) ↔
    railLinearNext i l ∨ railLinearNext l i
  closed : ∀ i r, D.fine.BridgeAdjacent j.castSucc_le_succ (rail i) r →
    r ∈ range rail ∨ D.fine.Stationary r
  side : Fin 2
  a : Fin q
  b : Fin q
  c : Fin q
  blocks : ℕ
  left : Fin blocks → Fin (groups + 1)
  right : Fin blocks → Fin (groups + 1)
  active : Finset (Fin blocks)
  frequency : pathBlockFrequency w < active.card
  collars : ∀ i, start + 1 + sectionGroupSize w ≤ (left i).val ∧
    (right i).val + sectionGroupSize w + 1 ≤ start + cleanSectionCount w
  block_width : ∀ i, (right i).val = (left i).val + pathBlockLength t
  separation : ∀ ⦃i l⦄, i < l → (right i).val + pathBlockLength t ≤ (left l).val
  marked : ∀ i ∈ active, ∀ h : left i < right i,
    PathBlockMark.realized D.grouped h rail width (.inr (side, a, b, c))

def orderedPath (t : ℕ) : SimpleGraph (Fin t) where
  Adj i j := railLinearNext i j ∨ railLinearNext j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => h.elim (Nat.succ_ne_self i.val) (Nat.succ_ne_self i.val)⟩

/-- With the drawn-cylinder implication, an actual large bounded-width
instance either is two-apex or presents the repeated extreme-triple
configuration on a clean path component. -/
theorem two_apex_or_repeated_extreme_triple [Finite V]
    (D : GroupedRailSections G q m (groupedSectionCount w) (sectionGroupSize w))
    (input : BoundedTwExternalInputs) (cylinder : DrawnCylinderConclusion) (hm : 11 ≤ m)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q) (hqw : q ≤ w) (j : Fin m) :
    IsTwoApex G ∨ Nonempty (RepeatedExtremeTriple D j w) := by
  classical
  obtain ⟨start, t, ρ, len, ht, clean, moving, closed, cases⟩ :=
    D.exists_recurrent_path_or_cycle input hG hfree hq hqw j
  rcases cases with path | ⟨ht3, cyc⟩
  · let J := orderedPath t
    have htq : t ≤ q := by simpa using Fintype.card_le_of_injective ρ ρ.injective
    have hpow : w + 2 ≤ (w + 2) ^ 2 := Nat.le_pow (by decide)
    have hg : 7 ≤ sectionGroupSize w := by unfold sectionGroupSize; omega
    obtain ⟨lo, hi, active, M, hfreq, bounds, hwidth, hgap, marked⟩ :=
      D.repeated_path_mark input.KNTWbdtw_2_3 input.KNTWbdtw_2_4 input.KNTWbdtw_7_3
        hm hg hqw (htq.trans hqw) hG hfree ht start len ρ moving j J
        (fun _ _ => Iff.rfl) (fun r s => (path r s).symm) closed
        (fun i _ _ C hC => D.two_selected_rails hG hfree hq (long_groupedSectionCount hqw) ht ρ moving i C hC)
        (fun i hL hR => D.fine_twist_absent ρ moving railLinearNext
          (by intro r s h he; subst s; exact Nat.succ_ne_self _ h) (clean i hL hR))
        (fun i hL hR => D.fine_tunnel_absent ρ moving railLinearNext
          (by intro r s u a b; exact linearNext_distinct a b) (clean i hL hR))
    rcases M with ⟨tag, i, u, v⟩ | ⟨side, a, b, c⟩
    · exact Or.inl (D.two_apex_of_frequent_pair_mark input.NT2016 hG hfree hqw ht ρ moving j
        (fun r s h => (path r s).mpr (Or.inl h)) start len tag i u v lo hi active hfreq
        bounds hwidth (by intro i j h; exact hgap h) marked)
    · exact Or.inr ⟨⟨start, len, clean, t, ht, ρ, moving, path, closed, side, a, b, c,
        pathBlockCount w, lo, hi, active, hfreq, bounds, hwidth, hgap, marked⟩⟩
  · exact Or.inl (D.two_apex_of_recurrent_cycle input cylinder hm hG hfree hq hqw ht3 ρ moving j cyc closed)

end GroupedRailSections

/-- Exact reduction of the bounded-treewidth theorem at the manuscript
order threshold to its remaining extreme-triple case. -/
theorem boundedTreewidth_of_extreme_triple_with_rails (input : BoundedTwExternalInputs)
    (cylinder : DrawnCylinderConclusion)
    (extreme : ∀ {n q w : ℕ} {G : SimpleGraph (Fin n)}
      (D : GroupedRailSections G q (sectionPayload w) (groupedSectionCount w) (sectionGroupSize w))
      (j : Fin (sectionPayload w)), IsSevenConnected G → ¬ HasK7Minor G → 7 ≤ q → q ≤ w →
      11 ≤ sectionPayload w →
      D.RepeatedExtremeTriple j w → IsTwoApex G) :
    BoundedTreewidthConclusion := by
  intro w _ n G hG hfree hw hn
  obtain ⟨q, hq, hqw, ⟨D⟩⟩ := grouped_rail_sections_of_large_order input G hG hfree hw hn
  have hm : 11 ≤ sectionPayload w := by
    have h₁ := long_groupedSectionCount hqw
    have hg : 0 < sectionGroupSize w := by unfold sectionGroupSize; positivity
    have hge := Nat.le_mul_of_pos_left (groupedSectionCount w) hg
    unfold sectionPayload
    omega
  let j : Fin (sectionPayload w) := ⟨0, by omega⟩
  rcases D.two_apex_or_repeated_extreme_triple input cylinder hm hG hfree hq hqw j with h | h
  · exact h
  · obtain ⟨T⟩ := h
    exact extreme D j hG hfree hq hqw hm T

theorem boundedTreewidth_of_extreme_triple (input : BoundedTwExternalInputs) (cylinder : DrawnCylinderConclusion)
    (extreme : ∀ {n q w : ℕ} {G : SimpleGraph (Fin n)}
      (D : GroupedRailSections G q (sectionPayload w) (groupedSectionCount w) (sectionGroupSize w))
      (j : Fin (sectionPayload w)), IsSevenConnected G → ¬ HasK7Minor G → q ≤ w →
      D.RepeatedExtremeTriple j w → IsTwoApex G) :
    BoundedTreewidthConclusion :=
  boundedTreewidth_of_extreme_triple_with_rails input cylinder
    (fun D j hG hfree _ hqw _ T => extreme D j hG hfree hqw T)

end Paper2
