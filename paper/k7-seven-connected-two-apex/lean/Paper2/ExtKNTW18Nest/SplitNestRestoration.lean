module

public import Paper2.ExtKNTW18Nest.CompatibleStart
public import Paper2.ExtKNTW18Nest.StartingCut
public import Mathlib.Combinatorics.Graph.Simple
import Paper2.ExtKNTW18.RuralLift

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S : Society V E}

/-- The middle-ring split either exposes a configuration or supplies a
depth-79 starting cut from which the outer nest can be restored. -/
theorem split_nest_obstruction_or_leap_or_nested_bounded_depth {s : ℕ} (hs : 25 ≤ s)
    (hc : S.IsKConnected 6) (hsimple : S.G.Simple) (hnr : ¬ S.IsRuralSociety)
    (hn : IsNestedSociety S (2 * s + 1)) :
    (∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧ HasSocietyObstruction T) ∨
    (∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧ ExtLinkages.LeapOfFive T) ∨
    (∃ W O, IsPlanarTruncation S W O ∧ IsNestedSociety W s ∧
      W.HasLinearDecompositionOfDepthLE (2 * (79 + 2 * s))) := by
  rcases split_nest_obstruction_or_leap_or_start hs hc hsimple hnr hn with ho | hl | hstart
  · exact Or.inl ho
  · exact Or.inr (Or.inl hl)
  · obtain ⟨K⟩ := hstart
    obtain ⟨J, R, hJ, hR, hcontain, horder, htight⟩ :=
      exists_tight_presented_nest K.presentation K.nest
    obtain ⟨W, _⟩ := K.initial_cut_with_rings (C := J) (R := R)
    exact Or.inr (Or.inr (compatible_start_kntw_lemma_9_3 K.comp K.presentation K.cuff
      hJ (fun i => (hR i).1) (fun i => (hR i).2) hcontain horder htight W))

/-- Theorem 1.8 for simple graphs with a `(2 * s + 1)`-nest, given
the leap upgrade and the bounded-depth classification of nested societies. -/
theorem kntwlarge_1_8_simple_of_two_s_plus_one
    (hleap : ∀ {V E : Type} {s : ℕ} (S : Society V E),
      S.G.Simple → 25 ≤ s → S.IsKConnected 6 → IsNestedSociety S s →
      ExtLinkages.LeapOfFive S → IsNearlyRural S ∨
        (∃ (C : Graph V E) (U : Society V E), IsTriangle S.G C ∧
          U.G = S.G.deleteEdges E(C) ∧ U.Ω = S.Ω ∧ U.IsRuralSociety) ∨ HasSocietyObstruction S)
    (hbounded : ∀ d : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ {V E : Type} {s : ℕ} (U : Society V E),
      25 ≤ s → U.IsKConnected 6 → IsCosmopolitan U k → IsNestedSociety U s →
      U.HasLinearDecompositionOfDepthLE d → IsNearlyRural U ∨ HasSocietyObstruction U) :
    ∀ s : ℕ, 25 ≤ s → ∃ k : ℕ, 1 ≤ k ∧ ∀ {V E : Type} (S : Society V E),
      S.G.Simple → S.IsKConnected 6 → IsCosmopolitan S k → IsNestedSociety S (2 * s + 1) →
      IsNearlyRural S ∨
        (∃ (C : Graph V E) (U : Society V E), IsTriangle S.G C ∧
          U.G = S.G.deleteEdges E(C) ∧ U.Ω = S.Ω ∧ U.IsRuralSociety) ∨
        ∃ U N, IsPlanarTruncation S U N ∧ IsNestedSociety U s ∧ HasSocietyObstruction U := by
  intro s hs
  obtain ⟨k, hk, classify⟩ := hbounded (2 * (79 + 2 * s))
  refine ⟨k, hk, ?_⟩
  intro V E S hsimple hc hcos hn
  by_cases hr : S.IsRuralSociety
  · obtain ⟨O, htr⟩ := hn.refl_truncation
    exact Or.inl (nearlyRural_of_rural_truncation (by omega) hc hn htr hr)
  rcases split_nest_obstruction_or_leap_or_nested_bounded_depth hs hc hsimple hr hn with
    ho | ⟨T, O, htr, hnT, hl⟩ | ⟨W, O, htr, hnW, hd⟩
  · exact Or.inr (Or.inr ho)
  · have hsimpleT : T.G.Simple := @Graph.Simple.anti V E S.G T.G hsimple htr.1
    exact lift_leap_upgrade_from_truncation hc htr hnT
      (hleap T hsimpleT hs (htr.connected hc) hnT hl)
  · rcases classify W hs (htr.connected hc) (hcos.truncation hk htr) hnW hd with hrW | ho
    · obtain ⟨_, hcomp, hR⟩ := htr.exists_composition_with_same_core
      exact Or.inl (nearlyRural_of_nearlyRural_core (fun j hj => hc j (by omega)) hcomp hR hrW)
    · exact Or.inr (Or.inr ⟨W, O, htr, hnW, ho⟩)

end Paper2.ExtKNTW18Nest
