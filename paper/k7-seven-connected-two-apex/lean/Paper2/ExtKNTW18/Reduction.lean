module

public import Paper2.ExtKNTW18.Configurations
public import Paper2.ExtKNTW18.Cosmopolitan
import Paper2.ExtKNTW18.RuralLift

/-! The assembly of Theorem 1.8 isolates the three inputs in their
precise scope. The depth used in the cosmopolitan bound is the depth after
restoring the nest. -/

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM09

/-- The exact leap upgrade needed in the deep-nest application. -/
def LeapUpgradeAtDepth25 : Prop :=
  ∀ {V E : Type} {s : ℕ} (S : Society V E), 25 ≤ s → S.IsKConnected 6 →
    IsNestedSociety S s → ExtLinkages.LeapOfFive S →
    IsNearlyRural S ∨
      (∃ (C : Graph V E) (U : Society V E), IsTriangle S.G C ∧
        U.G = S.G.deleteEdges E(C) ∧ U.Ω = S.Ω ∧ U.IsRuralSociety) ∨
      HasSocietyObstruction S

/-- The depth-79 instance of the nest restoration in KNTW Lemma 9.3. -/
def RestoreNestAtDepth79 : Prop :=
  ∀ {V E : Type} {s : ℕ} {S U : Society V E} {N : Neighborhood V E},
    25 ≤ s → S.IsKConnected 6 → IsNestedSociety S s →
    IsPlanarTruncation S U N → U.HasLinearDecompositionOfDepthLE 79 →
    ∃ W O, IsPlanarTruncation S W O ∧ IsNestedSociety W s ∧
      W.HasLinearDecompositionOfDepthLE (2 * (79 + 2 * s))

/-- The unrestricted bounded-depth statement, recorded for the counterexample
in `BoundaryFanExample`. -/
def UnnestedBoundedDepthCosmopolitanClassification : Prop :=
  ∀ d : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ {V E : Type} (U : Society V E),
    U.IsKConnected 6 → IsCosmopolitan U k → U.HasLinearDecompositionOfDepthLE d →
    IsNearlyRural U ∨ HasSocietyObstruction U

/-- The bounded-depth classification needed after restoring the nest.
See `not_bounded_depth_classification` for the depth-four counterexample
when the nesting hypothesis is omitted. -/
def BoundedDepthCosmopolitanClassification : Prop :=
  ∀ d : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ {V E : Type} {s : ℕ} (U : Society V E),
    25 ≤ s → U.IsKConnected 6 → IsCosmopolitan U k → IsNestedSociety U s →
    U.HasLinearDecompositionOfDepthLE d → IsNearlyRural U ∨ HasSocietyObstruction U

/-- Assembly with threshold 25 from the leap upgrade, nest restoration and
bounded-depth classification. Both connectivity and cosmopolitanity pass
to the restored truncation, and the nearly rural outcome lifts back. -/
theorem kntwlarge_1_8_deep_of_components (hleap : LeapUpgradeAtDepth25)
    (hrestore : RestoreNestAtDepth79) (hbounded : BoundedDepthCosmopolitanClassification) :
    KNTWlarge_1_8_deep := by
  refine ⟨25, fun s hs => ?_⟩
  obtain ⟨k, hk, classify⟩ := hbounded (2 * (79 + 2 * s))
  refine ⟨k, hk, ?_⟩
  intro V E S hc hcos hn
  rcases nested_obstruction_or_leap_or_bounded_depth hs hn hc with hob | hl | ht
  · exact Or.inr (Or.inr hob)
  · rcases hleap S hs hc hn hl with hr | ht | ho
    · exact Or.inl hr
    · exact Or.inr (Or.inl ht)
    · obtain ⟨N, hN⟩ := hn.refl_truncation
      exact Or.inr (Or.inr ⟨S, N, hN, hn, ho⟩)
  · obtain ⟨U, N, htr, hd⟩ := ht
    obtain ⟨W, O, hWO, hWn, hWd⟩ := hrestore hs hc hn htr hd
    rcases classify W hs (hWO.connected hc) (hcos.truncation hk hWO) hWn hWd with hr | ho
    · obtain ⟨O', hcomp, hr'⟩ := hWO.exists_composition_with_same_core
      exact Or.inl (nearlyRural_of_nearlyRural_core (fun j hj => hc j (by omega)) hcomp hr' hr)
    · exact Or.inr (Or.inr ⟨W, O, hWO, hWn, ho⟩)

end Paper2.ExtKNTW18
