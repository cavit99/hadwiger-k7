module

public import Paper2.Integration.BoundedTwUnconditional
public import Paper2.Integration.HighTangleInputs
public import Paper2.Integration.SectionThreeAssembly
import Paper2.HighTangle.ReceiverOneDispersed

@[expose] public section

namespace Paper2.Integration

open SimpleGraph Surfaces HighTangle

theorem theorem_5_7_unconditional : BoundedTreewidthConclusion :=
  boundedTreewidth_unconditional

/-- Theorem 4.9 on the placed arrangement used by both Section 3 adapters. -/
theorem theorem_4_9_of_pending (hTW28 : TWLemma28) (hTW31 : TWLemma31)
    (hKNTW18 : KNTWlarge_1_8) (hKNTW11 : KNTWlarge_11_1_11_2) :
    HighTangleConclusion :=
  HighTangle.theorem_4_9 placedArrangementProjection
    (highTangleExternalInputs placedDT2014_28_projection hKNTW18 hKNTW11)
    (sphereOnlyTangle_of_tw hTW28 hTW31) (vortexSurgery_of_tw hTW28 hTW31)

theorem theorem_1_1_of_pending (hTW28 : TWLemma28) (hTW31 : TWLemma31)
    (hKNTW18 : KNTWlarge_1_8) (hKNTW11 : KNTWlarge_11_1_11_2) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G :=
  theorem_1_1_of_highTangle_unconditional (theorem_4_9_of_pending hTW28 hTW31 hKNTW18 hKNTW11)

theorem corollary_1_2_of_pending (hTW28 : TWLemma28) (hTW31 : TWLemma31)
    (hKNTW18 : KNTWlarge_1_8) (hKNTW11 : KNTWlarge_11_1_11_2) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → MinDegree G 8 → n < N₇ :=
  corollary_1_2_of_highTangle_unconditional (theorem_4_9_of_pending hTW28 hTW31 hKNTW18 hKNTW11)

theorem corollary_1_3_of_pending (hTW28 : TWLemma28) (hTW31 : TWLemma31)
    (hKNTW18 : KNTWlarge_1_8) (hKNTW11 : KNTWlarge_11_1_11_2)
    (h4CT : ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → G.Colorable 4) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      ¬ HasK7Minor G → MinorMinimalNonSixColourable G → n < N₇ :=
  corollary_1_3_of_highTangle h4CT (theorem_4_9_of_pending hTW28 hTW31 hKNTW18 hKNTW11)

theorem corollary_1_4_of_pending (hTW28 : TWLemma28) (hTW31 : TWLemma31)
    (hKNTW18 : KNTWlarge_1_8) (hKNTW11 : KNTWlarge_11_1_11_2) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n →
      edgeCount G ≤ 5 * n - 15 ∧
      (edgeCount G = 5 * n - 15 ↔
        ∃ S : Set (Fin n), S.ncard = 2 ∧ IsKConnected 5 (delete G S) ∧
          IsTriangulation (delete G S) ∧ Nonempty (joinTwo (delete G S) ≃g G)) :=
  corollary_1_4_of_highTangle_unconditional (theorem_4_9_of_pending hTW28 hTW31 hKNTW18 hKNTW11)

end Paper2.Integration
