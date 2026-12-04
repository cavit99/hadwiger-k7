module

public import Paper2.Integration.BoundedTwUnconditional
public import Paper2.Integration.HighTangleInputs
public import Paper2.Integration.KNTW18Bridge
public import Paper2.Integration.SectionThreeAssembly
import Paper2.HighTangle.ReceiverOneDispersed

@[expose] public section

namespace Paper2.Integration

open SimpleGraph Surfaces HighTangle

theorem theorem_5_7_unconditional : BoundedTreewidthConclusion :=
  boundedTreewidth_unconditional

/-- Theorem 4.9 on the placed arrangement used by both Section 3 adapters. -/
theorem theorem_4_9_of_kntw18 (hKNTW18 : KNTWlarge_1_8) : HighTangleConclusion :=
  HighTangle.theorem_4_9 placedArrangementProjection
    (highTangleExternalInputs placedDT2014_28_projection hKNTW18)
    sphereOnlyTangle_unconditional vortexSurgery_unconditional

theorem theorem_1_1_of_kntw18 (hKNTW18 : KNTWlarge_1_8) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G :=
  theorem_1_1_of_highTangle_unconditional (theorem_4_9_of_kntw18 hKNTW18)

theorem corollary_1_2_of_kntw18 (hKNTW18 : KNTWlarge_1_8) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → MinDegree G 8 → n < N₇ :=
  corollary_1_2_of_highTangle_unconditional (theorem_4_9_of_kntw18 hKNTW18)

theorem corollary_1_3_of_kntw18 (hKNTW18 : KNTWlarge_1_8)
    (h4CT : ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → G.Colorable 4) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      ¬ HasK7Minor G → MinorMinimalNonSixColourable G → n < N₇ :=
  corollary_1_3_of_highTangle h4CT (theorem_4_9_of_kntw18 hKNTW18)

theorem corollary_1_4_of_kntw18 (hKNTW18 : KNTWlarge_1_8) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n →
      edgeCount G ≤ 5 * n - 15 ∧
      (edgeCount G = 5 * n - 15 ↔
        ∃ S : Set (Fin n), S.ncard = 2 ∧ IsKConnected 5 (delete G S) ∧
          IsTriangulation (delete G S) ∧ Nonempty (joinTwo (delete G S) ≃g G)) :=
  corollary_1_4_of_highTangle_unconditional (theorem_4_9_of_kntw18 hKNTW18)

theorem theorem_1_1 :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G :=
  theorem_1_1_of_kntw18 kntwlarge_1_8_unconditional

theorem corollary_1_2 :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → MinDegree G 8 → n < N₇ :=
  corollary_1_2_of_kntw18 kntwlarge_1_8_unconditional

theorem corollary_1_2_strong :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n →
      ¬ IsKApex 1 G ∧ ∃ a b : Fin n, a ≠ b ∧ IsPlanar (delete G {a, b}) ∧
        12 ≤ ({v | v ≠ a ∧ v ≠ b ∧ degree G v = 7 ∧ G.Adj v a ∧ G.Adj v b} : Set (Fin n)).ncard := by
  obtain ⟨N₇, main⟩ := theorem_1_1
  exact ⟨N₇, fun G hc hf hn =>
    ⟨not_one_apex_of_sevenConnected ExtBridges.euler hc,
      twelve_deg_seven_of_twoApex ExtBridges.euler hc (main G hc hf hn)⟩⟩

theorem corollary_1_3
    (h4CT : ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → G.Colorable 4) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      ¬ HasK7Minor G → MinorMinimalNonSixColourable G → n < N₇ :=
  corollary_1_3_of_kntw18 kntwlarge_1_8_unconditional h4CT

theorem corollary_1_4 :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n →
      edgeCount G ≤ 5 * n - 15 ∧
      (edgeCount G = 5 * n - 15 ↔
        ∃ S : Set (Fin n), S.ncard = 2 ∧ IsKConnected 5 (delete G S) ∧
          IsTriangulation (delete G S) ∧ Nonempty (joinTwo (delete G S) ≃g G)) :=
  corollary_1_4_of_kntw18 kntwlarge_1_8_unconditional

end Paper2.Integration
