module

public import Paper2.SectionFive
public import Paper2.Extremal
public import Paper2.ExtBridges
public import Paper2.ExtLinkages
public import Paper2.ExtMader
public import Paper2.ExtNT2016

@[expose] public section

namespace Paper2

open SimpleGraph

theorem boundedTwExternalInputs : BoundedTwExternalInputs where
  Euler := ExtBridges.euler
  EulerBipartite := ExtLinkages.eulerBipartite
  Wagner1937 := ExtBridges.wagner1937
  KNTWbdtw := ExtBridges.kntwbdtw_3_4
  KNTWbdtw_2_1 := ExtBridges.kntwbdtw_2_1
  KNTWbdtw_2_3 := ExtBridges.kntwbdtw_2_3
  KNTWbdtw_2_4 := ExtBridges.kntwbdtw_2_4_cyclic
  KNTWbdtw_2_5 := ExtBridges.kntwbdtw_2_5
  KNTWbdtw_4_1 := ExtLinkages.kntwbdtw_4_1
  KNTWbdtw_7_3 := ExtBridges.kntwbdtw_7_3
  KNTWbdtw_8_1 := ExtLinkages.kntwbdtw_8_1
  NT2016 := ExtNT2016.nt2016_10_2

theorem externalInputs_of_4CT
    (h4CT : ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → G.Colorable 4) :
    ExternalInputs where
  toBoundedTwExternalInputs := boundedTwExternalInputs
  RSST1997 := h4CT
  Mader1968b := Paper2.Mader1968b
  Mader1968a := ExtBridges.mader1968a

/-- Theorem 5.7 at the explicit threshold `N₀`. -/
theorem boundedTreewidth_unconditional : BoundedTreewidthConclusion :=
  theorem_5_7_of_boundedTwInputs boundedTwExternalInputs

theorem theorem_1_1_of_highTangle_unconditional (highTangle : HighTangleConclusion) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G :=
  theorem_1_1 ⟨highTangle, boundedTreewidth_unconditional⟩

theorem corollary_1_2_of_highTangle_unconditional (highTangle : HighTangleConclusion) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → MinDegree G 8 → n < N₇ := by
  obtain ⟨N₇, main⟩ := theorem_1_1_of_highTangle_unconditional highTangle
  exact ⟨N₇, fun G hc hf hd => Nat.lt_of_not_ge fun hn =>
    order_bound_minDegree_of_euler ExtBridges.euler hc hd (main G hc hf hn)⟩

theorem corollary_1_3_of_highTangle
    (h4CT : ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → G.Colorable 4)
    (highTangle : HighTangleConclusion) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      ¬ HasK7Minor G → MinorMinimalNonSixColourable G → n < N₇ := by
  obtain ⟨N₇, main⟩ := theorem_1_1_of_highTangle_unconditional highTangle
  exact ⟨N₇, corollary_1_3 (externalInputs_of_4CT h4CT) main⟩

theorem corollary_1_4_of_highTangle_unconditional (highTangle : HighTangleConclusion) :
    ∃ N₇ : ℕ, ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n →
      edgeCount G ≤ 5 * n - 15 ∧
      (edgeCount G = 5 * n - 15 ↔
        ∃ S : Set (Fin n), S.ncard = 2 ∧ IsKConnected 5 (delete G S) ∧
          IsTriangulation (delete G S) ∧ Nonempty (joinTwo (delete G S) ≃g G)) := by
  obtain ⟨N₇, main⟩ := theorem_1_1_of_highTangle_unconditional highTangle
  exact ⟨N₇, fun G hc hf hn => twoApex_edge_bound_of_euler ExtBridges.euler hc (main G hc hf hn)⟩

end Paper2
