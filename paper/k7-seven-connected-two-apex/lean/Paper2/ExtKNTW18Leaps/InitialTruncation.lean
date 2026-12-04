module

public import Paper2.ExtKNTW18Leaps.CleanCuff
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtLinkages.NestedSocieties
import GraphMinor.GM09.Section8

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- A rural society can have the null graph as its depth-zero
truncation. Such an input need not contain the core of a separately
chosen nested presentation. -/
theorem exists_null_truncation_of_rural (hr : S.IsRuralSociety) :
    ∃ U N, IsPlanarTruncation S U N ∧ U.G = ⊥ ∧ U.HasLinearDecompositionOfDepthLE 0 := by
  obtain ⟨Ω, hΩ, hbar, hr⟩ := hr
  let U : Society V E := ⟨⊥, Ω, finite_empty, finite_empty, by rw [hbar]; exact empty_subset _⟩
  let N : Neighborhood V E := ⟨S.G, S.Ω, Ω, S.finite_V, S.finite_E, S.bar_subset, hΩ⟩
  have hcomp : S.IsComposition U N := by
    refine ⟨⟨⟨bot_le, le_rfl, ?_, ?_, ?_⟩, S.bar_subset⟩, rfl, rfl, ?_⟩
    · change (∅ : Set V) ∪ V(S.G) = V(S.G)
      exact empty_union _
    · change (∅ : Set E) ∪ E(S.G) = E(S.G)
      exact empty_union _
    · exact empty_disjoint _
    · change Ω.bar = (∅ : Set V) ∩ V(S.G)
      rw [hbar, empty_inter]
  refine ⟨U, N, isPlanarTruncation_of_composition hcomp hr, rfl, ?_⟩
  apply U.theorem_8_1_proof (Or.inr rfl)
  intro P hP
  obtain ⟨A, _, _, hf, hpath⟩ := hP
  have he : P = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun Q hQ => by
    obtain ⟨x, hx, _, _, _⟩ := hpath Q hQ
    exact (hbar ▸ hf.1 hx : x ∈ (∅ : Set V)).elim
  simp [he]

/-- A connected society with empty boundary is null. This applies to
the core of a planar truncation by inherited society connectivity. -/
theorem graph_eq_bot_of_connected_empty_boundary {k : ℕ} (hk : 0 < k)
    (hc : U.IsKConnected k) (he : U.Ω.bar = ∅) : U.G = ⊥ := by
  apply vertexSet_eq_empty_iff.mp
  by_contra hn
  have hs : GraphMinor.GM06.IsGraphSeparation U.G U.G ⊥ :=
    ⟨le_rfl, bot_le, union_empty _, union_empty _, disjoint_empty _⟩
  exact hc 0 hk U.G ⊥ ⟨⟨hs, he ▸ empty_subset _⟩, by simp, fun h => hn h.symm⟩

/-- In the connected case, an empty truncation boundary reduces the
entire host to a rural society. -/
theorem rural_of_empty_truncation_boundary {k : ℕ} (hk : 0 < k)
    (hc : S.IsKConnected k) (ht : IsPlanarTruncation S U N) (he : U.Ω.bar = ∅) :
    S.IsRuralSociety := by
  have hU := graph_eq_bot_of_connected_empty_boundary hk (ht.connected hc) he
  obtain ⟨h₁, h₂, hUnion, hΩ, hΩ₀, _, hR⟩ := ht
  have hG : N.G = S.G := by
    refine (Compatible.of_le_le h₂ le_rfl).ext ?_ ?_
    · have hh := congrArg Graph.vertexSet hUnion
      rwa [vertexSet_subgraphUnion, hU, vertexSet_bot, empty_union] at hh
    · have hh := congrArg Graph.edgeSet hUnion
      rwa [edgeSet_subgraphUnion h₁ h₂, hU, edgeSet_bot, empty_union] at hh
  obtain ⟨G, Ω, Ω₀, hV, hE, hΩV, hΩ₀V⟩ := N
  dsimp at hG hΩ hΩ₀
  subst G
  subst Ω
  exact ⟨Ω₀, hΩ₀V, congrArg CyclicPerm.bar hΩ₀ |>.trans he, hR⟩

/-- For the depth-reduction branch of Theorem 1.8, a rural truncation
already gives the nearly rural outcome in the original society. -/
theorem nearlyRural_of_rural_truncation {s : ℕ} (hs : 0 < s)
    (hc : S.IsKConnected 6) (hn : IsNestedSociety S s)
    (ht : IsPlanarTruncation S U N) (hrural : U.IsRuralSociety) :
    IsNearlyRural S := by
  obtain ⟨N', hcomp, hr⟩ := ht.exists_composition_with_same_core
  have hrS := Paper2.ExtLinkages.rural_of_rural_core (fun j hj => hc j (by omega)) hcomp hr hrural
  obtain ⟨_, O, htr, _, C, _, hC⟩ := hn
  let i : Fin s := ⟨0, hs⟩
  obtain ⟨e, he⟩ := (hC.1 i).edgeSet_nonempty
  obtain ⟨v, _, hlink⟩ := (C i).exists_isLink_of_mem_edgeSet he
  have hv : v ∈ V(S.G) := ((hC.1 i).1.trans htr.2.1).vertexSet_mono hlink.left_mem
  apply (nearlyRural_iff_has_cross_transversal (fun j hj => hc j (by omega))).mpr
  obtain ⟨_, _, _, hdraw⟩ := hrS
  exact ⟨v, hv, fun _ _ hcross => (not_omegaPathsCross_of_isRural hdraw hcross).elim⟩

/-- The positive cosmopolitan bound in Theorem 1.8 excludes rural
input truncations, including those with empty boundary. -/
theorem not_rural_truncation_of_cosmopolitan {k : ℕ} (hk : 1 ≤ k)
    (hc : S.IsKConnected 4) (hcos : IsCosmopolitan S k)
    (ht : IsPlanarTruncation S U N) : ¬ U.IsRuralSociety := by
  intro hrural
  obtain ⟨N', hcomp, hr⟩ := ht.exists_composition_with_same_core
  obtain ⟨W, O, htr, hW, _⟩ :=
    exists_null_truncation_of_rural (Paper2.ExtLinkages.rural_of_rural_core hc hcomp hr hrural)
  have hbar : W.Ω.bar = ∅ := eq_empty_of_subset_empty (by
    simpa only [hW, vertexSet_bot] using W.bar_subset)
  have hn := hcos W O htr
  simp [hbar] at hn
  omega

/-- The assembly of Theorem 1.8 only needs nest restoration for a
non-rural depth-79 truncation. Positive cosmopolitanity supplies that
restriction before the restoration step. -/
theorem kntwlarge_1_8_deep_of_nonrural_truncation
    (hleap : LeapUpgradeAtDepth25) (hbounded : BoundedDepthCosmopolitanClassification)
    (restore : ∀ {V E : Type} {s : ℕ} {S U : Society V E} {N : Neighborhood V E},
      25 ≤ s → S.IsKConnected 6 → IsNestedSociety S s →
      IsPlanarTruncation S U N → U.HasLinearDecompositionOfDepthLE 79 → ¬ U.IsRuralSociety →
      ∃ W O, IsPlanarTruncation S W O ∧ IsNestedSociety W s ∧
        W.HasLinearDecompositionOfDepthLE (2 * (79 + 2 * s))) :
    KNTWlarge_1_8_deep := by
  refine ⟨25, fun s hs => ?_⟩
  obtain ⟨k, hk, classify⟩ := hbounded (2 * (79 + 2 * s))
  refine ⟨k, hk, ?_⟩
  intro V E S hc hcos hn
  rcases nested_obstruction_or_leap_or_bounded_depth hs hn hc with hob | hl | hdepth
  · exact Or.inr (Or.inr hob)
  · rcases hleap S hs hc hn hl with hr | htriangle | ho
    · exact Or.inl hr
    · exact Or.inr (Or.inl htriangle)
    · obtain ⟨N, hN⟩ := hn.refl_truncation
      exact Or.inr (Or.inr ⟨S, N, hN, hn, ho⟩)
  · obtain ⟨U, N, htr, hd⟩ := hdepth
    have hnr := not_rural_truncation_of_cosmopolitan hk (fun j hj => hc j (by omega)) hcos htr
    obtain ⟨W, O, hWO, hWn, hWd⟩ := restore hs hc hn htr hd hnr
    rcases classify W hs (hWO.connected hc) (hcos.truncation hk hWO) hWn hWd with hr | ho
    · obtain ⟨O', hcomp, hr'⟩ := hWO.exists_composition_with_same_core
      exact Or.inl (nearlyRural_of_nearlyRural_core (fun j hj => hc j (by omega)) hcomp hr' hr)
    · exact Or.inr (Or.inr ⟨W, O, hWO, hWn, ho⟩)

end Paper2.ExtKNTW18Leaps
