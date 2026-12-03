module

public import Paper2.ExtKNTW18Leaps.CleanCuff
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

end Paper2.ExtKNTW18Leaps
