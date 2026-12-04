module

public import Paper2.ExtKNTW18.Reduction
import Paper2.ExtKNTW18.BoundaryLoops
import Paper2.ExtKNTW18.Depth
import Paper2.ExtKNTW18.RuralLift
import GraphMinor.GM09.Basic

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM09

variable {V E : Type} {S U : Society V E}

/-- With the boundary permutation fixed, an obstruction in a subgraph
is an obstruction in the whole society. -/
theorem obstruction_of_subgraph_same_boundary (hG : U.G ≤ S.G) (hΩ : U.Ω = S.Ω)
    (ho : HasSocietyObstruction U) : HasSocietyObstruction S := by
  rcases U with ⟨G, Ω, hfV, hfE, hbar⟩
  rcases S with ⟨G', Ω', hfV', hfE', hbar'⟩
  change Ω = Ω' at hΩ
  subst Ω'
  let U : Society V E := ⟨G, Ω, hfV, hfE, hbar⟩
  let S : Society V E := ⟨G', Ω, hfV', hfE', hbar'⟩
  have bump {P : Graph V E} {a b : V} (h : IsBump U P a b) : IsBump S P a b :=
    ⟨⟨h.1.1.mono hG, h.1.2⟩, h.2⟩
  change HasSocietyObstruction U at ho
  change HasSocietyObstruction S
  rcases ho with ht | ht | hg | hd
  · left
    obtain ⟨u, v, P, L, Z, a, b, Q, horder, hP₀, hP₁, hneck, hd₀, hd₁, hd₂, hne,
      hb, hb₀, hb₁, hbody⟩ := ht
    refine ⟨u, v, P, L, Z, a, b, Q, horder, bump hP₀, bump hP₁, ?_, hd₀, hd₁, hd₂, hne, hb,
      hb₀, hb₁, fun i => ⟨(hbody i).1, (hbody i).2.1.mono hG, (hbody i).2.2⟩⟩
    rcases hneck with ⟨hL, hZ⟩ | ⟨x, y, C, D, hx, hy, hC, hD, hd, hL, hZ⟩
    · exact Or.inl ⟨bump hL, hZ⟩
    · right
      have hC' := hC.1.1.le
      have hD' := hD.1.1.le
      have he : subgraphUnion U.G C D = subgraphUnion S.G C D := by
        apply (Compatible.of_le_le ((subgraphUnion_le hC' hD').trans hG)
          (subgraphUnion_le (hC'.trans hG) (hD'.trans hG))).ext
        · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion]
        · rw [edgeSet_subgraphUnion hC' hD', edgeSet_subgraphUnion (hC'.trans hG) (hD'.trans hG)]
      exact ⟨x, y, C, D, hx, hy, bump hC, bump hD, hd, hL.trans he, hZ⟩
  · obtain ⟨u, v, P, horder, hP, hdis⟩ := ht
    exact Or.inr (Or.inl ⟨u, v, P, horder, fun i => bump (hP i), hdis⟩)
  · obtain ⟨u, v, P, horder, hP, hdis⟩ := hg
    exact Or.inr (Or.inr (Or.inl ⟨u, v, P, horder, fun i => bump (hP i), hdis⟩))
  · obtain ⟨Ω, u, v, P, Q, a, b, hΩ, horder, hP, hdis, hQ, ha, hb, hbody⟩ := hd
    exact Or.inr (Or.inr (Or.inr ⟨Ω, u, v, P, Q, a, b, hΩ, horder, fun i => bump (hP i),
      hdis, hQ.mono hG, ha, hb, hbody⟩))

/-- It suffices to prove the bounded-depth classification for societies
without boundary loops. Removing the loops is a planar truncation
and preserves the boundary used by all four obstruction predicates. -/
theorem bounded_depth_classification_of_boundary_loopless
    (classify : ∀ d : ℕ, ∃ k : ℕ, 1 ≤ k ∧ ∀ {V E : Type} (U : Society V E),
      U.IsKConnected 6 → IsCosmopolitan U k → U.HasLinearDecompositionOfDepthLE d →
      (∀ v ∈ U.Ω.bar, ¬ U.G.Adj v v) →
      IsNearlyRural U ∨ HasSocietyObstruction U) :
    UnnestedBoundedDepthCosmopolitanClassification := by
  intro d
  obtain ⟨k, hk, hclass⟩ := classify (2 * d)
  refine ⟨k, hk, ?_⟩
  intro V E S hc hcos hd
  obtain ⟨U, N, htr, _, hΩ, hloop⟩ := exists_boundary_loopless_truncation S
  have hcU := htr.connected hc
  have hcosU := hcos.truncation hk htr
  have hne : U.Ω.bar.Nonempty := by
    by_contra! hempty
    have hdeg := hcosU.boundary_degree_count
    simp only [hempty, mem_empty_iff_false, false_and, Set.ofPred_false, ncard_empty] at hdeg
    omega
  have ho : S.Ω.IsRestriction U.Ω.bar U.Ω := by
    rw [hΩ]
    refine ⟨(inter_self _).symm, fun v hv => ⟨1, le_rfl, rfl, S.Ω.toFun_mem hv, ?_⟩⟩
    intro j hj hj'
    omega
  have hdU := depth_of_subgraph_with_restricted_boundary hd htr.1 ho (Or.inl hne)
  rcases hclass U hcU hcosU hdU hloop with hr | hb
  · obtain ⟨N', hcomp, hnr⟩ := htr.exists_composition_with_same_core
    exact Or.inl (nearlyRural_of_nearlyRural_core (fun j hj => hc j (by omega)) hcomp hnr hr)
  · exact Or.inr (obstruction_of_subgraph_same_boundary htr.1 hΩ hb)

end Paper2.ExtKNTW18
