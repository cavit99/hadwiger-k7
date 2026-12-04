module

public import Paper2.ExtLinkages.DoublecrossMatching
public import Paper2.ExtLinkages.FiniteSocieties
import Paper2.ExtLinkages.NestDepth
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section7

/-! The connector placements in an oriented separated doublecross. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM09

private theorem marked_interval_only_middle {V : Type} {Ω : CyclicPerm V}
    {left mid right x : V} {L : List V} (h : Ω.IsClockwiseSeq ([left, mid, right] ++ L))
    (hx : x ∈ [left, mid, right] ++ L) (hi : x ∈ Ω.interval left right) : x = mid := by
  simp only [List.cons_append, List.nil_append, List.mem_cons] at hx
  rcases hx with rfl | rfl | rfl | hx
  · exact (Ω.not_mem_interval_left _ _ hi).elim
  · rfl
  · exact (Ω.not_mem_interval_right _ _ hi).elim
  · have h' : Ω.IsClockwiseSeq ([left, mid] ++ (right :: L)) := h
    have hL : List.Sublist [x] L := List.singleton_sublist.mpr hx
    have hsub : List.Sublist [right, x, left] ((right :: L) ++ [left, mid]) :=
      (List.Sublist.cons_cons right hL).append (.cons_cons left (.cons mid .slnil))
    have hback : x ∈ Ω.interval right left :=
      Ω.mem_interval_of_lt (h'.append_comm.sublist hsub) (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by simp)
    exact (disjoint_left.mp (Ω.disjoint_interval_swap _ _) hi hback).elim

private theorem free_right_attachment {V E : Type} {S : Society V E} {Ω : CyclicPerm V}
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E} {b : V}
    (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hb : b ∈ (V(P 2) ∪ closedSocietyInterval Ω (v 1) (u 3)) \ {v 1, v 2, u 3})
    (hnb : b ∉ V(P 2)) :
    b ∉ (⋃ i, V(P i)) ∧ (b ∈ Ω.interval (v 1) (u 2) ∨ b ∈ Ω.interval (u 2) (u 3)) := by
  have hi : b ∈ Ω.interval (v 1) (u 3) := by
    rcases hb.1 with h | ((h | h) | h)
    · exact (hnb h).elim
    · exact (hb.2 (Or.inl h)).elim
    · exact (hb.2 (Or.inr (Or.inr h))).elim
    · exact h
  have hbar : b ∈ S.Ω.bar := by
    have hm := Ω.interval_subset_bar _ _ hi
    rcases hΩ with rfl | rfl <;> exact hm
  have hmid : u 2 ∈ Ω.interval (v 1) (u 3) :=
    Ω.mem_interval_of_lt hcw (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp)
  refine ⟨?_, ?_⟩
  · intro hm
    obtain ⟨i, hbi⟩ := mem_iUnion.mp hm
    let L := [v 1, u 2, u 3] ++ [v 2, v 3, u 0, u 1, v 0]
    have hL : Ω.IsClockwiseSeq L :=
      (show Ω.IsClockwiseSeq ([u 0, u 1, v 0] ++ [v 1, u 2, u 3, v 2, v 3]) from hcw).append_comm
    have hmem (j : Fin 4) : u j ∈ L ∧ v j ∈ L := by
      fin_cases j <;> simp [L]
    have hbL : b ∈ L := by
      rcases (hP i).2 ⟨hbi, hbar⟩ with h | h
      · exact h.symm ▸ (hmem i).1
      · exact h.symm ▸ (hmem i).2
    have he : b = u 2 := marked_interval_only_middle hL hbL hi
    exact hnb (he.symm ▸ (hP 2).1.1.left_mem)
  · rw [Ω.interval_eq_union_of_mem hmid] at hi
    rcases hi with (hi | hi) | hi
    · exact Or.inl hi
    · exact (hnb ((mem_singleton_iff.mp hi).symm ▸ (hP 2).1.1.left_mem)).elim
    · exact Or.inr hi

/-- The disjoint-connector and inner-gap theorems, together with the
two joined-bump cases, cover every oriented separated doublecross. -/
theorem separated_doublecross_minor_of_nested_society_of_joined_cases
    (joined :
      ∃ L : ℕ, ∀ {V E : Type} (S : Society V E), IsNestedSociety S L →
        HasJoinedBumpSeparatedDoublecross S → IsMinor (clique 6) S.G.toSimpleGraph)
    (outer :
      ∃ L : ℕ, ∀ {V E : Type} (S : Society V E), IsNestedSociety S L →
        HasMixedOuterGapSeparatedDoublecross S → IsMinor (clique 6) S.G.toSimpleGraph) :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E), IsNestedSociety S L →
      HasSeparatedDoublecrossOriented S → IsMinor (clique 6) S.G.toSimpleGraph := by
  obtain ⟨j, hj⟩ := joined
  obtain ⟨o, ho⟩ := outer
  obtain ⟨d, hd, hdisjoint⟩ := separated_doublecross_disjoint_connector_minor_of_nested_society
  obtain ⟨k, _, hinner⟩ := separated_doublecross_inner_gap_minor_of_nested_society
  refine ⟨max j o + d + k, by omega, ?_⟩
  intro V E S hn h
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hPd, hQ, ha, hb, hQi⟩ := h
  let σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]
  have hσ : Function.Injective σ := by
    have htest : ∀ i j : Fin 4, σ i = σ j → i = j := by
      dsimp only [σ]
      decide
    exact fun {i j} => htest i j
  have hswap (i : Fin 4) : σ (σ i) = i := by
    fin_cases i <;> rfl
  have hrot : Ω.IsClockwiseSeq
      [(u ∘ σ) 0, (u ∘ σ) 1, (v ∘ σ) 0, (v ∘ σ) 1,
        (u ∘ σ) 2, (u ∘ σ) 3, (v ∘ σ) 2, (v ∘ σ) 3] :=
    (show Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1] ++ [u 2, u 3, v 2, v 3]) from hcw).append_comm
  have hU : (⋃ i, V((P ∘ σ) i)) = (⋃ i, V(P i)) := by
    ext x
    simp only [mem_iUnion, Function.comp_apply]
    exact ⟨fun ⟨i, hi⟩ => ⟨σ i, hi⟩, fun ⟨i, hi⟩ => ⟨σ i, (hswap i).symm ▸ hi⟩⟩
  have hQi' : Disjoint (V(Q) \ {b, a}) (⋃ i, V((P ∘ σ) i)) := by
    rw [hU, pair_comm b a]
    exact hQi
  have harot : a ∈ (V((P ∘ σ) 2) ∪ closedSocietyInterval Ω ((v ∘ σ) 1) ((u ∘ σ) 3)) \
      {(v ∘ σ) 1, (v ∘ σ) 2, (u ∘ σ) 3} := by
    refine ⟨ha.1, ?_⟩
    rintro (h | h | h)
    · exact ha.2 (Or.inr (Or.inr h))
    · exact ha.2 (Or.inr (Or.inl h))
    · exact ha.2 (Or.inl h)
  by_cases hA : a ∈ V(P 0) <;> by_cases hB : b ∈ V(P 2)
  · exact hj S (hn.of_le (by omega)) ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hPd, hQ, hA, hB, hQi⟩
  · obtain ⟨_, hbg | hbg⟩ := free_right_attachment hΩ hcw hP hb hB
    · exact ho S (hn.of_le (by omega)) ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hPd, hQ, hA, hbg, hQi⟩
    · exact hinner S (hn.of_le (by omega)) hΩ hcw hP hPd hQ hQi (Or.inl ⟨hA, hbg⟩)
  · obtain ⟨_, hag | hag⟩ := free_right_attachment hΩ hrot (fun i => hP (σ i)) harot hA
    · exact ho S (hn.of_le (by omega)) ⟨Ω, u ∘ σ, v ∘ σ, P ∘ σ, Q, b, a, hΩ, hrot,
        fun i => hP (σ i), fun _ _ h => hPd (hσ.ne h), hQ.symm, hB, hag, hQi'⟩
    · exact hinner S (hn.of_le (by omega)) hΩ hcw hP hPd hQ hQi (Or.inr ⟨hB, hag⟩)
  · obtain ⟨hao, _⟩ := free_right_attachment hΩ hrot (fun i => hP (σ i)) harot hA
    obtain ⟨hbo, _⟩ := free_right_attachment hΩ hcw hP hb hB
    have hao' : a ∉ (⋃ i, V(P i)) := fun h => hao (hU.symm ▸ h)
    have hq : Disjoint V(Q) (⋃ i, V(P i)) := by
      refine disjoint_left.mpr fun x hx hpx => ?_
      by_cases he : x ∈ ({a, b} : Set V)
      · rcases he with rfl | rfl
        · exact hao' hpx
        · exact hbo hpx
      · exact disjoint_left.mp hQi ⟨hx, he⟩ hpx
    exact hdisjoint S (hn.of_le (by omega)) ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hPd, hQ, ha, hb, hq⟩

end Paper2.ExtLinkages
