module

public import Paper2.ExtLinkages.FiniteSocieties
import GraphMinor.GM09.Section7

/-! Turtle forks with a free far end reduce to joined or mixed
outer-gap separated doublecrosses. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor.GM09

/-- A far end in the gap immediately preceding the neck supplies a
bump crossing the neck. The other arm joins this bump to the first
crossed pair, either at the first leg or in the preceding gap. -/
theorem buffered_fork_doublecross_cases {V E : Type} {S : Society V E}
    {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {L₀ L₁ K A B C : Graph V E} {u₀ u₁ v₀ v₁ n₀ n₁ a c x w : V}
    (horder : Ω.IsClockwiseSeq [u₀, u₁, v₀, v₁, c, n₀, a, n₁])
    (hL₀ : IsBump S L₀ u₀ v₀) (hL₁ : IsBump S L₁ u₁ v₁) (hK : IsBump S K n₀ n₁)
    (hA : IsGraphPathWithEnds S.G A w a) (hC : IsGraphPathWithEnds S.G C w c)
    (hB : IsGraphPathWithEnds S.G B x w) (hAC : V(A) ∩ V(C) = {w})
    (hApure : V(A) ∩ S.Ω.bar ⊆ {a}) (hCpure : V(C) ∩ S.Ω.bar ⊆ {w, c})
    (hx : x ∈ V(L₀) ∨ x ∈ Ω.interval n₁ u₀)
    (h₀₁ : Disjoint V(L₀) V(L₁)) (h₀K : Disjoint V(L₀) V(K)) (h₁K : Disjoint V(L₁) V(K))
    (h₀Q : Disjoint V(L₀) (V(A) ∪ V(C))) (h₁Q : Disjoint V(L₁) (V(A) ∪ V(C)))
    (hKQ : Disjoint V(K) (V(A) ∪ V(C)))
    (hBi : Disjoint (V(B) \ {x, w}) (V(L₀) ∪ V(L₁) ∪ V(K) ∪ (V(A) ∪ V(C)))) :
    HasJoinedBumpSeparatedDoublecross S ∨ HasMixedOuterGapSeparatedDoublecross S := by
  let F := subgraphUnion S.G C A
  have hF : IsGraphPathWithEnds S.G F c a :=
    hC.symm.subgraphUnion hA (inter_comm _ _ ▸ hAC)
  have hFV : V(F) = V(A) ∪ V(C) := union_comm _ _
  have hFbar : V(F) ∩ S.Ω.bar ⊆ {c, a} := by
    rintro z ⟨hzC | hzA, hzbar⟩
    · rcases hCpure ⟨hzC, hzbar⟩ with rfl | rfl
      · exact Or.inr (hApure ⟨hA.left_mem, hzbar⟩)
      · exact Or.inl rfl
    · exact Or.inr (hApure ⟨hzA, hzbar⟩)
  have hca : c ≠ a := by
    have hc := horder.1.sublist (show List.Sublist [c, a] [u₀, u₁, v₀, v₁, c, n₀, a, n₁] by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    simpa using hc
  have hb : Ω.bar = S.Ω.bar := by
    rcases hΩ with rfl | rfl <;> rfl
  have hF' : IsBump S F c a :=
    ⟨⟨hF, hca, hb ▸ horder.2.1 _ (by simp), hb ▸ horder.2.1 _ (by simp)⟩, hFbar⟩
  have h₀F : Disjoint V(L₀) V(F) := hFV.symm ▸ h₀Q
  have h₁F : Disjoint V(L₁) V(F) := hFV.symm ▸ h₁Q
  have hKF : Disjoint V(K) V(F) := hFV.symm ▸ hKQ
  let P : Fin 4 → Graph V E := ![L₀, L₁, F, K]
  let u : Fin 4 → V := ![u₀, u₁, c, n₀]
  let v : Fin 4 → V := ![v₀, v₁, a, n₁]
  have hP (i : Fin 4) : IsBump S (P i) (u i) (v i) := by
    fin_cases i <;> first | exact hL₀ | exact hL₁ | exact hF' | exact hK
  have hPd : Pairwise fun i j => Disjoint V(P i) V(P j) := by
    intro i j hn
    fin_cases i <;> fin_cases j <;>
      first | exact (hn rfl).elim | exact h₀₁ | exact h₀₁.symm | exact h₀K | exact h₀K.symm |
        exact h₁K | exact h₁K.symm | exact h₀F | exact h₀F.symm | exact h₁F | exact h₁F.symm |
        exact hKF | exact hKF.symm
  have hwF : w ∈ V(F) := Or.inr hA.left_mem
  have hQi : Disjoint (V(B) \ {x, w}) (⋃ i, V(P i)) := by
    refine hBi.mono_right (iUnion_subset fun i => ?_)
    fin_cases i
    · exact fun _ h => Or.inl (Or.inl (Or.inl h))
    · exact fun _ h => Or.inl (Or.inl (Or.inr h))
    · exact fun _ h => Or.inr (hFV ▸ h)
    · exact fun _ h => Or.inl (Or.inr h)
  rcases hx with hx | hx
  · exact Or.inl ⟨Ω, u, v, P, B, x, w, hΩ, horder, hP, hPd, hB, hx, hwF, hQi⟩
  · let σ : Fin 4 → Fin 4 := ![2, 3, 0, 1]
    have hinj : Function.Injective σ := by
      have h : ∀ i j : Fin 4, σ i = σ j → i = j := by
        dsimp only [σ]
        decide
      exact fun {i j} => h i j
    have hc : Ω.IsClockwiseSeq [(u ∘ σ) 0, (u ∘ σ) 1, (v ∘ σ) 0, (v ∘ σ) 1,
        (u ∘ σ) 2, (u ∘ σ) 3, (v ∘ σ) 2, (v ∘ σ) 3] :=
      (show Ω.IsClockwiseSeq ([u₀, u₁, v₀, v₁] ++ [c, n₀, a, n₁]) from horder).append_comm
    have hi : Disjoint (V(B) \ {w, x}) (⋃ i, V((P ∘ σ) i)) := by
      rw [pair_comm w x]
      exact hQi.mono_right (iUnion_subset fun i => subset_iUnion (fun j => V(P j)) (σ i))
    exact Or.inr ⟨Ω, u ∘ σ, v ∘ σ, P ∘ σ, B, w, x, hΩ, hc,
      fun i => hP (σ i), fun _ _ h => hPd (hinj.ne h), hB.symm, hwF, hx, hi⟩

/-- Reversing the boundary order gives the same reduction when the
free far end precedes the first leg. -/
theorem buffered_fork_doublecross_cases_reversed {V E : Type} {S : Society V E}
    {L₀ L₁ K A B C : Graph V E} {u₀ u₁ v₀ v₁ n₀ n₁ a c x w : V}
    (horder : S.Ω.IsClockwiseSeq [c, u₀, u₁, v₀, v₁, n₀, a, n₁])
    (hL₀ : IsBump S L₀ u₀ v₀) (hL₁ : IsBump S L₁ u₁ v₁) (hK : IsBump S K n₀ n₁)
    (hA : IsGraphPathWithEnds S.G A w a) (hC : IsGraphPathWithEnds S.G C w c)
    (hB : IsGraphPathWithEnds S.G B x w) (hAC : V(A) ∩ V(C) = {w})
    (hApure : V(A) ∩ S.Ω.bar ⊆ {a}) (hCpure : V(C) ∩ S.Ω.bar ⊆ {w, c})
    (hx : x ∈ V(L₁) ∨ x ∈ S.Ω.interval v₁ n₀)
    (h₀₁ : Disjoint V(L₀) V(L₁)) (h₀K : Disjoint V(L₀) V(K)) (h₁K : Disjoint V(L₁) V(K))
    (h₀Q : Disjoint V(L₀) (V(A) ∪ V(C))) (h₁Q : Disjoint V(L₁) (V(A) ∪ V(C)))
    (hKQ : Disjoint V(K) (V(A) ∪ V(C)))
    (hBi : Disjoint (V(B) \ {x, w}) (V(L₀) ∪ V(L₁) ∪ V(K) ∪ (V(A) ∪ V(C)))) :
    HasJoinedBumpSeparatedDoublecross S ∨ HasMixedOuterGapSeparatedDoublecross S := by
  have hrev : S.Ω.reverse.IsClockwiseSeq ([n₁, a, n₀] ++ [v₁, v₀, u₁, u₀, c]) :=
    clockwiseSeq_reverse_iff.mpr horder
  have hc : S.Ω.reverse.IsClockwiseSeq [v₁, v₀, u₁, u₀, c, n₁, a, n₀] := hrev.append_comm
  have reverseBump {P : Graph V E} {u v : V} (h : IsBump S P u v) : IsBump S P v u :=
    ⟨⟨h.1.1.symm, h.1.2.1.symm, h.1.2.2.2, h.1.2.2.1⟩, pair_comm u v ▸ h.2⟩
  have hx' : x ∈ V(L₁) ∨ x ∈ S.Ω.reverse.interval n₀ v₁ := by
    rw [interval_reverse_eq]
    exact hx
  have hi : Disjoint (V(B) \ {x, w}) (V(L₁) ∪ V(L₀) ∪ V(K) ∪ (V(A) ∪ V(C))) := by
    rw [union_comm V(L₁) V(L₀)]
    exact hBi
  exact buffered_fork_doublecross_cases (Or.inr rfl) hc
    (reverseBump hL₁) (reverseBump hL₀) (reverseBump hK) hA hC hB hAC hApure hCpure hx'
    h₀₁.symm h₁K h₀K h₁Q h₀Q hKQ hi

end Paper2.ExtLinkages
