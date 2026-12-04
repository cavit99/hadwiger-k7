module

public import Paper2.ExtKNTW18.Society
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S T : Society V E}

private theorem iterate_reverse_cancel (Ω : CyclicPerm V) (n : ℕ)
    {a : V} (ha : a ∈ Ω.bar) :
    (Ω.toFun^[n]) ((Ω.reverse.toFun^[n]) a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Function.iterate_succ_apply (f := Ω.toFun),
      Function.iterate_succ_apply' (f := Ω.reverse.toFun)]
    have hm : (Ω.reverse.toFun^[n]) a ∈ Ω.bar := Ω.reverse.iterate_mem n ha
    change (Ω.toFun^[n]) (Ω.toFun (Ω.invFunBar ((Ω.reverse.toFun^[n]) a))) = a
    rw [Ω.toFun_invFunBar hm]
    exact ih

private theorem firstHit_of_reverse (Ω : CyclicPerm V) {X : Set V} {a b : V}
    (ha : a ∈ Ω.bar) (haX : a ∈ X) (h : Ω.reverse.FirstHitIn X a b) :
    Ω.FirstHitIn X b a := by
  obtain ⟨n, hn, hab, _, hmin⟩ := h
  refine ⟨n, hn, hab ▸ iterate_reverse_cancel Ω n ha, haX, ?_⟩
  intro j hj hjn
  have heq : (Ω.reverse.toFun^[j]) ((Ω.reverse.toFun^[n - j]) a) = b := by
    rw [← Function.iterate_add_apply, Nat.add_sub_of_le hjn.le, hab]
  rw [← heq, iterate_reverse_cancel Ω j (Ω.reverse.iterate_mem (n - j) ha)]
  exact hmin (n - j) (by omega) (by omega)

private theorem clockwise_four_of_reverse (Ω : CyclicPerm V) {a b c d : V}
    (h : Ω.reverse.IsClockwiseSeq [a, b, c, d]) :
    Ω.IsClockwiseSeq [d, c, b, a] := by
  obtain ⟨hab, hac, had, hbc, hbd, hcd, ha, hb, hc, hd, h₁, h₂, h₃, h₄⟩ :=
    Ω.reverse.isClockwise4_iff.mp h
  have heq : ({a, b, c, d} : Set V) = {d, c, b, a} := by
    ext x
    simp only [mem_insert_iff, mem_singleton_iff, or_comm, or_left_comm]
  exact Ω.isClockwise4_iff.mpr
    ⟨hcd.symm, hbd.symm, had.symm, hbc.symm, hac.symm, hab.symm, hd, hc, hb, ha,
      heq ▸ firstHit_of_reverse Ω hc (by simp) h₃,
      heq ▸ firstHit_of_reverse Ω hb (by simp) h₂,
      heq ▸ firstHit_of_reverse Ω ha (by simp) h₁,
      heq ▸ firstHit_of_reverse Ω hd (by simp) h₄⟩

private theorem crossing_uses_outside_edge {A B : Graph V E} {a b c d : V}
    (hΩ : T.Ω = S.Ω) (hcross : ¬ ∃ P Q, T.IsCross P Q)
    (hA : IsBump S A a c) (hB : IsBump S B b d) (hAB : Disjoint V(A) V(B))
    (h : S.Ω.Crosses a c b d) : ¬ A ≤ T.G ∨ ¬ B ≤ T.G := by
  by_contra! hn
  apply hcross
  rw [← hΩ] at h
  refine ⟨A, B, hAB, a, c, b, d, ?_, ?_, h⟩
  · exact ⟨⟨hn.1, hA.1.1.2⟩, hA.1.2.1, hΩ.symm ▸ hA.1.2.2.1, hΩ.symm ▸ hA.1.2.2.2⟩
  · exact ⟨⟨hn.2, hB.1.1.2⟩, hB.1.2.1, hΩ.symm ▸ hB.1.2.2.1, hΩ.symm ▸ hB.1.2.2.2⟩

variable (hΩ : T.Ω = S.Ω) (hcross : ¬ ∃ P Q, T.IsCross P Q)
  (hmeet : ∀ {P Q : Graph V E}, P ≤ S.G → Q ≤ S.G → ¬ P ≤ T.G → ¬ Q ≤ T.G →
    ¬ Disjoint (V(P) \ S.Ω.bar) (V(Q) \ S.Ω.bar))

include hΩ hcross hmeet

/-- Three pairwise crossing bumps would require two disjoint bumps using
edges outside the cross-free society. -/
theorem no_threeCrossedPaths_of_common_interior : ¬ HasThreeCrossedPaths S := by
  rintro ⟨u, v, P, h, hb, hd⟩
  have cross {i j : Fin 3} (hij : i ≠ j)
      (hc : S.Ω.IsClockwiseSeq [u i, u j, v i, v j]) :
      ¬ P i ≤ T.G ∨ ¬ P j ≤ T.G :=
    crossing_uses_outside_edge hΩ hcross (hb i) (hb j) (hd hij) (Or.inl hc)
  have no_pair {i j : Fin 3} (hij : i ≠ j) (hi : ¬ P i ≤ T.G) (hj : ¬ P j ≤ T.G) : False :=
    hmeet (hb i).1.1.le (hb j).1.1.le hi hj ((hd hij).mono sdiff_subset sdiff_subset)
  rcases cross (show (0 : Fin 3) ≠ 1 by decide) (h.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    with h₀ | h₁
  · rcases cross (show (1 : Fin 3) ≠ 2 by decide) (h.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
      with h₁ | h₂
    · exact no_pair (by decide) h₀ h₁
    · exact no_pair (by decide) h₀ h₂
  · rcases cross (show (0 : Fin 3) ≠ 2 by decide) (h.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
      with h₀ | h₂
    · exact no_pair (by decide) h₀ h₁
    · exact no_pair (by decide) h₁ h₂

/-- The two crossing pairs of a gridlet would require distinct bumps using
edges outside the cross-free society. The shared-foot case still has
disjoint interiors. -/
theorem no_gridlet_of_common_interior : ¬ HasGridlet S := by
  rintro ⟨u, v, P, h, hb, hd⟩
  have interior {i j : Fin 4} (hne : i ≠ j) :
      Disjoint (V(P i) \ S.Ω.bar) (V(P j) \ S.Ω.bar) :=
    Set.disjoint_left.mpr fun z hz hz' =>
      hz.2 ((hd i j hne z ⟨hz.1, hz'.1⟩).1.symm ▸ (hb 1).1.2.2.2)
  have hd03 : Disjoint V(P 0) V(P 3) := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases (hd 0 3 (by decide) z ⟨hz, hz'⟩).2.2 with h' | h'
    · exact (by decide : (0 : Fin 4) ≠ 1) h'.1
    · exact (by decide : (0 : Fin 4) ≠ 3) h'.1
  have hd12 : Disjoint V(P 1) V(P 2) := by
    refine Set.disjoint_left.mpr fun z hz hz' => ?_
    rcases (hd 1 2 (by decide) z ⟨hz, hz'⟩).2.2 with h' | h'
    · exact (by decide : (2 : Fin 4) ≠ 3) h'.2
    · exact (by decide : (1 : Fin 4) ≠ 3) h'.1
  have h03 : S.Ω.IsClockwiseSeq [u 0, u 3, v 0, v 3] := by
    rcases h with h | h | ⟨e, h⟩
    · exact h.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    · exact h.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    · rw [← e]
      exact h.sublist (by
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have h12 : S.Ω.IsClockwiseSeq [u 1, u 2, v 1, v 2] := by
    rcases h with h | h | ⟨_, h⟩
    all_goals exact h.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  rcases crossing_uses_outside_edge hΩ hcross (hb 0) (hb 3) hd03 (Or.inl h03) with h₀ | h₃ <;>
    rcases crossing_uses_outside_edge hΩ hcross (hb 1) (hb 2) hd12 (Or.inl h12) with h₁ | h₂
  · exact hmeet (hb 0).1.1.le (hb 1).1.1.le h₀ h₁ (interior (by decide))
  · exact hmeet (hb 0).1.1.le (hb 2).1.1.le h₀ h₂ (interior (by decide))
  · exact hmeet (hb 3).1.1.le (hb 1).1.1.le h₃ h₁ (interior (by decide))
  · exact hmeet (hb 3).1.1.le (hb 2).1.1.le h₃ h₂ (interior (by decide))

/-- Each cross of a separated doublecross would contribute an outside
edge on a bump disjoint from the other cross. -/
theorem no_separatedDoublecross_of_common_interior : ¬ HasSeparatedDoublecross S := by
  rintro ⟨Ω, u, v, P, _, _, _, hΩ', h, hb, hd, _, _, _, _⟩
  have cross {i j : Fin 4} (hne : i ≠ j)
      (hij : Ω.IsClockwiseSeq [u i, u j, v i, v j]) :
      ¬ P i ≤ T.G ∨ ¬ P j ≤ T.G := by
    apply crossing_uses_outside_edge hΩ hcross (hb i) (hb j) (hd hne)
    rcases hΩ' with rfl | rfl
    · exact Or.inl hij
    · exact Or.inr (clockwise_four_of_reverse S.Ω hij)
  have no_pair {i j : Fin 4} (hij : i ≠ j) (hi : ¬ P i ≤ T.G) (hj : ¬ P j ≤ T.G) : False :=
    hmeet (hb i).1.1.le (hb j).1.1.le hi hj ((hd hij).mono sdiff_subset sdiff_subset)
  rcases cross (show (0 : Fin 4) ≠ 1 by decide) (h.sublist (by
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    with h₀ | h₁ <;>
    rcases cross (show (2 : Fin 4) ≠ 3 by decide) (h.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
      with h₂ | h₃
  · exact no_pair (by decide) h₀ h₂
  · exact no_pair (by decide) h₀ h₃
  · exact no_pair (by decide) h₁ h₂
  · exact no_pair (by decide) h₁ h₃

end Paper2.ExtKNTW18Leaps
