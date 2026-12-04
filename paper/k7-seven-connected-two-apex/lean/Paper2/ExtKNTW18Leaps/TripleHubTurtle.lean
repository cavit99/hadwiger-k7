module

public import Paper2.ExtKNTW18.Society
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S T : Society V E}

private theorem neck_has_crossing_bump {u v a z : V} {L : Graph V E} {Z : Set V}
    (hL : IsTurtleNeck S u v L Z)
    (ha : a ∈ S.Ω.interval u v \ Z) (hz : z ∈ S.Ω.interval v u) :
    ∃ (N : Graph V E) (x y : V), N ≤ L ∧ IsBump S N x y ∧ S.Ω.Crosses x y a z := by
  classical
  rcases hL with ⟨hL, _⟩ | ⟨x, y, A, B, hx, hy, hA, hB, _, rfl, hZ⟩
  · exact ⟨L, u, v, le_rfl, hL, S.Ω.crosses_iff_interval.mpr (Or.inl ⟨ha.1, hz⟩)⟩
  have hAs : A ≤ subgraphUnion S.G A B := le_subgraphUnion_left hA.1.1.le hB.1.1.le
  have hBs : B ≤ subgraphUnion S.G A B := le_subgraphUnion_right hA.1.1.le hB.1.1.le
  by_cases hxv : x = v
  · subst x
    exact ⟨A, u, v, hAs, hA, S.Ω.crosses_iff_interval.mpr (Or.inl ⟨ha.1, hz⟩)⟩
  by_cases hyu : y = u
  · subst y
    exact ⟨B, v, u, hBs, hB, S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hz, ha.1⟩)⟩
  have hxi : x ∈ S.Ω.interval u v := hx.resolve_left (fun h => h.elim hA.1.2.1.symm hxv)
  have hyi : y ∈ S.Ω.interval u v := hy.resolve_left (fun h => h.elim hyu hB.1.2.1.symm)
  by_cases hax : a ∈ S.Ω.interval u x
  · have hzx := S.Ω.interval_subset_interval_right (S.Ω.mem_interval_rotate_left hxi) hz
    exact ⟨A, u, x, hAs, hA, S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hax, hzx⟩)⟩
  by_cases hay : a ∈ S.Ω.interval y v
  · have hzy := S.Ω.interval_subset_interval_left (S.Ω.mem_interval_rotate_right hyi) hz
    exact ⟨B, v, y, hBs, hB, S.Ω.crosses_iff_interval.mpr (Or.inr ⟨hzy, hay⟩)⟩
  suffices a ∈ Z from (ha.2 this).elim
  by_cases hxy : x = y
  · rw [hZ, ite_eq_left hxy]
    have ha' := S.Ω.interval_eq_union_of_mem hxi ▸ ha.1
    exact (ha'.resolve_right (hxy ▸ hay)).resolve_left hax
  rw [hZ, ite_eq_right hxy]
  have hu : x ≠ u := hA.1.2.1.symm
  have hv : y ≠ v := hB.1.2.1.symm
  by_cases ho : S.Ω.IsClockwise3 u x y
  · rw [ite_eq_left (Or.inl ho)]
    by_cases hax' : a = x
    · exact Or.inl (Or.inl hax')
    by_cases hay' : a = y
    · exact Or.inl (Or.inr hay')
    have hBeforeY : a ∈ S.Ω.interval u y := by
      have h := S.Ω.interval_eq_union_of_mem hyi ▸ ha.1
      exact ((h.resolve_right hay).resolve_right hay')
    have hxy' : x ∈ S.Ω.interval u y := ⟨⟨hxi.1.1, fun h => h.elim hu hxy⟩, ho⟩
    have h := S.Ω.interval_eq_union_of_mem hxy' ▸ hBeforeY
    exact Or.inr (h.resolve_left (fun h => h.elim hax hax'))
  · rw [ite_eq_right (fun h => h.elim ho (fun h' => h'.elim hu hv))]
    by_cases hax' : a = x
    · exact Or.inl (Or.inr hax')
    have hAfterX : a ∈ S.Ω.interval x v := by
      have h := S.Ω.interval_eq_union_of_mem hxi ▸ ha.1
      exact h.resolve_left (fun h => h.elim hax hax')
    have hxafter : x ∈ S.Ω.interval y v := by
      have h := S.Ω.interval_eq_union_of_mem hyi ▸ hxi
      exact h.resolve_left (fun h => h.elim (fun h' => ho h'.2) hxy)
    exact (hay (S.Ω.interval_subset_interval_right hxafter hAfterX)).elim

private theorem body_not_avoiding_nonbase_leg
    (hΩ : T.Ω = S.Ω) (hcross : ¬ ∃ P Q, T.IsCross P Q)
    (hmeet : ∀ {P Q : Graph V E}, P ≤ S.G → Q ≤ S.G → ¬ P ≤ T.G → ¬ Q ≤ T.G →
      ¬ Disjoint (V(P) \ S.Ω.bar) (V(Q) \ S.Ω.bar))
    {A B L Q : Graph V E} {l r l' r' u v a b : V} {Z : Set V}
    (hA : IsBump S A l r) (hB : IsBump S B l' r') (hbad : ¬ A ≤ T.G)
    (hdAB : Disjoint V(A) V(B)) (hdAL : Disjoint V(A) V(L)) (hdBL : Disjoint V(B) V(L))
    (hL : IsTurtleNeck S u v L Z)
    (hl : l ∈ S.Ω.interval v u) (hr : r ∈ S.Ω.interval v u)
    (hl' : l' ∈ S.Ω.interval v u)
    (ha : a ∈ S.Ω.interval u v \ Z) (hb : b ∈ V(B) ∨ b ∈ S.Ω.interval v u)
    (hbA : b ∉ V(A)) (hQ : IsGraphPathWithEnds S.G Q a b)
    (hdQ : Disjoint (V(Q) \ {a, b}) (V(A) ∪ V(B) ∪ V(L) ∪ S.Ω.bar)) :
    False := by
  have hBbase : B ≤ T.G := by
    by_contra hn
    exact hmeet hA.1.1.le hB.1.1.le hbad hn (hdAB.mono sdiff_subset sdiff_subset)
  have haA : a ∉ V(A) := by
    intro h
    have he := hA.2 ⟨h, ha.1.1.1⟩
    exact (S.Ω.disjoint_interval_swap u v).le_bot ⟨ha.1, he.elim (fun e => e ▸ hl) (fun e => e ▸ hr)⟩
  have hdQA : Disjoint V(Q) V(A) := by
    rw [disjoint_left]
    intro w hwQ hwA
    apply disjoint_left.mp hdQ ⟨hwQ, fun h => h.elim (fun he => haA (he ▸ hwA))
      (fun he => hbA (he ▸ hwA))⟩
    exact Or.inl (Or.inl (Or.inl hwA))
  have hQbase : Q ≤ T.G := by
    by_contra hn
    exact hmeet hA.1.1.le hQ.le hbad hn (hdQA.symm.mono sdiff_subset sdiff_subset)
  have hQ' : IsGraphPathWithEnds T.G Q a b := ⟨hQbase, hQ.2⟩
  obtain ⟨z, hz, W, hW, hbW⟩ : ∃ z ∈ S.Ω.interval v u, ∃ W : GraphWalk T.G a z,
      {w | w ∈ W.support} ⊆ V(Q) ∪ V(B) ∧ (b = z ∨ b ∈ V(B)) := by
    rcases hb with hb | hb
    · obtain ⟨J, hJ, _, hJpath⟩ := hB.1.1.exists_subpath hb hB.1.1.left_mem
      have hJ' : IsGraphPathWithEnds T.G J b l' := ⟨hJ.trans hBbase, hJpath.2⟩
      obtain ⟨W, hW⟩ := exists_walk_in_trans
        (hQ'.exists_walk_in (subset_union_left : V(Q) ⊆ V(Q) ∪ V(B)))
        (hJ'.exists_walk_in (hJ.vertexSet_mono.trans subset_union_right))
      exact ⟨l', hl', W, hW, Or.inr hb⟩
    · obtain ⟨W, hW⟩ := hQ'.exists_walk_in (subset_union_left : V(Q) ⊆ V(Q) ∪ V(B))
      exact ⟨b, hb, W, hW, Or.inl rfl⟩
  obtain ⟨N, x, y, hNL, hN, hc⟩ := neck_has_crossing_bump hL ha hz
  have hNbase : N ≤ T.G := by
    by_contra hn
    have hd := hdAL.mono_right hNL.vertexSet_mono
    exact hmeet hA.1.1.le hN.1.1.le hbad hn (hd.mono sdiff_subset sdiff_subset)
  have hN' : IsGraphPathWithEnds T.G N x y := ⟨hNbase, hN.1.1.2⟩
  have avoid_feet {w : V} (hw : w ∈ S.Ω.interval x y ∨ w ∈ S.Ω.interval y x) : w ∉ V(N) := by
    intro hv
    rcases hw with h | h
    · exact h.1.2 (hN.2 ⟨hv, h.1.1⟩)
    · exact h.1.2 ((pair_comm x y) ▸ hN.2 ⟨hv, h.1.1⟩)
  have hdWN : Disjoint {w | w ∈ W.support} V(N) := by
    rw [disjoint_left]
    intro w hw hwN
    rcases hW hw with hwQ | hwB
    · by_cases hwa : w = a
      · subst w
        exact avoid_feet ((S.Ω.crosses_iff_interval.mp hc).elim (fun h => Or.inl h.1)
          (fun h => Or.inr h.2)) hwN
      by_cases hwb : w = b
      · subst w
        rcases hbW with he | hBv
        · subst b
          exact avoid_feet ((S.Ω.crosses_iff_interval.mp hc).elim (fun h => Or.inr h.2)
            (fun h => Or.inl h.1)) hwN
        · exact disjoint_left.mp hdBL hBv (hNL.vertexSet_mono hwN)
      exact disjoint_left.mp hdQ ⟨hwQ, fun h => h.elim hwa hwb⟩
        (Or.inl (Or.inr (hNL.vertexSet_mono hwN)))
    · exact disjoint_left.mp hdBL hwB (hNL.vertexSet_mono hwN)
  exact hcross (T.exists_isCross_of_disjoint_walks (hΩ.symm ▸ ha.1.1.1) (hΩ.symm ▸ hz.1.1)
    (hΩ.symm ▸ hN.1.2.2.1) (hΩ.symm ▸ hN.1.2.2.2) (hΩ.symm ▸ hc.symm) hdWN
    ⟨W, Subset.rfl⟩ (hN'.exists_walk_in Subset.rfl))

/-- A turtle requires two paths, disjoint in the interior of the boundary,
that use edges outside a cross-free base. One supplies an exceptional
leg and the other supplies an exceptional neck bump or body path. -/
theorem not_hasTurtle_of_exceptional_paths_meet
    (hΩ : T.Ω = S.Ω) (hcross : ¬ ∃ P Q, T.IsCross P Q)
    (hmeet : ∀ {P Q : Graph V E}, P ≤ S.G → Q ≤ S.G → ¬ P ≤ T.G → ¬ Q ≤ T.G →
      ¬ Disjoint (V(P) \ S.Ω.bar) (V(Q) \ S.Ω.bar)) :
    ¬ HasTurtle S := by
  classical
  rintro ⟨u, v, P, L, Z, a, b, Q, hc, hP₀, hP₁, hL, hd, hd₀, hd₁, _, hb, hn₀, hn₁, hQ⟩
  have hlegcross : S.Ω.Crosses (u 0) (v 0) (u 1) (v 1) :=
    Or.inl (hc.sublist (List.prefix_append [u 0, u 1, v 0, v 1] [u 2, v 2]).sublist)
  have out₀L : u 0 ∈ S.Ω.interval (v 2) (u 2) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hc
      (i₁ := 0) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp))
  have out₁L : u 1 ∈ S.Ω.interval (v 2) (u 2) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hc
      (i₁ := 1) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp))
  have out₀R : v 0 ∈ S.Ω.interval (v 2) (u 2) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hc
      (i₁ := 2) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp))
  have out₁R : v 1 ∈ S.Ω.interval (v 2) (u 2) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt hc
      (i₁ := 3) (i₂ := 4) (i₃ := 5) (by decide) (by decide) (by simp))
  have chooseBody {H : Graph V E} {Y : Set V}
      (hh : ¬ ({b 0, b 1} : Set V) ⊆ V(H) ∪ Y) :
      ∃ i : Fin 2, b i ∉ V(H) := by
    obtain ⟨q, hq, hq'⟩ := not_subset.mp hh
    rcases hq with rfl | rfl
    · exact ⟨0, fun ht => hq' (Or.inl ht)⟩
    · exact ⟨1, fun ht => hq' (Or.inl ht)⟩
  have gap_from_closed {z : V} (hz : z ∈ closedSocietyInterval S.Ω (v 2) (u 2))
      (hne : z ∉ ({u 2, v 2} : Set V)) : z ∈ S.Ω.interval (v 2) (u 2) :=
    hz.resolve_left (fun h => hne (pair_comm _ _ ▸ h))
  by_cases h₀ : P 0 ≤ T.G
  · have hbad : ¬ P 1 ≤ T.G := fun h₁ => hcross ⟨P 0, P 1, hd, u 0, v 0, u 1, v 1,
      ⟨⟨h₀, hP₀.1.1.2⟩, hP₀.1.2.1, hΩ.symm ▸ hP₀.1.2.2.1, hΩ.symm ▸ hP₀.1.2.2.2⟩,
      ⟨⟨h₁, hP₁.1.1.2⟩, hP₁.1.2.1, hΩ.symm ▸ hP₁.1.2.2.1, hΩ.symm ▸ hP₁.1.2.2.2⟩,
      hΩ.symm ▸ hlegcross⟩
    obtain ⟨i, hi⟩ := chooseBody hn₁
    have hbi : b i ∈ V(P 0) ∨ b i ∈ S.Ω.interval (v 2) (u 2) := by
      rcases (hb i).1 with (h | h) | h
      · exact Or.inl h
      · exact (hi h).elim
      · exact Or.inr (gap_from_closed h (hb i).2)
    have hQi := hQ i
    exact body_not_avoiding_nonbase_leg hΩ hcross hmeet hP₁ hP₀ hbad hd.symm hd₁ hd₀
      hL out₁L out₁R out₀L hQi.1 hbi hi hQi.2.1 (by simpa only [union_comm V(P 1) V(P 0)] using hQi.2.2)
  · obtain ⟨i, hi⟩ := chooseBody hn₀
    have hbi : b i ∈ V(P 1) ∨ b i ∈ S.Ω.interval (v 2) (u 2) := by
      rcases (hb i).1 with (h | h) | h
      · exact (hi h).elim
      · exact Or.inl h
      · exact Or.inr (gap_from_closed h (hb i).2)
    have hQi := hQ i
    exact body_not_avoiding_nonbase_leg hΩ hcross hmeet hP₀ hP₁ h₀ hd hd₀ hd₁
      hL out₀L out₀R out₁L hQi.1 hbi hi hQi.2.1 hQi.2.2

end Paper2.ExtKNTW18Leaps
