module

public import Paper2.ExtKNTW18Leaps.Jump
public import Paper2.ExtKNTW18Leaps.AugmentingLinkage
import GraphMinor.GM09.Section7

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem clockwise_set_internal {L : List V} {j : ℕ} {a : V}
    (hc : S.Ω.IsClockwiseSeq L) (hj : j + 2 < L.length)
    (ha : a ∈ S.Ω.interval (L[j]'(by omega)) L[j + 2]) :
    S.Ω.IsClockwiseSeq (L.set (j + 1) a) := by
  have h₀ : j < L.length := by omega
  have h₁ : j + 1 < L.length := by omega
  have hbefore :
      S.Ω.IsClockwiseSeq (L.take j ++ L[j] :: L[j + 1] :: L[j + 2] :: L.drop (j + 3)) := by
    rw [← List.drop_eq_getElem_cons hj, ← List.drop_eq_getElem_cons h₁,
      ← List.drop_eq_getElem_cons h₀, List.take_append_drop]
    exact hc
  rw [List.set_eq_take_append_cons_drop, ite_eq_left h₁, List.take_succ_eq_append_getElem h₀,
    List.drop_eq_getElem_cons hj, List.append_assoc, List.singleton_append]
  exact clockwise_replace_between hbefore ha

private theorem clockwise_set_first {L : List V} {a : V}
    (hc : S.Ω.IsClockwiseSeq L) (hL : 2 < L.length)
    (ha : a ∈ S.Ω.interval (L.getLast (by rintro rfl; simp at hL)) L[1]) :
    S.Ω.IsClockwiseSeq (L.set 0 a) := by
  rcases L with _ | ⟨p, L⟩
  · simp at hL
  rcases L with _ | ⟨q, T⟩
  · simp at hL
  have hT : T ≠ [] := by rintro rfl; simp at hL
  let r := T.getLast hT
  have hsplit : T.dropLast ++ [r] = T := List.dropLast_concat_getLast hT
  have h : S.Ω.IsClockwiseSeq ((p :: q :: T.dropLast) ++ [r]) := by
    simpa only [List.cons_append, hsplit] using hc
  have ha' : a ∈ S.Ω.interval r q := by
    simpa only [List.getLast_cons (List.cons_ne_nil q T), List.getLast_cons hT,
      List.getElem_cons_succ, List.getElem_cons_zero] using ha
  have h' : S.Ω.IsClockwiseSeq ([r] ++ a :: q :: T.dropLast) :=
    clockwise_replace_between (L := []) (by
      simpa only [List.nil_append, List.singleton_append] using h.append_comm) ha'
  simpa only [List.cons_append, hsplit, List.set_cons_zero] using h'.append_comm

private theorem ofFn_update {n : ℕ} (t : Fin n → V) (i : Fin n) (a : V) :
    List.ofFn (Function.update t i a) = (List.ofFn t).set i.val a := by
  apply List.ext_getElem (by simp)
  intro j hj hj'
  rw [List.getElem_ofFn, List.getElem_set]
  by_cases e : j = i.val
  · simp only [e, ite_true]
    exact Function.update_self i a t
  · rw [ite_eq_right (fun he => e he.symm),
      Function.update_of_ne (fun he => e (congrArg Fin.val he)), List.getElem_ofFn]

private theorem exists_replacement_crossing_bump {k : ℕ} (L : Leap S k)
    {t : Fin (2 * (k + 1)) → V} {Q : Graph V E}
    (hc : S.Ω.IsClockwiseSeq (List.ofFn t))
    (hQ : IsBump S Q (t (leapLeft 0)) (t (leapRight 0)))
    (hleft : ∀ i, i ≠ 0 → t (leapLeft i) = L.left i)
    (hright : ∀ i, i ≠ 0 → t (leapRight i) = L.right i)
    (hd : ∀ i, i ≠ 0 → Disjoint V(Q) V(L.path i)) :
    ∃ M : Leap S k, M.path 0 = Q ∧ M.left 0 = t (leapLeft 0) ∧ M.right 0 = t (leapRight 0) ∧
      ∀ i, i ≠ 0 → M.path i = L.path i ∧ M.left i = L.left i ∧ M.right i = L.right i := by
  let P := Function.update L.path 0 Q
  have hb (i : Fin (k + 1)) : IsBump S (P i) (t (leapLeft i)) (t (leapRight i)) := by
    by_cases hi : i = 0
    · simpa [hi, P] using hQ
    · rw [show P i = L.path i from Function.update_of_ne hi Q L.path, hleft i hi, hright i hi]
      exact L.bump i
  have hP : Pairwise fun i j => Disjoint V(P i) V(P j) := by
    intro i j hij
    by_cases hi : i = 0
    · subst i
      simpa [P, hij.symm] using hd j hij.symm
    by_cases hj : j = 0
    · subst j
      simpa [P, hi] using (hd i hi).symm
    simpa [P, hi, hj] using L.disjoint hij
  exact ⟨⟨t, P, hc, hb, hP⟩, by simp [P], rfl, rfl,
    fun i hi => ⟨Function.update_of_ne hi Q L.path, hleft i hi, hright i hi⟩⟩

/-- The first foot of the crossing bump can slide within the gap between
the first ordinary bump's feet. All ordinary bumps keep their paths and
their labelled feet. -/
theorem Leap.slide_first_crossing_foot {k : ℕ} (L : Leap S (k + 1))
    {a : V} {Q : Graph V E} (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hQ : IsBump S Q a (L.right 0))
    (hd : ∀ i, i ≠ 0 → Disjoint V(Q) V(L.path i)) :
    ∃ M : Leap S (k + 1), M.path 0 = Q ∧ M.left 0 = a ∧ M.right 0 = L.right 0 ∧
      ∀ i, i ≠ 0 → M.path i = L.path i ∧ M.left i = L.left i ∧ M.right i = L.right i := by
  let p := leapLeft (0 : Fin (k + 1 + 1))
  let t := Function.update L.feet p a
  have hv (i : Fin (k + 1 + 1)) : leapRight i ≠ p := by
    change leapRight i ≠ leapLeft 0
    intro he
    have h := congrArg Fin.val he
    rcases eq_or_ne i 0 with rfl | hi
    · simp only [Leap.right_zero, Leap.left_val, Fin.val_zero] at h
      omega
    · simp only [Leap.right_val hi, Leap.left_val, Fin.val_zero] at h
      have := i.isLt
      omega
  have hu (i : Fin (k + 1 + 1)) (hi : i ≠ 0) : leapLeft i ≠ p := by
    intro he
    have h := congrArg Fin.val he
    exact hi (Fin.ext h)
  have hfirst : t (leapLeft 0) = a := Function.update_self ..
  have hright (i : Fin (k + 1 + 1)) : t (leapRight i) = L.right i :=
    Function.update_of_ne (hv i) a L.feet
  have hc : S.Ω.IsClockwiseSeq (List.ofFn t) := by
    change S.Ω.IsClockwiseSeq (List.ofFn (Function.update L.feet p a))
    rw [ofFn_update]
    apply clockwise_set_first L.clockwise (by simp)
    have hlast : (List.ofFn L.feet).getLast (by simp) = L.right 1 := by
      rw [List.getLast_eq_getElem, List.getElem_ofFn]
      apply congrArg L.feet
      apply Fin.ext
      have hne : (1 : Fin (k + 1 + 1)) ≠ 0 := by simp
      simp only [Leap.right_val hne, List.length_ofFn, Fin.val_one]
    rwa [hlast, List.getElem_ofFn]
  obtain ⟨M, hM, hMa, hMb, hrest⟩ := exists_replacement_crossing_bump L hc
    (by rwa [hfirst, hright]) (fun i hi => Function.update_of_ne (hu i hi) a L.feet)
    (fun i _ => hright i) hd
  exact ⟨M, hM, hMa.trans hfirst, hMb.trans (hright 0), hrest⟩

/-- The other foot of the crossing bump can slide within the gap between
the last ordinary bump's feet. -/
theorem Leap.slide_last_crossing_foot {k : ℕ} (L : Leap S (k + 1))
    {a : V} {Q : Graph V E}
    (ha : a ∈ S.Ω.interval (L.left (Fin.last (k + 1))) (L.right (Fin.last (k + 1))))
    (hQ : IsBump S Q (L.left 0) a)
    (hd : ∀ i, i ≠ 0 → Disjoint V(Q) V(L.path i)) :
    ∃ M : Leap S (k + 1), M.path 0 = Q ∧ M.left 0 = L.left 0 ∧ M.right 0 = a ∧
      ∀ i, i ≠ 0 → M.path i = L.path i ∧ M.left i = L.left i ∧ M.right i = L.right i := by
  let p := leapRight (0 : Fin (k + 1 + 1))
  let t := Function.update L.feet p a
  have hu (i : Fin (k + 1 + 1)) : leapLeft i ≠ p := by
    intro he
    have h := congrArg Fin.val he
    simp only [p, Leap.left_val, Leap.right_zero] at h
    exact i.isLt.ne h
  have hv (i : Fin (k + 1 + 1)) (hi : i ≠ 0) : leapRight i ≠ p := by
    intro he
    have h := congrArg Fin.val he
    simp only [p, Leap.right_val hi, Leap.right_zero] at h
    have := i.isLt
    omega
  have hleft (i : Fin (k + 1 + 1)) : t (leapLeft i) = L.left i :=
    Function.update_of_ne (hu i) a L.feet
  have hlast : t (leapRight 0) = a := Function.update_self ..
  have hc : S.Ω.IsClockwiseSeq (List.ofFn t) := by
    change S.Ω.IsClockwiseSeq (List.ofFn (Function.update L.feet p a))
    rw [ofFn_update, show p.val = k + 1 + 1 from Leap.right_zero]
    apply clockwise_set_internal L.clockwise (j := k + 1) (by simp; omega)
    have hvLast : (leapRight (Fin.last (k + 1))).val = k + 1 + 2 := by
      have hne : Fin.last (k + 1) ≠ 0 := by simp
      simp only [Leap.right_val hne, Fin.val_last]
      omega
    rw [List.getElem_ofFn, List.getElem_ofFn]
    exact (show L.right (Fin.last (k + 1)) = L.feet ⟨k + 1 + 2, by omega⟩ from
      congrArg L.feet (Fin.ext hvLast)) ▸ ha
  obtain ⟨M, hM, hMa, hMb, hrest⟩ := exists_replacement_crossing_bump L hc
    (by rwa [hleft, hlast]) (fun i _ => hleft i)
    (fun i hi => Function.update_of_ne (hv i hi) a L.feet) hd
  exact ⟨M, hM, hMa.trans (hleft 0), hMb.trans hlast, hrest⟩

private theorem reroute_crossing_bump {k n : ℕ} (L : Leap S k)
    {A B : Set V} {R : OrderedLinkage S.G A B n}
    {a x b : V} {T : Graph V E}
    (hΩ : S.Ω.bar ⊆ R.frame) (hF : ∀ i, V(L.path i) ⊆ R.frame)
    (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar) (hfree : ∀ i, a ∉ V(L.path i))
    (hT : IsGraphPathWithEnds (L.path 0) T x b) (hTbar : V(T) ∩ S.Ω.bar ⊆ {b})
    (hbridge : R.Bridge a x) :
    ∃ Q, IsBump S (subgraphUnion S.G Q T) a b ∧
      (∀ i, i ≠ 0 → Disjoint V(subgraphUnion S.G Q T) V(L.path i)) ∧
      IsGraphPathWithEnds S.G Q a x ∧ V(Q) ∩ V(T) = {x} := by
  obtain ⟨Q, hQ, hclean⟩ := hbridge
  have hTa : a ∉ V(T) := fun h => hfree 0 (hT.le.vertexSet_mono h)
  have hmeet : V(Q) ∩ V(T) = {x} := by
    refine subset_antisymm (fun z hz => ?_) (singleton_subset_iff.mpr ⟨hQ.right_mem, hT.left_mem⟩)
    by_contra hx
    exact hclean z hz.1 (fun he => hTa (he ▸ hz.2)) hx (hF 0 (hT.le.vertexSet_mono hz.2))
  have hP := hQ.subgraphUnion (hT.mono (L.bump 0).1.1.le) hmeet
  refine ⟨Q, ⟨⟨hP, fun h => hTa (h.symm ▸ hT.right_mem), ha, hb⟩, ?_⟩, ?_, hQ, hmeet⟩
  · intro z hz
    rcases hz.1 with h | h
    · by_cases hza : z = a
      · exact Or.inl hza
      have hzx : z = x := by
        by_contra hn
        exact hclean z h hza hn (hΩ hz.2)
      exact Or.inr (hTbar ⟨hzx.symm ▸ hT.left_mem, hz.2⟩)
    · exact Or.inr (hTbar ⟨h, hz.2⟩)
  · intro i hi
    apply Disjoint.union_left _ ((L.disjoint hi.symm).mono_left hT.le.vertexSet_mono)
    rw [Set.disjoint_left]
    intro z hz hzP
    exact hclean z hz (fun he => hfree i (he ▸ hzP))
      (fun he => Set.disjoint_left.mp (L.disjoint hi.symm) (hT.le.vertexSet_mono hT.left_mem)
        (he ▸ hzP)) (hF i hzP)

/-- A bridge from the first gap to a retained suffix of the crossing bump
can be used verbatim. The new crossing bump keeps that entire suffix. -/
theorem Leap.slide_first_crossing_along_bridge {k n : ℕ} (L : Leap S (k + 1))
    {A B : Set V} {R : OrderedLinkage S.G A B n} {a x : V} {T : Graph V E}
    (ha : a ∈ S.Ω.interval (L.right 1) (L.left 1))
    (hΩ : S.Ω.bar ⊆ R.frame) (hF : ∀ i, V(L.path i) ⊆ R.frame)
    (hfree : ∀ i, a ∉ V(L.path i))
    (hT : IsGraphPathWithEnds (L.path 0) T x (L.right 0))
    (hTbar : V(T) ∩ S.Ω.bar ⊆ {L.right 0}) (hbridge : R.Bridge a x) :
    ∃ (Q : Graph V E) (M : Leap S (k + 1)), IsGraphPathWithEnds S.G Q a x ∧ V(Q) ∩ V(T) = {x} ∧
      M.path 0 = subgraphUnion S.G Q T ∧ M.left 0 = a ∧ M.right 0 = L.right 0 ∧
      ∀ i, i ≠ 0 → M.path i = L.path i ∧ M.left i = L.left i ∧ M.right i = L.right i := by
  obtain ⟨Q, hQ, hd, hpath, hmeet⟩ :=
    reroute_crossing_bump L hΩ hF ha.1.1 (L.bump 0).1.2.2.2 hfree hT hTbar hbridge
  obtain ⟨M, hM⟩ := L.slide_first_crossing_foot ha hQ hd
  exact ⟨Q, M, hpath, hmeet, hM⟩

/-- A bridge from the last gap to a retained prefix of the crossing bump
can be used verbatim. The new crossing bump keeps that entire prefix. -/
theorem Leap.slide_last_crossing_along_bridge {k n : ℕ} (L : Leap S (k + 1))
    {A B : Set V} {R : OrderedLinkage S.G A B n} {a x : V} {T : Graph V E}
    (ha : a ∈ S.Ω.interval (L.left (Fin.last (k + 1))) (L.right (Fin.last (k + 1))))
    (hΩ : S.Ω.bar ⊆ R.frame) (hF : ∀ i, V(L.path i) ⊆ R.frame)
    (hfree : ∀ i, a ∉ V(L.path i))
    (hT : IsGraphPathWithEnds (L.path 0) T (L.left 0) x)
    (hTbar : V(T) ∩ S.Ω.bar ⊆ {L.left 0}) (hbridge : R.Bridge a x) :
    ∃ (Q : Graph V E) (M : Leap S (k + 1)), IsGraphPathWithEnds S.G Q a x ∧ V(Q) ∩ V(T) = {x} ∧
      M.path 0 = subgraphUnion S.G Q T ∧ M.left 0 = L.left 0 ∧ M.right 0 = a ∧
      ∀ i, i ≠ 0 → M.path i = L.path i ∧ M.left i = L.left i ∧ M.right i = L.right i := by
  obtain ⟨Q, hQ, hd, hpath, hmeet⟩ :=
    reroute_crossing_bump L hΩ hF ha.1.1 (L.bump 0).1.2.2.1 hfree hT.symm hTbar hbridge
  have hQ' : IsBump S (subgraphUnion S.G Q T) (L.left 0) a :=
    ⟨hQ.1.symm S, hQ.2.trans (pair_comm _ _).subset⟩
  obtain ⟨M, hM⟩ := L.slide_last_crossing_foot ha hQ' hd
  exact ⟨Q, M, hpath, hmeet, hM⟩

end Paper2.ExtKNTW18Leaps
