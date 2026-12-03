module

public import Paper2.ExtKNTW18
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem clockwise_map_of_increasing {n : ℕ} {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) {I : List (Fin n)}
    (hI : I.Pairwise (· < ·)) : S.Ω.IsClockwiseSeq (I.map t) := by
  apply ht.sublist
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  have hincr : StrictMono (fun i : Fin I.length => I[i]) := by
    intro i j hij
    exact List.pairwise_iff_getElem.mp hI i j i.isLt j.isLt hij
  let e := (Fin.castOrderIso (List.length_map (f := t) (as := I))).toOrderEmbedding
  let f := (Fin.castOrderIso (List.length_ofFn (f := t)).symm).toOrderEmbedding
  refine ⟨e.trans ((OrderEmbedding.ofStrictMono _ hincr).trans f), ?_⟩
  intro i
  simp [e, f]

private theorem clockwise_triple_of_increasing {n : ℕ} {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) {a b c : Fin n} (hab : a < b) (hbc : b < c) :
    S.Ω.IsClockwise3 (t a) (t b) (t c) := by
  exact clockwise_map_of_increasing ht
    (I := [a, b, c]) (by simp [hab, hbc, hab.trans hbc])

private theorem between_iff {n : ℕ} {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) {a b c : Fin n} (hac : a < c) :
    t b ∈ S.Ω.interval (t a) (t c) ↔ a < b ∧ b < c := by
  have hinj := List.nodup_ofFn.mp ht.1
  constructor
  · intro hb
    have hba : b ≠ a := fun he => S.Ω.not_mem_interval_left _ _ (he ▸ hb)
    have hbc : b ≠ c := fun he => S.Ω.not_mem_interval_right _ _ (he ▸ hb)
    constructor
    · by_contra! h
      have hba' : b < a := lt_of_le_of_ne h hba
      have h' := S.Ω.mem_interval_rotate_right
        (show t a ∈ S.Ω.interval (t b) (t c) from
          ⟨⟨ht.2.1 _ (List.mem_ofFn.mpr ⟨a, rfl⟩), by simp [hinj.ne hba'.ne.symm, hinj.ne hac.ne]⟩,
            clockwise_triple_of_increasing ht hba' hac⟩)
      exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hb h'
    · by_contra! h
      have hcb : c < b := lt_of_le_of_ne h hbc.symm
      have h' := S.Ω.mem_interval_rotate_left
        (show t c ∈ S.Ω.interval (t a) (t b) from
          ⟨⟨ht.2.1 _ (List.mem_ofFn.mpr ⟨c, rfl⟩), by simp [hinj.ne hac.ne.symm, hinj.ne hcb.ne]⟩,
            clockwise_triple_of_increasing ht hac hcb⟩)
      exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hb h'
  · rintro ⟨hab, hbc⟩
    exact ⟨⟨ht.2.1 _ (List.mem_ofFn.mpr ⟨b, rfl⟩), by simp [hinj.ne hab.ne.symm, hinj.ne hbc.ne]⟩,
      clockwise_triple_of_increasing ht hab hbc⟩

private theorem swap_bump {P : Graph V E} {a b : V} (h : IsBump S P a b) :
    IsBump S P b a :=
  ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _).subset⟩

private theorem three_crossed_bumps {u v : Fin 3 → V} {P : Fin 3 → Graph V E}
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hclock : S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 0, v 1, v 2]) :
    HasSocietyObstruction S :=
  Or.inr (Or.inl ⟨u, v, P, hclock, hP, hd⟩)

private theorem gridlet_of_disjoint_bumps {u v : Fin 4 → V} {P : Fin 4 → Graph V E}
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hclock : S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, u 3, v 0, v 3, v 2] ∨
      S.Ω.IsClockwiseSeq [u 0, u 1, u 2, u 3, v 1, v 0, v 3, v 2]) :
    HasSocietyObstruction S := by
  refine Or.inr (Or.inr (Or.inl ⟨u, v, P, hclock.imp_right Or.inl, hP, ?_⟩))
  intro i j hij w hw
  exact (Set.disjoint_left.mp (hd hij) hw.1 hw.2).elim

/-- The cyclic calculation in KNTW Lemma 4.4. A jump avoiding the
distinguished bump and two retained ordinary bumps supplies either a
gridlet or three crossed paths. The two retained bumps are ordered
from outside to inside in the orderly transaction. -/
theorem obstruction_of_jump_and_two_bumps
    {A B C Q : Graph V E} {a b c d e f x y : V}
    (hclock : S.Ω.IsClockwiseSeq [a, b, c, d, e, f])
    (hA : IsBump S A a d) (hB : IsBump S B b f) (hC : IsBump S C c e)
    (hQ : IsBump S Q x y)
    (hd : Pairwise fun i j : Fin 4 => Disjoint V((![A, B, C, Q] : Fin 4 → Graph V E) i)
      V((![A, B, C, Q] : Fin 4 → Graph V E) j))
    (hjump : S.Ω.Crosses b f x y ∨ S.Ω.Crosses c e x y) :
    HasSocietyObstruction S := by
  classical
  let W : Set V := S.Ω.bar
  obtain ⟨L, _, hLset, hLfirst, hL⟩ :=
    S.Ω.exists_isClockwiseSeq_of_subset_bar (W := W) Subset.rfl (hA.1.2.2.1)
  let t : Fin L.length → V := fun i => L[i]
  have ht : S.Ω.IsClockwiseSeq (List.ofFn t) := List.ofFn_getElem.symm ▸ hL
  have hr {w : V} (hw : w ∈ S.Ω.bar) : ∃ i, t i = w := by
    have hwL : w ∈ L := by
      change w ∈ ({v | v ∈ L} : Set V)
      rwa [hLset]
    obtain ⟨i, hi, h⟩ := List.mem_iff_getElem.mp hwL
    exact ⟨⟨i, hi⟩, h⟩
  obtain ⟨i₀, rfl⟩ := hr hA.1.2.2.1
  obtain ⟨i₁, rfl⟩ := hr hB.1.2.2.1
  obtain ⟨i₂, rfl⟩ := hr hC.1.2.2.1
  obtain ⟨i₃, rfl⟩ := hr hA.1.2.2.2
  obtain ⟨i₄, rfl⟩ := hr hC.1.2.2.2
  obtain ⟨i₅, rfl⟩ := hr hB.1.2.2.2
  obtain ⟨j, rfl⟩ := hr hQ.1.2.2.1
  obtain ⟨k, rfl⟩ := hr hQ.1.2.2.2
  have hinj := List.nodup_ofFn.mp ht.1
  have hfirst : i₀ = ⟨0, Nat.zero_lt_of_lt i₀.isLt⟩ := hinj (hLfirst _).symm
  have lt_base {u v : Fin L.length} (h : S.Ω.IsClockwise3 (t i₀) (t u) (t v)) :
      i₀ < u ∧ u < v := by
    have hv : i₀ < v := by
      have hn : t v ≠ t i₀ := (List.nodup_cons.mp h.1).1.imp (by simp_all)
      have hv' : i₀.val ≠ v.val := fun he => hn (congrArg t (Fin.ext he).symm)
      rw [hfirst] at hv' ⊢
      exact Nat.pos_of_ne_zero (Ne.symm hv')
    refine (between_iff ht hv).mp ⟨⟨h.2.1 _ (by simp), ?_⟩, h⟩
    have hs := (List.nodup_cons.mp h.1).1
    have hs' := (List.nodup_cons.mp (List.nodup_cons.mp h.1).2).1
    simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hs hs'
    exact fun hx => hx.elim (fun he => hs.1 he.symm) hs'
  obtain ⟨_, hi₁₂⟩ := lt_base (u := i₁) (v := i₂) (hclock.sublist
    (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
  have hi₂₃ := (lt_base (u := i₂) (v := i₃) (hclock.sublist
    (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))).2
  have hi₃₄ := (lt_base (u := i₃) (v := i₄) (hclock.sublist
    (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))).2
  have hi₄₅ := (lt_base (u := i₄) (v := i₅) (hclock.sublist
    (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))).2

  have separated (j k : Fin L.length) (hjk : j < k)
      (hQ : IsBump S Q (t j) (t k))
      (hjump : S.Ω.Crosses (t i₁) (t i₅) (t j) (t k) ∨
        S.Ω.Crosses (t i₂) (t i₄) (t j) (t k)) : HasSocietyObstruction S := by
    have hBds : j ≠ i₁ ∧ k ≠ i₁ ∧ j ≠ i₅ ∧ k ≠ i₅ := by
      have h := Set.disjoint_left.mp (hd (show (3 : Fin 4) ≠ 1 by decide))
      exact ⟨fun e => h hQ.1.1.left_mem (e.symm ▸ hB.1.1.left_mem),
        fun e => h hQ.1.1.right_mem (e.symm ▸ hB.1.1.left_mem),
        fun e => h hQ.1.1.left_mem (e.symm ▸ hB.1.1.right_mem),
        fun e => h hQ.1.1.right_mem (e.symm ▸ hB.1.1.right_mem)⟩
    have hCds : j ≠ i₂ ∧ k ≠ i₂ ∧ j ≠ i₄ ∧ k ≠ i₄ := by
      have h := Set.disjoint_left.mp (hd (show (3 : Fin 4) ≠ 2 by decide))
      exact ⟨fun e => h hQ.1.1.left_mem (e.symm ▸ hC.1.1.left_mem),
        fun e => h hQ.1.1.right_mem (e.symm ▸ hC.1.1.left_mem),
        fun e => h hQ.1.1.left_mem (e.symm ▸ hC.1.1.right_mem),
        fun e => h hQ.1.1.right_mem (e.symm ▸ hC.1.1.right_mem)⟩
    have hAds : j ≠ i₀ ∧ k ≠ i₀ ∧ j ≠ i₃ ∧ k ≠ i₃ := by
      have h := Set.disjoint_left.mp (hd (show (3 : Fin 4) ≠ 0 by decide))
      exact ⟨fun e => h hQ.1.1.left_mem (e.symm ▸ hA.1.1.left_mem),
        fun e => h hQ.1.1.right_mem (e.symm ▸ hA.1.1.left_mem),
        fun e => h hQ.1.1.left_mem (e.symm ▸ hA.1.1.right_mem),
        fun e => h hQ.1.1.right_mem (e.symm ▸ hA.1.1.right_mem)⟩
    have hi₀j : i₀ < j := by
      have he : i₀.val = 0 := congrArg Fin.val hfirst
      have hn := Fin.val_ne_of_ne hAds.1
      omega
    have crossing {a b : Fin L.length} (hab : a < b)
        (h : S.Ω.Crosses (t a) (t b) (t j) (t k)) :
        (j < a ∧ a < k ∧ k < b) ∨ (a < j ∧ j < b ∧ b < k) := by
      rcases S.Ω.crosses_iff_interval.mp h with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · have hj := (between_iff ht hab).mp h₁
        have hk : ¬ (a < k ∧ k < b) := fun hk =>
          Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h₂ ((between_iff ht hab).mpr hk)
        have hne : k ≠ b := fun he => S.Ω.not_mem_interval_left _ _ (he ▸ h₂)
        have := Fin.val_ne_of_ne hne
        exact Or.inr ⟨hj.1, hj.2, by omega⟩
      · have hk := (between_iff ht hab).mp h₁
        have hj : ¬ (a < j ∧ j < b) := fun hj =>
          Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h₂ ((between_iff ht hab).mpr hj)
        have hne : j ≠ a := fun he => S.Ω.not_mem_interval_right _ _ (he ▸ h₂)
        have := Fin.val_ne_of_ne hne
        exact Or.inl ⟨by omega, hk.1, hk.2⟩
    have hcross := hjump.imp (crossing (hi₁₂.trans (hi₂₃.trans (hi₃₄.trans hi₄₅))))
      (crossing (hi₂₃.trans hi₃₄))
    have hcases :
        (j < i₁ ∧ i₁ < k ∧ k < i₂) ∨
        (j < i₁ ∧ i₂ < k ∧ k < i₃) ∨
        (j < i₁ ∧ i₃ < k ∧ k < i₅) ∨
        (i₁ < j ∧ j < i₂ ∧ i₂ < k ∧ k < i₃) ∨
        (i₁ < j ∧ j < i₂ ∧ i₃ < k ∧ k < i₄) ∨
        (i₁ < j ∧ j < i₃ ∧ i₅ < k) ∨
        (i₂ < j ∧ j < i₃ ∧ i₄ < k ∧ k < i₅) ∨
        (i₃ < j ∧ j < i₄ ∧ i₄ < k ∧ k < i₅) ∨
        (i₃ < j ∧ j < i₄ ∧ i₅ < k) ∨
        (i₄ < j ∧ j < i₅ ∧ i₅ < k) := by
      rcases hcross with (h | h) | (h | h)
      · rcases lt_or_gt_of_ne hAds.2.2.2 with hk | hk
        · rcases lt_or_gt_of_ne hCds.2.1 with hk' | hk'
          · exact Or.inl ⟨h.1, h.2.1, hk'⟩
          · exact Or.inr (Or.inl ⟨h.1, hk', hk⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨h.1, hk, h.2.2⟩))
      · rcases lt_or_gt_of_ne hAds.2.2.1 with hj | hj
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h.1, hj, h.2.2⟩)))))
        · rcases lt_or_gt_of_ne hCds.2.2.1 with hj' | hj'
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨hj, hj', h.2.2⟩))))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨hj', h.2.1, h.2.2⟩))))))))
      · rcases lt_or_gt_of_ne hAds.2.2.2 with hk | hk
        · rcases lt_or_gt_of_ne hBds.1 with hj | hj
          · exact Or.inr (Or.inl ⟨hj, h.2.1, hk⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, h.1, h.2.1, hk⟩)))
        · rcases lt_or_gt_of_ne hBds.1 with hj | hj
          · exact Or.inr (Or.inr (Or.inl ⟨hj, hk, h.2.2.trans hi₄₅⟩))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hj, h.1, hk, h.2.2⟩))))
      · rcases lt_or_gt_of_ne hAds.2.2.1 with hj | hj
        · rcases lt_or_gt_of_ne hBds.2.2.2 with hk | hk
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨h.1, hj, h.2.2, hk⟩))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨hi₁₂.trans h.1, hj, hk⟩)))))
        · rcases lt_or_gt_of_ne hBds.2.2.2 with hk | hk
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨hj, h.2.1, h.2.2, hk⟩)))))))
          · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inl ⟨hj, h.2.1, hk⟩))))))))
    let P : Fin 4 → Graph V E := ![A, B, C, Q]
    have distinct {m : ℕ} {ix : Fin m → Fin 4} (hinj : Function.Injective ix) :
        Pairwise fun i j => Disjoint V(P (ix i)) V(P (ix j)) :=
      fun _ _ h => hd (hinj.ne h)
    have cw {I : List (Fin L.length)} (hI : I.IsChain (· < ·)) :
        S.Ω.IsClockwiseSeq (I.map t) :=
      clockwise_map_of_increasing ht (List.isChain_iff_pairwise.mp hI)
    rcases hcases with h | h | h | h | h | h | h | h | h | h
    · refine gridlet_of_disjoint_bumps
        (u := ![t i₀, t j, t i₁, t i₂]) (v := ![t i₃, t k, t i₅, t i₄]) (P := P ∘ ![0, 3, 1, 2]) ?_
        (distinct (by decide)) (Or.inl ?_)
      · intro i
        fin_cases i
        · exact hA
        · exact hQ
        · exact hB
        · exact hC
      · exact cw (I := [i₀, j, i₁, k, i₂, i₃, i₄, i₅]) (by simp; omega)
    · refine gridlet_of_disjoint_bumps
        (u := ![t i₀, t j, t i₁, t i₂]) (v := ![t i₃, t k, t i₅, t i₄]) (P := P ∘ ![0, 3, 1, 2]) ?_
        (distinct (by decide)) (Or.inr ?_)
      · intro i
        fin_cases i
        · exact hA
        · exact hQ
        · exact hB
        · exact hC
      · exact cw (I := [i₀, j, i₁, i₂, k, i₃, i₄, i₅]) (by simp; omega)
    · refine three_crossed_bumps
        (u := ![t i₀, t j, t i₁]) (v := ![t i₃, t k, t i₅]) (P := P ∘ ![0, 3, 1]) ?_
        (distinct (by decide)) ?_
      · intro i
        fin_cases i
        · exact hA
        · exact hQ
        · exact hB
      · exact cw (I := [i₀, j, i₁, i₃, k, i₅]) (by simp; omega)
    · refine gridlet_of_disjoint_bumps
        (u := ![t i₄, t i₅, t i₀, t j]) (v := ![t i₂, t i₁, t i₃, t k]) (P := P ∘ ![2, 1, 0, 3]) ?_
        (distinct (by decide)) (Or.inl ?_)
      · intro i
        fin_cases i
        · exact swap_bump hC
        · exact swap_bump hB
        · exact hA
        · exact hQ
      · exact (cw (I := [i₀, i₁, j, i₂, k, i₃, i₄, i₅]) (by simp; omega)).append_comm
          (L₁ := [t i₀, t i₁, t j, t i₂, t k, t i₃]) (L₂ := [t i₄, t i₅])
    · refine three_crossed_bumps
        (u := ![t i₀, t j, t i₂]) (v := ![t i₃, t k, t i₄]) (P := P ∘ ![0, 3, 2]) ?_
        (distinct (by decide)) ?_
      · intro i
        fin_cases i
        · exact hA
        · exact hQ
        · exact hC
      · exact cw (I := [i₀, j, i₂, i₃, k, i₄]) (by simp; omega)
    · refine three_crossed_bumps
        (u := ![t i₀, t i₁, t j]) (v := ![t i₃, t i₅, t k]) (P := P ∘ ![0, 1, 3]) ?_
        (distinct (by decide)) ?_
      · intro i
        fin_cases i
        · exact hA
        · exact hB
        · exact hQ
      · exact cw (I := [i₀, i₁, j, i₃, i₅, k]) (by simp; omega)
    · refine three_crossed_bumps
        (u := ![t i₀, t i₂, t j]) (v := ![t i₃, t i₄, t k]) (P := P ∘ ![0, 2, 3]) ?_
        (distinct (by decide)) ?_
      · intro i
        fin_cases i
        · exact hA
        · exact hC
        · exact hQ
      · exact cw (I := [i₀, i₂, j, i₃, i₄, k]) (by simp; omega)
    · refine gridlet_of_disjoint_bumps
        (u := ![t i₃, t j, t i₄, t i₅]) (v := ![t i₀, t k, t i₂, t i₁]) (P := P ∘ ![0, 3, 2, 1]) ?_
        (distinct (by decide)) (Or.inl ?_)
      · intro i
        fin_cases i
        · exact swap_bump hA
        · exact hQ
        · exact swap_bump hC
        · exact swap_bump hB
      · exact (cw (I := [i₀, i₁, i₂, i₃, j, i₄, k, i₅]) (by simp; omega)).append_comm
          (L₁ := [t i₀, t i₁, t i₂]) (L₂ := [t i₃, t j, t i₄, t k, t i₅])
    · refine gridlet_of_disjoint_bumps
        (u := ![t i₃, t j, t i₄, t i₅]) (v := ![t i₀, t k, t i₂, t i₁]) (P := P ∘ ![0, 3, 2, 1]) ?_
        (distinct (by decide)) (Or.inr ?_)
      · intro i
        fin_cases i
        · exact swap_bump hA
        · exact hQ
        · exact swap_bump hC
        · exact swap_bump hB
      · exact (cw (I := [i₀, i₁, i₂, i₃, j, i₄, i₅, k]) (by simp; omega)).append_comm
          (L₁ := [t i₀, t i₁, t i₂]) (L₂ := [t i₃, t j, t i₄, t i₅, t k])
    · refine gridlet_of_disjoint_bumps
        (u := ![t i₁, t i₂, t i₃, t j]) (v := ![t i₅, t i₄, t i₀, t k]) (P := P ∘ ![1, 2, 0, 3]) ?_
        (distinct (by decide)) (Or.inl ?_)
      · intro i
        fin_cases i
        · exact hB
        · exact hC
        · exact swap_bump hA
        · exact hQ
      · exact (cw (I := [i₀, i₁, i₂, i₃, i₄, j, i₅, k]) (by simp; omega)).append_comm
          (L₁ := [t i₀]) (L₂ := [t i₁, t i₂, t i₃, t i₄, t j, t i₅, t k])

  rcases lt_trichotomy j k with h | h | h
  · exact separated j k h hQ hjump
  · exfalso
    subst k
    rcases hjump with h' | h'
    · rcases S.Ω.crosses_iff_interval.mp h' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha hb
    · rcases S.Ω.crosses_iff_interval.mp h' with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;>
        exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) ha hb
  · exact separated k j h (swap_bump hQ) (hjump.imp (·.swap_right) (·.swap_right))

private theorem exists_unused_bump {P : Fin 6 → Graph V E} {Q : Graph V E} {x y : V}
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hmeet : ∀ i, ¬ Disjoint V(Q) V(P i) → x ∈ V(P i) ∨ y ∈ V(P i)) (i : Fin 6) :
    ∃ j, j ≠ 0 ∧ j ≠ i ∧ Disjoint V(Q) V(P j) := by
  classical
  let F (v : V) := Finset.univ.filter fun j : Fin 6 => v ∈ V(P j)
  have hF (v : V) : (F v).card ≤ 1 := by
    apply Finset.card_le_one_iff.mpr
    intro j k hj hk
    by_contra h
    exact Set.disjoint_left.mp (hd h) (Finset.mem_filter.mp hj).2 (Finset.mem_filter.mp hk).2
  by_contra! hn
  have hall : (Finset.univ : Finset (Fin 6)) ⊆ insert 0 (insert i (F x ∪ F y)) := by
    intro j _
    by_cases h₀ : j = 0
    · exact Finset.mem_insert.mpr (Or.inl h₀)
    by_cases hi : j = i
    · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_insert.mpr (Or.inl hi)))
    have h := hmeet j (hn j h₀ hi)
    simp only [Finset.mem_insert, Finset.mem_union, F, Finset.mem_filter, Finset.mem_univ, true_and]
    exact Or.inr (Or.inr h)
  have hcard := Finset.card_le_card hall
  have h₁ := Finset.card_insert_le (a := (0 : Fin 6)) (s := insert i (F x ∪ F y))
  have h₂ := Finset.card_insert_le (a := i) (s := F x ∪ F y)
  have h₃ := Finset.card_union_le (F x) (F y)
  simp only [Finset.card_univ, Fintype.card_fin] at hcard
  have := hF x
  have := hF y
  omega

private theorem obstruction_of_ordered_jump
    {t : Fin 12 → V} {P : Fin 6 → Graph V E} {Q : Graph V E} {x y : V}
    (hc : S.Ω.IsClockwiseSeq (List.ofFn t))
    (hp : ∀ i, ExtLinkages.IsCleanBoundaryPath S (P i)
      (t (![0, 1, 2, 3, 4, 5] i)) (t (![6, 11, 10, 9, 8, 7] i)))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    {i j : Fin 6} (hi : 0 < i) (hij : i < j)
    (hQ : IsBump S Q x y) (h₀ : Disjoint V(Q) V(P 0))
    (hᵢ : Disjoint V(Q) V(P i)) (hⱼ : Disjoint V(Q) V(P j))
    (hcr : S.Ω.Crosses (t (![0, 1, 2, 3, 4, 5] i)) (t (![6, 11, 10, 9, 8, 7] i)) x y ∨
      S.Ω.Crosses (t (![0, 1, 2, 3, 4, 5] j)) (t (![6, 11, 10, 9, 8, 7] j)) x y) :
    HasSocietyObstruction S := by
  let u : Fin 6 → Fin 12 := ![0, 1, 2, 3, 4, 5]
  let v : Fin 6 → Fin 12 := ![6, 11, 10, 9, 8, 7]
  have hu (k : Fin 6) : (u k).val = k.val := by fin_cases k <;> rfl
  have hv (k : Fin 6) (hk : 0 < k) : (v k).val = 12 - k.val := by
    fin_cases k <;> first | exact (lt_irrefl _ hk).elim | rfl
  have hcc : S.Ω.IsClockwiseSeq [t 0, t (u i), t (u j), t 6, t (v j), t (v i)] := by
    have hvj := hv j (hi.trans hij)
    have hvi := hv i hi
    have hux := hu i
    have huy := hu j
    exact clockwise_map_of_increasing hc
      (I := [0, u i, u j, 6, v j, v i])
      (List.isChain_iff_pairwise.mp (by simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]; omega))
  have hB (k : Fin 6) : IsBump S (P k) (t (u k)) (t (v k)) := ⟨(hp k).1, (hp k).2.subset⟩
  apply obstruction_of_jump_and_two_bumps hcc (hB 0) (hB i) (hB j) hQ _ hcr
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first
    | exact (hab rfl).elim
    | exact hd hi.ne
    | exact hd hi.ne.symm
    | exact hd (hi.trans hij).ne
    | exact hd (hi.trans hij).ne.symm
    | exact hd hij.ne
    | exact hd hij.ne.symm
    | exact h₀
    | exact h₀.symm
    | exact hᵢ
    | exact hᵢ.symm
    | exact hⱼ
    | exact hⱼ.symm

/-- KNTW Lemma 4.4 for the six bumps of a clean leap. Coterminality is used
only through the fact that every ordinary bump met by the jump contains
one of its ends. -/
theorem obstruction_of_coterminal_jump {t : Fin 12 → V} {P : Fin 6 → Graph V E}
    {Q : Graph V E} {x y : V}
    (hc : S.Ω.IsClockwiseSeq (List.ofFn t))
    (hp : ∀ i, ExtLinkages.IsCleanBoundaryPath S (P i)
      (t (![0, 1, 2, 3, 4, 5] i)) (t (![6, 11, 10, 9, 8, 7] i)))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsBump S Q x y) (h₀ : Disjoint V(Q) V(P 0))
    (hmeet : ∀ i, ¬ Disjoint V(Q) V(P i) → x ∈ V(P i) ∨ y ∈ V(P i))
    {i : Fin 6} (hi : 0 < i) (hᵢ : Disjoint V(Q) V(P i))
    (hcr : S.Ω.Crosses (t (![0, 1, 2, 3, 4, 5] i)) (t (![6, 11, 10, 9, 8, 7] i)) x y) :
    HasSocietyObstruction S := by
  obtain ⟨j, hj, hji, hⱼ⟩ := exists_unused_bump hd hmeet i
  have hj₀ : 0 < j := lt_of_le_of_ne (Fin.zero_le j) hj.symm
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · exact obstruction_of_ordered_jump hc hp hd hj₀ hlt hQ h₀ hⱼ hᵢ (Or.inr hcr)
  · exact obstruction_of_ordered_jump hc hp hd hi hgt hQ h₀ hᵢ hⱼ (Or.inl hcr)

end Paper2.ExtKNTW18Leaps
