module

public import Paper2.ExtKNTW18
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- Positions of the two feet of a bump in the clockwise list of a leap. -/
def leapLeft {k : ℕ} (i : Fin (k + 1)) : Fin (2 * (k + 1)) :=
  ⟨i.val, by have := i.isLt; omega⟩

def leapRight {k : ℕ} (i : Fin (k + 1)) : Fin (2 * (k + 1)) :=
  ⟨if i = 0 then k + 1 else 2 * (k + 1) - i.val, by
    split
    · omega
    · have hi : 0 < i.val := Nat.pos_of_ne_zero fun h => by
        rename_i hne
        exact hne (Fin.ext h)
      omega⟩

/-- A leap of length `k` consists of a crossing bump at index zero and
`k` ordinary bumps with pairwise nested feet. -/
structure Leap (S : Society V E) (k : ℕ) where
  feet : Fin (2 * (k + 1)) → V
  path : Fin (k + 1) → Graph V E
  clockwise : S.Ω.IsClockwiseSeq (List.ofFn feet)
  bump : ∀ i, IsBump S (path i) (feet (leapLeft i)) (feet (leapRight i))
  disjoint : Pairwise fun i j => Disjoint V(path i) V(path j)

namespace Leap

variable {k : ℕ}

abbrev left (L : Leap S k) (i : Fin (k + 1)) : V := L.feet (leapLeft i)
abbrev right (L : Leap S k) (i : Fin (k + 1)) : V := L.feet (leapRight i)

theorem left_val (i : Fin (k + 1)) : (leapLeft i).val = i.val := rfl

theorem right_zero : (leapRight (0 : Fin (k + 1))).val = k + 1 := by
  simp [leapRight]

theorem right_val {i : Fin (k + 1)} (hi : i ≠ 0) :
    (leapRight i).val = 2 * (k + 1) - i.val := by
  simp [leapRight, hi]

theorem ofFive (h : ExtLinkages.LeapOfFive S) : Nonempty (Leap S 5) := by
  obtain ⟨t, P, ht, hP, hd⟩ := h
  refine ⟨⟨t, P, ht, ?_, hd⟩⟩
  intro i
  fin_cases i <;> exact ⟨(hP _).1, (hP _).2.subset⟩

end Leap

theorem clockwise_map_of_increasing {n : ℕ} {t : Fin n → V}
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

/-- Deleting ordinary bumps from a leap preserves the clockwise order
and the actual paths of the retained bumps. -/
theorem Leap.restrict {k m : ℕ} (L : Leap S k) (f : Fin (m + 1) → Fin (k + 1))
    (hf : StrictMono f) (hzero : f 0 = 0) :
    ∃ M : Leap S m, ∀ i, M.path i = L.path (f i) ∧
      M.left i = L.left (f i) ∧ M.right i = L.right (f i) := by
  let g (p : Fin (2 * (m + 1))) : Fin (2 * (k + 1)) :=
    if h : p.val < m + 1 then leapLeft (f ⟨p.val, h⟩)
    else if h' : p.val = m + 1 then leapRight 0
    else leapRight (f ⟨2 * (m + 1) - p.val, by have := p.isLt; omega⟩)
  have gl (i : Fin (m + 1)) : g (leapLeft i) = leapLeft (f i) := by
    have hi : (leapLeft i).val < m + 1 := i.isLt
    simp only [g, dite_eq_left hi]
    rfl
  have gr (i : Fin (m + 1)) : g (leapRight i) = leapRight (f i) := by
    by_cases hi : i = 0
    · subst i
      simp [g, Leap.right_zero, hzero]
    have hval := Leap.right_val hi
    have hpos : 0 < i.val := Nat.pos_of_ne_zero fun e => hi (Fin.ext e)
    have hsmall := i.isLt
    have hi₁ : ¬ (leapRight i).val < m + 1 := by omega
    have hi₂ : (leapRight i).val ≠ m + 1 := by omega
    simp only [g, dite_eq_right hi₁, dite_eq_right hi₂]
    congr 2
    apply Fin.ext
    change 2 * (m + 1) - (leapRight i).val = i.val
    omega
  have classify (p : Fin (2 * (m + 1))) :
      (∃ i, p = leapLeft i) ∨ ∃ i, p = leapRight i := by
    by_cases hp : p.val < m + 1
    · exact Or.inl ⟨⟨p.val, hp⟩, rfl⟩
    by_cases h : p.val = m + 1
    · exact Or.inr ⟨0, Fin.ext (h.trans Leap.right_zero.symm)⟩
    let i : Fin (m + 1) := ⟨2 * (m + 1) - p.val, by omega⟩
    have hi : i ≠ 0 := by
      intro e
      have hv := congrArg Fin.val e
      change 2 * (m + 1) - p.val = 0 at hv
      have := p.isLt
      omega
    exact Or.inr ⟨i, Fin.ext (by rw [Leap.right_val hi]; dsimp [i]; omega)⟩
  have ltr {d : ℕ} (i j : Fin (d + 1)) : leapLeft i < leapRight j := by
    change i.val < (leapRight j).val
    have hi := i.isLt
    have hj := j.isLt
    rcases eq_or_ne j 0 with rfl | h
    · simpa only [Leap.right_zero] using hi
    · rw [Leap.right_val h]
      omega
  have rightOrder {d : ℕ} {i j : Fin (d + 1)} (hi : i ≠ 0) (hj : j ≠ 0) :
      leapRight i < leapRight j ↔ j < i := by
    have hb := i.isLt
    have hb' := j.isLt
    simp only [Fin.lt_def, Leap.right_val hi, Leap.right_val hj]
    omega
  have rightFirst {d : ℕ} {i : Fin (d + 1)} (hi : i ≠ 0) : leapRight 0 < leapRight i := by
    have := i.isLt
    simp only [Fin.lt_def, Leap.right_zero, Leap.right_val hi]
    omega
  have hg : StrictMono g := by
    intro p q hpq
    rcases classify p with ⟨i, rfl⟩ | ⟨i, rfl⟩ <;> rcases classify q with ⟨j, rfl⟩ | ⟨j, rfl⟩
    · rw [gl, gl]
      exact hf hpq
    · rw [gl, gr]
      exact ltr _ _
    · exact ((ltr j i).not_gt hpq).elim
    · rw [gr, gr]
      have hj : j ≠ 0 := by
        rintro rfl
        by_cases hi : i = 0
        · exact hpq.ne (congrArg leapRight hi)
        · exact (rightFirst hi).not_gt hpq
      have hfne {i} (hi : i ≠ 0) : f i ≠ 0 := hzero ▸ hf.injective.ne hi
      by_cases hi : i = 0
      · subst i
        rw [hzero]
        exact rightFirst (hfne hj)
      · exact (rightOrder (hfne hi) (hfne hj)).mpr (hf ((rightOrder hi hj).mp hpq))
  have hclock : S.Ω.IsClockwiseSeq (List.ofFn (L.feet ∘ g)) := by
    rw [← List.map_ofFn]
    exact clockwise_map_of_increasing L.clockwise (List.pairwise_ofFn.mpr hg)
  refine ⟨⟨L.feet ∘ g, L.path ∘ f, hclock, ?_, fun _ _ h => L.disjoint (hf.injective.ne h)⟩, ?_⟩
  · intro i
    simpa only [Function.comp_apply, gl, gr] using L.bump (f i)
  · intro i
    exact ⟨rfl, congrArg L.feet (gl i), congrArg L.feet (gr i)⟩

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

private theorem strict_indices_of_clockwise {n m : ℕ} {t : Fin n → V}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) {f : Fin m → Fin n} (hm : 0 < m)
    (hzero : (f ⟨0, hm⟩).val = 0) (h : S.Ω.IsClockwiseSeq (List.ofFn (t ∘ f))) :
    StrictMono f := by
  intro i j hij
  let z : Fin m := ⟨0, hm⟩
  have hz : ∀ i : Fin m, z ≤ i := fun _ => Nat.zero_le _
  have hp : f z < f j := by
    have hfj : f j ≠ f z := fun e => ((hz i).trans_lt hij).ne'
      (List.nodup_ofFn.mp h.1 (congrArg t e))
    have hne := Fin.val_ne_of_ne hfj
    change (f z).val < (f j).val
    change (f z).val = 0 at hzero
    rw [hzero] at hne ⊢
    exact Nat.pos_of_ne_zero hne
  by_cases hi : i = z
  · simpa only [hi] using hp
  · have hin : t (f i) ∈ S.Ω.interval (t (f z)) (t (f j)) := by
      have hj : j.val < (List.ofFn (t ∘ f)).length := by simp
      simpa only [List.getElem_ofFn, Function.comp_apply] using
        S.Ω.mem_interval_of_lt h (lt_of_le_of_ne (hz i) (fun e => hi (Fin.ext e.symm))) hij hj
    exact ((between_iff ht hp).mp hin).2

/-- A foot may be moved anywhere in the open interval between its two
neighbours, including when this interval crosses the starting point of
the clockwise list. -/
theorem clockwise_replace_between {p x q y : V} {L M : List V}
    (hc : S.Ω.IsClockwiseSeq (L ++ p :: x :: q :: M))
    (hy : y ∈ S.Ω.interval p q) :
    S.Ω.IsClockwiseSeq (L ++ p :: y :: q :: M) := by
  classical
  have hp := hy.1.1
  have hc' : S.Ω.IsClockwiseSeq (p :: x :: q :: (M ++ L)) := by
    simpa only [List.cons_append] using hc.append_comm
  have hpbar : p ∈ S.Ω.bar := hc'.2.1 p (by simp)
  obtain ⟨B, _, hBset, hBfirst, hB⟩ :=
    S.Ω.exists_isClockwiseSeq_of_subset_bar (W := S.Ω.bar) Subset.rfl hpbar
  let t : Fin B.length → V := fun i => B[i]
  have ht : S.Ω.IsClockwiseSeq (List.ofFn t) := List.ofFn_getElem.symm ▸ hB
  have exists_index (z : V) (hz : z ∈ S.Ω.bar) : ∃ i, t i = z := by
    have hzB : z ∈ B := by
      change z ∈ ({v | v ∈ B} : Set V)
      rwa [hBset]
    obtain ⟨i, hi, hz'⟩ := List.mem_iff_getElem.mp hzB
    exact ⟨⟨i, hi⟩, hz'⟩
  have hpos : 0 < B.length := (exists_index p hpbar).elim fun i _ => Nat.zero_lt_of_lt i.isLt
  let rank (z : V) : Fin B.length :=
    if h : z ∈ S.Ω.bar then (exists_index z h).choose else ⟨0, hpos⟩
  have at_rank {z : V} (hz : z ∈ S.Ω.bar) : t (rank z) = z := by
    simpa only [rank, dite_eq_left hz] using (exists_index z hz).choose_spec
  have rp : (rank p).val = 0 := by
    have hfirst : t ⟨0, hpos⟩ = p := hBfirst hpos
    have he := (List.nodup_ofFn.mp ht.1) ((at_rank hpbar).trans hfirst.symm)
    exact congrArg Fin.val he
  let I := (p :: x :: q :: (M ++ L)).map rank
  have map_rank (Z : List V) (hZ : ∀ z ∈ Z, z ∈ S.Ω.bar) :
      (Z.map rank).map t = Z := by
    rw [List.map_map]
    induction Z with
    | nil => rfl
    | cons a tail ih =>
      rw [List.map_cons, ih (fun z hz => hZ z (List.mem_cons_of_mem _ hz))]
      rw [Function.comp_apply, at_rank (hZ _ (by simp))]
  have hI : I.Pairwise (· < ·) := by
    let f : Fin I.length → Fin B.length := fun i => I[i]
    have hf : List.ofFn (t ∘ f) = p :: x :: q :: (M ++ L) := by
      exact (List.ofFn_getElem_eq_map I t).trans (map_rank _ hc'.2.1)
    have hm := strict_indices_of_clockwise ht (f := f) (by simp [I]) (by simpa [I, f] using rp)
      (hf.symm ▸ (show S.Ω.IsClockwiseSeq (p :: x :: q :: (M ++ L)) from hc'))
    simpa only [show List.ofFn f = I from List.ofFn_getElem] using
      (List.pairwise_ofFn.mpr hm : (List.ofFn f).Pairwise (· < ·))
  have hI' : List.Pairwise (· < ·) (rank p :: rank y :: rank q :: (M ++ L).map rank) := by
    have hi := List.pairwise_cons.mp hI
    have hq := (List.pairwise_cons.mp hi.2).2
    have hpq : rank p < rank q := hi.1 _ (by simp)
    have hqbar := hc'.2.1 q (by simp)
    have hyq : t (rank y) ∈ S.Ω.interval (t (rank p)) (t (rank q)) := by
      simpa only [at_rank hp, at_rank hpbar, at_rank hqbar] using hy
    obtain ⟨hpy, hyq⟩ := (between_iff ht hpq).mp hyq
    refine List.pairwise_cons.mpr ⟨?_, List.pairwise_cons.mpr ⟨?_, hq⟩⟩
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hpy
      · exact hi.1 _ (List.mem_cons_of_mem _ hz)
    · intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact hyq
      · exact hyq.trans ((List.pairwise_cons.mp hq).1 z hz)
  have hm := clockwise_map_of_increasing ht hI'
  have he := map_rank (p :: y :: q :: (M ++ L)) (fun z hz => by
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hpbar
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hp
    exact hc'.2.1 z (List.mem_cons_of_mem p (List.mem_cons_of_mem x hz)))
  simp only [List.map_cons] at he
  simp only [List.map_cons] at hm
  rw [he] at hm
  exact (show S.Ω.IsClockwiseSeq ((p :: y :: q :: M) ++ L) from hm).append_comm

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

/-- A jump that avoids the crossing bump, the ordinary bump it crosses
and one other ordinary bump yields an obstruction. Only these three
bumps are retained, so the result also applies after dropping a bump. -/
theorem Leap.obstruction_of_jump {k : ℕ} (L : Leap S k)
    {Q : Graph V E} {x y : V} {i j : Fin (k + 1)} (hi : 0 < i) (hij : i < j)
    (hQ : IsBump S Q x y) (h₀ : Disjoint V(Q) V(L.path 0))
    (hᵢ : Disjoint V(Q) V(L.path i)) (hⱼ : Disjoint V(Q) V(L.path j))
    (hcr : S.Ω.Crosses (L.left i) (L.right i) x y ∨
      S.Ω.Crosses (L.left j) (L.right j) x y) :
    HasSocietyObstruction S := by
  have hcc : S.Ω.IsClockwiseSeq [L.left 0, L.left i, L.left j, L.right 0, L.right j, L.right i] :=
    clockwise_map_of_increasing L.clockwise
      (I := [leapLeft 0, leapLeft i, leapLeft j, leapRight 0, leapRight j, leapRight i])
      (List.isChain_iff_pairwise.mp (by
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        have hj := hi.trans hij
        have hbound := j.isLt
        simp only [Fin.lt_def, Leap.left_val, Leap.right_zero,
          Leap.right_val hi.ne', Leap.right_val hj.ne', Fin.val_zero] at *
        omega))
  apply obstruction_of_jump_and_two_bumps hcc (L.bump 0) (L.bump i) (L.bump j) hQ _ hcr
  intro a b hab
  fin_cases a <;> fin_cases b
  all_goals first
    | exact (hab rfl).elim
    | exact L.disjoint hi.ne
    | exact L.disjoint hi.ne.symm
    | exact L.disjoint (hi.trans hij).ne
    | exact L.disjoint (hi.trans hij).ne.symm
    | exact L.disjoint hij.ne
    | exact L.disjoint hij.ne.symm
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
  have hleft (i : Fin 6) : leapLeft i = (![0, 1, 2, 3, 4, 5] : Fin 6 → Fin 12) i := by
    fin_cases i <;> rfl
  have hright (i : Fin 6) : leapRight i = (![6, 11, 10, 9, 8, 7] : Fin 6 → Fin 12) i := by
    fin_cases i <;> rfl
  let L : Leap S 5 := ⟨t, P, hc, fun i => by
    rw [hleft, hright]
    exact ⟨(hp i).1, (hp i).2.subset⟩, hd⟩
  have he : S.Ω.Crosses (L.left i) (L.right i) x y := by
    simpa only [Leap.left, Leap.right, L, hleft, hright] using hcr
  obtain ⟨j, hj, hji, hⱼ⟩ := exists_unused_bump hd hmeet i
  have hj₀ : 0 < j := lt_of_le_of_ne (Fin.zero_le j) hj.symm
  rcases lt_or_gt_of_ne hji with hlt | hgt
  · exact L.obstruction_of_jump hj₀ hlt hQ h₀ hⱼ hᵢ (Or.inr he)
  · exact L.obstruction_of_jump hi hgt hQ h₀ hᵢ hⱼ (Or.inl he)

end Paper2.ExtKNTW18Leaps
