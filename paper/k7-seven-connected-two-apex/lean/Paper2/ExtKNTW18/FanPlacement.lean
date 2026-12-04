module

public import Paper2.ExtKNTW18.FanReroute
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section10e
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM09

variable {V E : Type} {S : Society V E}

private theorem clockwise_triple_of_increasing_indices {m : ℕ} {w : Fin m → V}
    (hw : S.Ω.IsClockwiseSeq (List.ofFn w)) {i j k : Fin m}
    (hij : i < j) (hjk : j < k) : S.Ω.IsClockwise3 (w i) (w j) (w k) := by
  let f : Fin 3 → Fin m := ![i, j, k]
  have hik := hij.trans hjk
  have hf : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  exact clockwise_sublist_of_strictMono hw hf

private theorem clockwise_triple_change_feet {m : ℕ} {u v w : Fin m → V}
    (h : ∀ a : Fin m → V, (∀ i, a i = u i ∨ a i = v i) → S.Ω.IsClockwiseSeq (List.ofFn a))
    (hw : ∀ i, w i = u i ∨ w i = v i) {i j k : Fin m}
    (hu : S.Ω.IsClockwise3 (u i) (u j) (u k)) : S.Ω.IsClockwise3 (w i) (w j) (w k) := by
  have hind {p q : Fin m} (he : u p ≠ u q) : p ≠ q := fun hp => he (congrArg u hp)
  obtain ⟨hij, hik, hjk, _⟩ := S.Ω.isClockwise3_iff.mp hu
  have neij := hind hij
  have neik := hind hik
  have nejk := hind hjk
  have rotate {a b c : V} (habc : S.Ω.IsClockwise3 a b c) : S.Ω.IsClockwise3 b c a :=
    (show S.Ω.IsClockwiseSeq ([a] ++ [b, c]) from habc).append_comm
  have exclusive {a b c : V} (habc : S.Ω.IsClockwise3 a b c)
      (hacb : S.Ω.IsClockwise3 a c b) : False := by
    have mem {p q r : V} (hpqr : S.Ω.IsClockwise3 p q r) : q ∈ S.Ω.interval p r := by
      obtain ⟨hpq, _, hqr, _, hq, _⟩ := S.Ω.isClockwise3_iff.mp hpqr
      exact ⟨⟨hq, fun he => he.elim hpq.symm hqr⟩, hpqr⟩
    exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) (mem habc)
      (mem (rotate hacb))
  have hu' := h u fun _ => Or.inl rfl
  have hw' := h w hw
  by_cases h₀ : i < j
  · by_cases h₁ : j < k
    · exact clockwise_triple_of_increasing_indices hw' h₀ h₁
    · have hkj := lt_of_le_of_ne (le_of_not_gt h₁) nejk.symm
      by_cases h₂ : i < k
      · exact (exclusive hu (clockwise_triple_of_increasing_indices hu' h₂ hkj)).elim
      · have hki := lt_of_le_of_ne (le_of_not_gt h₂) neik.symm
        exact rotate (clockwise_triple_of_increasing_indices hw' hki h₀)
  · have hji := lt_of_le_of_ne (le_of_not_gt h₀) neij.symm
    by_cases h₁ : i < k
    · exact (exclusive hu (rotate (clockwise_triple_of_increasing_indices hu' hji h₁))).elim
    · have hki := lt_of_le_of_ne (le_of_not_gt h₁) neik.symm
      by_cases h₂ : j < k
      · exact rotate (rotate (clockwise_triple_of_increasing_indices hw' h₂ hki))
      · have hkj := lt_of_le_of_ne (le_of_not_gt h₂) nejk.symm
        exact (exclusive hu (rotate (rotate (clockwise_triple_of_increasing_indices hu' hkj hji)))).elim

private theorem rank_of_selected_foot {m n : ℕ} {u v : Fin m → V} {t : Fin n → V}
    {rank : V → Fin n}
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t))
    (hr : ∀ i, t (rank (u i)) = u i ∧ t (rank (v i)) = v i)
    (h : ∀ a : Fin m → V, (∀ i, a i = u i ∨ a i = v i) → S.Ω.IsClockwiseSeq (List.ofFn a))
    {i j k : Fin m} (hij : rank (u i) < rank (u j)) (hjk : rank (u j) < rank (u k))
    {a : V} (ha : a = u j ∨ a = v j) :
    rank (u i) < rank a ∧ rank a < rank (u k) := by
  rcases ha with rfl | rfl
  · exact ⟨hij, hjk⟩
  · have hcw := clockwise_triple_of_increasing_indices ht hij hjk
    rw [(hr i).1, (hr j).1, (hr k).1] at hcw
    let w (l : Fin m) := if l = j then v l else u l
    have hw : ∀ l, w l = u l ∨ w l = v l := fun l => by
      by_cases he : l = j <;> simp [w, he]
    have hi : i ≠ j := fun he => (lt_irrefl _) (he ▸ hij)
    have hk : k ≠ j := fun he => (lt_irrefl _) (he ▸ hjk)
    have hcw' := clockwise_triple_change_feet h hw hcw
    simp only [w, hi, hk, ↓reduceIte] at hcw'
    have hmb : v j ∈ S.Ω.interval (u i) (u k) := by
      obtain ⟨hne₁, _, hne₂, _, hbar, _⟩ := S.Ω.isClockwise3_iff.mp hcw'
      exact ⟨⟨hbar, fun he => he.elim hne₁.symm hne₂⟩, hcw'⟩
    rw [← (hr i).1, ← (hr j).2, ← (hr k).1] at hmb
    exact (mem_interval_iff_indices ht (hij.trans hjk)).mp hmb

/-- Keep consecutive blades in an interval avoiding the marked boundary
vertices. The two end blades of a block supply the bounding interval, so
either choice of foot on every retained blade lies strictly inside it. -/
theorem subfan_interval_avoiding_marks {m p : ℕ} {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsFan S x y u v P Q) (I : Finset (Fin m)) (M : Finset V)
    (hm : (p + 2) * (I.card + M.card + 1) ≤ m) :
    ∃ (e : Fin p ↪o Fin m) (a b : V), a ∈ S.Ω.bar ∧ b ∈ S.Ω.bar ∧ a ≠ b ∧
      Disjoint (closedSocietyInterval S.Ω a b) (↑M : Set V) ∧
      (∀ j, e j ∉ I ∧ u (e j) ∈ S.Ω.interval a b ∧ v (e j) ∈ S.Ω.interval a b) ∧
      IsFan S x y (u ∘ e) (v ∘ e) (P ∘ e) (Q ∘ e) ∧
      ∀ f : Fin p → V, (∀ j, f j = u (e j) ∨ f j = v (e j)) →
        S.Ω.IsClockwiseSeq ([a] ++ List.ofFn f ++ [b]) := by
  classical
  let n := I.card + M.card + 1
  let ix (i : Fin n) (j : Fin (p + 2)) : Fin m :=
    ⟨(p + 2) * i.val + j.val, by
      have hi := Nat.mul_le_mul_left (p + 2) (Nat.succ_le_of_lt i.isLt)
      rw [Nat.mul_succ] at hi
      exact (Nat.add_lt_add_left j.isLt _).trans_le (hi.trans hm)⟩
  let first (i : Fin n) := ix i 0
  let last (i : Fin n) := ix i ⟨p + 1, by omega⟩
  have before {i j : Fin n} (hij : i < j) (k l : Fin (p + 2)) : ix i k < ix j l := by
    have hi := Nat.mul_le_mul_left (p + 2) (Nat.succ_le_of_lt hij)
    rw [Nat.mul_succ] at hi
    have hk := k.isLt
    change (p + 2) * i.val + k.val < (p + 2) * j.val + l.val
    omega
  have block (i : Fin n) : StrictMono (ix i) := fun _ _ hj => Nat.add_lt_add_left hj _
  have hu := h.2.1 u (fun _ => Or.inl rfl)
  have hu_inj := List.nodup_ofFn.mp hu.1
  have hu_bar (j : Fin m) := hu.2.1 _ (List.mem_ofFn.mpr ⟨j, rfl⟩)
  have hab (i : Fin n) : first i < last i :=
    block i (show (0 : Fin (p + 2)).val < p + 1 from Nat.succ_pos p)
  let J (i : Fin n) := closedSocietyInterval S.Ω (u (first i)) (u (last i))
  have in_gap {a b c : V} (h : S.Ω.IsClockwise3 a b c) : b ∈ S.Ω.interval a c := by
    obtain ⟨hab, _, hbc, _, hb, _⟩ := S.Ω.isClockwise3_iff.mp h
    exact ⟨⟨hb, fun he => he.elim hab.symm hbc⟩, h⟩
  have int_disjoint {i j : Fin n} (hij : i < j) : Disjoint (J i) (J j) := by
    have hbc : last i < first j := before hij _ _
    have h₁ := clockwise_triple_of_increasing_indices hu (hab i) hbc
    have h₂ := clockwise_triple_of_increasing_indices hu hbc (hab j)
    have h₃ := clockwise_triple_of_increasing_indices hu (hab i) (hbc.trans (hab j))
    have h₄ := clockwise_triple_of_increasing_indices hu ((hab i).trans hbc) (hab j)
    have outside {a b c : V} (hc : S.Ω.IsClockwise3 a b c) :
        a ∉ S.Ω.interval b c := fun h' => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap b c)
          h' (in_gap (S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate hc)))
    have hl₀ := outside h₄
    have hl₁ := outside h₂
    have hr₀ := outside (S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate h₁))
    have hr₁ := outside (S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate h₃))
    have hd := S.Ω.disjoint_interval_of_not_mem (hu_bar _) (hu_bar _)
      (hu_inj.ne ((hab i).trans hbc).ne) hl₀ hr₀
    apply Set.disjoint_left.mpr
    rintro w ((rfl | rfl) | hwi) ((he | he) | hwj)
    · exact hu_inj.ne ((hab i).trans hbc).ne he
    · exact hu_inj.ne (((hab i).trans hbc).trans (hab j)).ne he
    · exact hl₀ hwj
    · exact hu_inj.ne hbc.ne he
    · exact hu_inj.ne (hbc.trans (hab j)).ne he
    · exact hl₁ hwj
    · exact hr₀ (he ▸ hwi)
    · exact hr₁ (he ▸ hwi)
    · exact Set.disjoint_left.mp hd hwi hwj
  have good : ∃ i : Fin n, (∀ j, ix i j ∉ I) ∧ Disjoint (J i) (↑M : Set V) := by
    by_contra! hnone
    let K : Set (Fin m ⊕ V) := Sum.inl '' (↑I : Set (Fin m)) ∪ Sum.inr '' (↑M : Set V)
    let hit (i : Fin n) (z : Fin m ⊕ V) : Prop :=
      match z with
      | .inl l => l ∈ I ∧ ∃ j, l = ix i j
      | .inr w => w ∈ M ∧ w ∈ J i
    have pick (i : Fin n) : ∃ z, hit i z := by
      by_cases hi : ∀ j, ix i j ∉ I
      · obtain ⟨w, hw, hwM⟩ := Set.not_disjoint_iff.mp (hnone i hi)
        exact ⟨Sum.inr w, hwM, hw⟩
      · push Not at hi
        obtain ⟨j, hj⟩ := hi
        exact ⟨Sum.inl (ix i j), hj, ⟨j, rfl⟩⟩
    choose f hf using pick
    have hfK : range f ⊆ K := by
      rintro _ ⟨i, rfl⟩
      have hfi := hf i
      cases he : f i with
      | inl l => exact Or.inl ⟨l, (he ▸ hfi : hit i (Sum.inl l)).1, rfl⟩
      | inr w => exact Or.inr ⟨w, (he ▸ hfi : hit i (Sum.inr w)).1, rfl⟩
    have hinj : Function.Injective f := by
      suffices ∀ i j, i < j → f i ≠ f j by
        intro i j he
        rcases lt_trichotomy i j with hij | hij | hij
        · exact (this i j hij he).elim
        · exact hij
        · exact (this j i hij he.symm).elim
      intro i j hij he
      have hi := hf i
      have hj : hit j (f i) := he.symm ▸ hf j
      cases he' : f i with
      | inl l =>
        obtain ⟨_, k, hk⟩ := (he' ▸ hi : hit i (Sum.inl l))
        obtain ⟨_, l', hl⟩ := (he' ▸ hj : hit j (Sum.inl l))
        exact (before hij k l').ne (hk.symm.trans hl)
      | inr w =>
        exact Set.disjoint_left.mp (int_disjoint hij)
          (show hit i (Sum.inr w) from he' ▸ hi).2 (show hit j (Sum.inr w) from he' ▸ hj).2
    have hcard := ncard_le_ncard hfK ((I.finite_toSet.image _).union (M.finite_toSet.image _))
    rw [ncard_range_of_injective hinj, Nat.card_fin] at hcard
    have hK : K.ncard ≤ I.card + M.card := (ncard_union_le _ _).trans
      (Nat.add_le_add (by rw [ncard_image_of_injective _ Sum.inl_injective, ncard_coe_finset])
        (by rw [ncard_image_of_injective _ Sum.inr_injective, ncard_coe_finset]))
    dsimp only [n] at hcard
    omega
  obtain ⟨i, hi, hM⟩ := good
  let mid (j : Fin p) : Fin (p + 2) := ⟨j.val + 1, by have := j.isLt; omega⟩
  let e := OrderEmbedding.ofStrictMono (ix i ∘ mid) (fun _ _ hlt => block i (Nat.add_lt_add_right hlt 1))
  have hlo (j : Fin p) : first i < e j := block i (show 0 < (mid j).val from Nat.succ_pos _)
  have hhi (j : Fin p) : e j < last i := block i (show (mid j).val < p + 1 from Nat.add_lt_add_right j.isLt 1)
  have hfeet (j : Fin p) {w : V} (hw : w = u (e j) ∨ w = v (e j)) :
      w ∈ S.Ω.interval (u (first i)) (u (last i)) := by
    let f (l : Fin m) := if l = e j then w else u l
    have hf (l : Fin m) : f l = u l ∨ f l = v l := by
      by_cases hl : l = e j
      · subst l
        simpa [f] using hw
      · simp [f, hl]
    have htr := clockwise_triple_of_increasing_indices (h.2.1 f hf) (hlo j) (hhi j)
    exact in_gap (by simpa [f, (hlo j).ne, (hhi j).ne.symm] using htr)
  have clock (f : Fin p → V) (hf : ∀ j, f j = u (e j) ∨ f j = v (e j)) :
      S.Ω.IsClockwiseSeq ([u (first i)] ++ List.ofFn f ++ [u (last i)]) := by
    let w := Function.extend e f u
    have hw (j : Fin p) : w (e j) = f j := e.injective.extend_apply f u j
    have hw' (l : Fin m) : w l = u l ∨ w l = v l := by
      by_cases he : ∃ j, e j = l
      · obtain ⟨j, rfl⟩ := he
        rw [hw]
        exact hf j
      · exact Or.inl (Function.extend_apply' f u l he)
    have hfst : w (first i) = u (first i) :=
      Function.extend_apply' f u _ (fun ⟨j, hj⟩ => (hlo j).ne hj.symm)
    have hlst : w (last i) = u (last i) :=
      Function.extend_apply' f u _ (fun ⟨j, hj⟩ => (hhi j).ne hj)
    have he : ∀ j : Fin p, ix i (mid j) = e j := fun _ => rfl
    have hs := clockwise_sublist_of_strictMono (h.2.1 w hw') (block i)
    unfold Function.comp at hs
    rw [List.ofFn_succ, List.ofFn_succ_last] at hs
    change S.Ω.IsClockwiseSeq (w (first i) :: List.ofFn (fun j : Fin p => w (ix i (mid j))) ++ [w (last i)]) at hs
    simpa only [he, hw, hfst, hlst, List.singleton_append] using hs
  refine ⟨e, _, _, hu_bar _, hu_bar _, hu_inj.ne (hab i).ne, hM,
    fun j => ⟨hi _, hfeet j (Or.inl rfl), hfeet j (Or.inr rfl)⟩, ?_, clock⟩
  refine ⟨h.1, fun f hf => (clock f hf).sublist ?_, fun j => h.2.2.1 (e j),
    fun _ _ hne => h.2.2.2 (e.injective.ne hne)⟩
  exact (List.sublist_append_left _ _).trans (List.sublist_cons_self _ _)

/-- A large fan with interior hubs has a turtle whenever a cross survives
the deletion of both hubs. -/
theorem hasTurtle_of_large_interior_fan_of_cross_avoiding_hubs {m : ℕ} {x y : V}
    {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (h : IsFan S x y u v P Q) (hm : 45 ≤ m) (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    (hcross : ∃ A B, ((S.deleteBarVertex x).deleteBarVertex y).IsCross A B) :
    HasTurtle S := by
  classical
  obtain ⟨A, B, a, b, c, d, I, hA, hB, hAB, hC, _, hI, havoid⟩ :=
    fan_cross_avoiding_most_blades h hcross
  have placement {A B : Graph V E} {a b c d : V}
      (hA : ExtLinkages.IsCleanBoundaryPath S A a c) (hB : ExtLinkages.IsCleanBoundaryPath S B b d)
      (hAB : Disjoint V(A) V(B)) (hC : S.Ω.IsClockwiseSeq [a, b, c, d])
      (havoid : ∀ i ∉ I, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i))) : HasTurtle S := by
    have hubar (i : Fin m) : u i ∈ S.Ω.bar :=
      (h.2.1 u fun _ => Or.inl rfl).2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have hvbar (i : Fin m) : v i ∈ S.Ω.bar :=
      (h.2.1 v fun _ => Or.inr rfl).2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
    have ha : a ∈ S.Ω.bar := hC.2.1 _ (by simp)
    have hb : b ∈ S.Ω.bar := hC.2.1 _ (by simp)
    have hc : c ∈ S.Ω.bar := hC.2.1 _ (by simp)
    have hd : d ∈ S.Ω.bar := hC.2.1 _ (by simp)
    obtain ⟨n, t, ht, htr, hta⟩ := clockwise_enum_from ha
    let rank (w : V) : Fin (n + 1) := if hw : w ∈ S.Ω.bar then
      (show w ∈ range t from htr.symm ▸ hw).choose else 0
    have at_rank {w : V} (hw : w ∈ S.Ω.bar) : t (rank w) = w := by
      unfold rank
      rw [dite_eq_left hw]
      exact (show w ∈ range t from htr.symm ▸ hw).choose_spec
    have rank_inj {p q : V} (hp : p ∈ S.Ω.bar) (hq : q ∈ S.Ω.bar)
        (he : rank p = rank q) : p = q := by rw [← at_rank hp, ← at_rank hq, he]
    have ra : rank a = 0 := List.nodup_ofFn.mp ht.1 ((at_rank ha).trans hta.symm)
    have rab : rank a < rank b := by
      rw [ra]
      exact lt_of_le_of_ne (Fin.zero_le _) fun he =>
        (List.nodup_cons.mp hC.1).1 (rank_inj ha hb (ra.trans he) ▸ List.mem_cons_self)
    have rbc : rank b < rank c := by
      apply zero_index_clockwise_lt ht
      rw [hta, at_rank hb, at_rank hc]
      exact hC.sublist (by simp)
    have rcd : rank c < rank d := by
      apply zero_index_clockwise_lt ht
      rw [hta, at_rank hc, at_rank hd]
      exact hC.sublist (by simp)
    let K := Finset.univ \ I
    have hK : 40 < K.card := by
      have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ I)
      rw [Finset.card_univ, Fintype.card_fin] at he
      change K.card + I.card = m at he
      omega
    have outI {i : Fin m} (hi : i ∈ K) : i ∉ I := (Finset.mem_sdiff.mp hi).2
    have avoids {i : Fin m} (hi : i ∈ K) {w : V} (hwb : w ∈ S.Ω.bar)
        (hw : w ∈ V(A) ∪ V(B)) : rank (u i) ≠ rank w := by
      intro he
      exact Set.disjoint_left.mp (havoid i (outI hi)) hw
        (Or.inl (rank_inj (hubar i) hwb he ▸ (h.2.2.1 i).1.right_mem))
    let gap (i : Fin m) : Fin 4 :=
      if rank (u i) < rank b then 0 else if rank (u i) < rank c then 1
      else if rank (u i) < rank d then 2 else 3
    obtain ⟨g, _, hg⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := K) (t := Finset.univ) (f := gap) (fun _ _ => Finset.mem_univ _)
      (by simpa using hK : (Finset.univ : Finset (Fin 4)).card * 10 < K.card)
    let L := K.filter fun i => gap i = g
    let T := L.image fun i => rank (u i)
    have hT : 11 ≤ T.card := by
      have huinj := List.nodup_ofFn.mp (h.2.1 u fun _ => Or.inl rfl).1
      dsimp only [T, L]
      rw [Finset.card_image_of_injective _ (fun i j he => huinj (rank_inj (hubar i) (hubar j) he))]
      omega
    let e := T.orderEmbOfCardLe hT
    have pick (j : Fin 11) : ∃ i ∈ L, rank (u i) = e j :=
      Finset.mem_image.mp (T.orderEmbOfCardLe_mem hT j)
    choose f hf he using pick
    have hfK (j : Fin 11) : f j ∈ K := (Finset.mem_filter.mp (hf j)).1
    have hfGap (j : Fin 11) : gap (f j) = g := (Finset.mem_filter.mp (hf j)).2
    have hfOrder {i j : Fin 11} (hij : i < j) :
        rank (u (f i)) < rank (u (f j)) := by rw [he, he]; exact e.strictMono hij
    let lower (i : Fin 5) : Fin 11 := ⟨2 * i.val, by omega⟩
    let middle (i : Fin 5) : Fin 11 := ⟨2 * i.val + 1, by omega⟩
    let upper (i : Fin 5) : Fin 11 := ⟨2 * i.val + 2, by omega⟩
    let p := f ∘ middle
    have bounds (i : Fin 5) {z : V} (hz : z = u (p i) ∨ z = v (p i)) :
        rank (u (f (lower i))) < rank z ∧ rank z < rank (u (f (upper i))) :=
      rank_of_selected_foot ht (fun j => ⟨at_rank (hubar j), at_rank (hvbar j)⟩) h.2.1
        (hfOrder (show lower i < middle i by simp [lower, middle]))
        (hfOrder (show middle i < upper i by simp [middle, upper])) hz
    have ordered {i j : Fin 5} (hij : i < j) {z z' : V}
        (hz : z = u (p i) ∨ z = v (p i)) (hz' : z' = u (p j) ∨ z' = v (p j)) :
        rank z < rank z' := by
      have hle : upper i ≤ lower j := by
        change 2 * i.val + 2 ≤ 2 * j.val
        omega
      have hle' : rank (u (f (upper i))) ≤ rank (u (f (lower j))) := by
        rw [he, he]
        exact e.monotone hle
      exact (bounds i hz).2.trans (hle'.trans_lt (bounds j hz').1)
    have clock (l : List V) (hbar : ∀ w ∈ l, w ∈ S.Ω.bar)
        (horder : l.Pairwise (fun z z' => rank z < rank z')) : S.Ω.IsClockwiseSeq l := by
      let F (i : Fin l.length) := rank (l.get i)
      have hF : StrictMono F := fun i j hij =>
        List.pairwise_iff_getElem.mp horder _ _ i.isLt j.isLt hij
      have hw : ∀ i : Fin l.length, t (F i) = l.get i := fun i => at_rank (hbar _ (List.get_mem l i))
      simpa only [Function.comp_def, hw, List.ofFn_get] using clockwise_sublist_of_strictMono ht hF
    have mixed (w : Fin 5 → V) (hw : ∀ i, w i = u (p i) ∨ w i = v (p i)) :
        (∀ z ∈ List.ofFn w, z ∈ S.Ω.bar) ∧
          (List.ofFn w).Pairwise (fun z z' => rank z < rank z') := by
      refine ⟨?_, List.pairwise_iff_getElem.mpr ?_⟩
      · intro z hz
        obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hz
        exact (hw i).elim (fun he => he.symm ▸ hubar _) (fun he => he.symm ▸ hvbar _)
      · intro i j hi hj hij
        simp only [List.length_ofFn] at hi hj
        simpa only [List.getElem_ofFn] using ordered (show (⟨i, hi⟩ : Fin 5) < ⟨j, hj⟩ from hij)
          (hw ⟨i, hi⟩) (hw ⟨j, hj⟩)
    have hp : Function.Injective p := by
      intro i j he
      rcases lt_trichotomy i j with hlt | hEq | hlt
      · exact ((ne_of_lt (ordered hlt (Or.inl rfl) (Or.inl rfl))) (congrArg (rank ∘ u) he)).elim
      · exact hEq
      · exact ((ne_of_lt (ordered hlt (Or.inl rfl) (Or.inl rfl))) (congrArg (rank ∘ u) he.symm)).elim
    have hsubfan : IsFan S x y (u ∘ p) (v ∘ p) (P ∘ p) (Q ∘ p) :=
      ⟨h.1, fun w hw => clock _ (mixed w hw).1 (mixed w hw).2,
        fun i => h.2.2.1 (p i), fun _ _ hne => h.2.2.2 (fun he => hne (hp he))⟩
    let tail := [v (p 0), u (p 1), v (p 2), u (p 3), v (p 4)]
    have htbar : ∀ w ∈ tail, w ∈ S.Ω.bar := by simp [tail, hubar, hvbar]
    have htorder : tail.Pairwise (fun z z' => rank z < rank z') := by
      let w : Fin 5 → V := ![v (p 0), u (p 1), v (p 2), u (p 3), v (p 4)]
      have hw (i : Fin 5) : w i = u (p i) ∨ w i = v (p i) := by
        fin_cases i <;> simp [w]
      exact (mixed w hw).2
    have hdsub : ∀ i, Disjoint (V(A) ∪ V(B)) (V(P (p i)) ∪ V(Q (p i))) :=
      fun i => havoid _ (outI (hfK (middle i)))
    have clean_symm {G : Graph V E} {w z : V} (hG : ExtLinkages.IsCleanBoundaryPath S G w z) :
        ExtLinkages.IsCleanBoundaryPath S G z w :=
      ⟨Society.IsOmegaPathWithEnds.symm S hG.1, hG.2.trans (pair_comm _ _)⟩
    have lt_left {j : Fin 11} : rank a < rank (u (f j)) :=
      lt_of_le_of_ne (ra ▸ Fin.zero_le _) (fun he => avoids (hfK j) ha (Or.inl hA.1.1.left_mem) he.symm)
    have window (j : Fin 11) :
        (g = 0 → rank a < rank (u (f j)) ∧ rank (u (f j)) < rank b) ∧
        (g = 1 → rank b < rank (u (f j)) ∧ rank (u (f j)) < rank c) ∧
        (g = 2 → rank c < rank (u (f j)) ∧ rank (u (f j)) < rank d) ∧
        (g = 3 → rank d < rank (u (f j))) := by
      have hj := hfGap j
      have hna : rank a < rank (u (f j)) := lt_left
      have hnb := avoids (hfK j) hb (Or.inr hB.1.1.left_mem)
      have hnc := avoids (hfK j) hc (Or.inl hA.1.1.right_mem)
      have hnd := avoids (hfK j) hd (Or.inr hB.1.1.right_mem)
      unfold gap at hj
      split_ifs at hj <;> subst g <;> omega
    have gap_bounds (i : Fin 5) {z : V} (hz : z = u (p i) ∨ z = v (p i)) :
        (g = 0 → rank a < rank z ∧ rank z < rank b) ∧
        (g = 1 → rank b < rank z ∧ rank z < rank c) ∧
        (g = 2 → rank c < rank z ∧ rank z < rank d) ∧
        (g = 3 → rank d < rank z) := by
      obtain ⟨hlo, hhi⟩ := bounds i hz
      obtain ⟨l0, l1, l2, l3⟩ := window (lower i)
      obtain ⟨u0, u1, u2, _⟩ := window (upper i)
      exact ⟨fun h0 => ⟨(l0 h0).1.trans hlo, hhi.trans (u0 h0).2⟩,
        fun h1 => ⟨(l1 h1).1.trans hlo, hhi.trans (u1 h1).2⟩,
        fun h2 => ⟨(l2 h2).1.trans hlo, hhi.trans (u2 h2).2⟩,
        fun h3 => (l3 h3).trans hlo⟩
    have tail_bounds (z : V) (hz : z ∈ tail) :
        (g = 0 → rank a < rank z ∧ rank z < rank b) ∧
        (g = 1 → rank b < rank z ∧ rank z < rank c) ∧
        (g = 2 → rank c < rank z ∧ rank z < rank d) ∧
        (g = 3 → rank d < rank z) := by
      simp only [tail, List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl | rfl
      · exact gap_bounds 0 (Or.inr rfl)
      · exact gap_bounds 1 (Or.inl rfl)
      · exact gap_bounds 2 (Or.inr rfl)
      · exact gap_bounds 3 (Or.inl rfl)
      · exact gap_bounds 4 (Or.inr rfl)
    have splice (L R : List V) (hLR : L ++ R = [a, b, c, d])
        (hL : ∀ w ∈ L, ∀ z ∈ tail, rank w < rank z)
        (hR : ∀ z ∈ tail, ∀ w ∈ R, rank z < rank w) :
        S.Ω.IsClockwiseSeq ((L ++ tail) ++ R) := by
      have hpair : (L ++ R).Pairwise (fun w z => rank w < rank z) := by
        rw [hLR]
        simp [rab, rbc, rcd, rab.trans rbc, rbc.trans rcd, (rab.trans rbc).trans rcd]
      obtain ⟨hLorder, hRorder, hLRorder⟩ := List.pairwise_append.mp hpair
      apply clock
      · intro w hw
        rcases List.mem_append.mp hw with hw | hw
        · rcases List.mem_append.mp hw with hw | hw
          · exact hC.2.1 _ (hLR ▸ List.mem_append_left _ hw)
          · exact htbar _ hw
        · exact hC.2.1 _ (hLR ▸ List.mem_append_right _ hw)
      · refine List.pairwise_append.mpr
          ⟨List.pairwise_append.mpr ⟨hLorder, htorder, hL⟩, hRorder, ?_⟩
        intro w hw z hz
        exact (List.mem_append.mp hw).elim (fun hw => hLRorder w hw z hz)
          (fun hw => hR w hw z hz)
    fin_cases g
    · have H := splice [a] [b, c, d] rfl (by
        intro w hw z hz
        rw [List.mem_singleton.mp hw]
        exact ((tail_bounds z hz).1 rfl).1) (by
        intro z hz w hw
        have e := ((tail_bounds z hz).1 rfl).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw₁ | hw₂ | hw₃ <;> subst w
        exacts [e, e.trans rbc, e.trans (rbc.trans rcd)])
      exact hasTurtle_of_fan_with_clean_cross hsubfan hx hy hB (clean_symm hA) hAB.symm
        (fun i => union_comm V(B) V(A) ▸ hdsub i)
        (show S.Ω.IsClockwiseSeq ([b, c, d, a] ++ tail) from H.append_comm).append_comm
    · have H := splice [a, b] [c, d] rfl (by
        intro w hw z hz
        have e := ((tail_bounds z hz).2.1 rfl).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw₁ | hw₂ <;> subst w
        exacts [rab.trans e, e]) (by
        intro z hz w hw
        have e := ((tail_bounds z hz).2.1 rfl).2
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw₁ | hw₂ <;> subst w
        exacts [e, e.trans rcd])
      exact hasTurtle_of_fan_with_clean_cross hsubfan hx hy (clean_symm hA) (clean_symm hB) hAB hdsub
        (show S.Ω.IsClockwiseSeq ([c, d, a, b] ++ tail) from H.append_comm).append_comm
    · have H := splice [a, b, c] [d] rfl (by
        intro w hw z hz
        have e := ((tail_bounds z hz).2.2.1 rfl).1
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hw₁ | hw₂ | hw₃ <;> subst w
        exacts [(rab.trans rbc).trans e, rbc.trans e, e]) (by
        intro z hz w hw
        rw [List.mem_singleton.mp hw]
        exact ((tail_bounds z hz).2.2.1 rfl).2)
      exact hasTurtle_of_fan_with_clean_cross hsubfan hx hy (clean_symm hB) hA hAB.symm
        (fun i => union_comm V(B) V(A) ▸ hdsub i)
        (show S.Ω.IsClockwiseSeq ([d, a, b, c] ++ tail) from H.append_comm).append_comm
    · have H := splice [a, b, c, d] [] rfl (by
        intro w hw z hz
        have e := (tail_bounds z hz).2.2.2 rfl
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with hwa | hwb | hwc | hwd <;> subst w
        exacts [((rab.trans rbc).trans rcd).trans e, (rbc.trans rcd).trans e, rcd.trans e, e])
        (fun _ _ _ hw => (List.not_mem_nil hw).elim)
      rw [List.append_nil] at H
      exact hasTurtle_of_fan_with_clean_cross hsubfan hx hy hA hB hAB hdsub H.append_comm
  rcases hC with hC | hC
  · exact placement hA hB hAB hC havoid
  · exact placement
      ⟨Society.IsOmegaPathWithEnds.symm S hB.1, hB.2.trans (pair_comm _ _)⟩
      ⟨Society.IsOmegaPathWithEnds.symm S hA.1, hA.2.trans (pair_comm _ _)⟩ hAB.symm hC
      (fun i hi => union_comm V(B) V(A) ▸ havoid i hi)

end Paper2.ExtKNTW18
