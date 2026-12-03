module

public import Paper2.ExtKNTW18.Windmills
public import Paper2.ExtKNTW18.BoundaryWindmills
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section10e
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM09

variable {V E : Type} {S : Society V E}

private theorem clockwise_sublist_of_strictMono {Ω : CyclicPerm V} {n m : ℕ}
    {t : Fin n → V} (hc : Ω.IsClockwiseSeq (List.ofFn t))
    {f : Fin m → Fin n} (hf : StrictMono f) :
    Ω.IsClockwiseSeq (List.ofFn (t ∘ f)) := by
  apply hc.sublist
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  let e := ((Fin.castOrderIso (List.length_ofFn (f := t ∘ f))).toOrderEmbedding.trans
      (OrderEmbedding.ofStrictMono f hf)).trans
        (Fin.castOrderIso (List.length_ofFn (f := t)).symm).toOrderEmbedding
  exact ⟨e, fun i => by simp only [List.get_ofFn]; rfl⟩

private theorem windmill_pair_order {m : ℕ} {x : V} {u z v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q) {i j : Fin m} (hij : i < j) :
    S.Ω.IsClockwiseSeq [u i, z i, v i, u j, z j, v j] := by
  let f : Fin 2 → Fin m := ![i, j]
  have hf : StrictMono f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  let T (i : Fin m) : List V := [u i, z i, v i]
  have hs : (List.ofFn (T ∘ f)).Sublist (List.ofFn T) := by
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    let e := ((Fin.castOrderIso (List.length_ofFn (f := T ∘ f))).toOrderEmbedding.trans
        (OrderEmbedding.ofStrictMono f hf)).trans
          (Fin.castOrderIso (List.length_ofFn (f := T)).symm).toOrderEmbedding
    exact ⟨e, fun i => by simp only [List.get_ofFn]; rfl⟩
  exact h.2.1.sublist hs.flatten

private theorem windmill_vane_order {m : ℕ} {x : V} {u z v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q) (i : Fin m) :
    S.Ω.IsClockwiseSeq [u i, z i, v i] := by
  apply h.2.1.sublist
  have hs : [[u i, z i, v i]].Sublist (List.ofFn fun j => [u j, z j, v j]) :=
    List.singleton_sublist.mpr (List.mem_ofFn.mpr ⟨i, rfl⟩)
  exact hs.flatten

private theorem clockwise_enum_from {Ω : CyclicPerm V} {a : V} (ha : a ∈ Ω.bar) :
    ∃ (n : ℕ) (t : Fin (n + 1) → V), Ω.IsClockwiseSeq (List.ofFn t) ∧
      range t = Ω.bar ∧ t 0 = a := by
  obtain ⟨L, _, hLset, hhead, hcw⟩ := Ω.exists_isClockwiseSeq_of_subset_bar Subset.rfl ha
  cases L with
  | nil => exact (List.not_mem_nil (hLset.symm ▸ ha)).elim
  | cons b L =>
    let t : Fin (L.length + 1) → V := (b :: L).get
    have hlist : List.ofFn t = b :: L := List.ofFn_get _
    refine ⟨L.length, t, hlist.symm ▸ hcw, ?_, ?_⟩
    · rw [← hLset, ← hlist]
      ext w
      exact ⟨fun ⟨i, hi⟩ => List.mem_ofFn.mpr ⟨i, hi⟩, List.mem_ofFn.mp⟩
    · simpa [t] using hhead

private theorem mem_interval_iff_indices {Ω : CyclicPerm V} {n : ℕ} {t : Fin n → V}
    (hc : Ω.IsClockwiseSeq (List.ofFn t)) {i j k : Fin n} (hik : i < k) :
    t j ∈ Ω.interval (t i) (t k) ↔ i < j ∧ j < k := by
  have gap {a b c : Fin n} (hab : a < b) (hbc : b < c) : t b ∈ Ω.interval (t a) (t c) := by
    have hcl : c.val < (List.ofFn t).length := by simpa only [List.length_ofFn] using c.isLt
    simpa only [List.getElem_ofFn] using Ω.mem_interval_of_lt hc hab hbc hcl
  refine ⟨fun hv => ⟨?_, ?_⟩, fun h => gap h.1 h.2⟩
  · by_contra! hj
    rcases hj.lt_or_eq with hj | rfl
    · exact Set.disjoint_left.mp (Ω.disjoint_interval_swap _ _) hv
        (Ω.mem_interval_rotate_left (Ω.mem_interval_rotate_left (gap hj hik)))
    · exact hv.1.2 (Or.inl rfl)
  · by_contra! hj
    rcases hj.lt_or_eq with hj | rfl
    · exact Set.disjoint_left.mp (Ω.disjoint_interval_swap _ _) hv
        (Ω.mem_interval_rotate_left (gap hik hj))
    · exact hv.1.2 (Or.inr rfl)

private theorem zero_index_clockwise_lt {Ω : CyclicPerm V} {n : ℕ} {t : Fin (n + 1) → V}
    (hc : Ω.IsClockwiseSeq (List.ofFn t)) {i j : Fin (n + 1)}
    (h : Ω.IsClockwise3 (t 0) (t i) (t j)) : i < j := by
  have hi : 0 < i := by
    by_contra! hi
    have he := le_antisymm hi (Fin.zero_le i)
    subst i
    exact (Ω.isClockwise3_iff.mp h).1 rfl
  have hji : t i ∈ Ω.interval (t 0) (t j) := ⟨⟨(Ω.isClockwise3_iff.mp h).2.2.2.2.1,
    fun he => he.elim (Ω.isClockwise3_iff.mp h).1.symm (Ω.isClockwise3_iff.mp h).2.2.1⟩, h⟩
  by_contra! hji'
  rcases hji'.lt_or_eq with hji' | rfl
  · have hj : 0 < j := by
      by_contra! hj
      have he := le_antisymm hj (Fin.zero_le j)
      subst j
      exact (Ω.isClockwise3_iff.mp h).2.1 rfl
    have hm := (mem_interval_iff_indices hc hi).mpr ⟨hj, hji'⟩
    exact Set.disjoint_left.mp (Ω.disjoint_interval_swap _ _) hji
      (Ω.mem_interval_rotate_left hm)
  · exact hji.1.2 (Or.inr rfl)

private theorem windmill_starts_separate {m : ℕ} {x : V} {u z v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q) {i j : Fin m} (hij : i ≠ j) :
    u i ∉ S.Ω.interval (u j) (v j) ∧ u j ∉ S.Ω.interval (u i) (v i) := by
  have aux {i j : Fin m} (hij : i < j) :
      u i ∉ S.Ω.interval (u j) (v j) ∧ u j ∉ S.Ω.interval (u i) (v i) := by
    have ht := windmill_pair_order h hij
    have c₁ : S.Ω.IsClockwise3 (u i) (u j) (v j) := ht.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    have c₂ : S.Ω.IsClockwise3 (u i) (v i) (u j) := ht.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
    have h₁ : u i ∈ S.Ω.interval (v j) (u j) := by
      have h3 := S.Ω.isClockwise3_iff.mp (S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate c₁))
      exact ⟨⟨h3.2.2.2.2.1, fun h => h.elim h3.1.symm h3.2.2.1 ⟩,
        S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate c₁)⟩
    have h₂ : u j ∈ S.Ω.interval (v i) (u i) := by
      have h3 := S.Ω.isClockwise3_iff.mp (S.Ω.isClockwise3_rotate c₂)
      exact ⟨⟨h3.2.2.2.2.1, fun h => h.elim h3.1.symm h3.2.2.1⟩,
        S.Ω.isClockwise3_rotate c₂⟩
    exact ⟨fun hm => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h₁ hm,
      fun hm => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h₂ hm⟩
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact aux hlt
  · exact (aux hgt).symm

private theorem pairwise_windmill_intervals {m : ℕ} {x : V} {u z v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q) :
    Pairwise fun i j => Disjoint (S.Ω.interval (u i) (v i)) (S.Ω.interval (u j) (v j)) := by
  intro i j hij
  have hu (r : Fin m) : u r ∈ (V(P r) ∪ V(Q r)) \ {x} :=
    ⟨Or.inl (h.2.2.1 r).1.1.1.left_mem, fun he => (h.2.2.1 r).2.1 (he ▸ (h.2.2.1 r).1.1.1.left_mem)⟩
  have hne : u i ≠ u j := fun he => Set.disjoint_left.mp (h.2.2.2 hij) (hu i) (he.symm ▸ hu j)
  exact S.Ω.disjoint_interval_of_not_mem (h.2.2.1 i).1.1.2.2.1 (h.2.2.1 j).1.1.2.2.1 hne
    (windmill_starts_separate h hij).1 (windmill_starts_separate h hij).2

private theorem exterior_cross_of_windmill {m : ℕ} {x : V} {u z v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q)
    {W : Set V} (hW : W ⊆ S.Ω.bar) (hm : 17 + W.ncard ≤ m) {A B : Graph V E} {a b c d : V}
    (hA : ExtLinkages.IsCleanBoundaryPath S A a c) (hB : ExtLinkages.IsCleanBoundaryPath S B b d)
    (hAB : Disjoint V(A) V(B)) (hcw : S.Ω.IsClockwiseSeq [a, b, c, d])
    (I : Finset (Fin m)) (hI : I.card ≤ 4)
    (hh : ∀ i ∉ I, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i))) :
    ∃ (A' B' : Graph V E) (a' b' c' d' : V) (f : Fin 3 → Fin m),
      ExtLinkages.IsCleanBoundaryPath S A' a' c' ∧ ExtLinkages.IsCleanBoundaryPath S B' b' d' ∧
      Disjoint V(A') V(B') ∧ Function.Injective f ∧
      (∀ i, Disjoint (V(A') ∪ V(B')) (V(P (f i)) ∪ V(Q (f i)))) ∧
      (∀ i, Disjoint W (S.Ω.interval (u (f i)) (v (f i)))) ∧
      S.Ω.IsClockwiseSeq [a', b', c', d',
        u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1), u (f 2), z (f 2), v (f 2)] := by
  classical
  let feet : Set V := {a, b, c, d}
  have hbar : feet ⊆ S.Ω.bar := by
    rintro w (rfl | rfl | rfl | rfl) <;> exact hcw.2.1 _ (by simp)
  have hfeet : feet.ncard ≤ 4 := by
    have hl := ncard_insert_le a ({b, c, d} : Set V)
    have hm := ncard_insert_le b ({c, d} : Set V)
    have hr := ncard_insert_le c ({d} : Set V)
    rw [ncard_singleton] at hr
    change ({a, b, c, d} : Set V).ncard ≤ 4
    omega
  let J := Finset.univ.filter fun i => ((feet ∪ W) ∩ S.Ω.interval (u i) (v i)).Nonempty
  let K := Finset.univ \ (I ∪ J)
  have hJ : J.card ≤ 4 + W.ncard := by
    have pick : ∀ i : J, ∃ w, w ∈ (feet ∪ W) ∩ S.Ω.interval (u i) (v i) :=
      fun i => (Finset.mem_filter.mp i.property).2
    choose f hf using pick
    have hinj : Function.Injective f := by
      intro i j he
      apply Subtype.ext
      by_contra hn
      exact Set.disjoint_left.mp (pairwise_windmill_intervals h hn) (hf i).2 (he.symm ▸ (hf j).2)
    rw [← Fintype.card_coe, ← Nat.card_eq_fintype_card, ← ncard_range_of_injective hinj]
    exact (ncard_le_ncard (range_subset_iff.mpr fun i => (hf i).1)
      (S.Ω.finite_bar.subset (union_subset hbar hW))).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add_right hfeet _))
  have hK : 9 ≤ K.card := by
    have hb := Finset.card_union_le I J
    have he := Finset.card_sdiff_add_card_eq_card (Finset.subset_univ (I ∪ J))
    rw [Finset.card_univ, Fintype.card_fin] at he
    change K.card + (I ∪ J).card = m at he
    omega
  obtain ⟨n, t, ht, htr, hat⟩ := clockwise_enum_from (hbar (Or.inl rfl))
  let rank (w : V) : Fin (n + 1) := if hw : w ∈ S.Ω.bar then
    (show w ∈ range t from htr.symm ▸ hw).choose else 0
  have at_rank {w : V} (hw : w ∈ S.Ω.bar) : t (rank w) = w := by
    unfold rank
    rw [dite_eq_left hw]
    exact (show w ∈ range t from htr.symm ▸ hw).choose_spec
  have tinj := List.nodup_ofFn.mp ht.1
  have rank_inj {p q : V} (hp : p ∈ S.Ω.bar) (hq : q ∈ S.Ω.bar)
      (he : rank p = rank q) : p = q := by
    rw [← at_rank hp, ← at_rank hq, he]
  have ra : rank a = 0 := tinj ((at_rank (hbar (Or.inl rfl))).trans hat.symm)
  have mem_bar (i : Fin m) : u i ∈ S.Ω.bar ∧ z i ∈ S.Ω.bar ∧ v i ∈ S.Ω.bar := by
    have hv := (windmill_vane_order h i).2.1
    exact ⟨hv _ (by simp), hv _ (by simp), hv _ (by simp)⟩
  have rb' : b ∈ S.Ω.bar := hcw.2.1 _ (by simp)
  have rc' : c ∈ S.Ω.bar := hcw.2.1 _ (by simp)
  have rd' : d ∈ S.Ω.bar := hcw.2.1 _ (by simp)
  have rbpos : 0 < rank b := by
    have hne : a ≠ b := fun he => (List.nodup_cons.mp hcw.1).1 (he ▸ List.mem_cons_self)
    exact lt_of_le_of_ne (Fin.zero_le _) (fun he => hne (rank_inj (hbar (Or.inl rfl)) rb' (ra.trans he)))
  have rbc : rank b < rank c := by
    apply zero_index_clockwise_lt ht
    rw [hat, at_rank rb', at_rank rc']
    exact hcw.sublist (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
      exact List.Sublist.slnil)
  have rcd : rank c < rank d := by
    apply zero_index_clockwise_lt ht
    rw [hat, at_rank rc', at_rank rd']
    exact hcw.sublist (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
      exact List.Sublist.slnil)
  have outI {i : Fin m} (hi : i ∈ K) : i ∉ I :=
    fun hin => (Finset.mem_sdiff.mp hi).2 (Finset.mem_union_left _ hin)
  have noFoot {i : Fin m} (hi : i ∈ K) {w : V} (hw : w ∈ feet) :
      w ∉ V(P i) := by
    apply Set.disjoint_left.mp (hh i (outI hi)) _ ∘ Or.inl
    rcases hw with rfl | rfl | rfl | rfl
    · exact Or.inl hA.1.1.left_mem
    · exact Or.inr hB.1.1.left_mem
    · exact Or.inl hA.1.1.right_mem
    · exact Or.inr hB.1.1.right_mem
  have noInterval {i : Fin m} (hi : i ∈ K) {w : V} (hw : w ∈ feet ∪ W) :
      w ∉ S.Ω.interval (u i) (v i) := fun hmem => (Finset.mem_sdiff.mp hi).2
    (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, w, hw, hmem⟩))
  have positions {i : Fin m} (hi : i ∈ K) :
      0 < rank (u i) ∧ rank (u i) < rank (z i) ∧ rank (z i) < rank (v i) := by
    have ⟨hu, hz, hv⟩ := mem_bar i
    have hp := (h.2.2.1 i).1.1
    have hpos : 0 < rank (u i) :=
      lt_of_le_of_ne (Fin.zero_le _) (fun he =>
        noFoot hi (Or.inl rfl) ((rank_inj (hbar (Or.inl rfl)) hu (ra.trans he)).symm ▸ hp.1.left_mem))
    have hvpos : 0 < rank (v i) :=
      lt_of_le_of_ne (Fin.zero_le _) (fun he =>
        noFoot hi (Or.inl rfl) ((rank_inj (hbar (Or.inl rfl)) hv (ra.trans he)).symm ▸ hp.1.right_mem))
    have huv : rank (u i) < rank (v i) := by
      by_contra! hn
      rcases hn.lt_or_eq with hlt | he
      · have ha' := (mem_interval_iff_indices ht hpos).mpr ⟨hvpos, hlt⟩
        rw [hat, at_rank hu, at_rank hv] at ha'
        exact noInterval hi (Or.inl (Or.inl rfl))
          (S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_rotate_left ha'))
      · exact hp.2.1 (rank_inj hu hv he.symm)
    have hz' : z i ∈ S.Ω.interval (u i) (v i) := by
      refine ⟨⟨hz, ?_⟩, windmill_vane_order h i⟩
      have hh := S.Ω.isClockwise3_iff.mp (windmill_vane_order h i)
      exact fun he => he.elim hh.1.symm hh.2.2.1
    rw [← at_rank hu, ← at_rank hv, ← at_rank hz] at hz'
    exact ⟨hpos, (mem_interval_iff_indices ht huv).mp hz'⟩
  have before {i : Fin m} (hi : i ∈ K) {w : V} (hw : w ∈ feet)
      (hlt : rank (u i) < rank w) : rank (v i) < rank w := by
    have ⟨hu, _, hv⟩ := mem_bar i
    have huv := (positions hi).2.1.trans (positions hi).2.2
    by_contra! hn
    rcases hn.lt_or_eq with hlt' | he
    · have hh := (mem_interval_iff_indices ht huv).mpr ⟨hlt, hlt'⟩
      rw [at_rank hu, at_rank hv, at_rank (hbar hw)] at hh
      exact noInterval hi (Or.inl hw) hh
    · exact noFoot hi hw ((rank_inj (hbar hw) hv he).symm ▸ (h.2.2.1 i).1.1.1.right_mem)
  have behind {i : Fin m} (hi : i ∈ K) {w : V} (hw : w ∈ feet)
      (hn : ¬ rank (u i) < rank w) : rank w < rank (u i) := by
    refine lt_of_le_of_ne (le_of_not_gt hn) (fun he => ?_)
    exact noFoot hi hw ((rank_inj (hbar hw) (mem_bar i).1 he).symm ▸ (h.2.2.1 i).1.1.1.left_mem)
  let gap (i : Fin m) : Fin 4 :=
    if rank (u i) < rank b then 0 else if rank (u i) < rank c then 1
    else if rank (u i) < rank d then 2 else 3
  obtain ⟨g, _, hg⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (s := K) (t := Finset.univ) (f := gap) (fun _ _ => Finset.mem_univ _)
    (by simp only [Finset.card_univ, Fintype.card_fin]; omega : (Finset.univ : Finset (Fin 4)).card * 2 < K.card)
  let L := K.filter fun i => gap i = g
  let K' := L.image fun i => rank (u i)
  have uinj : Function.Injective u := by
    intro i j he
    by_contra hne
    have hu' (r : Fin m) : u r ∈ (V(P r) ∪ V(Q r)) \ {x} :=
      ⟨Or.inl (h.2.2.1 r).1.1.1.left_mem, fun he => (h.2.2.1 r).2.1 (he ▸ (h.2.2.1 r).1.1.1.left_mem)⟩
    exact Set.disjoint_left.mp (h.2.2.2 hne) (hu' i) (he.symm ▸ hu' j)
  have hinj : Function.Injective (fun i => rank (u i)) :=
    fun {i j} he => uinj (rank_inj (mem_bar i).1 (mem_bar j).1 he)
  have hK' : 3 ≤ K'.card := by
    dsimp only [K', L]
    rw [Finset.card_image_of_injective _ hinj]
    omega
  let e := K'.orderEmbOfCardLe hK'
  have pick (a : Fin 3) : ∃ i ∈ L, rank (u i) = e a :=
    Finset.mem_image.mp (K'.orderEmbOfCardLe_mem hK' a)
  choose f hf he using pick
  have hfK (a : Fin 3) : f a ∈ K := (Finset.mem_filter.mp (hf a)).1
  have hfGap (a : Fin 3) : gap (f a) = g := (Finset.mem_filter.mp (hf a)).2
  have order {p q : Fin 3} (hpq : p < q) : rank (v (f p)) < rank (u (f q)) := by
    have hlt : rank (u (f p)) < rank (u (f q)) := by rw [he, he]; exact e.strictMono hpq
    have hp := positions (hfK p)
    have hq := positions (hfK q)
    by_contra! hn
    rcases hn.lt_or_eq with hlt' | ht'
    · have huv := (mem_interval_iff_indices ht (hp.2.1.trans hp.2.2)).mpr ⟨hlt, hlt'⟩
      rw [at_rank (mem_bar (f q)).1, at_rank (mem_bar (f p)).1, at_rank (mem_bar (f p)).2.2] at huv
      have hne : f p ≠ f q := fun he => (lt_irrefl _) (he ▸ hlt)
      exact (windmill_starts_separate h hne).2 huv
    · have ht' : v (f p) = u (f q) := rank_inj (mem_bar (f p)).2.2 (mem_bar (f q)).1 ht'.symm
      have hvp := (h.2.2.1 (f p)).1.1.1.right_mem
      have huq := (h.2.2.1 (f q)).1.1.1.left_mem
      have hne : f p ≠ f q := fun he => (lt_irrefl _) (he ▸ hlt)
      have hn : v (f p) ≠ x := fun he => (h.2.2.1 (f p)).2.1 (he ▸ hvp)
      exact Set.disjoint_left.mp (h.2.2.2 hne) ⟨Or.inl hvp, hn⟩ ⟨Or.inl (ht'.symm ▸ huq), hn⟩
  let L₀ := [u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1), u (f 2), z (f 2), v (f 2)]
  have hpos₀ := positions (hfK 0)
  have hpos₁ := positions (hfK 1)
  have hpos₂ := positions (hfK 2)
  have h₀₁ : rank (v (f 0)) < rank (u (f 1)) := order (by decide)
  have h₁₂ : rank (v (f 1)) < rank (u (f 2)) := order (by decide)
  have hclock (L : List V) (hL : ∀ a ∈ L, a ∈ S.Ω.bar)
      (hO : L.Pairwise (fun a b => rank a < rank b)) : S.Ω.IsClockwiseSeq L := by
    let F (i : Fin L.length) := rank (L.get i)
    have hF : StrictMono F := by
      intro i j hij
      exact List.pairwise_iff_getElem.mp hO _ _ i.isLt j.isLt hij
    have hw : ∀ i : Fin L.length, t (F i) = L.get i :=
      fun i => at_rank (hL _ (List.get_mem L i))
    simpa only [Function.comp_def, hw, List.ofFn_get] using clockwise_sublist_of_strictMono ht hF
  have hsel {A' B' : Graph V E} {a' b' c' d' : V}
      (hA' : ExtLinkages.IsCleanBoundaryPath S A' a' c')
      (hB' : ExtLinkages.IsCleanBoundaryPath S B' b' d')
      (hD : Disjoint V(A') V(B')) (hE : V(A') ∪ V(B') = V(A) ∪ V(B))
      (hc' : S.Ω.IsClockwiseSeq ([a', b', c', d'] ++ L₀)) :
      ∃ (A'' B'' : Graph V E) (a'' b'' c'' d'' : V) (g : Fin 3 → Fin m),
        ExtLinkages.IsCleanBoundaryPath S A'' a'' c'' ∧ ExtLinkages.IsCleanBoundaryPath S B'' b'' d'' ∧
        Disjoint V(A'') V(B'') ∧ Function.Injective g ∧
        (∀ i, Disjoint (V(A'') ∪ V(B'')) (V(P (g i)) ∪ V(Q (g i)))) ∧
        (∀ i, Disjoint W (S.Ω.interval (u (g i)) (v (g i)))) ∧
        S.Ω.IsClockwiseSeq [a'', b'', c'', d'', u (g 0), z (g 0), v (g 0),
          u (g 1), z (g 1), v (g 1), u (g 2), z (g 2), v (g 2)] := by
    have finj : Function.Injective f := by
      intro i j he'
      have hr : rank (u (f i)) = rank (u (f j)) := congrArg (rank ∘ u) he'
      rw [he, he] at hr
      exact e.injective hr
    refine ⟨A', B', a', b', c', d', f, hA', hB', hD, finj, ?_, ?_, hc'⟩
    · intro i
      rw [hE]
      exact hh _ (outI (hfK i))
    · exact fun i => Set.disjoint_left.mpr fun _ hw hv => noInterval (hfK i) (Or.inr hw) hv
  obtain ⟨hu₀, hz₀, hv₀⟩ := mem_bar (f 0)
  obtain ⟨hu₁, hz₁, hv₁⟩ := mem_bar (f 1)
  obtain ⟨hu₂, hz₂, hv₂⟩ := mem_bar (f 2)
  have habar : a ∈ S.Ω.bar := hcw.2.1 _ (by simp)
  have symm {H : Graph V E} {x y : V} (h : ExtLinkages.IsCleanBoundaryPath S H x y) :
      ExtLinkages.IsCleanBoundaryPath S H y x :=
    ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _)⟩
  have gap₀ (i : Fin m) : gap i = 0 ↔ rank (u i) < rank b := by
    by_cases hb : rank (u i) < rank b <;> by_cases hc : rank (u i) < rank c <;>
      by_cases hd : rank (u i) < rank d <;> simp [gap, hb, hc, hd]
  have gap₁ (i : Fin m) : gap i = 1 ↔ ¬rank (u i) < rank b ∧ rank (u i) < rank c := by
    by_cases hb : rank (u i) < rank b <;> by_cases hc : rank (u i) < rank c <;>
      by_cases hd : rank (u i) < rank d <;> simp [gap, hb, hc, hd]
  have gap₂ (i : Fin m) : gap i = 2 ↔ ¬rank (u i) < rank c ∧ rank (u i) < rank d := by
    by_cases hb : rank (u i) < rank b <;> by_cases hc : rank (u i) < rank c <;>
      by_cases hd : rank (u i) < rank d <;> simp [gap, hb, hc, hd] ; omega
  have gap₃ (i : Fin m) : gap i = 3 ↔ ¬rank (u i) < rank d := by
    by_cases hb : rank (u i) < rank b <;> by_cases hc : rank (u i) < rank c <;>
      by_cases hd : rank (u i) < rank d <;> simp [gap, hb, hc, hd] <;> omega
  fin_cases g
  · have hvb : rank (v (f 2)) < rank b := by
      apply before (hfK 2) (Or.inr (Or.inl rfl))
      exact (gap₀ _).mp (hfGap 2)
    have hC : S.Ω.IsClockwiseSeq ([a] ++ L₀ ++ [b, c, d]) := by
      apply hclock
      · simp [L₀, habar, hu₀, hz₀, hv₀, hu₁, hz₁, hv₁, hu₂, hz₂, hv₂, rb', rc', rd']
      · simp only [L₀, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies,
          implies_true, and_true]
        omega
    have hC' : S.Ω.IsClockwiseSeq (([a] ++ L₀) ++ [b, c, d]) := hC
    exact hsel hB (symm hA) hAB.symm (union_comm _ _) hC'.append_comm
  · have hbq : rank b < rank (u (f 0)) := by
      apply behind (hfK 0) (Or.inr (Or.inl rfl))
      exact ((gap₁ _).mp (hfGap 0)).1
    have hvc : rank (v (f 2)) < rank c := by
      apply before (hfK 2) (Or.inr (Or.inr (Or.inl rfl)))
      exact ((gap₁ _).mp (hfGap 2)).2
    have hC : S.Ω.IsClockwiseSeq (([a, b] ++ L₀) ++ [c, d]) := by
      apply hclock
      · simp [L₀, habar, hu₀, hz₀, hv₀, hu₁, hz₁, hv₁, hu₂, hz₂, hv₂, rb', rc', rd']
      · simp only [L₀, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
        omega
    exact hsel (symm hA) (symm hB) hAB rfl hC.append_comm
  · have hcq : rank c < rank (u (f 0)) := by
      apply behind (hfK 0) (Or.inr (Or.inr (Or.inl rfl)))
      exact ((gap₂ _).mp (hfGap 0)).1
    have hvd : rank (v (f 2)) < rank d := by
      apply before (hfK 2) (Or.inr (Or.inr (Or.inr rfl)))
      exact ((gap₂ _).mp (hfGap 2)).2
    have hC : S.Ω.IsClockwiseSeq (([a, b, c] ++ L₀) ++ [d]) := by
      apply hclock
      · simp [L₀, habar, hu₀, hz₀, hv₀, hu₁, hz₁, hv₁, hu₂, hz₂, hv₂, rb', rc', rd']
      · simp only [L₀, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
        omega
    exact hsel (symm hB) hA hAB.symm (union_comm _ _) hC.append_comm
  · have hdq : rank d < rank (u (f 0)) := by
      apply behind (hfK 0) (Or.inr (Or.inr (Or.inr rfl)))
      exact (gap₃ _).mp (hfGap 0)
    have hC : S.Ω.IsClockwiseSeq ([a, b, c, d] ++ L₀) := by
      apply hclock
      · simp [L₀, habar, hu₀, hz₀, hv₀, hu₁, hz₁, hv₁, hu₂, hz₂, hv₂, rb', rc', rd']
      · simp only [L₀, List.cons_append, List.nil_append, List.pairwise_cons, List.mem_cons,
          List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, List.Pairwise.nil, false_implies, implies_true, and_true]
        omega
    exact hsel hA hB hAB rfl hC

private theorem exists_exterior_cross_of_windmill {m : ℕ} {x : V} {u z v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q)
    (hc : S.IsKConnected 5) (hnr : ¬ IsNearlyRural S)
    {W : Set V} (hW : W ⊆ S.Ω.bar) (hm : 17 + W.ncard ≤ m) :
    ∃ (A B : Graph V E) (a b c d : V) (f : Fin 3 → Fin m),
      ExtLinkages.IsCleanBoundaryPath S A a c ∧ ExtLinkages.IsCleanBoundaryPath S B b d ∧
      Disjoint V(A) V(B) ∧ Function.Injective f ∧
      (∀ i, Disjoint (V(A) ∪ V(B)) (V(P (f i)) ∪ V(Q (f i)))) ∧
      (∀ i, Disjoint W (S.Ω.interval (u (f i)) (v (f i)))) ∧
      S.Ω.IsClockwiseSeq [a, b, c, d,
        u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1), u (f 2), z (f 2), v (f 2)] := by
  obtain ⟨A, B, a, b, c, d, I, hA, hB, hAB, hC, _, hI, hdis⟩ :=
    windmill_cross_avoiding_most_vanes h hc hnr
  rcases hC with hC | hC
  · exact exterior_cross_of_windmill h hW hm hA hB hAB hC I hI hdis
  · have hC' : S.Ω.IsClockwiseSeq [a, d, c, b] :=
      hC.append_comm (L₁ := [d, c, b]) (L₂ := [a])
    exact exterior_cross_of_windmill h hW hm hA
      ⟨Society.IsOmegaPathWithEnds.symm S hB.1, hB.2.trans (pair_comm _ _)⟩ hAB hC' I hI hdis

/-- The interior-hub windmill case of the bounded-depth classification.
Four vanes can meet the clean cross, at most four more straddle a foot of
that cross, and three of the remaining vanes lie in one gap. -/
theorem nearlyRural_or_turtle_of_large_interior_windmill {m : ℕ} {x : V}
    {u z v : Fin m → V} {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q)
    (hc : S.IsKConnected 5) (hx : x ∉ S.Ω.bar) (hm : 17 ≤ m) :
    IsNearlyRural S ∨ HasTurtle S := by
  by_cases hr : IsNearlyRural S
  · exact Or.inl hr
  · apply Or.inr
    obtain ⟨A, B, a, b, c, d, f, hA, hB, hAB, hf, hdis, _, hC⟩ :=
      exists_exterior_cross_of_windmill h hc hr (empty_subset _) (by simpa using hm)
    have hC' : S.Ω.IsClockwiseSeq ([a, b, c, d] ++
        [u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1), u (f 2), z (f 2), v (f 2)]) := hC
    apply hasTurtle_of_windmill_with_clean_cross h hx (hf.ne (by decide : (0 : Fin 3) ≠ 1))
      (hf.ne (by decide : (1 : Fin 3) ≠ 2)) hA hB hAB
    · rintro _ (rfl | rfl | rfl)
      · exact hdis 0
      · exact hdis 1
      · exact hdis 2
    · apply hC'.append_comm.sublist
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil

local macro "windmill_sublist" : tactic =>
  `(tactic| repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
    exact List.Sublist.slnil)

local macro "ranked_windmill " proof:ident : tactic =>
  `(tactic| refine $proof _ ?_ ?_ <;>
    first
    | (intro w hw
       simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hw
       simp only [List.mem_cons, List.not_mem_nil, or_false]
       tauto)
    | (apply List.IsChain.pairwise
       simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
         and_true]
       repeat' constructor
       all_goals first | assumption | omega))

set_option maxHeartbeats 2000000 in
private theorem boundary_obstruction_of_ordered_vanes {m : ℕ} {x : V}
    {u z v : Fin m → V} {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q)
    (hx : x ∈ S.Ω.bar) {A B : Graph V E} {a b c d : V} {f : Fin 3 → Fin m}
    (hA : ExtLinkages.IsCleanBoundaryPath S A a c)
    (hB : ExtLinkages.IsCleanBoundaryPath S B b d) (hAB : Disjoint V(A) V(B))
    (hf : Function.Injective f) (hdis : ∀ i, Disjoint (V(A) ∪ V(B)) (V(P (f i)) ∪ V(Q (f i))))
    (havoid : x ∉ S.Ω.interval (u (f 1)) (v (f 1)))
    (hC : S.Ω.IsClockwiseSeq [a, b, c, d,
      u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1), u (f 2), z (f 2), v (f 2)]) :
    HasSocietyObstruction S := by
  classical
  have ha := hA.1.2.2.1
  obtain ⟨n, t, ht, htr, hat⟩ := clockwise_enum_from ha
  have hrank : ∃ rank : V → Fin (n + 1), ∀ {w}, w ∈ S.Ω.bar → t (rank w) = w := by
    refine ⟨fun w => if hw : w ∈ S.Ω.bar then
      (show w ∈ range t from htr.symm ▸ hw).choose else 0, ?_⟩
    intro w hw
    simp only [dite_eq_left hw]
    exact (show w ∈ range t from htr.symm ▸ hw).choose_spec
  obtain ⟨rank, at_rank⟩ := hrank
  let R (y w : V) := rank y < rank w
  let : Trans R R R := ⟨fun h h' => LT.lt.trans h h'⟩
  have hinj : InjOn rank S.Ω.bar := fun y hy w hw he => by
    rw [← at_rank hy, ← at_rank hw, he]
  have ra : rank a = 0 := (List.nodup_ofFn.mp ht.1) ((at_rank ha).trans hat.symm)
  have step {y w : V} (h : S.Ω.IsClockwise3 a y w) : rank y < rank w := by
    apply zero_index_clockwise_lt ht
    rw [hat, at_rank (h.2.1 _ (by simp)), at_rank (h.2.1 _ (by simp))]
    exact h
  have hclock (L : List V) (hL : ∀ w ∈ L, w ∈ S.Ω.bar)
      (hO : L.Pairwise (fun y w => rank y < rank w)) : S.Ω.IsClockwiseSeq L := by
    let F (i : Fin L.length) := rank (L.get i)
    have hF : StrictMono F := fun i j hij =>
      List.pairwise_iff_getElem.mp hO _ _ i.isLt j.isLt hij
    have hw : ∀ i : Fin L.length, t (F i) = L.get i :=
      fun i => at_rank (hL _ (List.get_mem L i))
    simpa only [Function.comp_def, hw, List.ofFn_get] using clockwise_sublist_of_strictMono ht hF
  have rb : 0 < rank b := by
    rw [← ra]
    exact lt_of_le_of_ne (ra ▸ Fin.zero_le _) fun he =>
      Set.disjoint_left.mp hAB hA.1.1.left_mem
        ((hinj ha hB.1.2.2.1 he).symm ▸ hB.1.1.left_mem)
  have rbc : rank b < rank c := step (hC.sublist (by windmill_sublist))
  have rcd : rank c < rank d := step (hC.sublist (by windmill_sublist))
  have rd₀ : rank d < rank (u (f 0)) := step (hC.sublist (by windmill_sublist))
  have h₀u : rank (u (f 0)) < rank (z (f 0)) := step (hC.sublist (by windmill_sublist))
  have h₀v : rank (z (f 0)) < rank (v (f 0)) := step (hC.sublist (by windmill_sublist))
  have h₀₁ : rank (v (f 0)) < rank (u (f 1)) := step (hC.sublist (by windmill_sublist))
  have h₁u : rank (u (f 1)) < rank (z (f 1)) := step (hC.sublist (by windmill_sublist))
  have h₁v : rank (z (f 1)) < rank (v (f 1)) := step (hC.sublist (by windmill_sublist))
  have h₁₂ : rank (v (f 1)) < rank (u (f 2)) := step (hC.sublist (by windmill_sublist))
  have h₂u : rank (u (f 2)) < rank (z (f 2)) := step (hC.sublist (by windmill_sublist))
  have h₂v : rank (z (f 2)) < rank (v (f 2)) := step (hC.sublist (by windmill_sublist))
  have hxcross : x ∉ V(A) ∪ V(B) := fun he => Set.disjoint_left.mp (hdis 0) he
    (Or.inr (h.2.2.1 (f 0)).2.2.2.1.left_mem)
  have nz {w : V} (hw : w ∈ S.Ω.bar) (hw' : w ∈ V(A) ∪ V(B)) : rank x ≠ rank w :=
    fun he => hxcross (hinj hx hw he ▸ hw' : x ∈ V(A) ∪ V(B))
  have hxa := nz ha (Or.inl hA.1.1.left_mem)
  have hxb := nz hB.1.2.2.1 (Or.inr hB.1.1.left_mem)
  have hxc := nz hA.1.2.2.2 (Or.inl hA.1.1.right_mem)
  have hxd := nz hB.1.2.2.2 (Or.inr hB.1.1.right_mem)
  have hxs : rank x < rank (u (f 1)) ∨ rank (v (f 1)) < rank x := by
    have hu := (h.2.2.1 (f 1)).1.1.2.2.1
    have hv := (h.2.2.1 (f 1)).1.1.2.2.2
    have hu' : rank x ≠ rank (u (f 1)) := fun he =>
      (h.2.2.1 (f 1)).2.1 (hinj hx hu he ▸ (h.2.2.1 (f 1)).1.1.1.left_mem)
    have hv' : rank x ≠ rank (v (f 1)) := fun he =>
      (h.2.2.1 (f 1)).2.1 (hinj hx hv he ▸ (h.2.2.1 (f 1)).1.1.1.right_mem)
    by_contra! hs
    have hm := (mem_interval_iff_indices (j := rank x) ht (h₁u.trans h₁v)).mpr
      ⟨by omega, by omega⟩
    rw [at_rank hu, at_rank hv, at_rank hx] at hm
    exact havoid hm
  have finish {i j : Fin 3} (hne : i ≠ j) :=
    obstruction_of_boundary_windmill_with_clean_cross h (hf.ne hne)
      ⟨hA.1, hA.2.subset⟩ ⟨hB.1, hB.2.subset⟩ hAB (hdis i) (hdis j)
  have rank_nonneg : 0 ≤ rank x := Fin.zero_le _
  have makeClock (L : List V)
      (hsub : ∀ w ∈ L, w = x ∨ w ∈ [a, b, c, d,
        u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1), u (f 2), z (f 2), v (f 2)])
      (hO : L.Pairwise R) : S.Ω.IsClockwiseSeq L :=
    hclock L (fun w hw => (hsub w hw).elim (fun he => he.symm ▸ hx) (hC.2.1 w)) hO
  by_cases hb : rank x < rank b
  · apply finish (i := 0) (j := 1) (by decide)
    refine Or.inr (Or.inr (Or.inl ?_))
    have hh : S.Ω.IsClockwiseSeq ([a, x, b, c, d] ++
        [u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1)]) := by ranked_windmill makeClock
    exact hh.append_comm
  by_cases hc : rank x < rank c
  · apply finish (i := 0) (j := 1) (by decide)
    refine Or.inr (Or.inr (Or.inr (Or.inl ?_)))
    have hh : S.Ω.IsClockwiseSeq ([a, b, x, c, d] ++
        [u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1)]) := by ranked_windmill makeClock
    exact hh.append_comm
  by_cases hd : rank x < rank d
  · apply finish (i := 0) (j := 1) (by decide)
    refine Or.inr (Or.inr (Or.inr (Or.inr ?_)))
    have hh : S.Ω.IsClockwiseSeq ([a, b, c, x, d] ++
        [u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1)]) := by ranked_windmill makeClock
    exact hh.append_comm
  rcases hxs with hxs | hxs
  · apply finish (i := 1) (j := 2) (by decide)
    left
    have hh : S.Ω.IsClockwiseSeq ([a, b, c, d] ++
        [x, u (f 1), z (f 1), v (f 1), u (f 2), z (f 2), v (f 2)]) := by ranked_windmill makeClock
    exact hh
  · apply finish (i := 0) (j := 1) (by decide)
    refine Or.inr (Or.inl ?_)
    have hh : S.Ω.IsClockwiseSeq ([a, b, c, d] ++
        [u (f 0), z (f 0), v (f 0), u (f 1), z (f 1), v (f 1), x]) := by ranked_windmill makeClock
    exact hh.append_comm

/-- A boundary hub costs at most one extra vane. When the society is not
nearly rural, two surviving vanes and a cross give a society obstruction. -/
theorem nearlyRural_or_obstruction_of_large_boundary_windmill {m : ℕ} {x : V}
    {u z v : Fin m → V} {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q)
    (hc : S.IsKConnected 5) (hx : x ∈ S.Ω.bar) (hm : 18 ≤ m) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  by_cases hnr : IsNearlyRural S
  · exact Or.inl hnr
  · obtain ⟨A, B, a, b, c, d, f, hA, hB, hAB, hf, hdis, havoid, hC⟩ :=
      exists_exterior_cross_of_windmill h hc hnr (singleton_subset_iff.mpr hx) (by simpa using hm)
    exact Or.inr (boundary_obstruction_of_ordered_vanes h hx hA hB hAB hf hdis
      (fun he => Set.disjoint_left.mp (havoid 1) (mem_singleton x) he) hC)

/-- Every windmill with at least 18 vanes gives near-rurality or a society
obstruction in a 5-connected society. -/
theorem nearlyRural_or_obstruction_of_large_windmill {m : ℕ} {x : V}
    {u z v : Fin m → V} {P Q : Fin m → Graph V E} (h : IsWindmill S x u z v P Q)
    (hc : S.IsKConnected 5) (hm : 18 ≤ m) : IsNearlyRural S ∨ HasSocietyObstruction S := by
  by_cases hx : x ∈ S.Ω.bar
  · exact nearlyRural_or_obstruction_of_large_boundary_windmill h hc hx hm
  · exact (nearlyRural_or_turtle_of_large_interior_windmill h hc hx (by omega)).imp_right Or.inl

end Paper2.ExtKNTW18
