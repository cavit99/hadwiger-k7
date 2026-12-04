module

public import Paper2.ExtKNTW18.ConsecutiveCrosses
public import Paper2.ExtKNTW18.Depth
import Paper2.ExtKNTW18.IntervalSelection
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section8
import GraphMinor.GM09.Section10e

/-! Packing consecutive crosses in a linear decomposition. We hit intervals
of bag indices and use both cuts at a selected index. This retains the
vertex-disjoint conclusion even if two cross supports touch the same bag. -/

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {S : Society V E} {n : ℕ} {t : Fin n → V} {X : Fin n → Graph V E}

private structure OrderedCross (S : Society V E) (t : Fin n → V) where
  index : Fin 4 → Fin n
  increasing : StrictMono index
  first : Graph V E
  second : Graph V E
  first_clean : ExtLinkages.IsCleanBoundaryPath S first (t (index 0)) (t (index 2))
  second_clean : ExtLinkages.IsCleanBoundaryPath S second (t (index 1)) (t (index 3))
  disjoint : Disjoint V(first) V(second)

private def OrderedCross.vertices (C : OrderedCross S t) : Set V := V(C.first) ∪ V(C.second)

private theorem OrderedCross.cross (C : OrderedCross S t)
    (h : S.Ω.IsClockwiseSeq (List.ofFn t)) :
    S.Ω.Crosses (t (C.index 0)) (t (C.index 2)) (t (C.index 1)) (t (C.index 3)) := by
  have between {a b c : Fin n} (hab : a < b) (hbc : b < c) :
      t b ∈ S.Ω.interval (t a) (t c) := by
    have hc : c.val < (List.ofFn t).length := by simpa only [List.length_ofFn] using c.isLt
    simpa only [List.getElem_ofFn] using S.Ω.mem_interval_of_lt h hab hbc hc
  apply S.Ω.crosses_iff_interval.mpr
  exact Or.inl ⟨between (C.increasing (by decide)) (C.increasing (by decide)),
    S.Ω.mem_interval_rotate_left (between (C.increasing (by decide)) (C.increasing (by decide)))⟩

private theorem exists_ordered_cross_of_clean
    (h : S.IsLinearDecomposition t X) {P Q : Graph V E} {a b c d : Fin n}
    (hp : ExtLinkages.IsCleanBoundaryPath S P (t a) (t b))
    (hq : ExtLinkages.IsCleanBoundaryPath S Q (t c) (t d))
    (hdis : Disjoint V(P) V(Q)) (hc : S.Ω.Crosses (t a) (t b) (t c) (t d)) :
    ∃ C : OrderedCross S t, C.vertices = V(P) ∪ V(Q) := by
  have flip {R : Graph V E} {a b : V} (hp : ExtLinkages.IsCleanBoundaryPath S R a b) :
      ExtLinkages.IsCleanBoundaryPath S R b a :=
    ⟨Society.IsOmegaPathWithEnds.symm S hp.1, hp.2.trans (pair_comm _ _)⟩
  have between {a b c : Fin n} (hab : a < b) (hbc : b < c) :
      t b ∈ S.Ω.interval (t a) (t c) := by
    have hc : c.val < (List.ofFn t).length := by simpa only [List.length_ofFn] using c.isLt
    simpa only [List.getElem_ofFn] using S.Ω.mem_interval_of_lt h.clockwise_t hab hbc hc
  have build {P Q : Graph V E} {a b c d : Fin n}
      (hab : a < b) (hcd : c < d) (hac : a < c)
      (hp : ExtLinkages.IsCleanBoundaryPath S P (t a) (t b))
      (hq : ExtLinkages.IsCleanBoundaryPath S Q (t c) (t d))
      (hdis : Disjoint V(P) V(Q)) (hc : S.Ω.Crosses (t a) (t b) (t c) (t d)) :
      ∃ C : OrderedCross S t, C.vertices = V(P) ∪ V(Q) := by
    have hbc : b ≠ c := fun he =>
      Set.disjoint_left.mp hdis (he ▸ hp.1.1.right_mem) hq.1.1.left_mem
    have hbd : b ≠ d := fun he =>
      Set.disjoint_left.mp hdis (he ▸ hp.1.1.right_mem) hq.1.1.right_mem
    have order₁ : c < b := by
      by_contra! hnb
      have hbc' : b < c := lt_of_le_of_ne hnb hbc
      have hc' := S.Ω.mem_interval_rotate_left (between hab hbc')
      have hd' := S.Ω.mem_interval_rotate_left (between hab (hbc'.trans hcd))
      rcases S.Ω.crosses_iff_interval.mp hc with ⟨h, _⟩ | ⟨h, _⟩
      · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h hc'
      · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) h hd'
    have order₂ : b < d := by
      by_contra! hnb
      have hdb : d < b := lt_of_le_of_ne hnb hbd.symm
      rcases S.Ω.crosses_iff_interval.mp hc with ⟨_, h⟩ | ⟨_, h⟩
      · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) (between (hac.trans hcd) hdb) h
      · exact Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) (between hac order₁) h
    have had := hab.trans order₂
    let f : Fin 4 → Fin n := ![a, c, b, d]
    have hf : StrictMono f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    exact ⟨⟨f, hf, P, Q, hp, hq, hdis⟩, rfl⟩
  have order_cross {a b c d : Fin n} (hab : a < b) (hcd : c < d)
      (hp : ExtLinkages.IsCleanBoundaryPath S P (t a) (t b))
      (hq : ExtLinkages.IsCleanBoundaryPath S Q (t c) (t d))
      (hc : S.Ω.Crosses (t a) (t b) (t c) (t d)) :
      ∃ C : OrderedCross S t, C.vertices = V(P) ∪ V(Q) := by
    rcases lt_trichotomy a c with hac | he | hca
    · exact build hab hcd hac hp hq hdis hc
    · exact (Set.disjoint_left.mp hdis (he ▸ hp.1.1.left_mem) hq.1.1.left_mem).elim
    · obtain ⟨C, hC⟩ := build hcd hab hca hq hp hdis.symm (CyclicPerm.Crosses.symm S.Ω hc)
      exact ⟨C, hC.trans (union_comm _ _)⟩
  have hab : a ≠ b := fun he => hp.1.2.1 (congrArg t he)
  have hcd : c ≠ d := fun he => hq.1.2.1 (congrArg t he)
  rcases lt_or_gt_of_ne hab with hab | hab <;> rcases lt_or_gt_of_ne hcd with hcd | hcd
  · exact order_cross hab hcd hp hq hc
  · exact order_cross hab hcd hp (flip hq) (CyclicPerm.Crosses.swap_right S.Ω hc)
  · exact order_cross hab hcd (flip hp) hq (CyclicPerm.Crosses.swap_left S.Ω hc)
  · exact order_cross hab hcd (flip hp) (flip hq) (CyclicPerm.Crosses.swap_right S.Ω (CyclicPerm.Crosses.swap_left S.Ω hc))

private theorem exists_ordered_cross_in_cross
    (h : S.IsLinearDecomposition t X) {P Q : Graph V E} (hc : S.IsCross P Q) :
    ∃ C : OrderedCross S t, C.vertices ⊆ V(P) ∪ V(Q) := by
  obtain ⟨hd, a, b, c, d, hp, hq, hc⟩ := hc
  obtain ⟨P', hpP, Q', hqQ, a, b, c, d, hp, hq, hd, hc⟩ :=
    ExtLinkages.exists_clean_cross_subpaths hp hq hd hc
  obtain ⟨i, rfl⟩ := h.range_t.symm ▸ hp.1.2.2.1
  obtain ⟨j, rfl⟩ := h.range_t.symm ▸ hp.1.2.2.2
  obtain ⟨k, rfl⟩ := h.range_t.symm ▸ hq.1.2.2.1
  obtain ⟨l, rfl⟩ := h.range_t.symm ▸ hq.1.2.2.2
  obtain ⟨C, hC⟩ := exists_ordered_cross_of_clean h hp hq hd hc
  exact ⟨C, hC ▸ union_subset_union hpP.vertexSet_mono hqQ.vertexSet_mono⟩

private theorem walk_stays_in_left {G L R : Graph V E} (hsep : IsGraphSeparation G L R)
    {a b : V} (W : GraphWalk G a b) (ha : a ∈ V(L))
    (havoid : Disjoint {x | x ∈ W.support} (V(L) ∩ V(R))) :
    {x | x ∈ W.support} ⊆ V(L) := by
  induction W with
  | nil => simpa [GraphWalk.support] using ha
  | @cons a u b e he W ih =>
    have heu : e ∈ E(L) ∪ E(R) := hsep.2.2.2.1.symm ▸ he.edge_mem
    have hL : e ∈ E(L) := heu.resolve_right fun heR =>
      Set.disjoint_left.mp havoid (by simp [GraphWalk.support])
        ⟨ha, ((hsep.2.1.isLink_iff heR).mpr he).left_mem⟩
    have hu : u ∈ V(L) := ((hsep.1.isLink_iff hL).mpr he).right_mem
    have hsub : {x | x ∈ W.support} ⊆ {x | x ∈ (GraphWalk.cons he W).support} :=
      fun _ hx => List.mem_cons_of_mem _ hx
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact ha
    · exact ih hu (havoid.mono_left hsub) hx

private theorem path_stays_on_one_side {G L R P : Graph V E} (hsep : IsGraphSeparation G L R)
    {a b : V} (hP : IsGraphPathWithEnds G P a b)
    (havoid : Disjoint V(P) (V(L) ∩ V(R))) :
    V(P) ⊆ V(L) ∨ V(P) ⊆ V(R) := by
  obtain ⟨W, _, hV, _⟩ := hP.2
  obtain ⟨Z, hsupp, _⟩ := exists_walk_up_of_le hP.1 W
  rw [hV, ← hsupp] at havoid ⊢
  have ha : a ∈ V(L) ∪ V(R) := hsep.2.2.1.symm ▸ hP.1.vertexSet_mono hP.left_mem
  exact ha.elim (fun ha => Or.inl (walk_stays_in_left hsep Z ha havoid))
    (fun ha => Or.inr (walk_stays_in_left (IsGraphSeparation.symm hsep) Z ha
      (inter_comm _ _ ▸ havoid)))

private theorem cross_stays_on_one_side (h : S.IsLinearDecomposition t X) (C : OrderedCross S t)
    {L R : Graph V E} (hsep : IsGraphSeparation S.G L R) {q : ℕ}
    (hl : ∀ i : Fin n, i.val < q → X i ≤ L) (hr : ∀ i : Fin n, q ≤ i.val → X i ≤ R)
    (havoid : Disjoint C.vertices (V(L) ∩ V(R))) :
    C.vertices ⊆ V(L) ∨ C.vertices ⊆ V(R) := by
  have hpl := havoid.mono_left (show V(C.first) ⊆ C.vertices from subset_union_left)
  have hql := havoid.mono_left (show V(C.second) ⊆ C.vertices from subset_union_right)
  have hleft {i : Fin n} (hiC : t i ∈ C.vertices) (hi : t i ∈ V(L)) : i.val < q := by
    by_contra! hn
    exact Set.disjoint_left.mp havoid hiC ⟨hi, (hr i hn).vertexSet_mono (h.mem_vertexSet i)⟩
  have hright {i : Fin n} (hiC : t i ∈ C.vertices) (hi : t i ∈ V(R)) : q ≤ i.val := by
    by_contra! hn
    exact Set.disjoint_left.mp havoid hiC ⟨(hl i hn).vertexSet_mono (h.mem_vertexSet i), hi⟩
  have p0 : t (C.index 0) ∈ V(C.first) := C.first_clean.1.1.left_mem
  have p2 : t (C.index 2) ∈ V(C.first) := C.first_clean.1.1.right_mem
  have p1 : t (C.index 1) ∈ V(C.second) := C.second_clean.1.1.left_mem
  have p3 : t (C.index 3) ∈ V(C.second) := C.second_clean.1.1.right_mem
  have inPrefix {i : Fin n} (hi : i.val < q) : t i ∈ CyclicPerm.prefixSet t q :=
    CyclicPerm.prefixSet_mono t (Nat.succ_le_of_lt hi) (CyclicPerm.mem_prefixSet_succ t i)
  have inSuffix {i : Fin n} (hi : q ≤ i.val) : t i ∈ CyclicPerm.suffixSet t q :=
    CyclicPerm.suffixSet_anti t hi (CyclicPerm.mem_suffixSet_self t i)
  have hf := S.Ω.isFence_prefixSet_suffixSet h.injective_t h.range_t h.clockwise_t q
  have hmixed (hP : V(C.first) ⊆ V(L)) (hQ : V(C.second) ⊆ V(R)) : False := by
    exact hf.2.2.2.2 _ (inPrefix (hleft (Or.inl p0) (hP p0)))
      _ (inPrefix (hleft (Or.inl p2) (hP p2))) C.first_clean.1.2.1
      _ (inSuffix (hright (Or.inr p1) (hQ p1)))
      _ (inSuffix (hright (Or.inr p3) (hQ p3))) C.second_clean.1.2.1 (C.cross h.clockwise_t)
  have hmixed' (hP : V(C.first) ⊆ V(R)) (hQ : V(C.second) ⊆ V(L)) : False := by
    exact hf.symm.2.2.2.2 _ (inSuffix (hright (Or.inl p0) (hP p0)))
      _ (inSuffix (hright (Or.inl p2) (hP p2))) C.first_clean.1.2.1
      _ (inPrefix (hleft (Or.inr p1) (hQ p1)))
      _ (inPrefix (hleft (Or.inr p3) (hQ p3))) C.second_clean.1.2.1 (C.cross h.clockwise_t)
  rcases path_stays_on_one_side hsep C.first_clean.1.1 hpl with hP | hP <;>
    rcases path_stays_on_one_side hsep C.second_clean.1.1 hql with hQ | hQ
  · exact Or.inl (union_subset hP hQ)
  · exact (hmixed hP hQ).elim
  · exact (hmixed' hP hQ).elim
  · exact Or.inr (union_subset hP hQ)

/-- Every vertex occurs in a bag of a linear decomposition. -/
theorem some_bag_contains (h : S.IsLinearDecomposition t X) {v : V} (hv : v ∈ V(S.G)) :
    ∃ i, v ∈ V(X i) := by
  rw [← h.union_eq, vertexSet_subgraphSUnion] at hv
  obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.mp hv
  exact ⟨i, hi⟩

/-- A nonempty vertex set has a first and a last bag that meet it. -/
theorem exists_support_span (h : S.IsLinearDecomposition t X)
    {A : Set V} (hA : A ⊆ V(S.G)) (hne : A.Nonempty) :
    ∃ a b : Fin n, a ≤ b ∧ (A ∩ V(X a)).Nonempty ∧ (A ∩ V(X b)).Nonempty ∧
      ∀ i, (A ∩ V(X i)).Nonempty → a ≤ i ∧ i ≤ b := by
  classical
  let B := Finset.univ.filter fun i => (A ∩ V(X i)).Nonempty
  have hBmem (i : Fin n) : i ∈ B ↔ (A ∩ V(X i)).Nonempty := by simp [B]
  have hB : B.Nonempty := by
    obtain ⟨x, hx⟩ := hne
    obtain ⟨i, hi⟩ := some_bag_contains h (hA hx)
    exact ⟨i, (hBmem i).mpr ⟨x, hx, hi⟩⟩
  let a := B.min' hB
  let b := B.max' hB
  exact ⟨a, b, B.min'_le _ (B.max'_mem hB), (hBmem _).mp (B.min'_mem hB),
    (hBmem _).mp (B.max'_mem hB),
    fun i hi => ⟨B.min'_le _ ((hBmem _).mpr hi), B.le_max' _ ((hBmem _).mpr hi)⟩⟩

/-- A family of rooted supports has mutually separated bag spans, or a
small vertex transversal outside a bounded exceptional family. At each
transversal index, the only exception owns the root interval there. -/
theorem separated_rooted_supports_or_small_transversal {r d m : ℕ}
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (F : Fin r → Set V) (hF : ∀ i, F i ⊆ V(S.G)) (hne : ∀ i, (F i).Nonempty)
    (l u : Fin r → Fin n) (hrd : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hpath : ∀ i v, v ∈ F i → ∃ j ∈ Icc (l i) (u i), ∃ P,
      IsGraphPathWithEnds S.G P v (t j) ∧ V(P) ⊆ F i) :
    (∃ e : Fin m → Fin r, Function.Injective e ∧ ∀ i j, i < j → ∀ a b : Fin n,
      (F (e i) ∩ V(X a)).Nonempty → (F (e j) ∩ V(X b)).Nonempty → a < b) ∨
    ∃ (J : Finset (Fin r)) (Z : Set V), J.card ≤ m - 1 ∧ Z ⊆ V(S.G) ∧
      Z.ncard ≤ (m - 1) * (2 * d) ∧ ∀ i, i ∉ J → (F i ∩ Z).Nonempty := by
  classical
  have spans (i : Fin r) := exists_support_span ht (hF i) (hne i)
  choose lo hi hle hlo hhi hbnd using spans
  rcases interval_packing_or_transversal m (fun i => (lo i).val) (fun i => (hi i).val) hle with
    ⟨e, he⟩ | ⟨J, hJ, hhit⟩
  · refine Or.inl ⟨e, ?_, fun i j hij a b ha hb => ?_⟩
    · intro i j hij
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · exact (not_lt_of_ge (hle (e i))) (hij ▸ he i j h)
      · exact (not_lt_of_ge (hle (e j))) (hij.symm ▸ he j i h)
    · exact (hbnd _ _ ha).2.trans_lt ((show hi (e i) < lo (e j) from he _ _ hij).trans_le
        (hbnd _ _ hb).1)
  · right
    have cut (p : ℕ) := exists_bag_separation_at_linear_gap ht hd p
    choose A B hsep hA hB hsize using cut
    let C (p : ℕ) := (V(A p) ∩ V(B p)) ∪ (V(A (p + 1)) ∩ V(B (p + 1)))
    have hCS (p : ℕ) : C p ⊆ V(S.G) :=
      union_subset (inter_subset_left.trans (hsep p).1.vertexSet_mono)
        (inter_subset_left.trans (hsep (p + 1)).1.vertexSet_mono)
    have hC (p : ℕ) : (C p).ncard ≤ 2 * d := (ncard_union_le _ _).trans
      (by simpa only [two_mul] using Nat.add_le_add (hsize p) (hsize (p + 1)))
    let fin (p : ℕ) := (S.finite_V.subset (hCS p)).toFinset
    let Q := J.biUnion fin
    have hQ : ∀ p ∈ J, C p ⊆ (↑Q : Set V) := by
      intro p hp x hx
      exact Finset.mem_biUnion.mpr ⟨p, hp, (Finite.mem_toFinset _).mpr hx⟩
    have hQS : (↑Q : Set V) ⊆ V(S.G) := by
      intro v hv
      obtain ⟨p, _, hp⟩ := Finset.mem_biUnion.mp hv
      exact hCS p ((Finite.mem_toFinset _).mp hp)
    have hQc : Q.card ≤ J.card * (2 * d) := Finset.card_biUnion_le_card_mul _ _ _ fun p _ => by
      rw [← ncard_coe_finset, Finite.coe_toFinset]
      exact hC p
    let D (p : ℕ) := Finset.univ.filter fun i : Fin r => (l i).val ≤ p ∧ p ≤ (u i).val
    let K := J.biUnion D
    have hD (p : ℕ) : (D p).card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      obtain ⟨hil, hiu⟩ := (Finset.mem_filter.mp hi).2
      obtain ⟨hjl, hju⟩ := (Finset.mem_filter.mp hj).2
      by_contra h
      let b : Fin n := ⟨p, hiu.trans_lt (u i).isLt⟩
      exact Set.disjoint_left.mp (hrd h) (show b ∈ Icc (l i) (u i) from ⟨hil, hiu⟩)
        (show b ∈ Icc (l j) (u j) from ⟨hjl, hju⟩)
    have hKJ : K.card ≤ J.card := by
      simpa using Finset.card_biUnion_le_card_mul J D 1 (fun p _ => hD p)
    have hJ' : J.card ≤ m - 1 := by omega
    refine ⟨K, Q, hKJ.trans hJ', hQS, (ncard_coe_finset Q).trans_le
      (hQc.trans (Nat.mul_le_mul_right _ hJ')), ?_⟩
    intro i hiK
    obtain ⟨p, hp, hp₀, hp₁⟩ := hhit i
    have hit_cut {p : ℕ} {a b : V} {P : Graph V E}
        (hp : IsGraphPathWithEnds S.G P a b) (hP : V(P) ⊆ F i)
        (ha : a ∈ V(A p)) (hb : b ∈ V(B p)) :
        (F i ∩ (V(A p) ∩ V(B p))).Nonempty := by
      obtain ⟨v, hv, hv'⟩ := exists_mem_inter_of_isGraphPathWithEnds (hsep p) hp ha hb
      exact ⟨v, hP hv, hv'⟩
    by_cases hu : (u i).val < p
    · obtain ⟨v, hv, hvX⟩ := hhi i
      obtain ⟨j, hj, P, hP, hPF⟩ := hpath i v hv
      exact (hit_cut hP.symm hPF
        ((hA p j ((show j.val ≤ (u i).val from hj.2).trans_lt hu)).vertexSet_mono (ht.mem_vertexSet j))
        ((hB p _ hp₁).vertexSet_mono hvX)).mono (inter_subset_inter_right _ (subset_union_left.trans (hQ p hp)))
    · have hl : p < (l i).val := by
        by_contra! h
        exact hiK (Finset.mem_biUnion.mpr ⟨p, hp, Finset.mem_filter.mpr
          ⟨Finset.mem_univ _, h, le_of_not_gt hu⟩⟩)
      obtain ⟨v, hv, hvX⟩ := hlo i
      obtain ⟨j, hj, P, hP, hPF⟩ := hpath i v hv
      exact (hit_cut hP hPF ((hA (p + 1) _ (by omega)).vertexSet_mono hvX)
        ((hB (p + 1) j (Nat.succ_le_of_lt (hl.trans_le hj.1))).vertexSet_mono (ht.mem_vertexSet j))).mono
        (inter_subset_inter_right _ (subset_union_right.trans (hQ p hp)))

/-- Disjoint caps admit a large subfamily with separated full bag supports.
Otherwise each nonexceptional cap uses a distinct transversal vertex. -/
theorem select_separated_rooted_supports {r d m : ℕ}
    (ht : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (F : Fin r → Set V) (hF : ∀ i, F i ⊆ V(S.G)) (hne : ∀ i, (F i).Nonempty)
    (hdis : Pairwise fun i j => Disjoint (F i) (F j))
    (l u : Fin r → Fin n) (hrd : Pairwise fun i j => Disjoint (Icc (l i) (u i)) (Icc (l j) (u j)))
    (hpath : ∀ i v, v ∈ F i → ∃ j ∈ Icc (l i) (u i), ∃ P,
      IsGraphPathWithEnds S.G P v (t j) ∧ V(P) ⊆ F i)
    (hcount : (m - 1) * (2 * d + 1) < r) :
    ∃ e : Fin m → Fin r, Function.Injective e ∧ ∀ i j, i < j → ∀ a b : Fin n,
      (F (e i) ∩ V(X a)).Nonempty → (F (e j) ∩ V(X b)).Nonempty → a < b := by
  classical
  rcases separated_rooted_supports_or_small_transversal ht hd F hF hne l u hrd hpath with
    h | ⟨J, Z, hJ, hZ, hZc, hh⟩
  · exact h
  · exfalso
    let I := Jᶜ
    have choose_x (i : I) := hh i.val (Finset.mem_compl.mp i.property)
    choose x hx using choose_x
    have hinj : Function.Injective x := by
      intro i j he
      by_contra hij
      exact Set.disjoint_left.mp (hdis (fun h => hij (Subtype.ext h))) (hx i).1 (he ▸ (hx j).1)
    have h := ncard_le_ncard (show range x ⊆ Z from range_subset_iff.mpr fun i => (hx i).2)
      (S.finite_V.subset hZ)
    rw [ncard_range_of_injective hinj, Nat.card_eq_fintype_card] at h
    rw [Fintype.card_coe, show I.card = r - J.card by
      change Jᶜ.card = _
      rw [Finset.card_compl, Fintype.card_fin]] at h
    rw [Nat.mul_add, Nat.mul_one] at hcount
    omega

private theorem support_packing_or_transversal (m : ℕ) {d : ℕ} {ι : Type}
    (h : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d)
    (F : ι → Set V) (hF : ∀ c, F c ⊆ V(S.G))
    (hspan : ∀ c, ∃ a b : Fin n, a < b ∧ (F c ∩ V(X a)).Nonempty ∧ (F c ∩ V(X b)).Nonempty)
    (hside : ∀ (c : ι) {L R : Graph V E}, IsGraphSeparation S.G L R → ∀ {q : ℕ},
      (∀ i : Fin n, i.val < q → X i ≤ L) → (∀ i : Fin n, q ≤ i.val → X i ≤ R) →
      Disjoint (F c) (V(L) ∩ V(R)) → F c ⊆ V(L) ∨ F c ⊆ V(R)) :
    (∃ C : Fin m → ι, (∀ i j : Fin m, i < j → ∀ a b : Fin n,
      (F (C i) ∩ V(X a)).Nonempty → (F (C j) ∩ V(X b)).Nonempty → a < b) ∧
      Pairwise fun i j => Disjoint (F (C i)) (F (C j))) ∨
    ∃ Z ⊆ V(S.G), Z.ncard ≤ (m - 1) * (2 * d) ∧ ∀ c, (F c ∩ Z).Nonempty := by
  classical
  have spans (c : ι) := exists_support_span h (hF c)
    (let ⟨_, _, _, ha, _⟩ := hspan c; ha.mono inter_subset_left)
  choose lo hi hle hlo hhi hlim using spans
  rcases interval_packing_or_transversal m (fun c => (lo c).val) (fun c => (hi c).val) hle with
    ⟨C, hC⟩ | ⟨K, hK, hhK⟩
  · have horder (i j : Fin m) (hij : i < j) (a b : Fin n)
        (ha : (F (C i) ∩ V(X a)).Nonempty) (hb : (F (C j) ∩ V(X b)).Nonempty) : a < b :=
      lt_of_le_of_lt (hlim (C i) a ha).2 (lt_of_lt_of_le (hC i j hij) (hlim (C j) b hb).1)
    refine Or.inl ⟨C, horder, ?_⟩
    have disj {i j : Fin m} (hij : i < j) : Disjoint (F (C i)) (F (C j)) := by
      rw [Set.disjoint_left]
      intro v hv hw
      obtain ⟨b, hb⟩ := some_bag_contains h (hF (C i) hv)
      exact (lt_irrefl b) (horder i j hij b b ⟨v, hv, hb⟩ ⟨v, hw, hb⟩)
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hij
    · exact disj hij
    · exact (disj hij).symm
  · have hcuts (q : ℕ) := exists_bag_separation_at_linear_gap h hd q
    choose L R hg hl hr hcard using hcuts
    have hf (q : ℕ) : (V(L q) ∩ V(R q)).Finite :=
      S.finite_V.subset (inter_subset_left.trans (hg q).1.vertexSet_mono)
    let cut (q : ℕ) := (hf q).toFinset
    let Y (q : ℕ) := cut q ∪ cut (q + 1)
    let Z := K.biUnion Y
    have hcut (q : ℕ) : (cut q).card ≤ d := by
      rw [← Set.ncard_coe_finset, Finite.coe_toFinset]
      exact hcard q
    have hY (q : ℕ) : (Y q).card ≤ 2 * d :=
      (Finset.card_union_le _ _).trans (by have := hcut q; have := hcut (q + 1); omega)
    have hZS : (Z : Set V) ⊆ V(S.G) := by
      intro v hv
      obtain ⟨q, _, hv⟩ := Finset.mem_biUnion.mp hv
      rcases Finset.mem_union.mp hv with hp | hp
      · exact (hg q).1.vertexSet_mono ((Finite.mem_toFinset _).mp hp).1
      · exact (hg (q + 1)).1.vertexSet_mono ((Finite.mem_toFinset _).mp hp).1
    refine Or.inr ⟨Z, hZS, ?_, ?_⟩
    · rw [ncard_coe_finset]
      exact (Finset.card_biUnion_le_card_mul K Y (2 * d) (fun q _ => hY q)).trans
        (Nat.mul_le_mul_right _ (by omega))
    · intro c
      obtain ⟨q, hq, hal, hbr⟩ := hhK c
      obtain ⟨a, b, hab, ha, hb⟩ := hspan c
      have hlt : (lo c).val < (hi c).val :=
        lt_of_le_of_lt (hlim c a ha).1 (lt_of_lt_of_le hab (hlim c b hb).2)
      have hits {k : ℕ} (hlo' : (lo c).val < k) (hhi' : k ≤ (hi c).val) :
          ∃ x ∈ F c, x ∈ cut k := by
        by_contra! hn
        have hdis : Disjoint (F c) (V(L k) ∩ V(R k)) :=
          Set.disjoint_left.mpr fun x hx hx' => hn x hx ((Finite.mem_toFinset _).mpr hx')
        rcases hside c (hg k) (hl k) (hr k) hdis with hL | hR
        · obtain ⟨x, hxC, hxB⟩ := hhi c
          exact Set.disjoint_left.mp hdis hxC ⟨hL hxC, (hr k _ hhi').vertexSet_mono hxB⟩
        · obtain ⟨x, hxC, hxA⟩ := hlo c
          exact Set.disjoint_left.mp hdis hxC ⟨(hl k _ hlo').vertexSet_mono hxA, hR hxC⟩
      by_cases ha' : (lo c).val < q
      · obtain ⟨x, hxC, hxSep⟩ := hits ha' hbr
        exact ⟨x, hxC, Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_union.mpr (Or.inl hxSep)⟩⟩
      · obtain ⟨x, hxC, hxSep⟩ := hits (k := q + 1) (by omega) (by omega)
        exact ⟨x, hxC, Finset.mem_biUnion.mpr ⟨q, hq, Finset.mem_union.mpr (Or.inr hxSep)⟩⟩

private theorem three_consecutive_of_ordered_crosses
    (h : S.IsLinearDecomposition t X) (C : Fin 3 → OrderedCross S t)
    (horder : ∀ i j : Fin 3, i < j → ∀ a b, (C i).index a < (C j).index b)
    (hdis : Pairwise (fun i j => Disjoint (C i).vertices (C j).vertices)) :
    HasThreeConsecutiveCrosses S := by
  let block (i : Fin 12) : Fin 3 := ⟨i.val / 4, by omega⟩
  let idx (i : Fin 12) : Fin 4 := ⟨i.val % 4, by omega⟩
  let u (i : Fin 12) := (C (block i)).index (idx i)
  have hu : StrictMono u := by
    intro i j hij
    have hij' : i.val < j.val := hij
    have hblk : block i ≤ block j := show i.val / 4 ≤ j.val / 4 by omega
    rcases hblk.lt_or_eq with hh | hh
    · exact horder _ _ hh _ _
    · have he := congrArg Fin.val hh
      change i.val / 4 = j.val / 4 at he
      have hidx : idx i < idx j := show i.val % 4 < j.val % 4 by omega
      change (C (block i)).index (idx i) < (C (block j)).index (idx j)
      rw [hh]
      exact (C _).increasing hidx
  let group (i : Fin 6) : Fin 3 := ⟨i.val / 2, by omega⟩
  let P (i : Fin 6) := if i.val % 2 = 0 then (C (group i)).first else (C (group i)).second
  have hP (i : Fin 6) : V(P i) ⊆ (C (group i)).vertices := by
    dsimp only [P]
    split
    · exact subset_union_left
    · exact subset_union_right
  refine ⟨t ∘ u, P, ?_, ?_, ?_⟩
  · apply h.clockwise_t.sublist
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    let e : Fin (List.ofFn (t ∘ u)).length ↪o Fin (List.ofFn t).length :=
      ((Fin.castOrderIso (List.length_ofFn (f := t ∘ u))).toOrderEmbedding.trans
        (OrderEmbedding.ofStrictMono u hu)).trans
          (Fin.castOrderIso (List.length_ofFn (f := t)).symm).toOrderEmbedding
    exact ⟨e, fun i => by simp only [List.get_ofFn]; rfl⟩
  · intro i
    fin_cases i
    · exact (C 0).first_clean
    · exact (C 0).second_clean
    · exact (C 1).first_clean
    · exact (C 1).second_clean
    · exact (C 2).first_clean
    · exact (C 2).second_clean
  · intro i j hij
    by_cases he : group i = group j
    · have hev := congrArg Fin.val he
      change i.val / 2 = j.val / 2 at hev
      have hn : i.val ≠ j.val := fun e => hij (Fin.ext e)
      unfold P
      rw [he]
      split <;> split
      · rename_i hi hj
        exact (hn (by omega)).elim
      · exact (C _).disjoint
      · exact (C _).disjoint.symm
      · rename_i hi hj
        exact (hn (by omega)).elim
    · exact (hdis he).mono (hP i) (hP j)

/-- A bounded-depth society either contains a turtle from three consecutive
crosses or has a set of at most four times the depth meeting every cross. -/
theorem turtle_or_cross_transversal {d : ℕ} (h : S.HasLinearDecompositionOfDepthLE d) :
    HasTurtle S ∨ ∃ Z ⊆ V(S.G), Z.ncard ≤ 4 * d ∧
      ∀ P Q, S.IsCross P Q → ((V(P) ∪ V(Q)) ∩ Z).Nonempty := by
  classical
  obtain ⟨n, t, X, h, hd⟩ := h
  have marks (C : OrderedCross S t) (c : Fin 4) :
      (C.vertices ∩ V(X (C.index c))).Nonempty := by
    refine ⟨t (C.index c), ?_, h.mem_vertexSet _⟩
    fin_cases c
    · exact Or.inl C.first_clean.1.1.left_mem
    · exact Or.inr C.second_clean.1.1.left_mem
    · exact Or.inl C.first_clean.1.1.right_mem
    · exact Or.inr C.second_clean.1.1.right_mem
  rcases support_packing_or_transversal 3 h hd OrderedCross.vertices
    (fun C => union_subset C.first_clean.1.1.le.vertexSet_mono C.second_clean.1.1.le.vertexSet_mono)
    (fun C => ⟨C.index 0, C.index 2, C.increasing (by decide), marks C 0, marks C 2⟩)
    (fun C {_L _R} hs {_q} hl hr => cross_stays_on_one_side h C hs hl hr) with
    ⟨C, horder, hdis⟩ | ⟨Z, hZ, hsize, hhit⟩
  · exact Or.inl (hasTurtle_of_threeConsecutiveCrosses (three_consecutive_of_ordered_crosses h C
      (fun i j hij a b => horder i j hij _ _ (marks (C i) a) (marks (C j) b)) hdis))
  · refine Or.inr ⟨Z, hZ, by omega, ?_⟩
    intro P Q hPQ
    obtain ⟨C, hC⟩ := exists_ordered_cross_in_cross h hPQ
    exact (hhit C).mono (inter_subset_inter_left _ hC)

/-- Pairwise disjoint bumps whose pairs of feet occur consecutively and
in order on the boundary. -/
def HasGooseBump (S : Society V E) (m : ℕ) : Prop :=
  ∃ (f : Fin (2 * m) → V) (P : Fin m → Graph V E),
    S.Ω.IsClockwiseSeq (List.ofFn f) ∧
    (∀ i : Fin m, IsBump S (P i) (f ⟨2 * i.val, by omega⟩) (f ⟨2 * i.val + 1, by omega⟩)) ∧
    Pairwise fun i j => Disjoint V(P i) V(P j)

/-- A bump whose feet are indexed in a fixed linear enumeration of the boundary. -/
structure OrderedBump (S : Society V E) (t : Fin n → V) where
  path : Graph V E
  left : Fin n
  right : Fin n
  order : left < right
  bump : IsBump S path (t left) (t right)

private theorem exists_ordered_bump (h : S.IsLinearDecomposition t X)
    {P : Graph V E} {a b : V} (hp : IsBump S P a b) :
    ∃ C : OrderedBump S t, C.path = P := by
  obtain ⟨i, rfl⟩ := h.range_t.symm ▸ hp.1.2.2.1
  obtain ⟨j, rfl⟩ := h.range_t.symm ▸ hp.1.2.2.2
  have hne : i ≠ j := fun he => hp.1.2.1 (congrArg t he)
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨⟨P, i, j, hlt, hp⟩, rfl⟩
  · exact ⟨⟨P, j, i, hlt, Society.IsOmegaPathWithEnds.symm S hp.1,
      (pair_comm _ _) ▸ hp.2⟩, rfl⟩

/-- The interval packing of bumps retains all bags that a selected
bump meets. In the transversal outcome each selected index costs two
adjacent cuts. -/
theorem ordered_bumps_or_small_transversal {m d : ℕ} (h : S.IsLinearDecomposition t X)
    (hd : ∀ i j : Fin n, i < j → (V(X i) ∩ V(X j)).ncard ≤ d) :
    (∃ C : Fin m → OrderedBump S t, (∀ i j : Fin m, i < j → ∀ a b : Fin n,
      (V((C i).path) ∩ V(X a)).Nonempty → (V((C j).path) ∩ V(X b)).Nonempty → a < b) ∧
      Pairwise fun i j => Disjoint V((C i).path) V((C j).path)) ∨
    ∃ Z ⊆ V(S.G), Z.ncard ≤ (m - 1) * (2 * d) ∧
      ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty := by
  have markLeft (C : OrderedBump S t) : (V(C.path) ∩ V(X C.left)).Nonempty :=
    ⟨_, C.bump.1.1.left_mem, h.mem_vertexSet _⟩
  have markRight (C : OrderedBump S t) : (V(C.path) ∩ V(X C.right)).Nonempty :=
    ⟨_, C.bump.1.1.right_mem, h.mem_vertexSet _⟩
  rcases support_packing_or_transversal m h hd (fun C : OrderedBump S t => V(C.path))
    (fun C => C.bump.1.1.le.vertexSet_mono)
    (fun C => ⟨C.left, C.right, C.order, markLeft C, markRight C⟩)
    (fun C {_L _R} hs {_q} _ _ => path_stays_on_one_side hs C.bump.1.1) with
    hpack | ⟨Z, hZ, hsize, hhit⟩
  · exact Or.inl hpack
  · refine Or.inr ⟨Z, hZ, hsize, fun P a b hp => ?_⟩
    obtain ⟨C, rfl⟩ := exists_ordered_bump h hp
    exact hhit C

/-- The goose-bump alternative of KNTW Lemma 6.1. -/
theorem goose_bump_or_small_transversal {m d : ℕ} (h : S.HasLinearDecompositionOfDepthLE d) :
    HasGooseBump S m ∨ ∃ Z ⊆ V(S.G), Z.ncard ≤ (m - 1) * (2 * d) ∧
      ∀ P a b, IsBump S P a b → (V(P) ∩ Z).Nonempty := by
  obtain ⟨n, t, X, h, hd⟩ := h
  have markLeft (C : OrderedBump S t) : (V(C.path) ∩ V(X C.left)).Nonempty :=
    ⟨_, C.bump.1.1.left_mem, h.mem_vertexSet _⟩
  have markRight (C : OrderedBump S t) : (V(C.path) ∩ V(X C.right)).Nonempty :=
    ⟨_, C.bump.1.1.right_mem, h.mem_vertexSet _⟩
  rcases ordered_bumps_or_small_transversal (m := m) h hd with ⟨C, horder, hdis⟩ | hhit
  · let block (i : Fin (2 * m)) : Fin m := ⟨i.val / 2, by omega⟩
    let u (i : Fin (2 * m)) : Fin n :=
      if i.val % 2 = 0 then (C (block i)).left else (C (block i)).right
    have hu : StrictMono u := by
      intro i j hij
      have hij' : i.val < j.val := hij
      have hblk : block i ≤ block j := show i.val / 2 ≤ j.val / 2 by omega
      rcases hblk.lt_or_eq with hh | hh
      · unfold u
        split <;> split
        · exact horder _ _ hh _ _ (markLeft _) (markLeft _)
        · exact horder _ _ hh _ _ (markLeft _) (markRight _)
        · exact horder _ _ hh _ _ (markRight _) (markLeft _)
        · exact horder _ _ hh _ _ (markRight _) (markRight _)
      · have he := congrArg Fin.val hh
        change i.val / 2 = j.val / 2 at he
        have hmod : i.val % 2 = 0 ∧ j.val % 2 ≠ 0 := by omega
        simpa only [u, ite_eq_left hmod.1, ite_eq_right hmod.2, hh] using (C (block j)).order
    refine Or.inl ⟨t ∘ u, fun i => (C i).path, ?_, ?_, hdis⟩
    · apply h.clockwise_t.sublist
      rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      let e : Fin (List.ofFn (t ∘ u)).length ↪o Fin (List.ofFn t).length :=
        ((Fin.castOrderIso (List.length_ofFn (f := t ∘ u))).toOrderEmbedding.trans
          (OrderEmbedding.ofStrictMono u hu)).trans
            (Fin.castOrderIso (List.length_ofFn (f := t)).symm).toOrderEmbedding
      exact ⟨e, fun i => by simp only [List.get_ofFn]; rfl⟩
    · intro i
      have h₀ : block ⟨2 * i.val, by omega⟩ = i := by
        apply Fin.ext
        change 2 * i.val / 2 = i.val
        omega
      have h₁ : block ⟨2 * i.val + 1, by omega⟩ = i := by
        apply Fin.ext
        change (2 * i.val + 1) / 2 = i.val
        omega
      have hm₀ : (2 * i.val) % 2 = 0 := by omega
      have hm₁ : (2 * i.val + 1) % 2 ≠ 0 := by omega
      simpa only [Function.comp_apply, u, ite_eq_left hm₀, ite_eq_right hm₁, h₀, h₁] using (C i).bump
  · exact Or.inr hhit

end Paper2.ExtKNTW18
