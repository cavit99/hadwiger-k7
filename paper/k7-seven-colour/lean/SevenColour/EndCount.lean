import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Counting for the end of a seven-cut in §2 of the short paper.
Only mathlib is needed. All sets are finite even if the ambient graph is infinite. -/

namespace SevenColour.EndCount

open Finset
open scoped Classical

variable {V : Type*} (G : SimpleGraph V)

/-- Neighbours of a vertex within a specified finite set. -/
noncomputable def nbr (A : Finset V) (x : V) := A.filter (G.Adj x)

/-- Vertices of E adjacent to at least one root in J. -/
noncomputable def hit (E J : Finset V) := E.filter fun z => ∃ v ∈ J, G.Adj v z

theorem swap_count (A B : Finset V) :
    (∑ x ∈ A, (nbr G B x).card) = ∑ y ∈ B, (nbr G A y).card := by
  calc
    _ = ∑ x ∈ A, ∑ y ∈ B, if G.Adj x y then 1 else 0 := by
      refine sum_congr rfl fun x _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
      rfl
    _ = ∑ y ∈ B, ∑ x ∈ A, if G.Adj x y then 1 else 0 := sum_comm
    _ = _ := by
      refine sum_congr rfl fun y _ => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, Nat.mul_one]
      congr 1
      ext x
      exact mem_filter.trans ((and_congr_right fun _ => G.adj_comm x y).trans mem_filter.symm)

/-- Count a base contribution on S and an extra contribution on T. If
the estimate is tight, no individual term can exceed the combined rate. -/
private theorem layers {A S T : Finset V} (f : V → ℕ) (a b : ℕ)
    (s : S ⊆ A) (t : T ⊆ A)
    (lower : ∀ x ∈ A, (if x ∈ S then a else 0) + (if x ∈ T then b else 0) ≤ f x) :
    S.card * a + T.card * b ≤ ∑ x ∈ A, f x ∧
    ((∑ x ∈ A, f x) ≤ S.card * a + T.card * b → ∀ x ∈ A, f x ≤ a + b) := by
  have ind (U : Finset V) (u : U ⊆ A) (c : ℕ) :
      (∑ x ∈ A, if x ∈ U then c else 0) = U.card * c := by
    have e : A.filter (· ∈ U) = U := by
      ext x
      exact mem_filter.trans (and_iff_right_of_imp fun h => u h)
    rw [← sum_filter, e, sum_const, smul_eq_mul]
  have cost :
      (∑ x ∈ A, ((if x ∈ S then a else 0) + (if x ∈ T then b else 0))) =
        S.card * a + T.card * b := by
    rw [sum_add_distrib, ind S s, ind T t]
  rw [← cost]
  refine ⟨sum_le_sum lower, ?_⟩
  intro tight x hx
  by_contra! big
  apply (not_lt_of_ge tight)
  refine sum_lt_sum lower ⟨x, hx, ?_⟩
  split_ifs <;> omega

/-- If no edge gives the required lower bound in (7), the incidence
matrix must be tight in the density-three case. -/
theorem tight_of_no_choice (E K : Finset V) (ρ q h : ℕ)
    (five : K.card = 5)
    (expand : ∀ J ⊆ K, J.Nonempty → J.card + 1 ≤ (hit G E J).card)
    (small : ρ < 5) (gap : q ≤ h + 4)
    (budget : (∑ v ∈ K, (nbr G E v).card) + h ≤ 2 * ρ + q + 1)
    (noEdge : ∀ v ∈ K, ∀ z ∈ E, G.Adj v z →
      ρ < (nbr G E v).card + (nbr G K z).card) :
    ρ = 3 ∧ q = h + 4 ∧ ∀ z ∈ E, (nbr G K z).card ≤ 2 := by
  let d (v : V) := (nbr G E v).card
  let l (z : V) := (nbr G K z).card
  let k := ∑ v ∈ K, d v
  change k + h ≤ _ at budget
  have total : (∑ z ∈ E, l z) = k := swap_count G E K
  have minD (v) (hv : v ∈ K) : 2 ≤ d v := by
    have e : hit G E {v} = nbr G E v := by ext z; simp [hit, nbr]
    have b := expand {v} (singleton_subset_iff.mpr hv) (singleton_nonempty v)
    rw [e, card_singleton] at b
    exact b
  let D := K.filter fun v => d v = 2
  have sub : D ⊆ K := filter_subset _ _
  have low : K.card * 2 + (K \ D).card * 1 ≤ k ∧
      (k ≤ K.card * 2 + (K \ D).card * 1 → ∀ v ∈ K, d v ≤ 2 + 1) := by
    apply layers d 2 1 (Subset.refl K) sdiff_subset
    intro v hv
    have m := minD v hv
    by_cases eq : d v = 2 <;> simp [D, hv, eq]
    omega
  rw [card_sdiff sub, five] at low
  have maxD := card_le_card sub
  have dpos : D.Nonempty := card_pos.mp (by omega)
  let S := hit G E K
  let T := hit G E D
  have s : S ⊆ E := filter_subset _ _
  have t : T ⊆ E := filter_subset _ _
  have six : 6 ≤ S.card := by
    have b := expand K (Subset.refl K) (card_pos.mp (by omega))
    rw [five] at b
    exact b
  have many : D.card + 1 ≤ T.card := expand D sub dpos
  have single (z) (hz : z ∈ S) : 1 ≤ l z := by
    obtain ⟨_,v,hv,adj⟩ := mem_filter.mp hz
    exact card_pos.mpr ⟨v, mem_filter.mpr ⟨hv, adj.symm⟩⟩
  have mult (z) (hz : z ∈ T) : ρ < 2 + l z := by
    obtain ⟨ez,v,hv,adj⟩ := mem_filter.mp hz
    have eq : d v = 2 := (mem_filter.mp hv).2
    rw [← eq]
    exact noEdge v (sub hv) z ez adj
  have main := layers l 1 (ρ - 2) s t (by
    intro z _
    by_cases ht : z ∈ T
    · have m := mult z ht
      split_ifs <;> omega
    by_cases hs : z ∈ S
    · have m := single z hs
      simp [hs, ht, m]
    simp [hs, ht])
  rw [total] at main
  by_cases eq : ρ = 3
  · rw [eq] at main
    exact ⟨eq, by omega, main.2 (by omega)⟩
  have four : ρ = 4 := by omega
  rw [four] at main
  have maxThree := low.2 (by omega)
  have uniform (z) (hz : z ∈ S) : 2 ≤ l z := by
    obtain ⟨ez,v,hv,adj⟩ := mem_filter.mp hz
    have a : ρ < d v + l z := noEdge v hv z ez adj
    have b := maxThree v hv
    omega
  have stronger := (layers l 2 1 s t (by
    intro z _
    by_cases ht : z ∈ T
    · have m := mult z ht
      split_ifs <;> omega
    by_cases hs : z ∈ S
    · have m := uniform z hs
      simp [hs, ht, m]
    simp [hs, ht])).1
  rw [total] at stronger
  omega

/-- The interior vertices that see both omitted terminals. -/
noncomputable def common (E : Finset V) (r t : V) :=
  E.filter fun z => G.Adj z r ∧ G.Adj z t

/-- The interior vertices that see neither omitted terminal. -/
noncomputable def neither (E : Finset V) (r t : V) :=
  E.filter fun z => ¬G.Adj z r ∧ ¬G.Adj z t

/-- Neighbours of c inside E that see r but not t. -/
noncomputable def singleSide (E : Finset V) (c r t : V) :=
  E.filter fun z => G.Adj c z ∧ G.Adj z r ∧ ¬G.Adj z t

/-- The two applications of (4) with c as the centre of the triple.
It suffices to count interior contacts. -/
def TripleLimit (E : Finset V) (r t : V) : Prop :=
  ∀ c ∈ common G E r t, ∀ A ⊆ E, c ∉ A →
    ((∀ z ∈ A, G.Adj z r ∧ (G.Adj z t ∨ G.Adj c z)) ∨
     (∀ z ∈ A, G.Adj z t ∧ (G.Adj z r ∨ G.Adj c z))) → A.card ≤ 4

private theorem wings (E : Finset V) (r t c : V) (hc : c ∈ common G E r t)
    (limit : TripleLimit G E r t) :
    (common G E r t).card + (singleSide G E c r t).card ≤ 5 ∧
    (common G E r t).card + (singleSide G E c t r).card ≤ 5 := by
  let C := common G E r t
  have bound (W : Finset V) (sub : W ⊆ E) (dis : Disjoint C W) (outside : c ∉ W)
      (p : (∀ z ∈ W, G.Adj z r ∧ G.Adj c z) ∨ (∀ z ∈ W, G.Adj z t ∧ G.Adj c z)) :
      C.card + W.card ≤ 5 := by
    have m := limit c hc (C.erase c ∪ W) (by
      apply union_subset _ sub
      exact (erase_subset _ _).trans (filter_subset _ _)) (by simp [outside]) (by
      rcases p with left | right
      · left
        intro z hz
        rcases mem_union.mp hz with a | b
        · have u := (mem_filter.mp (mem_erase.mp a).2).2
          exact ⟨u.1, Or.inl u.2⟩
        exact ⟨(left z b).1, Or.inr (left z b).2⟩
      · right
        intro z hz
        rcases mem_union.mp hz with a | b
        · have u := (mem_filter.mp (mem_erase.mp a).2).2
          exact ⟨u.2, Or.inl u.1⟩
        exact ⟨(right z b).1, Or.inr (right z b).2⟩)
    rw [card_union_of_disjoint (dis.mono_left (erase_subset c C)), card_erase_of_mem hc] at m
    change (common G E r t).card + W.card ≤ 5
    omega
  constructor
  · apply bound _ (filter_subset _ _) _ _ (Or.inl fun z hz => by
      have a := (mem_filter.mp hz).2
      exact ⟨a.2.1,a.1⟩)
    · exact disjoint_left.mpr fun _ a b => (mem_filter.mp b).2.2.2 (mem_filter.mp a).2.2
    · exact fun a => (mem_filter.mp a).2.1.ne rfl
  · apply bound _ (filter_subset _ _) _ _ (Or.inr fun z hz => by
      have a := (mem_filter.mp hz).2
      exact ⟨a.2.1,a.1⟩)
    · exact disjoint_left.mpr fun _ a b => (mem_filter.mp b).2.2.2 (mem_filter.mp a).2.1
    · exact fun a => (mem_filter.mp a).2.1.ne rfl

/-- Partition the neighbours inside E according to their adjacencies to r,t. -/
private theorem partition_bound (E K : Finset V) (r t c : V) (hc : c ∈ common G E r t)
    (limit : TripleLimit G E r t) :
    (nbr G (E ∪ K ∪ {r,t}) c).card ≤
      (nbr G (common G E r t) c).card + (neither G E r t).card +
      2 * (5 - (common G E r t).card) + 2 + (nbr G K c).card := by
  let X := nbr G (common G E r t) c
  let Y := neither G E r t
  let R := singleSide G E c r t
  let T := singleSide G E c t r
  have sub : nbr G (E ∪ K ∪ {r,t}) c ⊆ X ∪ Y ∪ R ∪ T ∪ {r,t} ∪ nbr G K c := by
    intro z hz
    obtain ⟨m,adj⟩ := mem_filter.mp hz
    simp only [mem_union] at m ⊢
    rcases m with (e | k) | a
    · left; left
      by_cases p : G.Adj z r <;> by_cases q : G.Adj z t <;>
        simp [X, Y, R, T, nbr, common, neither, singleSide, adj, e, p, q]
    · exact Or.inr (mem_filter.mpr ⟨k,adj⟩)
    · exact Or.inl (Or.inr a)
  have bound : (nbr G (E ∪ K ∪ {r,t}) c).card ≤
      X.card + Y.card + R.card + T.card + ({r,t} : Finset V).card + (nbr G K c).card := by
    apply le_trans (card_le_card sub)
    iterate 4
      apply le_trans (card_union_le _ _)
      apply Nat.add_le_add_right
    exact card_union_le _ _
  have a : (common G E r t).card + R.card ≤ 5 := (wings G E r t c hc limit).1
  have b : (common G E r t).card + T.card ≤ 5 := (wings G E r t c hc limit).2
  have p : ({r,t} : Finset V).card ≤ 2 := by
    simpa using card_insert_le r ({t} : Finset V)
  change _ ≤ X.card + Y.card + _ + 2 + _
  omega

/-- If five vertices see both terminals and none sees neither, the triple
bound isolates those five vertices from the rest of the connected end. -/
theorem common_bound (E : Finset V) (r t : V) (large : 6 ≤ E.card)
    (connected : ∀ A ⊆ E, A.Nonempty → A ≠ E →
      ∃ c ∈ A, ∃ z ∈ E, z ∉ A ∧ G.Adj c z)
    (limit : TripleLimit G E r t) :
    (common G E r t).card ≤ 5 ∧
      (common G E r t).card ≤ (neither G E r t).card + 4 := by
  let C := common G E r t
  let H := neither G E r t
  change C.card ≤ 5 ∧ C.card ≤ H.card + 4
  rcases C.eq_empty_or_nonempty with empty | ne
  · simp [empty]
  obtain ⟨u,hu⟩ := ne
  have ub : C.card ≤ 5 := Nat.le_trans (Nat.le_add_right _ _) (wings G E r t u hu limit).1
  refine ⟨ub, ?_⟩
  obtain ⟨c,hc,z,hz,out,adj⟩ := connected C (filter_subset _ _) ⟨u,hu⟩ (by
    intro eq
    rw [eq] at ub
    omega)
  have nb : ¬(G.Adj z r ∧ G.Adj z t) := fun p => out (mem_filter.mpr ⟨hz,p⟩)
  by_cases p : G.Adj z r
  · have pos : 0 < (singleSide G E c r t).card :=
      card_pos.mpr ⟨z, mem_filter.mpr ⟨hz,adj,p,fun q => nb ⟨p,q⟩⟩⟩
    have m : C.card + (singleSide G E c r t).card ≤ 5 := (wings G E r t c hc limit).1
    omega
  by_cases q : G.Adj z t
  · have pos : 0 < (singleSide G E c t r).card :=
      card_pos.mpr ⟨z, mem_filter.mpr ⟨hz,adj,q,p⟩⟩
    have m : C.card + (singleSide G E c t r).card ≤ 5 := (wings G E r t c hc limit).2
    omega
  have pos : 0 < H.card := card_pos.mpr ⟨z, mem_filter.mpr ⟨hz,p,q⟩⟩
  omega

/-- Each nonexceptional vertex sees the rest of C and exactly two roots.
A root cannot be shared by two such vertices. This works uniformly for
both possible sizes of C and does not require a separate clique lemma. -/
theorem no_tight (C K U : Finset V) (r t : V) (h : ℕ)
    (five : K.card = 5) (tight : C.card = h + 4) (size : C.card ≤ 5)
    (normal : U ⊆ C) (few : C.card ≤ U.card + 1)
    (sep : Disjoint C K) (rt : r ≠ t) (rc : r ∉ C) (tc : t ∉ C)
    (rk : r ∉ K) (tk : t ∉ K)
    (both : ∀ c ∈ C, G.Adj c r ∧ G.Adj c t)
    (deg : ∀ c ∈ U, 9 ≤ (nbr G C c).card + h + 2 * (5 - C.card) +
        2 + (nbr G K c).card)
    (two : ∀ c ∈ U, (nbr G K c).card ≤ 2)
    (cap : ∀ c ∈ C, ∀ d ∈ C, G.Adj c d →
      ∀ A : Finset V, (∀ a ∈ A, G.Adj c a ∧ G.Adj d a) → A.card ≤ 4) :
    False := by
  have full (c) (hc : c ∈ U) :
      nbr G C c = C.erase c ∧ (nbr G K c).card = 2 := by
    have sub : nbr G C c ⊆ C.erase c := by
      intro x hx
      obtain ⟨cx,adj⟩ := mem_filter.mp hx
      exact mem_erase.mpr ⟨adj.ne.symm, cx⟩
    have ce := card_erase_of_mem (normal hc)
    have b := card_le_card sub
    have m := deg c hc
    have l := two c hc
    exact ⟨eq_of_subset_of_card_le sub (by omega), by omega⟩
  have sees (c) (hc : c ∈ U) (x) (hx : x ∈ C) (ne : x ≠ c) : G.Adj c x := by
    have m : x ∈ nbr G C c := (full c hc).1.symm ▸ mem_erase.mpr ⟨ne, hx⟩
    exact (mem_filter.mp m).2
  have unique (z) (hz : z ∈ K) : (nbr G U z).card ≤ 1 := by
    apply card_le_one.mpr
    intro c hc d hd
    obtain ⟨uc,zc⟩ := mem_filter.mp hc
    obtain ⟨ud,zd⟩ := mem_filter.mp hd
    by_contra ne
    change c ≠ d at ne
    have cc := normal uc
    have cd := normal ud
    let B := (C.erase c).erase d
    have count : B.card = C.card - 1 - 1 := by
      unfold B
      rw [card_erase_of_mem (mem_erase.mpr ⟨ne.symm,cd⟩), card_erase_of_mem cc]
    have small := cap c cc d cd (sees c uc d cd ne.symm)
      (insert z (insert r (insert t B))) (by
        intro a ha
        simp only [mem_insert] at ha
        rcases ha with rfl | rfl | rfl | ha
        · exact ⟨zc.symm,zd.symm⟩
        · exact ⟨(both c cc).1,(both d cd).1⟩
        · exact ⟨(both c cc).2,(both d cd).2⟩
        obtain ⟨nd,m⟩ := mem_erase.mp ha
        obtain ⟨nc,ca⟩ := mem_erase.mp m
        exact ⟨sees c uc a ca nc,sees d ud a ca nd⟩)
    have zr : z ≠ r := ne_of_mem_of_not_mem hz rk
    have zt : z ≠ t := ne_of_mem_of_not_mem hz tk
    have zn : z ∉ C := fun a => disjoint_left.mp sep a hz
    have zb : z ∉ insert r (insert t B) := by simp [B, zr, zt, zn]
    have rb : r ∉ insert t B := by simp [B, rt, rc]
    have tb : t ∉ B := by simp [B, tc]
    rw [card_insert_of_not_mem zb, card_insert_of_not_mem rb, card_insert_of_not_mem tb] at small
    omega
  have total : U.card * 2 ≤ K.card := by
    calc
      _ = ∑ _c ∈ U, (2 : ℕ) := by simp
      _ = ∑ c ∈ U, (nbr G K c).card := sum_congr rfl fun c hc => (full c hc).2.symm
      _ = ∑ z ∈ K, (nbr G U z).card := swap_count G U K
      _ ≤ ∑ _z ∈ K, (1 : ℕ) := sum_le_sum unique
      _ = _ := by simp
  omega

/-- The numerical change in (7). The common interior neighbours are
exactly the possible duplicate nonroot edges. -/
noncomputable def gain (E K : Finset V) (v z : V) : ℤ :=
  4 - ((nbr G K z).card : ℤ) - ((nbr G E v ∩ nbr G E z).card : ℤ)

/-- Twice the rooted density, computed from internal degrees and incidences
with the roots. Each interior edge contributes twice to the first sum. -/
noncomputable def twiceDensity (E K : Finset V) : ℤ :=
  ((∑ x ∈ E, (nbr G E x).card : ℕ) : ℤ) +
    2 * ((∑ v ∈ K, (nbr G E v).card : ℕ) : ℤ) - 8 * (E.card : ℤ)

private theorem indicator {E : Finset V} (A : Finset V) (sub : A ⊆ E) :
    (∑ x ∈ E, if x ∈ A then (1 : ℕ) else 0) = A.card := by
  have e : E.filter (· ∈ A) = A := by
    ext x
    exact mem_filter.trans (and_iff_right_of_imp fun h => sub h)
  rw [← sum_filter, e, sum_const, smul_eq_mul, Nat.mul_one]

/-- (5) specialised to the end, summed with the two terminal incidences.
A vertex seeing both terminals contributes one extra, and one seeing
neither contributes one less. -/
theorem end_budget (E K : Finset V) (r t w : V)
    (eight : ∀ x ∈ E, 8 ≤ (nbr G (E ∪ K ∪ {r,t}) x).card)
    (nine : ∀ x ∈ E, x ≠ w → 9 ≤ (nbr G (E ∪ K ∪ {r,t}) x).card) :
    ((∑ v ∈ K, (nbr G E v).card : ℕ) : ℤ) + (neither G E r t).card ≤
      twiceDensity G E K + (common G E r t).card + 1 := by
  let C := common G E r t
  let H := neither G E r t
  let W := E ∩ {w}
  have point (x) (hx : x ∈ E) :
      8 + (if x ∈ H then 1 else 0) ≤
        (nbr G E x).card + (nbr G K x).card +
        (if x ∈ C then 1 else 0) + (if x ∈ W then 1 else 0) := by
    have dl : 9 ≤ (nbr G (E ∪ K ∪ {r,t}) x).card + (if x ∈ W then 1 else 0) := by
      by_cases eq : x = w
      · have m := eight x hx
        rw [if_pos (show x ∈ W from mem_inter.mpr ⟨hx,mem_singleton.mpr eq⟩)]
        omega
      · exact (nine x hx eq).trans (Nat.le_add_right _ _)
    have union (A B : Finset V) :
        (nbr G (A ∪ B) x).card ≤ (nbr G A x).card + (nbr G B x).card := by
      unfold nbr
      rw [filter_union]
      exact card_union_le _ _
    have a := union (E ∪ K) {r,t}
    have b := union E K
    have p : (nbr G {r,t} x).card + (if x ∈ H then 1 else 0) ≤
        1 + (if x ∈ C then 1 else 0) := by
      have s := union {r} {t}
      rw [show ({r} : Finset V) ∪ {t} = {r,t} by ext z; simp] at s
      by_cases m : G.Adj x r <;> by_cases n : G.Adj x t <;>
        simp only [nbr, filter_singleton, m, n, if_true, if_false, card_singleton, card_empty] at s <;>
        simp only [nbr, H, C, common, neither, mem_filter, hx, G.adj_comm r x, G.adj_comm t x,
          m, n, and_self, true_and, not_true_eq_false, not_false_eq_true,
          and_false, false_and, if_true, if_false] <;> omega
    omega
  have count := sum_le_sum point
  simp only [sum_add_distrib, sum_const, smul_eq_mul] at count
  rw [indicator H (filter_subset _ _), indicator C (filter_subset _ _),
    indicator W inter_subset_left, swap_count G E K] at count
  have one : W.card ≤ 1 := (card_le_card (show W ⊆ {w} from inter_subset_right)).trans
    (card_singleton w).le
  unfold twiceDensity
  change _ + (H.card : ℤ) ≤ _ + (C.card : ℤ) + 1
  omega

/-- The counting part of §2. The hypotheses are local to the end and
its seven terminals. The input ρ names the signed rooted density.
The conclusion refers to the numerical expression in (7). -/
theorem end_choice (E K : Finset V) (r t : V) (ρ : ℤ)
    (five : K.card = 5) (sep : Disjoint E K)
    (rt : r ≠ t) (re : r ∉ E) (te : t ∉ E) (rk : r ∉ K) (tk : t ∉ K)
    (connected : ∀ A ⊆ E, A.Nonempty → A ≠ E →
      ∃ c ∈ A, ∃ z ∈ E, z ∉ A ∧ G.Adj c z)
    (eight : ∀ x ∈ E, 8 ≤ (nbr G (E ∪ K ∪ {r,t}) x).card)
    (degrees : ∃ w : V, ∀ c ∈ E, c ≠ w → 9 ≤ (nbr G (E ∪ K ∪ {r,t}) c).card)
    (cap : ∀ c ∈ E, ∀ d ∈ E, G.Adj c d →
      ∀ A : Finset V, (∀ a ∈ A, G.Adj c a ∧ G.Adj d a) → A.card ≤ 4)
    (limit : TripleLimit G E r t)
    (expand : ∀ J ⊆ K, J.Nonempty → J.card + 1 ≤ (hit G E J).card)
    (density : twiceDensity G E K = 2 * ρ) :
    5 ≤ ρ ∨ ∃ v ∈ K, ∃ z ∈ E, G.Adj v z ∧ 5 ≤ ρ + gain G E K v z := by
  by_cases big : 5 ≤ ρ
  · exact Or.inl big
  right
  let C := common G E r t
  let h := (neither G E r t).card
  have sub : C ⊆ E := filter_subset _ _
  have large : 6 ≤ E.card := by
    have b := expand K (Subset.refl K) (card_pos.mp (by omega))
    rw [five] at b
    exact b.trans (card_le_card (filter_subset _ _))
  obtain ⟨size,gap⟩ := common_bound G E r t large connected limit
  obtain ⟨w,high⟩ := degrees
  have budget := end_budget G E K r t w eight high
  rw [density] at budget
  have choose : ∃ v ∈ K, ∃ z ∈ E, G.Adj v z ∧
      (nbr G E v).card + (nbr G K z).card ≤ ρ.toNat := by
    by_contra! noEdge
    obtain ⟨_,tight,two⟩ := tight_of_no_choice G E K ρ.toNat C.card h five expand
      (by omega) gap (by unfold C h; omega) noEdge
    have few : C.card ≤ (C.erase w).card + 1 := by rw [card_erase_eq_ite]; split <;> omega
    apply no_tight G C K (C.erase w) r t h five tight size (erase_subset _ _) few
      (sep.mono_left sub) rt (fun a => re (sub a)) (fun a => te (sub a)) rk tk
    · exact fun _ a => (mem_filter.mp a).2
    · intro c hc
      obtain ⟨ne,m⟩ := mem_erase.mp hc
      exact (high c (sub m) ne).trans (partition_bound G E K r t c m limit)
    · exact fun c hc => two c (sub (mem_erase.mp hc).2)
    · exact fun c hc d hd => cap c (sub hc) d (sub hd)
  obtain ⟨v,hv,z,hz,adj,ok⟩ := choose
  refine ⟨v,hv,z,hz,adj,?_⟩
  have mem : z ∈ nbr G E v := mem_filter.mpr ⟨hz,adj⟩
  have less : nbr G E v ∩ nbr G E z ⊆ (nbr G E v).erase z := by
    intro x hx
    obtain ⟨a,b⟩ := mem_inter.mp hx
    exact mem_erase.mpr ⟨(mem_filter.mp b).2.ne.symm,a⟩
  have b := card_le_card less
  have e := card_erase_add_one mem
  unfold gain
  omega

#print axioms end_choice

end SevenColour.EndCount
