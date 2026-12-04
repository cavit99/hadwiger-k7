module

public import Paper2.HighTangle.Fans
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace Paper2.HighTangle

open Set Finset

private theorem exists_small_indegree {ι : Type} [DecidableEq ι]
    (arc : ι → ι → Prop) [DecidableRel arc] (S : Finset ι) (d : ℕ)
    (hn : S.Nonempty) (hout : ∀ i ∈ S, (S.filter (arc i)).card ≤ d) :
    ∃ i ∈ S, (S.filter (fun j => arc j i)).card ≤ d := by
  classical
  by_contra! hx
  have hsum : ∑ i ∈ S, (S.filter (fun j => arc j i)).card = ∑ i ∈ S, (S.filter (arc i)).card := by
    simp_rw [Finset.card_eq_sum_ones, Finset.sum_filter]
    rw [Finset.sum_comm]
  obtain ⟨i, hi⟩ := hn
  have hl : ∑ _ ∈ S, d < ∑ i ∈ S, (S.filter (fun j => arc j i)).card :=
    Finset.sum_lt_sum (fun i hi => (hx i hi).le) ⟨i, hi, hx i hi⟩
  exact (not_le_of_gt hl) (hsum.trans_le (Finset.sum_le_sum hout))

/-- Iteratively remove a vertex of in-degree and out-degree at most d
together with its neighbours. The surviving chosen vertices are independent
in the underlying undirected conflict graph. -/
theorem independent_of_outdegree_bound {ι : Type} [DecidableEq ι]
    (arc : ι → ι → Prop) [DecidableRel arc] (S : Finset ι) (d : ℕ)
    (hout : ∀ i ∈ S, (S.filter (arc i)).card ≤ d) :
    ∃ J : Finset ι, J ⊆ S ∧ S.card ≤ (2 * d + 1) * J.card ∧
      (J : Set ι).Pairwise (fun i j => ¬ arc i j ∧ ¬ arc j i) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hn : S.Nonempty
  · obtain ⟨i, hi, hdi⟩ := exists_small_indegree arc S d hn hout
    let excluded := insert i (S.filter (arc i) ∪ S.filter (fun j => arc j i))
    have hsub : excluded ⊆ S := Finset.insert_subset hi
      (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    let R := S \ excluded
    have hnot : i ∉ R := fun h => (Finset.mem_sdiff.1 h).2 (Finset.mem_insert_self _ _)
    have hR : R ⊂ S := Finset.ssubset_iff_subset_ne.2 ⟨Finset.sdiff_subset, fun he => hnot (he.symm ▸ hi)⟩
    obtain ⟨J, hJ, hsize, hd⟩ := ih R hR (fun j hj =>
      (Finset.card_le_card (Finset.filter_subset_filter _ hR.le)).trans (hout j (hR.le hj)))
    have hJne : i ∉ J := fun h => hnot (hJ h)
    have harc (j : ι) (hj : j ∈ J) : ¬ arc i j ∧ ¬ arc j i := by
      obtain ⟨hjs, hjnot⟩ := Finset.mem_sdiff.1 (hJ hj)
      exact ⟨fun h => hjnot (Finset.mem_insert_of_mem (Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hjs, h⟩))),
        fun h => hjnot (Finset.mem_insert_of_mem (Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hjs, h⟩)))⟩
    refine ⟨insert i J, Finset.insert_subset hi (hJ.trans hR.le), ?_, ?_⟩
    · have hc := Finset.card_sdiff_add_card_eq_card hsub
      have hbound := Finset.card_insert_le (s := S.filter (arc i) ∪ S.filter (fun j => arc j i)) (a := i)
      have hsum := Finset.card_union_le (S.filter (arc i)) (S.filter (fun j => arc j i))
      have hdout := hout i hi
      change R.card + excluded.card = S.card at hc
      change excluded.card ≤ _ at hbound
      rw [Finset.card_insert_of_notMem hJne, Nat.mul_succ]
      omega
    · intro u hu v hv hne
      simp only [Finset.mem_coe, Finset.mem_insert] at hu hv
      rcases hu with rfl | hu <;> rcases hv with rfl | hv
      · exact (hne rfl).elim
      · exact harc _ hv
      · exact (harc _ hu).symm
      · exact hd hu hv hne
  · rw [Finset.not_nonempty_iff_eq_empty] at hn
    subst S
    exact ⟨∅, by simp⟩

/-- With 33N disjoint fans and stars of order at most sixteen, retain N
whose stars avoid every other retained fan. -/
theorem retain_nonconflicting_fans {V ι : Type} [Finite V] [Fintype ι]
    (star fan : ι → Set V) (hs : ∀ i, (star i).ncard ≤ 16)
    (hf : Pairwise fun i j => Disjoint (fan i) (fan j))
    (N : ℕ) (hsize : 33 * N ≤ Fintype.card ι) :
    ∃ e : Fin N ↪ ι, Pairwise (fun i j => Disjoint (star (e i)) (fan (e j))) := by
  classical
  let arc (i j : ι) := i ≠ j ∧ ¬ Disjoint (star i) (fan j)
  have hdeg (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) :
      (Finset.univ.filter (arc i)).card ≤ 16 := by
    let S := Finset.univ.filter (arc i)
    have exists_contact (j : S) : ∃ v : V, v ∈ star i ∧ v ∈ fan j.val :=
      Set.not_disjoint_iff_nonempty_inter.1 (Finset.mem_filter.1 j.2).2.2
    choose x hxs hxf using exists_contact
    let f : S → star i := fun j => ⟨x j, hxs j⟩
    have hinj : Function.Injective f := by
      intro j k he
      by_contra hn
      have hne : j.val ≠ k.val := fun h => hn (Subtype.ext h)
      have eq : x j = x k := congrArg Subtype.val he
      exact Set.disjoint_left.1 (hf hne) (hxf j) (eq ▸ hxf k)
    have hcard : S.card ≤ (star i).ncard := by simpa using Nat.card_le_card_of_injective f hinj
    exact hcard.trans (hs i)
  obtain ⟨J, _, hJ, hd⟩ := independent_of_outdegree_bound arc Finset.univ 16 hdeg
  have hN : N ≤ J.card := by simp only [Finset.card_univ] at hJ; omega
  obtain ⟨Q, hQ, hc⟩ := Finset.exists_subset_card_eq hN
  let e : Fin N ≃ Q := (Fintype.equivFinOfCardEq (by simp [hc])).symm
  refine ⟨⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩, ?_⟩
  intro i j hij
  by_contra hb
  have hne : (e i).val ≠ (e j).val := (Subtype.val_injective.comp e.injective).ne hij
  exact (hd (hQ (e i).2) (hQ (e j).2) hne).1 ⟨hne, hb⟩

/-- Thinning also keeps the assembled routings disjoint, since each uses
only its own fan and its own short closed star. -/
theorem retain_disjoint_fan_routings {V ι : Type} [Finite V] [Fintype ι]
    (star fan route : ι → Set V) (hs : ∀ i, (star i).ncard ≤ 16)
    (hstars : Pairwise fun i j => Disjoint (star i) (star j))
    (hfans : Pairwise fun i j => Disjoint (fan i) (fan j))
    (hroute : ∀ i, route i ⊆ star i ∪ fan i)
    (N : ℕ) (hsize : 33 * N ≤ Fintype.card ι) :
    ∃ e : Fin N ↪ ι, Pairwise fun i j => Disjoint (route (e i)) (route (e j)) := by
  obtain ⟨e, hcross⟩ := retain_nonconflicting_fans star fan hs hfans N hsize
  refine ⟨e, fun i j hij => ?_⟩
  have hne := e.injective.ne hij
  exact (((hstars hne).union_right (hcross hij)).union_left
    ((hcross hij.symm).symm.union_right (hfans hne))).mono (hroute _) (hroute _)

end Paper2.HighTangle
