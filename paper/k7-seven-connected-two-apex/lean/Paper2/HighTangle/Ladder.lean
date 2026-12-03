module

public import Paper2.OrdinaryPinwheel
public import Paper2.HighTangle.Fans

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

private theorem interval_packing_cover {ι : Type} [DecidableEq ι]
    (left right : ι → ℕ) (hends : ∀ i, left i ≤ right i) (S : Finset ι) :
    ∃ (J : Finset ι) (P : Finset ℕ), J ⊆ S ∧ P.card ≤ J.card ∧
      (J : Set ι).Pairwise (fun i j => Disjoint (Icc (left i) (right i)) (Icc (left j) (right j))) ∧
      ∀ i ∈ S, ∃ p ∈ P, p ∈ Icc (left i) (right i) := by
  classical
  induction S using Finset.strongInductionOn
  rename_i S ih
  by_cases hS : S.Nonempty
  · obtain ⟨i, hi, hmin⟩ := Finset.exists_min_image S right hS
    let R := S.filter (fun j => right i < left j)
    have hiR : i ∉ R := fun h => (not_lt_of_ge (hends i)) (Finset.mem_filter.1 h).2
    have hRS : R ⊂ S :=
      ssubset_iff_subset_ne.2 ⟨Finset.filter_subset _ _, fun h => hiR (h.symm ▸ hi)⟩
    obtain ⟨J, P, hJ, hcard, hd, hp⟩ := ih R hRS
    have hiJ : i ∉ J := fun h => hiR (hJ h)
    have new_disjoint (j : ι) (hj : j ∈ J) :
        Disjoint (Icc (left i) (right i)) (Icc (left j) (right j)) :=
      Set.disjoint_left.2 (fun _ ha hb =>
        (not_lt_of_ge (hb.1.trans ha.2)) (Finset.mem_filter.1 (hJ hj)).2)
    refine ⟨insert i J, insert (right i) P, Finset.insert_subset hi (hJ.trans hRS.le), ?_, ?_, ?_⟩
    · have hle := Finset.card_insert_le (s := P) (a := right i)
      rw [Finset.card_insert_of_notMem hiJ]
      omega
    · intro a ha b hb hne
      simp only [Finset.mem_coe, Finset.mem_insert] at ha hb
      rcases ha with rfl | ha <;> rcases hb with rfl | hb
      · exact (hne rfl).elim
      · exact new_disjoint _ hb
      · exact (new_disjoint _ ha).symm
      · exact hd ha hb hne
    · intro j hj
      by_cases h : right i < left j
      · obtain ⟨p, hP, hmem⟩ := hp j (Finset.mem_filter.2 ⟨hj, h⟩)
        exact ⟨p, Finset.mem_insert_of_mem hP, hmem⟩
      · exact ⟨right i, Finset.mem_insert_self _ _, le_of_not_gt h, hmin j hj⟩
  · rw [Finset.not_nonempty_iff_eq_empty] at hS
    subst S
    exact ⟨∅, ∅, by simp⟩

/-- The endpoint-counting step in Lemma 4.8. Either enough intervals are
pairwise disjoint or enough share a point. -/
theorem intervals_disjoint_or_overlap {ι : Type} [Fintype ι]
    (left right : ι → ℕ) (hends : ∀ i, left i ≤ right i) (r : ℕ)
    (hsize : (r - 1) ^ 2 < Fintype.card ι) :
    (∃ J : Finset ι, r ≤ J.card ∧
      (J : Set ι).Pairwise (fun i j => Disjoint (Icc (left i) (right i)) (Icc (left j) (right j)))) ∨
    (∃ (p : ℕ) (J : Finset ι), r ≤ J.card ∧ ∀ i ∈ J, p ∈ Icc (left i) (right i)) := by
  classical
  obtain ⟨J, P, _, hP, hJ, hhit⟩ := interval_packing_cover left right hends Finset.univ
  by_cases hlarge : r ≤ J.card
  · exact Or.inl ⟨J, hlarge, hJ⟩
  · right
    choose f hfp hfi using fun i : ι => hhit i (Finset.mem_univ i)
    by_contra! hn
    have hb (p : ℕ) : (Finset.univ.filter (fun i => f i = p)).card ≤ r - 1 := by
      have hs := hn p (Finset.univ.filter (fun i => f i = p))
      have ht : ∀ i, f i = p → p ∈ Icc (left i) (right i) := fun i h => h ▸ hfi i
      have hlt : (Finset.univ.filter (fun i => f i = p)).card < r := by
        by_contra! hl
        obtain ⟨i, hi, hnot⟩ := hs hl
        exact hnot (ht i (Finset.mem_filter.1 hi).2)
      omega
    have hsum := Finset.card_eq_sum_card_fiberwise (s := Finset.univ)
      (t := P) (f := f) (fun i _ => hfp i)
    have hbound := Finset.sum_le_sum fun (p : ℕ) (_ : p ∈ P) => hb p
    simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ] at hsum hbound
    have hr : P.card ≤ r - 1 := by omega
    have hn' := Nat.mul_le_mul_right (r - 1) hr
    exact (not_le_of_gt hsize) (hsum.le.trans (hbound.trans (by simpa [pow_two] using hn')))

/-- Once alternating ends are excluded by Jordan separation, paths whose
intervals meet at a common interior point have reverse endpoint order. -/
theorem nesting_of_nonalternating {ι : Type} {left right : ι → ℕ} {p : ℕ}
    (hleft : ∀ i, left i < p) (hright : ∀ i, p < right i)
    (hinj : Function.Injective right)
    (hnoncross : ∀ i j, ¬ (left i < left j ∧ left j < right i ∧ right i < right j))
    {i j : ι} (h : left i < left j) : right j < right i := by
  have hmiddle := (hleft j).trans (hright i)
  exact lt_of_le_of_ne (le_of_not_gt (fun hr => hnoncross i j ⟨h, hmiddle, hr⟩))
    (fun he => h.ne (congrArg left (hinj he).symm))

private theorem order_selected_by_left {ι : Type} (S : Finset ι) (left : ι → ℕ)
    (hinj : Function.Injective left) {r : ℕ} (hs : r ≤ S.card) :
    ∃ select : Fin r ↪ ι, (∀ i, select i ∈ S) ∧ StrictMono (left ∘ select) := by
  classical
  let I := S.image left
  have hI : r ≤ I.card := by
    rw [show I.card = S.card from Finset.card_image_of_injective S hinj]
    exact hs
  let p := I.orderEmbOfCardLe hI
  have hp (i : Fin r) : ∃ u ∈ S, left u = p i :=
    Finset.mem_image.1 (Finset.orderEmbOfCardLe_mem I hI i)
  choose f hf hfp using hp
  have hi : StrictMono (left ∘ f) := by
    intro i j hij
    change left (f i) < left (f j)
    rw [hfp, hfp]
    exact p.strictMono hij
  exact ⟨⟨f, fun _ _ he => hi.injective (congrArg left he)⟩, hf, hi⟩

/-- Order a selected family of disjoint fan intervals along the working rim. -/
theorem order_disjoint_intervals {ι : Type} (S : Finset ι) (left right : ι → ℕ)
    (hinj : Function.Injective left) (hends : ∀ i, left i ≤ right i) {r : ℕ} (hs : r ≤ S.card)
    (hd : (S : Set ι).Pairwise fun i j => Disjoint (Icc (left i) (right i)) (Icc (left j) (right j))) :
    ∃ select : Fin r ↪ ι, (∀ i, select i ∈ S) ∧
      ∀ i j, i < j → right (select i) < left (select j) := by
  obtain ⟨select, hmem, hord⟩ := order_selected_by_left S left hinj hs
  refine ⟨select, hmem, fun i j hij => ?_⟩
  by_contra! hn
  exact Set.disjoint_left.1 (hd (hmem i) (hmem j) (select.injective.ne hij.ne))
    (show left (select j) ∈ Icc (left (select i)) (right (select i)) from ⟨(hord hij).le, hn⟩)
    ⟨le_rfl, hends (select j)⟩

/-- Ordered first feet and reverse-ordered last feet for selected fans whose
intervals share a point. Distinct feet give a strict gap between the two
families, even when the common point is at an endpoint. -/
theorem order_nested_intervals {ι : Type} (S : Finset ι) (left right : ι → ℕ)
    (hl : Function.Injective left) (hr : Function.Injective right)
    (hends : ∀ i j, left i ≠ right j) {r : ℕ} (hs : r ≤ S.card)
    (p : ℕ) (hp : ∀ i ∈ S, p ∈ Icc (left i) (right i))
    (hnonalternating : ∀ i j, ¬ (left i < left j ∧ left j < right i ∧ right i < right j)) :
    ∃ select : Fin r ↪ ι, (∀ i, select i ∈ S) ∧ StrictMono (left ∘ select) ∧
      StrictAnti (right ∘ select) ∧ ∀ i j, left (select i) < right (select j) := by
  obtain ⟨select, hmem, hord⟩ := order_selected_by_left S left hl hs
  have gap (i j) : left (select i) < right (select j) :=
    lt_of_le_of_ne ((hp _ (hmem i)).1.trans (hp _ (hmem j)).2) (hends _ _)
  refine ⟨select, hmem, hord, ?_, gap⟩
  intro i j hij
  have hn := hnonalternating (select i) (select j)
  exact lt_of_le_of_ne (le_of_not_gt (fun h => hn ⟨hord hij, gap j i, h⟩))
    (fun he => hij.ne (select.injective (hr he.symm)))

/-- The final use of Norin–Thomas in Lemma 4.8. The planar construction
must supply the subdivision and an internal centre on each rung. -/
theorem planar_of_ladder_centres {V : Type} [Finite V] {G : SimpleGraph V}
    (nt : OrdinaryPinwheel.NT2016_10_2) (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (S : OrdinaryPinwheel.LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (outside : Disjoint (range hubs) S.carrier.verts)
    (center : Fin 104 → V)
    (hon : ∀ i, center i ∈ S.interior (.rung i))
    (ha : ∀ i j, G.Adj (hubs j) (center i)) : IsPlanar (delete G (range hubs)) := by
  let rungIndex (i : Fin 52) : Fin 104 := ⟨2 * i.val + 1, by omega⟩
  let C (i : Fin 52) : OrdinaryPinwheel.RungContact S hubs i :=
    .direct (center (rungIndex i)) (hon (rungIndex i)) (ha (rungIndex i))
  exact OrdinaryPinwheel.planar_delete_of_contacts nt hc hfree S hubs outside C
    (fun _ _ _ => empty_disjoint _)

end Paper2.HighTangle
