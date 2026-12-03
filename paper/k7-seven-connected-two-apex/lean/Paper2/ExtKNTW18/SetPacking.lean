module

public import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset

@[expose] public section

namespace Paper2.ExtKNTW18

/-- A bound for selecting a family whose pairwise intersections are all
contained in a set of size at most the size of one member. -/
def intersectionSelectionBound : ℕ → ℕ → ℕ
  | 0, r => r
  | d + 1, r => r + r * (d + 1) * intersectionSelectionBound d r

/-- A bounded-size finite family with enough indices has a subfamily
whose overlaps are confined to a bounded set. Repeated members are
allowed and the selected subfamily has exactly `r` indices. -/
theorem select_with_bounded_intersections {ι α : Type} [DecidableEq ι] [DecidableEq α]
    {d r : ℕ} (I : Finset ι) (F : ι → Finset α)
    (hsize : ∀ i ∈ I, (F i).card ≤ d) (hmany : intersectionSelectionBound d r ≤ I.card) :
    ∃ J ⊆ I, J.card = r ∧ ∃ Z : Finset α, Z.card ≤ d ∧
      ∀ i ∈ J, ∀ j ∈ J, i ≠ j → F i ∩ F j ⊆ Z := by
  classical
  induction d generalizing I F with
  | zero =>
    obtain ⟨J, hJ, hr⟩ := Finset.exists_subset_card_eq (show r ≤ I.card from hmany)
    refine ⟨J, hJ, hr, ∅, by simp, fun i hi _ _ _ => ?_⟩
    have he : F i = ∅ := Finset.card_eq_zero.mp (Nat.le_zero.mp (hsize i (hJ hi)))
    simp [he]
  | succ d ih =>
    let fiber (v : α) := I.filter fun i => v ∈ F i
    by_cases hex : ∃ v, intersectionSelectionBound d r ≤ (fiber v).card
    · obtain ⟨v, hv⟩ := hex
      have hsize' (i : ι) (hi : i ∈ fiber v) : ((F i).erase v).card ≤ d := by
        obtain ⟨hiI, hiv⟩ := Finset.mem_filter.mp hi
        have hc := hsize i hiI
        rw [Finset.card_erase_of_mem hiv]
        omega
      obtain ⟨J, hJ, hr, Z, hZ, hmeet⟩ := ih (fiber v) (fun i => (F i).erase v) hsize' hv
      refine ⟨J, hJ.trans (Finset.filter_subset _ _), hr, insert v Z, ?_, ?_⟩
      · exact (Finset.card_insert_le _ _).trans (by omega)
      · intro i hi j hj hij w hw
        by_cases h : w = v
        · exact Finset.mem_insert.mpr (Or.inl h)
        · exact Finset.mem_insert.mpr (Or.inr (hmeet i hi j hj hij
            (Finset.mem_inter.mpr ⟨Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hw).1⟩,
              Finset.mem_erase.mpr ⟨h, (Finset.mem_inter.mp hw).2⟩⟩)))
    let disjointFamily (J : Finset ι) := ∀ i ∈ J, ∀ j ∈ J, i ≠ j → Disjoint (F i) (F j)
    let C := I.powerset.filter disjointFamily
    have memC (J) : J ∈ C ↔ J ⊆ I ∧ disjointFamily J := by
      simp only [C, Finset.mem_filter, Finset.mem_powerset]
    have hC : C.Nonempty := ⟨∅, (memC _).mpr ⟨Finset.empty_subset _,
      fun _ hi => (Finset.notMem_empty _ hi).elim⟩⟩
    obtain ⟨J, hJ, hmax⟩ := C.exists_max_image Finset.card hC
    obtain ⟨hsub, hJdis⟩ := (memC _).mp hJ
    by_cases hr : r ≤ J.card
    · obtain ⟨K, hK, hk⟩ := Finset.exists_subset_card_eq hr
      refine ⟨K, hK.trans hsub, hk, ∅, by simp, ?_⟩
      intro i hi j hj hij v hv
      exact (Finset.disjoint_left.mp (hJdis i (hK hi) j (hK hj) hij)
        (Finset.mem_inter.mp hv).1 (Finset.mem_inter.mp hv).2).elim
    let W := J.biUnion F
    have hcover : I ⊆ J ∪ W.biUnion fiber := by
      intro i hi
      by_cases hiJ : i ∈ J
      · exact Finset.mem_union.mpr (Or.inl hiJ)
      apply Finset.mem_union.mpr
      right
      by_contra! hn
      have hd (j : ι) (hj : j ∈ J) : Disjoint (F i) (F j) := by
        apply Finset.disjoint_left.mpr
        intro v hvi hvj
        exact hn (Finset.mem_biUnion.mpr ⟨v, Finset.mem_biUnion.mpr ⟨j, hj, hvj⟩,
          Finset.mem_filter.mpr ⟨hi, hvi⟩⟩)
      have hint : insert i J ∈ C := by
        refine (memC _).mpr ⟨Finset.insert_subset hi hsub, ?_⟩
        intro a ha b hb hab
        rcases Finset.mem_insert.mp ha with ha | ha <;> rcases Finset.mem_insert.mp hb with hb | hb
        · exact (hab (ha.trans hb.symm)).elim
        · exact ha.symm ▸ hd b hb
        · exact hb.symm ▸ (hd a ha).symm
        · exact hJdis a ha b hb hab
      have hcard := hmax (insert i J) hint
      rw [Finset.card_insert_of_notMem hiJ] at hcard
      omega
    have hW : W.card ≤ J.card * (d + 1) :=
      Finset.card_biUnion_le_card_mul J F (d + 1) (fun i hi => hsize i (hsub hi))
    have hfiber (v : α) : (fiber v).card ≤ intersectionSelectionBound d r :=
      Nat.le_of_lt (lt_of_not_ge (fun hv => hex ⟨v, hv⟩))
    have htotal := (Finset.card_le_card hcover).trans
      ((Finset.card_union_le _ _).trans (Nat.add_le_add_left
        ((Finset.card_biUnion_le_card_mul W fiber _ (fun v _ => hfiber v)).trans
          (Nat.mul_le_mul_right _ (hW.trans (Nat.mul_le_mul_right _ (by omega : J.card ≤ r))))) _))
    simp only [intersectionSelectionBound] at hmany
    omega

end Paper2.ExtKNTW18
