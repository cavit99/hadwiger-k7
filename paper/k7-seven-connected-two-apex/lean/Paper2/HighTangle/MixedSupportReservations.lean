module

public import Paper2.HighTangle.TorsoFaces
import Mathlib.Data.Finset.Powerset

@[expose] public section

namespace Paper2.HighTangle

open Set

variable {V I : Type}

/-- Reserve bounded vertex-disjoint families of singletons and pairs
for a finite set of labels. Any support remaining outside the reservation
has a full private family for its label. -/
theorem reserve_disjoint_mixed_supports (labels : Finset I) (U : I → Finset (Finset V)) (cap : I → ℕ)
    (hU : ∀ i ∈ labels, ∀ A ∈ U i, A.Nonempty ∧ A.card ≤ 2) :
    ∃ R : Finset V, R.card ≤ ∑ i ∈ labels, 2 * cap i ∧
      ∀ i ∈ labels, ∀ A ∈ U i, Disjoint A R → ∃ e : Fin (cap i) ↪ Finset V,
        (∀ j, e j ∈ U i ∧ e j ⊆ R) ∧ Pairwise (fun j k => Disjoint (e j) (e k)) := by
  classical
  let separate (A B : Finset V) := Disjoint A B
  let possible (i : I) := (U i).powerset.filter (fun K : Finset (Finset V) =>
    K.card ≤ cap i ∧ (K : Set (Finset V)).Pairwise separate)
  have chooseK (i : I) : ∃ K ∈ possible i, ∀ L ∈ possible i, L.card ≤ K.card :=
    (possible i).exists_max_image Finset.card ⟨∅, by simp [possible]⟩
  choose K hK maxK using chooseK
  have hKU (i : I) : K i ⊆ U i := Finset.mem_powerset.1 ((Finset.mem_filter.1 (hK i)).1)
  have hCap (i : I) : (K i).card ≤ cap i := (Finset.mem_filter.1 (hK i)).2.1
  have hSep (i : I) : (K i : Set (Finset V)).Pairwise separate := (Finset.mem_filter.1 (hK i)).2.2
  let all (i : I) := (K i).biUnion id
  let R := labels.biUnion all
  have each (i : I) (hi : i ∈ labels) (A : Finset V) (hA : A ∈ K i) : A ⊆ R :=
    fun _ hv => Finset.mem_biUnion.2 ⟨i, hi, Finset.mem_biUnion.2 ⟨A, hA, hv⟩⟩
  have count (i : I) (hi : i ∈ labels) : (all i).card ≤ 2 * cap i := calc
    _ ≤ ∑ A ∈ K i, A.card := Finset.card_biUnion_le
    _ ≤ ∑ _ ∈ K i, 2 := Finset.sum_le_sum (fun A hA => (hU i hi A (hKU i hA)).2)
    _ = 2 * (K i).card := by simp [Nat.mul_comm]
    _ ≤ _ := Nat.mul_le_mul_left _ (hCap i)
  refine ⟨R, Finset.card_biUnion_le.trans (Finset.sum_le_sum count), ?_⟩
  intro i hi A hA hAR
  have hnot : A ∉ K i := by
    intro h
    obtain ⟨v, hv⟩ := (hU i hi A hA).1
    exact Finset.disjoint_left.1 hAR hv (each i hi A h hv)
  have hfull : cap i ≤ (K i).card := by
    by_contra! hn
    have hex : insert A (K i) ∈ possible i := by
      refine Finset.mem_filter.2 ⟨Finset.mem_powerset.2 (Finset.insert_subset hA (hKU i)), ?_, ?_⟩
      · rw [Finset.card_insert_of_notMem hnot]
        omega
      · have sep (D : Finset V) (hD : D ∈ K i) : separate A D := by
          refine Finset.disjoint_left.2 fun v hv hv' => ?_
          exact Finset.disjoint_left.1 hAR hv (each i hi D hD hv')
        intro C hC D hD hCD
        rcases Finset.mem_insert.1 hC with rfl | hc <;> rcases Finset.mem_insert.1 hD with rfl | hd
        · exact (hCD rfl).elim
        · exact sep _ hd
        · exact (sep _ hc).symm
        · exact hSep i hc hd hCD
    have h := maxK i _ hex
    rw [Finset.card_insert_of_notMem hnot] at h
    omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset (show Fintype.card (Fin (cap i)) ≤ (K i).card from by
    rw [Fintype.card_fin]; exact hfull)
  exact ⟨e, fun j => ⟨hKU i (he ⟨j, rfl⟩), each i hi (e j) (he ⟨j, rfl⟩)⟩,
    fun j k h => hSep i (he ⟨j, rfl⟩) (he ⟨k, rfl⟩) (e.injective.ne h)⟩

end Paper2.HighTangle
