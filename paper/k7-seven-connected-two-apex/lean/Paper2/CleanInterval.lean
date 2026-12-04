module

public import Paper2.Parameters

@[expose] public section

namespace Paper2

/-- A run of consecutive sections survives when the number of disjoint
candidate intervals exceeds the number of bad sections. -/
theorem exists_clean_interval {n k : ℕ} (bad : Finset (Fin n))
    (hlen : (bad.card + 1) * k ≤ n) :
    ∃ a : ℕ, a + k ≤ n ∧ ∀ i : Fin n, a ≤ i.val → i.val < a + k → i ∉ bad := by
  classical
  by_contra! h
  have hit (j : Fin (bad.card + 1)) :
      ∃ i : ↥bad, j.val * k ≤ i.val.val ∧ i.val.val < (j.val + 1) * k := by
    have hend : (j.val + 1) * k ≤ n :=
      (Nat.mul_le_mul_right k (Nat.succ_le_of_lt j.isLt)).trans hlen
    obtain ⟨i, ha, hb, hi⟩ := h (j.val * k) (by rwa [Nat.add_mul, Nat.one_mul] at hend)
    exact ⟨⟨i, hi⟩, ha, by simpa only [Nat.add_mul, Nat.one_mul] using hb⟩
  choose pick hstart hend using hit
  have hinj : Function.Injective pick := by
    have neq (i j : Fin (bad.card + 1)) (hij : i < j) : pick i ≠ pick j := by
      intro he
      have hle : (i.val + 1) * k ≤ j.val * k := Nat.mul_le_mul_right k hij
      exact (not_lt_of_ge ((hstart j).trans' hle)) (he ▸ hend i)
    intro i j he
    by_contra hn
    exact (lt_or_gt_of_ne hn).elim (fun hlt => neq i j hlt he)
      (fun hlt => neq j i hlt he.symm)
  have hc := Fintype.card_le_of_injective pick hinj
  simp only [Fintype.card_fin, Fintype.card_coe] at hc
  omega

/-- The four obstruction types can be indexed by ordered rail triples with
one spare label for types using only two rails. -/
abbrev SectionObstructionIndex (q : ℕ) :=
  Fin 4 × Fin (q + 1) × Fin (q + 1) × Fin (q + 1)

noncomputable def obstructionOccurrences {n k : ℕ}
    (obstruction : Fin n → SectionObstructionIndex k → Prop)
    (t : SectionObstructionIndex k) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun i => obstruction i t

/-- Lemma 5.6's clean interval follows from its bound on the number of
occurrences of each obstruction type, using the paper's exact constants. -/
theorem clean_interval_of_bounded_occurrences {q w : ℕ} (hqw : q ≤ w)
    (obstruction : Fin (groupedSectionCount w) → SectionObstructionIndex q → Prop)
    (hbound : ∀ t, (obstructionOccurrences obstruction t).card ≤ 1000 * (q + 2)) :
    ∃ a, a + cleanSectionCount w ≤ groupedSectionCount w ∧
      ∀ i : Fin (groupedSectionCount w), a ≤ i.val → i.val < a + cleanSectionCount w →
        ∀ t, ¬ obstruction i t := by
  classical
  let bad := (Finset.univ : Finset (SectionObstructionIndex q)).biUnion (obstructionOccurrences obstruction)
  have hc : bad.card ≤ badSectionBound w := by
    calc
      bad.card ≤ ∑ t : SectionObstructionIndex q, (obstructionOccurrences obstruction t).card := Finset.card_biUnion_le
      _ ≤ ∑ _t : SectionObstructionIndex q, 1000 * (q + 2) :=
        Finset.sum_le_sum (fun t _ => hbound t)
      _ = 4 * 1000 * ((q + 1) ^ 3 * (q + 2)) := by
        simp [SectionObstructionIndex, pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
      _ ≤ 4 * 1000 * ((w + 2) ^ 3 * (w + 2)) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega))
      _ ≤ badSectionBound w := by
        rw [badSectionBound, ← pow_succ]
        exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_right (by omega) (by omega))
  have hlen : (bad.card + 1) * cleanSectionCount w ≤ groupedSectionCount w :=
    Nat.mul_le_mul (Nat.succ_le_succ hc) (by omega)
  obtain ⟨a, ha, hh⟩ := exists_clean_interval bad hlen
  exact ⟨a, ha, fun i hi₁ hi₂ t h => hh i hi₁ hi₂
    (Finset.mem_biUnion.2 ⟨t, Finset.mem_univ _, Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩)⟩

end Paper2
