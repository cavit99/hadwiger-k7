module

public import Paper2.Homogenisation

public section

namespace Paper2.ExtBridges

open Finset

private def intervalRecords {α : Type} [DecidableEq α] (record : ℕ → Finset α) (a b : ℕ) :
    Finset α :=
  (Ico a b).biUnion record

private theorem exists_equal_intervalRecords {α : Type} [DecidableEq α] (m : ℕ)
    (hm : 0 < m) (record : ℕ → Finset α) (s : Finset α) (a : ℕ)
    (hs : ∀ j, a ≤ j → j < a + m ^ (s.card + 1) → record j ⊆ s) :
    ∃ (cut : Fin (m + 1) → ℕ) (common : Finset α),
      StrictMono cut ∧ (∀ j, a ≤ cut j ∧ cut j ≤ a + m ^ (s.card + 1)) ∧
      ∀ i : Fin m, intervalRecords record (cut i.castSucc) (cut i.succ) = common := by
  let b := m ^ s.card
  have hb : 0 < b := pow_pos hm _
  have hpow : m ^ (s.card + 1) = m * b := by
    simpa only [b, pow_succ] using Nat.mul_comm (m ^ s.card) m
  let cut : Fin (m + 1) → ℕ := fun j => a + j.val * b
  have hmono : StrictMono cut := fun i j hij => Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hij hb) _
  have hcut (j : Fin (m + 1)) : a ≤ cut j ∧ cut j ≤ a + m ^ (s.card + 1) := by
    refine ⟨Nat.le_add_right .., ?_⟩
    rw [hpow]
    exact Nat.add_le_add_left (Nat.mul_le_mul_right b (Nat.le_of_lt_succ j.isLt)) _
  by_cases hall : ∀ i : Fin m, intervalRecords record (cut i.castSucc) (cut i.succ) = s
  · exact ⟨cut, s, hmono, hcut, hall⟩
  · push Not at hall
    obtain ⟨i, hi⟩ := hall
    have hsubset : intervalRecords record (cut i.castSucc) (cut i.succ) ⊆ s := by
      intro x hx
      obtain ⟨j, hj, hxj⟩ := mem_biUnion.mp hx
      obtain ⟨hlo, hhi⟩ := mem_Ico.mp hj
      exact hs j ((hcut _).1.trans hlo) (hhi.trans_le (hcut _).2) hxj
    obtain ⟨x, hx, hxMissing⟩ := Finset.exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨hsubset, hi⟩)
    have hcard : (s.erase x).card + 1 = s.card := by
      rw [Finset.card_erase_of_mem hx]
      have := Finset.card_pos.mpr ⟨x, hx⟩
      omega
    have hEnd : cut i.castSucc + m ^ ((s.erase x).card + 1) = cut i.succ := by
      rw [hcard]
      change (a + i.val * b) + b = a + (i.val + 1) * b
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    have hs' (j : ℕ) (hlo : cut i.castSucc ≤ j)
        (hhi : j < cut i.castSucc + m ^ ((s.erase x).card + 1)) : record j ⊆ s.erase x := by
      rw [hEnd] at hhi
      intro y hy
      refine Finset.mem_erase.mpr ⟨?_, hs j ((hcut _).1.trans hlo) (hhi.trans_le (hcut _).2) hy⟩
      rintro rfl
      exact hxMissing (mem_biUnion.mpr ⟨j, mem_Ico.mpr ⟨hlo, hhi⟩, hy⟩)
    obtain ⟨d, common, hmono', hd, heq⟩ :=
      exists_equal_intervalRecords m hm record (s.erase x) (cut i.castSucc) hs'
    refine ⟨d, common, hmono', fun j => ⟨(hcut _).1.trans (hd j).1, ?_⟩, heq⟩
    exact (hd j).2.trans (hEnd.symm ▸ (hcut i.succ).2)
termination_by s.card
decreasing_by omega

/-- KNTW Lemma 3.4, via the stronger length bound `m ^ (n + 1)`.
Partition the interval into `m` equal blocks. If one block misses a record label,
recurse within that block on the remaining labels. -/
theorem kntwbdtw_3_4 : KNTWbdtw_3_4 := by
  intro n length m hm hlength record
  let extended (j : ℕ) := if hj : j < length then record ⟨j, hj⟩ else ∅
  have hsize : m ^ (n + 1) ≤ length :=
    (Nat.le_mul_of_pos_right _ (Nat.factorial_pos _)).trans hlength
  obtain ⟨cut, common, hmono, hcut, heq⟩ := exists_equal_intervalRecords m hm extended
    (univ : Finset (Fin n)) 0 (fun _ _ _ => Finset.subset_univ _)
  simp only [card_univ, Fintype.card_fin, zero_add] at hcut
  refine ⟨cut, common, hmono, fun j => (hcut j).2.trans hsize, fun i => ?_⟩
  rw [← heq i]
  ext x
  simp only [sectionRecords, intervalRecords, mem_biUnion, mem_filter, mem_univ, true_and,
    mem_Ico]
  constructor
  · rintro ⟨j, hj, hx⟩
    exact ⟨j.val, hj, by simpa [extended, j.isLt] using hx⟩
  · rintro ⟨j, hj, hx⟩
    have hj' := hj.2.trans_le ((hcut i.succ).2.trans hsize)
    exact ⟨⟨j, hj'⟩, hj, by simpa [extended, hj'] using hx⟩

end Paper2.ExtBridges
