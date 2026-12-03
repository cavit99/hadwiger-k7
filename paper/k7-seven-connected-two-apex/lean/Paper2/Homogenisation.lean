module

public import Paper2.Parameters

@[expose] public section

namespace Paper2

/-- The union of the records for the original sections in `[a,b)`. -/
def sectionRecords {n length : ℕ} (record : Fin length → Finset (Fin n)) (a b : ℕ) :
    Finset (Fin n) :=
  (Finset.univ.filter (fun i : Fin length => a ≤ i.val ∧ i.val < b)).biUnion record

/-- Kawarabayashi–Norine–Thomas–Wollan, Lemma 3.4, using zero-based,
half-open intervals and a positive number of blocks. -/
def KNTWbdtw_3_4 : Prop :=
  ∀ {n length m : ℕ}, 1 ≤ m → m ^ (n + 1) * n.factorial ≤ length →
    ∀ record : Fin length → Finset (Fin n),
      ∃ (cut : Fin (m + 1) → ℕ) (common : Finset (Fin n)),
        StrictMono cut ∧ (∀ j, cut j ≤ length) ∧
        ∀ i : Fin m, sectionRecords record (cut i.castSucc) (cut i.succ) = common

theorem homogenisationBound_ge (n m : ℕ) :
    m ^ (n + 1) * n.factorial ≤ homogenisationBound n m := by
  unfold homogenisationBound
  exact Nat.mul_le_mul (Nat.pow_le_pow_left (by omega : m ≤ m + 2) (n + 1)) (Nat.factorial_le (by omega))

theorem homogenise_sections (input : KNTWbdtw_3_4) {n length m : ℕ}
    (hm : 1 ≤ m) (hlength : homogenisationBound n m ≤ length) (record : Fin length → Finset (Fin n)) :
    ∃ (cut : Fin (m + 1) → ℕ) (common : Finset (Fin n)),
      StrictMono cut ∧ (∀ j, cut j ≤ length) ∧
      ∀ i : Fin m, sectionRecords record (cut i.castSucc) (cut i.succ) = common :=
  input hm ((homogenisationBound_ge n m).trans hlength) record

end Paper2
