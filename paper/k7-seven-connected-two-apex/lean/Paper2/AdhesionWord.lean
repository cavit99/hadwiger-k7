module

public import Mathlib.Data.List.Basic
public import Mathlib.Data.Nat.Basic

@[expose] public section

namespace Paper2

/-- A block of adhesion sizes containing at least `m` copies of its minimum. -/
def HasRepeatedMinimum (m : ℕ) (xs : List ℕ) : Prop :=
  ∃ k pre block post, xs = pre ++ block ++ post ∧ m ≤ block.count k ∧ ∀ x ∈ block, k ≤ x

private theorem repeatedMinimum_of_block {m : ℕ} {xs left right : List ℕ}
    (h : HasRepeatedMinimum m xs) : HasRepeatedMinimum m (left ++ xs ++ right) := by
  obtain ⟨k, a, b, c, rfl, hn, hb⟩ := h
  exact ⟨k, left ++ a, b, c ++ right, by simp only [List.append_assoc], hn, hb⟩

/-- Cutting at every occurrence of `k` breaks the word into at most
`count k + 1` blocks, with one fewer separator than blocks. -/
private theorem length_le_of_cut {k b : ℕ} (xs : List ℕ)
    (hblock : ∀ a ys c, xs = a ++ ys ++ c → k ∉ ys → ys.length + 1 ≤ b) :
    xs.length + 1 ≤ (xs.count k + 1) * b := by
  classical
  by_cases hk : k ∈ xs
  · obtain ⟨a, c, hxs⟩ := List.append_of_mem hk
    have ha : a.length < xs.length := by rw [hxs]; simp
    have hc : c.length < xs.length := by
      rw [hxs, List.length_append, List.length_cons]
      omega
    have hleft := length_le_of_cut a (k := k) (b := b) (by
      intro p ys q hp hn
      apply hblock p ys (q ++ k :: c) _ hn
      rw [hxs, hp]
      simp only [List.append_assoc])
    have hright := length_le_of_cut c (k := k) (b := b) (by
      intro p ys q hp hn
      apply hblock (a ++ k :: p) ys q _ hn
      rw [hxs, hp]
      simp only [List.append_assoc, List.cons_append])
    rw [hxs]
    simp only [List.length_append, List.length_cons, List.count_append,
      List.count_cons_self, Nat.add_mul]
    simp only [Nat.add_mul, Nat.one_mul] at hleft hright
    omega
  · have h := hblock [] xs [] (by simp) hk
    simpa [List.count_eq_zero_of_not_mem hk] using h
termination_by xs.length

private theorem length_add_one_le_pow {m : ℕ} (d : ℕ) (k : ℕ) (xs : List ℕ)
    (hrange : ∀ x ∈ xs, k ≤ x ∧ x < k + d) (havoid : ¬ HasRepeatedMinimum m xs) :
    xs.length + 1 ≤ m ^ d := by
  induction d generalizing k xs with
  | zero =>
    have hx : xs = [] := by
      cases xs with
      | nil => rfl
      | cons x ys =>
        have h := hrange x (by simp)
        omega
    simp [hx]
  | succ d ih =>
    have hcount : xs.count k < m :=
      Nat.lt_of_not_ge (fun h => havoid ⟨k, [], xs, [], by simp, h,
        fun x hx => (hrange x hx).1⟩)
    have hcut := length_le_of_cut xs (k := k) (b := m ^ d) (by
      intro a ys c hys hnot
      apply ih (k + 1) ys
      · intro x hx
        have hmem : x ∈ xs := by rw [hys]; simp [hx]
        have hr := hrange x hmem
        have hne : x ≠ k := fun he => hnot (he ▸ hx)
        omega
      · intro h
        exact havoid (hys ▸ repeatedMinimum_of_block (left := a) (right := c) h))
    rw [Nat.pow_succ, Nat.mul_comm]
    exact Nat.le_trans hcut (Nat.mul_le_mul_right _ (by omega))

/-- The quantitative word lemma in Lemma 5.1, including the stated exponent. -/
theorem adhesion_word {m w : ℕ} {xs : List ℕ} (hw : 7 ≤ w)
    (hrange : ∀ x ∈ xs, 7 ≤ x ∧ x ≤ w) (hlen : m ^ (w - 6) ≤ xs.length) :
    HasRepeatedMinimum m xs := by
  by_contra h
  have hbound := length_add_one_le_pow (w - 6) 7 xs (by
    intro x hx
    have hx' := hrange x hx
    omega) h
  omega

end Paper2
