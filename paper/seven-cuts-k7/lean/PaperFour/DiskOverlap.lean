import PaperFour

namespace PaperFour.DiskOverlap
open C21 C21.Graph Finset
open scoped Classical
theorem disk_overlap : ∀ (n : ℕ) (T X Y : Finset (Fin n)) (d : Fin n → ℕ) (b e : ℕ),
    T.card = 7 → X ⊆ T → Y ⊆ T → X.card = 4 → Y.card = 4 → 3 ≤ b →
    (∀ t ∈ T, 2 ≤ d t ∧ d t ≤ b) →
    7*b ≤ 2*e + ∑ t ∈ T, d t →
    e + (∑ t ∈ X, d t) ≤ 3*b+1 → e + (∑ t ∈ Y, d t) ≤ 3*b+1 →
    3 ≤ (X ∩ Y).card := by
  intro n T X Y d b e hT hXT hYT hXc hYc hb hd hglob hXd hYd
  generalize hr : (X ∩ Y).card = r
  have hUsub : X ∪ Y ⊆ T := union_subset hXT hYT
  have hucard : (X ∪ Y).card + r = 8 := by
    have h := card_union_add_card_inter X Y
    rw [hXc, hYc, hr] at h
    exact h
  have hUle : (X ∪ Y).card ≤ 7 := by
    rw [← hT]
    exact card_le_card hUsub
  have hcs : (T \ (X ∪ Y)).card = T.card - ((X ∪ Y) ∩ T).card := card_sdiff
  have hOadd : (T \ (X ∪ Y)).card + (X ∪ Y).card = 7 := by
    rw [hcs, inter_eq_left.mpr hUsub, hT]
    exact Nat.sub_add_cancel hUle
  have hOcard : (T \ (X ∪ Y)).card + 1 = r := by
    omega
  have hI : 2 * r ≤ ∑ t ∈ X ∩ Y, d t := by
    have hpt : ∀ t ∈ X ∩ Y, 2 ≤ d t := by
      intro t ht
      exact (hd t (hXT (mem_of_mem_inter_left ht))).1
    have hle := sum_le_sum hpt
    have hc : ∑ t ∈ X ∩ Y, 2 = r * 2 := by
      simp [sum_const, hr]
    rw [hc] at hle
    omega
  have hOb : ∑ t ∈ T \ (X ∪ Y), d t ≤ (T \ (X ∪ Y)).card * b := by
    have hpt : ∀ t ∈ T \ (X ∪ Y), d t ≤ b := by
      intro t ht
      exact (hd t (sdiff_subset ht)).2
    have hle := sum_le_sum hpt
    have hc : ∑ t ∈ T \ (X ∪ Y), b = (T \ (X ∪ Y)).card * b := by
      simp [sum_const]
    simpa [hc] using hle
  have hsumU : ∑ t ∈ X ∪ Y, d t + ∑ t ∈ X ∩ Y, d t =
      ∑ t ∈ X, d t + ∑ t ∈ Y, d t := sum_union_inter
  have hTeq : ∑ t ∈ T, d t =
      ∑ t ∈ T \ (X ∪ Y), d t + ∑ t ∈ X ∪ Y, d t :=
    (sum_sdiff (f := d) hUsub).symm
  have hsum : (e + ∑ t ∈ X, d t) + (e + ∑ t ∈ Y, d t) ≤ (3 * b + 1) + (3 * b + 1) :=
    Nat.add_le_add hXd hYd
  have h2e : 2 * e + (∑ t ∈ X, d t + ∑ t ∈ Y, d t) ≤ 6 * b + 2 := by
    have hL : 2 * e + (∑ t ∈ X, d t + ∑ t ∈ Y, d t) =
        (e + ∑ t ∈ X, d t) + (e + ∑ t ∈ Y, d t) := by
      generalize ∑ t ∈ X, d t = x
      generalize ∑ t ∈ Y, d t = y
      omega
    have hR : (3 * b + 1) + (3 * b + 1) = 6 * b + 2 := by omega
    rw [hL, ← hR]
    exact hsum
  have h2eU : 2 * e + (∑ t ∈ X ∪ Y, d t + ∑ t ∈ X ∩ Y, d t) ≤ 6 * b + 2 := by
    rw [hsumU]
    exact h2e
  have hglob' : 7 * b ≤ 2 * e + (∑ t ∈ T \ (X ∪ Y), d t + ∑ t ∈ X ∪ Y, d t) := by
    rw [hTeq] at hglob
    exact hglob
  have hpack : 7 * b + ∑ t ∈ X ∩ Y, d t ≤
      6 * b + 2 + ∑ t ∈ T \ (X ∪ Y), d t := by
    have h1 : 7 * b + ∑ t ∈ X ∩ Y, d t ≤
        2 * e + (∑ t ∈ T \ (X ∪ Y), d t + ∑ t ∈ X ∪ Y, d t) + ∑ t ∈ X ∩ Y, d t :=
      Nat.add_le_add_right hglob' (∑ t ∈ X ∩ Y, d t)
    have h2 :
        2 * e + (∑ t ∈ T \ (X ∪ Y), d t + ∑ t ∈ X ∪ Y, d t) + ∑ t ∈ X ∩ Y, d t =
          2 * e + (∑ t ∈ X ∪ Y, d t + ∑ t ∈ X ∩ Y, d t) + ∑ t ∈ T \ (X ∪ Y), d t := by
      generalize ∑ t ∈ T \ (X ∪ Y), d t = o
      generalize ∑ t ∈ X ∪ Y, d t = u
      generalize ∑ t ∈ X ∩ Y, d t = i
      omega
    have h3 :
        2 * e + (∑ t ∈ X ∪ Y, d t + ∑ t ∈ X ∩ Y, d t) + ∑ t ∈ T \ (X ∪ Y), d t ≤
          6 * b + 2 + ∑ t ∈ T \ (X ∪ Y), d t :=
      Nat.add_le_add_right h2eU (∑ t ∈ T \ (X ∪ Y), d t)
    exact le_trans (le_trans h1 (le_of_eq h2)) h3
  have hmain : ∑ t ∈ X ∩ Y, d t + b ≤ ∑ t ∈ T \ (X ∪ Y), d t + 2 := by
    have hD : 6 * b + (∑ t ∈ X ∩ Y, d t + b) ≤
        6 * b + (∑ t ∈ T \ (X ∪ Y), d t + 2) := by
      have hL : 6 * b + (∑ t ∈ X ∩ Y, d t + b) = 7 * b + ∑ t ∈ X ∩ Y, d t := by
        generalize ∑ t ∈ X ∩ Y, d t = i
        omega
      have hR : 6 * b + 2 + ∑ t ∈ T \ (X ∪ Y), d t =
          6 * b + (∑ t ∈ T \ (X ∪ Y), d t + 2) := by
        generalize ∑ t ∈ T \ (X ∪ Y), d t = o
        omega
      rw [hL, ← hR]
      exact hpack
    exact Nat.le_of_add_le_add_left hD
  by_contra hlt
  have hr12 : r = 1 ∨ r = 2 := by
    cases r with
    | zero => omega
    | succ r =>
      cases r with
      | zero =>
        left
        rfl
      | succ r =>
        cases r with
        | zero =>
          right
          rfl
        | succ r => exact (hlt (by omega)).elim
  rcases hr12 with hr1 | hr2
  · subst hr1
    have hOc : (T \ (X ∪ Y)).card = 0 := by
      omega
    have hSO : ∑ t ∈ T \ (X ∪ Y), d t ≤ 0 := by
      simpa [hOc] using hOb
    have hSI : 2 ≤ ∑ t ∈ X ∩ Y, d t := by
      omega
    have hbad : 2 + b ≤ 2 := by
      calc
        2 + b ≤ ∑ t ∈ X ∩ Y, d t + b := by omega
        _ ≤ ∑ t ∈ T \ (X ∪ Y), d t + 2 := hmain
        _ ≤ 2 := by omega
    omega
  · subst hr2
    have hOc : (T \ (X ∪ Y)).card = 1 := by
      omega
    have hSO : ∑ t ∈ T \ (X ∪ Y), d t ≤ b := by
      simpa [hOc] using hOb
    have hSI : 4 ≤ ∑ t ∈ X ∩ Y, d t := by
      omega
    have hbad : 4 + b ≤ b + 2 := by
      calc
        4 + b ≤ ∑ t ∈ X ∩ Y, d t + b := by omega
        _ ≤ ∑ t ∈ T \ (X ∪ Y), d t + 2 := hmain
        _ ≤ b + 2 := by omega
    omega

end PaperFour.DiskOverlap

#print axioms PaperFour.DiskOverlap.disk_overlap
