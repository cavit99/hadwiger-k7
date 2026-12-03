module

public import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

public section

namespace Paper2.ExtBridges

open scoped BigOperators

/-- Euler and handshaking give the perimeter budget for one boundary deletion.
Here `c + 1` is the number of remaining components, `n` and `e` count their
vertices and edges, and `a` and `t` count the boundary and crossing edges. -/
theorem perimeter_after_peeling {b p p' c n e a t d : ℕ}
    (outerEuler : e + a + t + p + 3 ≤ 3 * (b + n))
    (innerEuler : e + p' + 3 * (c + 1) ≤ 3 * n)
    (degreeSum : 6 * n ≤ 2 * e + t + d)
    (boundaryEdges : 3 * b ≤ 2 * p + a) :
    p' + 6 + 3 * c ≤ p + d := by
  omega

/-- A connected outer facial walk spans its `b` vertices with at least
`b - 1` edges. When its length equals `b`, a cycle supplies `b` edges. -/
theorem boundary_edge_budget {b p a : ℕ} (hbp : b ≤ p) (htree : b ≤ a + 1)
    (hcycle : b = p → b ≤ a) : 3 * b ≤ 2 * p + a := by
  by_cases h : b = p
  · have := hcycle h
    omega
  · omega

/-- The data required from repeated deletion of the outer boundary. The
children are the non-empty remaining components, so their number is `c + 1`.
The perimeter is measured with edge multiplicities on the outer face. -/
inductive BoundaryPeeling (loss : ℕ) : ℕ → ℕ → Prop where
  | singleton : BoundaryPeeling loss 1 0
  | boundary {n p : ℕ} (h : n ≤ p) : BoundaryPeeling loss n p
  | peel {n p c : ℕ} (orders perimeters : Fin (c + 1) → ℕ)
      (children : ∀ i, BoundaryPeeling loss (orders i) (perimeters i))
      (order_le : n ≤ p + ∑ i, orders i)
      (perimeter_le : (∑ i, perimeters i) + loss + 3 * c ≤ p) : BoundaryPeeling loss n p

private theorem sum_sq_le_sq_sum {ι : Type*} (s : Finset ι) (p : ι → ℕ) :
    (∑ i ∈ s, p i ^ 2) ≤ (∑ i ∈ s, p i) ^ 2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, add_sq]
    omega

private theorem order_le_of_boundary {k n p : ℕ} (hk : k ≤ 6) (hn : n ≤ p) :
    (2 * k) * n ≤ p ^ 2 + k * p + 2 * k := by
  apply (Nat.mul_le_mul_left (2 * k) hn).trans
  by_cases hp : 2 ≤ p
  · have hk' : (k : ℤ) ≤ 6 := by exact_mod_cast hk
    have hp' : (2 : ℤ) ≤ p := by exact_mod_cast hp
    exact_mod_cast (show (2 * (k : ℤ)) * p ≤ (p : ℤ) ^ 2 + (k : ℤ) * p + 2 * k by
      nlinarith [sq_nonneg ((p : ℤ) - 3), mul_nonneg (sub_nonneg.mpr hk') (sub_nonneg.mpr hp')])
  · calc
      (2 * k) * p = k * p + k * p := by ring
      _ ≤ k * p + k * 2 := Nat.add_le_add_left (Nat.mul_le_mul_left k (by omega)) _
      _ ≤ p ^ 2 + k * p + 2 * k := by rw [Nat.mul_comm k 2]; omega

private theorem quadratic_budget {k c p s : ℕ} (h : s + k + 3 * c ≤ p) :
    s ^ 2 + k * s + (2 * k) * (p + c) ≤ p ^ 2 + k * p := by
  let r := p - k
  have hr : r + k = p := Nat.sub_add_cancel (by omega)
  have hs : s + 2 * c ≤ r := by omega
  have hsq : s ^ 2 ≤ r ^ 2 := Nat.pow_le_pow_left (by omega) 2
  calc
    s ^ 2 + k * s + (2 * k) * (p + c) = s ^ 2 + k * (s + 2 * c) + (2 * k) * p := by ring
    _ ≤ r ^ 2 + k * r + (2 * k) * p :=
      Nat.add_le_add_right (Nat.add_le_add hsq (Nat.mul_le_mul_left k hs)) _
    _ = r ^ 2 + k * r + (2 * k) * (r + k) := by rw [hr]
    _ = (r + k) ^ 2 + k * (r + k) := by ring
    _ = p ^ 2 + k * p := by rw [hr]

/-- A perimeter drop of `k`, together with the component correction from
Euler's formula, gives the quadratic order bound. -/
theorem order_le_of_boundaryPeeling {k n p : ℕ} (hk : k ≤ 6) (h : BoundaryPeeling k n p) :
    (2 * k) * n ≤ p ^ 2 + k * p + 2 * k := by
  induction h with
  | singleton => simp
  | boundary hn => exact order_le_of_boundary hk hn
  | @peel n p c orders perimeters _ hn hbudget ih =>
    let s := ∑ i, perimeters i
    have hsum : (2 * k) * (∑ i, orders i) ≤
        (∑ i, perimeters i ^ 2) + k * s + (c + 1) * (2 * k) := by
      rw [Finset.mul_sum]
      refine (Finset.sum_le_sum fun i _ => ih i).trans_eq ?_
      simp [s, Finset.sum_add_distrib, Finset.mul_sum]
    have hsq := sum_sq_le_sq_sum Finset.univ perimeters
    have hchildren : (2 * k) * (∑ i, orders i) ≤ s ^ 2 + k * s + (2 * k) * c + 2 * k := by
      calc
        (2 * k) * (∑ i, orders i) ≤ (∑ i, perimeters i ^ 2) + k * s + (c + 1) * (2 * k) := hsum
        _ ≤ s ^ 2 + k * s + (c + 1) * (2 * k) := Nat.add_le_add_right (Nat.add_le_add_right hsq _) _
        _ = s ^ 2 + k * s + (2 * k) * c + 2 * k := by ring
    calc
      (2 * k) * n ≤ (2 * k) * (p + ∑ i, orders i) := Nat.mul_le_mul_left _ hn
      _ = (2 * k) * p + (2 * k) * (∑ i, orders i) := by ring
      _ ≤ (2 * k) * p + (s ^ 2 + k * s + (2 * k) * c + 2 * k) := Nat.add_le_add_left hchildren _
      _ = s ^ 2 + k * s + (2 * k) * (p + c) + 2 * k := by ring
      _ ≤ p ^ 2 + k * p + 2 * k := Nat.add_le_add_right (quadratic_budget hbudget) _

/-- The numerical form of the DeVos–Seymour bound under the boundary
deletion certificate with loss six. -/
theorem ds2003_order_of_boundaryPeeling {n p : ℕ} (h : BoundaryPeeling 6 n p) :
    12 * n ≤ p ^ 2 + 6 * p + 12 := by
  simpa using order_le_of_boundaryPeeling (show 6 ≤ 6 from le_rfl) h

/-- The numerical form of KNTW Theorem 7.3 under the boundary deletion
certificate with loss one. -/
theorem kntw_7_3_order_of_boundaryPeeling {n p : ℕ} (h : BoundaryPeeling 1 n p)
    (hp : 3 ≤ p) : 2 * n + 2 ≤ p ^ 2 + 3 * p := by
  have hn : 2 * n ≤ p ^ 2 + p + 2 := by
    simpa using order_le_of_boundaryPeeling (show 1 ≤ 6 by decide) h
  omega

end Paper2.ExtBridges
