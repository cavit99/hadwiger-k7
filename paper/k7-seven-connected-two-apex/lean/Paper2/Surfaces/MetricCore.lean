module

public import Paper2.Surfaces.GraphArguments

/-! The counting and metric-diameter steps in Proposition 3.6. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

private theorem walk_bound {V : Type} {F : SimpleGraph V} (d : V → V → ℕ)
    (hzero : ∀ x, d x x = 0) (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    {b : ℕ} (hedge : ∀ ⦃x y⦄, F.Adj x y → d x y ≤ b)
    {x y : V} (p : F.Walk x y) : d x y ≤ p.length * b := by
  induction p with
  | nil => simp [hzero]
  | @cons x y z h _ ih =>
    rw [Walk.length_cons, Nat.add_mul, Nat.one_mul]
    exact (htriangle x y z).trans (by have := hedge h; omega)

/-- A connected graph covered by (m) metric balls of radius (r), with
adjacent vertices at distance at most (e), has metric diameter at most
((m+1)(2r+e)). Empty covering classes are permitted. -/
theorem diameter_of_ball_cover (hconn : G.Connected)
    (d : V → V → ℕ) (hzero : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    {m r e : ℕ} (hedge : ∀ ⦃x y⦄, G.Adj x y → d x y ≤ e)
    (center : Fin m → V) (hcover : ∀ v, ∃ i, d v (center i) ≤ r) :
    ∀ x y, d x y ≤ (m + 1) * (2 * r + e) := by
  classical
  choose f hf using hcover
  let I := Set.range f
  let label : V → I := fun v => ⟨f v, mem_range_self v⟩
  have hsurj : Function.Surjective label := by
    rintro ⟨i, ⟨v, rfl⟩⟩
    exact ⟨v, rfl⟩
  let F : SimpleGraph I := fromRel fun i j =>
    ∃ x y : V, G.Adj x y ∧ label x = i ∧ label y = j
  have liftReach {x y : V} (p : G.Walk x y) : F.Reachable (label x) (label y) := by
    induction p with
    | nil => exact Reachable.rfl
    | @cons x y z hadj _ ih =>
      by_cases hEq : label x = label y
      · rwa [hEq]
      · exact (Adj.reachable (G := F) (u := label x) (v := label y)
          ⟨hEq, Or.inl ⟨x, y, hadj, rfl, rfl⟩⟩).trans ih
  have hconnected : F.Connected := by
    have : Nonempty I := hconn.nonempty.map label
    refine ⟨?_⟩
    intro i j
    obtain ⟨x, rfl⟩ := hsurj i
    obtain ⟨y, rfl⟩ := hsurj j
    obtain ⟨p⟩ := hconn.preconnected x y
    exact liftReach p
  have hstep {i j : I} (h : F.Adj i j) : d (center i) (center j) ≤ 2 * r + e := by
    have hbound : ∀ x y : V, G.Adj x y →
        d (center (label x)) (center (label y)) ≤ 2 * r + e := by
      intro x y hxy
      have h₁ := htriangle (center (f x)) x (center (f y))
      have h₂ := htriangle x y (center (f y))
      rw [hsymm (center (f x)) x] at h₁
      have hx := hf x
      have hy := hf y
      have hxy' := hedge hxy
      change d (center (f x)) (center (f y)) ≤ _
      omega
    rcases h.2 with ⟨x, y, hxy, rfl, rfl⟩ | ⟨x, y, hxy, rfl, rfl⟩
    · exact hbound x y hxy
    · rw [hsymm]
      exact hbound x y hxy
  intro x y
  obtain ⟨p, hp⟩ := hconnected.exists_isPath (label x) (label y)
  have hcard : Fintype.card I ≤ m := by
    simpa using Fintype.card_le_of_injective (Subtype.val : I → Fin m) Subtype.val_injective
  have hlength : p.length < m := hp.length_lt.trans_le hcard
  have hdistance := walk_bound (fun (i j : I) => d (center i) (center j))
    (fun i => hzero (center i)) (fun i j k => htriangle (center i) (center j) (center k))
    (fun _ _ h => hstep h) p
  have hxy₁ := htriangle x (center (f x)) y
  have hxy₂ := htriangle (center (f x)) (center (f y)) y
  have hx := hf x
  have hy := hf y
  rw [hsymm (center (f y)) y] at hxy₂
  have hcost : p.length * (2 * r + e) + (2 * r + e) ≤ (m + 1) * (2 * r + e) := by
    rw [← Nat.succ_mul]
    exact Nat.mul_le_mul_right _ (by omega)
  change d (center (f x)) (center (f y)) ≤ _ at hdistance
  omega

/-- With twice the edge count at most six times the order, every vertex of
degree at least seven outside the exceptional set uses at least one unit
of the degree deficit on that set. -/
theorem ncard_high_degree_of_euler [Finite V] (S : Set V)
    (hEuler : 2 * edgeCount G ≤ 6 * order V)
    (hmin : ∀ v, v ∉ S → 6 ≤ degree G v) :
    {v | v ∉ S ∧ 7 ≤ degree G v}.ncard ≤ 6 * S.ncard := by
  classical
  let := Fintype.ofFinite V
  let P : Set V := {v | v ∉ S ∧ 7 ≤ degree G v}
  let weight (Q : Set V) (n : ℕ) (v : V) : ℕ := if v ∈ Q then n else 0
  have hpoint (v : V) : 6 + weight P 1 v ≤ degree G v + weight S 6 v := by
    by_cases hs : v ∈ S
    · have hp : v ∉ P := fun hp => hp.1 hs
      simp [weight, hs, hp]
    · have hm := hmin v hs
      by_cases hp : v ∈ P
      · have hv : 7 ≤ degree G v := hp.2
        simpa [weight, hs, hp] using hv
      · simpa [weight, hs, hp] using hm
  have hsum := Finset.sum_le_sum (s := Finset.univ) (fun v _ => hpoint v)
  have hcount (Q : Set V) (n : ℕ) :
      (∑ v : V, weight Q n v) = Q.ncard * n := by
    dsimp only [weight]
    rw [Finset.sum_ite, Finset.sum_const, smul_eq_mul]
    simp only [Finset.sum_const_zero, add_zero]
    have he : (↑(Finset.univ.filter (· ∈ Q)) : Set V) = Q := by
      ext v
      simp
    rw [← Set.ncard_coe_finset, he]
  simp only [Finset.sum_add_distrib] at hsum
  rw [hcount P 1, hcount S 6, sum_degree] at hsum
  simp only [Finset.sum_const, Finset.card_univ, smul_eq_mul, Nat.mul_one] at hsum
  rw [order, Nat.card_eq_fintype_card] at hEuler
  change P.ncard ≤ _
  omega

/-- The last metric step of Proposition 3.6. The cover is the union of the
enlarged apex balls and the surviving exceptional singleton classes. -/
theorem projective_core_order_of_cover (hconn : G.Connected)
    (d : V → V → ℕ) (hzero : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    {a u radius θ : ℕ} (hedge : ∀ ⦃x y⦄, G.Adj x y → d x y ≤ 4)
    (center : Fin (5 * a + 7 * (u + 25 * a.choose 2)) → V)
    (hcover : ∀ v, ∃ i, d v (center i) ≤ radius)
    (hfar : ∀ x, ∃ y, θ ≤ d x y + 4) :
    θ ≤ (5 * a + 7 * (u + 25 * a.choose 2) + 1) * (2 * radius + 4) + 4 := by
  obtain ⟨x⟩ := hconn.nonempty
  obtain ⟨y, hy⟩ := hfar x
  have hbound := diameter_of_ball_cover hconn d hzero hsymm htriangle hedge center hcover x y
  exact hy.trans (Nat.add_le_add_right hbound 4)

end Paper2.Surfaces
