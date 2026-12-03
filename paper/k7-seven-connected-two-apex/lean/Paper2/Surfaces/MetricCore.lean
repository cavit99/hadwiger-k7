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

/-- The surviving vertices needing singletons after the Menger deletions
consist of the exceptional set and the vertices seeing no apex. The latter
are bounded by the degree deficit of the former. -/
theorem ncard_uncovered_after_cuts [Finite V] {R N : Set V} (S : Set R)
    {budget : ℕ} (hS : S.ncard ≤ budget)
    (hEuler : 2 * edgeCount (G.induce R) ≤ 6 * order R)
    (hmin : ∀ v : R, v ∉ S → 6 ≤ degree (G.induce R) v)
    (hhigh : ∀ v : R, v ∉ S → v.val ∉ N → 7 ≤ degree (G.induce R) v) :
    (R \ N).ncard ≤ 7 * budget := by
  let P : Set R := {v | v ∉ S ∧ 7 ≤ degree (G.induce R) v}
  have hP : P.ncard ≤ 6 * S.ncard := ncard_high_degree_of_euler S hEuler hmin
  have hsub : R \ N ⊆ Subtype.val '' (S ∪ P) := by
    rintro v ⟨hv, hn⟩
    refine ⟨⟨v, hv⟩, ?_, rfl⟩
    by_cases hx : (⟨v, hv⟩ : R) ∈ S
    · exact Or.inl hx
    · exact Or.inr ⟨hx, hhigh ⟨v, hv⟩ hx hn⟩
  have hcard := Set.ncard_le_ncard hsub
  rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hcard
  have hu := Set.ncard_union_le S P
  omega

/-- Supplement an existing cover by at most `b` singleton classes. -/
theorem ball_cover_with_singletons [Finite V] [Nonempty V] (d : V → V → ℕ)
    (hzero : ∀ v, d v v = 0) {m b radius : ℕ} (center : Fin m → V)
    (exception : Set V) (hsize : exception.ncard ≤ b)
    (hcover : ∀ v, v ∉ exception → ∃ i, d v (center i) ≤ radius) :
    ∃ c : Fin (m + b) → V, ∀ v, ∃ i, d v (c i) ≤ radius := by
  classical
  let := Fintype.ofFinite exception
  let f := Fintype.equivFin exception
  have hb : Fintype.card exception ≤ b := by
    simpa [Set.fintypeCard_eq_ncard] using hsize
  let label : exception → Fin b := fun v => Fin.castLE hb (f v)
  have hlabel : Function.Injective label := fun _ _ he =>
    f.injective (Fin.ext (congrArg (fun i : Fin b => i.val) he))
  let extra : Fin b → V := fun i =>
    if h : ∃ v, label v = i then h.choose.val else Classical.choice ‹Nonempty V›
  have hextra (v : exception) : extra (label v) = v.val := by
    have hv : ∃ u, label u = label v := ⟨v, rfl⟩
    simp only [extra, dite_eq_left hv]
    exact congrArg Subtype.val (hlabel hv.choose_spec)
  let c : Fin (m + b) → V := Fin.addCases center extra
  refine ⟨c, fun v => ?_⟩
  by_cases hv : v ∈ exception
  · refine ⟨Fin.natAdd m (label ⟨v, hv⟩), ?_⟩
    change d v (Fin.addCases center extra (Fin.natAdd m (label ⟨v, hv⟩))) ≤ radius
    rw [Fin.addCases_right, hextra, hzero]
    exact Nat.zero_le _
  · obtain ⟨j, hj⟩ := hcover v hv
    refine ⟨Fin.castAdd b j, ?_⟩
    change d v (Fin.addCases center extra (Fin.castAdd b j)) ≤ radius
    rwa [Fin.addCases_left]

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

/-- The quantitative conclusion of Proposition 3.6 once the apex balls
and the deleted regions have been obtained. Here `R` is the retained
vertex set, `N` is the set of apex neighbours and `S` is the union of the
surviving contacts and cut vertices. -/
theorem projective_core_order_of_cut_regions [Finite V] (hconn : G.Connected)
    (d : V → V → ℕ) (hzero : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    {a u radius θ : ℕ} (hedge : ∀ ⦃x y⦄, G.Adj x y → d x y ≤ 4)
    {R N : Set V} (S : Set R) (hS : S.ncard ≤ u + 25 * a.choose 2)
    (hEuler : 2 * edgeCount (G.induce R) ≤ 6 * order R)
    (hmin : ∀ v : R, v ∉ S → 6 ≤ degree (G.induce R) v)
    (hhigh : ∀ v : R, v ∉ S → v.val ∉ N → 7 ≤ degree (G.induce R) v)
    (center : Fin (5 * a) → V)
    (hcover : ∀ v, v ∉ R ∨ v ∈ N → ∃ i, d v (center i) ≤ radius)
    (hfar : ∀ x, ∃ y, θ ≤ d x y + 4) :
    θ ≤ (5 * a + 7 * (u + 25 * a.choose 2) + 1) * (2 * radius + 4) + 4 := by
  have := hconn.nonempty
  have hrest := ncard_uncovered_after_cuts S hS hEuler hmin hhigh
  have hcover' : ∀ v, v ∉ R \ N → ∃ i, d v (center i) ≤ radius := by
    intro v hv
    apply hcover
    by_cases hr : v ∈ R
    · right
      exact not_not.mp (fun hn => hv ⟨hr, hn⟩)
    · exact Or.inl hr
  obtain ⟨fullCenter, hfull⟩ := ball_cover_with_singletons d hzero center (R \ N) hrest hcover'
  exact projective_core_order_of_cover hconn d hzero hsymm htriangle hedge fullCenter hfull hfar

end Paper2.Surfaces
