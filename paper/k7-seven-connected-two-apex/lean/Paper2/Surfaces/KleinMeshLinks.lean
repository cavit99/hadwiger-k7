module

public import Paper2.Surfaces.KleinMeshConnectivity
public import Paper2.Surfaces.TriangularDisks

/-! Coordinates for the three rows meeting a vertex of the Klein mesh. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph

section

variable {j : ℕ} [NeZero j] [NeZero (2 * j)]

private def seam (r : Fin (2 * j)) (x : Fin j) : Fin j :=
  if r.val + 1 = 2 * j then -x else x

omit [NeZero j] [NeZero (2 * j)] in
private theorem seam_twice (r : Fin (2 * j)) (x : Fin j) : seam r (seam r x) = x := by
  by_cases h : r.val + 1 = 2 * j <;> simp [seam, h]

omit [NeZero j] [NeZero (2 * j)] in
private theorem seam_injective (r : Fin (2 * j)) : Function.Injective (seam r) :=
  (show Function.Involutive (seam r) from seam_twice r).injective

private def stagger (hj : 4 ≤ j) (r : Fin (2 * j)) : Fin j :=
  ⟨r.val % 2, by omega⟩

private theorem fin_one_val {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private theorem fin_two_val {n : ℕ} [NeZero n] (hn : 3 ≤ n) : (2 : Fin n).val = 2 := by
  change 2 % n = 2
  exact Nat.mod_eq_of_lt (by omega)

private theorem fin_three_val {n : ℕ} [NeZero n] (hn : 4 ≤ n) : (3 : Fin n).val = 3 := by
  change 3 % n = 3
  exact Nat.mod_eq_of_lt (by omega)

private theorem fin_one_add_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) : (1 : Fin n) + 1 = 2 := by
  apply Fin.ext
  rw [Fin.val_add, fin_one_val (by omega), fin_two_val (by omega), Nat.mod_eq_of_lt (by omega)]

private theorem fin_two_add_one {n : ℕ} [NeZero n] (hn : 4 ≤ n) : (2 : Fin n) + 1 = 3 := by
  apply Fin.ext
  rw [Fin.val_add, fin_two_val (by omega), fin_one_val (by omega), fin_three_val hn,
    Nat.mod_eq_of_lt (by omega)]

private theorem fin_small_ne_zero {n : ℕ} [NeZero n] (hn : 4 ≤ n) :
    (1 : Fin n) ≠ 0 ∧ (2 : Fin n) ≠ 0 ∧ (3 : Fin n) ≠ 0 := by
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [fin_one_val (by omega), Fin.val_zero] at hv
    omega
  constructor
  · intro h
    have hv := congrArg Fin.val h
    rw [fin_two_val (by omega), Fin.val_zero] at hv
    omega
  · intro h
    have hv := congrArg Fin.val h
    rw [fin_three_val hn, Fin.val_zero] at hv
    omega

omit [NeZero (2 * j)] in
private theorem seam_value (r : Fin (2 * j)) (x : Fin j) :
    (seam r x).val = if r.val + 1 = 2 * j then (j - x.val) % j else x.val := by
  by_cases hr : r.val + 1 = 2 * j
  · simp only [seam, hr, ite_true, Fin.val_neg]
    by_cases hx : x = 0
    · simp [hx]
    · rw [ite_eq_right hx, Nat.mod_eq_of_lt]
      have hp : 0 < x.val := Nat.pos_of_ne_zero (fun hz => hx (Fin.ext hz))
      omega
  · simp [seam, hr]

private theorem forward_iff (hj : 4 ≤ j) (x y : Fin j) (r s : Fin (2 * j)) :
    kleinMeshRelation j (x,r) (y,s) ↔
      (r = s ∧ x + 1 = y) ∨
      (r + 1 = s ∧ (seam r (x + stagger hj r) = y ∨ seam r (x + stagger hj r - 1) = y)) := by
  have col₁ : (x + 1).val = (x.val + 1) % j := by
    rw [Fin.val_add, fin_one_val (by omega)]
  have col₀ : (x + stagger hj r).val = (x.val + r.val % 2) % j := rfl
  have col₂ : ((x + stagger hj r) - 1).val = (x.val + r.val % 2 + j - 1) % j := by
    let y : Fin j := ⟨(x.val + r.val % 2 + j - 1) % j, Nat.mod_lt _ (by omega)⟩
    have h : y + 1 = x + stagger hj r := by
      apply Fin.ext
      rw [Fin.val_add, Fin.val_add, fin_one_val (by omega)]
      change ((x.val + r.val % 2 + j - 1) % j + 1) % j = (x.val + r.val % 2) % j
      rw [Nat.mod_add_mod, show x.val + r.val % 2 + j - 1 + 1 = x.val + r.val % 2 + j by omega]
      simp
    exact congrArg Fin.val (eq_sub_of_add_eq h).symm
  have row : (r + 1).val = (r.val + 1) % (2 * j) := by
    rw [Fin.val_add, fin_one_val (by omega)]
  have col_iff (z : Fin j) : seam r y = z ↔ seam r z = y := by
    constructor
    · intro h
      rw [← h, seam_twice]
    · intro h
      rw [← h, seam_twice]
  unfold kleinMeshRelation
  simp only [← seam_value r y, ← row, ← col₁, ← col₀, ← col₂, Fin.val_inj, col_iff]

private theorem in_row (hj : 4 ≤ j) (x y : Fin j) (r : Fin (2 * j)) :
    (kleinMesh j).Adj (x,r) (y,r) ↔ x + 1 = y ∨ y + 1 = x := by
  have hr : r + 1 ≠ r := fun h =>
    (fin_small_ne_zero (by omega : 4 ≤ 2 * j)).1 (add_left_cancel (h.trans (add_zero r).symm))
  have hn : (1 : Fin j) ≠ 0 := (fin_small_ne_zero hj).1
  change ((x,r) ≠ (y,r) ∧ _) ↔ _
  rw [forward_iff hj, forward_iff hj]
  simp only [hr, false_and, or_false, true_and]
  constructor
  · exact And.right
  · intro h
    refine ⟨fun e => ?_, h⟩
    have he : x = y := congrArg Prod.fst e
    subst y
    exact hn (add_left_cancel ((h.elim id id).trans (add_zero _).symm))

private theorem next_row (hj : 4 ≤ j) (x y : Fin j) (r : Fin (2 * j)) :
    (kleinMesh j).Adj (x,r) (y,r+1) ↔
      seam r (x + stagger hj r) = y ∨ seam r (x + stagger hj r - 1) = y := by
  have hsmall := fin_small_ne_zero (by omega : 4 ≤ 2 * j)
  have hr : r + 1 ≠ r := fun h => hsmall.1 (add_left_cancel (h.trans (add_zero r).symm))
  have hr₂ : r + 1 + 1 ≠ r := by
    intro h
    rw [add_assoc, fin_one_add_one (by omega)] at h
    exact hsmall.2.1 (add_left_cancel (h.trans (add_zero r).symm))
  change ((x,r) ≠ (y,r+1) ∧ _) ↔ _
  rw [forward_iff hj, forward_iff hj]
  simp [hr, hr.symm, hr₂]

private theorem skip_row (hj : 4 ≤ j) (x y : Fin j) (r : Fin (2 * j)) :
    ¬ (kleinMesh j).Adj (x,r-1) (y,r+1) := by
  have hs := fin_small_ne_zero (by omega : 4 ≤ 2 * j)
  have hne : r - 1 ≠ r + 1 := by
    intro h
    have h' := congrArg (fun t : Fin (2 * j) => t + 1) h
    rw [sub_add_cancel, add_assoc, fin_one_add_one (by omega)] at h'
    exact hs.2.1 (add_left_cancel (h'.symm.trans (add_zero r).symm))
  have h₁ : r ≠ r + 1 := fun h => hs.1 (add_left_cancel (h.symm.trans (add_zero r).symm))
  have h₃ : r + 1 + 1 ≠ r - 1 := by
    intro h
    have h' := congrArg (fun t : Fin (2 * j) => t + 1) h
    rw [sub_add_cancel, add_assoc r 1, fin_one_add_one (by omega), add_assoc r _ 1,
      fin_two_add_one (by omega)] at h'
    exact hs.2.2 (add_left_cancel (h'.trans (add_zero r).symm))
  intro h
  change _ ∧ _ at h
  rw [forward_iff hj, forward_iff hj] at h
  simp [hne, hne.symm, h₁, h₃] at h

omit [NeZero (2 * j)] in
private theorem successive_seam (r : Fin (2 * j)) (x y : Fin j) :
    (seam r x + 1 = seam r y ∨ seam r y + 1 = seam r x) ↔
      x + 1 = y ∨ y + 1 = x := by
  by_cases hr : r.val + 1 = 2 * j
  · simp only [seam, hr, ite_true]
    have flip (a b : Fin j) : -a + 1 = -b ↔ b + 1 = a := by
      constructor
      · intro h
        calc
          b + 1 = -(-b) + 1 := by abel
          _ = -(-a + 1) + 1 := by rw [h]
          _ = a := by abel
      · intro h
        calc
          -a + 1 = -(b + 1) + 1 := by rw [h]
          _ = -b := by abel
    rw [flip, flip, or_comm]
  · simp [seam, hr]

private def lowerStagger (hj : 4 ≤ j) (r : Fin (2 * j)) : Fin j :=
  if (r - 1).val + 1 = 2 * j then 1 - stagger hj (r - 1) else stagger hj (r - 1)

private theorem below_to_middle (hj : 4 ≤ j) (x y : Fin j) (r : Fin (2 * j)) :
    (kleinMesh j).Adj (seam (r-1) x, r-1) (y,r) ↔
      x + lowerStagger hj r = y ∨ x + lowerStagger hj r - 1 = y := by
  have hr : r - 1 + 1 = r := sub_add_cancel _ _
  have h := next_row hj (seam (r-1) x) y (r-1)
  rw [hr] at h
  rw [h]
  by_cases hw : (r - 1).val + 1 = 2 * j
  · simp only [lowerStagger, seam, hw, ite_true]
    have he₀ : -(-x + stagger hj (r - 1)) = x + (1 - stagger hj (r - 1)) - 1 := by abel
    have he₁ : -(-x + stagger hj (r - 1) - 1) = x + (1 - stagger hj (r - 1)) := by abel
    rw [he₀, he₁, or_comm]
  · simp [lowerStagger, seam, hw]

private def mid (x : Fin j) (r : Fin (2 * j)) (a : Fin j) : Fin j × Fin (2 * j) :=
  (x + a,r)

private def high (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a : Fin j) :
    Fin j × Fin (2 * j) :=
  (seam r (x + stagger hj r + a),r+1)

private def low (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a : Fin j) :
    Fin j × Fin (2 * j) :=
  (seam (r-1) (x - lowerStagger hj r + a),r-1)

private def succession (a b : Fin j) : Prop := a + 1 = b ∨ b + 1 = a

private theorem mid_mid (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a b : Fin j) :
    (kleinMesh j).Adj (mid x r a) (mid x r b) ↔ succession a b := by
  rw [mid, mid, in_row hj]
  simp only [succession, add_assoc, add_left_cancel_iff]

private theorem high_high (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a b : Fin j) :
    (kleinMesh j).Adj (high hj x r a) (high hj x r b) ↔ succession a b := by
  rw [high, high, in_row hj, successive_seam]
  simp only [succession, add_assoc (x + stagger hj r), add_left_cancel_iff]

private theorem low_low (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a b : Fin j) :
    (kleinMesh j).Adj (low hj x r a) (low hj x r b) ↔ succession a b := by
  rw [low, low, in_row hj, successive_seam]
  simp only [succession, add_assoc (x - lowerStagger hj r), add_left_cancel_iff]

private theorem mid_high (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a b : Fin j) :
    (kleinMesh j).Adj (mid x r a) (high hj x r b) ↔ a = b ∨ a - 1 = b := by
  rw [mid, high, next_row hj]
  have e₀ : x + a + stagger hj r = (x + stagger hj r) + a := by abel
  have e₁ : x + a + stagger hj r - 1 = (x + stagger hj r) + (a - 1) := by abel
  rw [e₁, e₀]
  simp only [(seam_injective r).eq_iff, add_left_cancel_iff]

private theorem low_mid (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a b : Fin j) :
    (kleinMesh j).Adj (low hj x r a) (mid x r b) ↔ a = b ∨ a - 1 = b := by
  rw [low, mid, below_to_middle hj]
  have e₀ : x - lowerStagger hj r + a + lowerStagger hj r = x + a := by abel
  rw [e₀, add_sub_assoc]
  simp only [add_left_cancel_iff]

private theorem low_high (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a b : Fin j) :
    ¬ (kleinMesh j).Adj (low hj x r a) (high hj x r b) :=
  skip_row hj _ _ _

private theorem mid_low (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a b : Fin j) :
    (kleinMesh j).Adj (mid x r a) (low hj x r b) ↔ b = a ∨ b - 1 = a :=
  (adj_comm _ _ _).trans (low_mid hj x r b a)

private theorem high_mid (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a b : Fin j) :
    (kleinMesh j).Adj (high hj x r a) (mid x r b) ↔ b = a ∨ b - 1 = a :=
  (adj_comm _ _ _).trans (mid_high hj x r b a)

private theorem high_low (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (a b : Fin j) :
    ¬ (kleinMesh j).Adj (high hj x r a) (low hj x r b) :=
  fun h => low_high hj x r b a h.symm

private def linkVertex (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (i : Fin 6) :
    Fin j × Fin (2 * j) :=
  ![mid x r 1, high hj x r 0, high hj x r (-1), mid x r (-1),
    low hj x r 0, low hj x r 1] i

private theorem linkVertex_isNeighbour (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (i : Fin 6) :
    (kleinMesh j).Adj (x,r) (linkVertex hj x r i) := by
  have hx : (x,r) = mid x r 0 := by simp [mid]
  conv_lhs => rw [hx]
  fin_cases i <;> simp [linkVertex, mid_mid hj, mid_high, mid_low, succession]

private theorem linkVertex_adj (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j)) (i k : Fin 6) :
    (kleinMesh j).Adj (linkVertex hj x r i) (linkVertex hj x r k) ↔ LinkAdj i k := by
  obtain ⟨h₁, h₂, h₃⟩ := fin_small_ne_zero hj
  have h₂' : (1 : Fin j) + 1 ≠ 0 := by rwa [fin_one_add_one hj]
  have hn₁ : -(1 : Fin j) ≠ 1 := by
    intro h
    have e := congrArg (fun a : Fin j => a + 1) h
    exact h₂' (by simpa using e.symm)
  have hn₂ : -(1 : Fin j) - 1 ≠ 0 := by
    intro h
    have e := congrArg (fun a : Fin j => a + 1) h
    exact hn₁ (by simpa using e)
  have hp₃ : (1 : Fin j) + 1 ≠ -1 := by
    intro h
    have e := congrArg (fun a : Fin j => a + 1) h
    rw [fin_one_add_one hj, fin_two_add_one hj, neg_add_cancel] at e
    exact h₃ e
  fin_cases i <;> fin_cases k <;>
    simp [linkVertex, mid_mid hj, high_high, low_low, mid_high, high_mid, mid_low, low_mid,
      low_high, high_low, succession, h₁, h₁.symm, h₂', hn₁, hn₁.symm, hn₂, hp₃, LinkAdj]

private theorem linkVertex_surjective (hj : 4 ≤ j) (x : Fin j) (r : Fin (2 * j))
    (v : (kleinMesh j).neighborSet (x,r)) : ∃ i, linkVertex hj x r i = v.val := by
  obtain ⟨⟨y,s⟩, hadj⟩ := v
  have hr : kleinMeshRelation j (x,r) (y,s) ∨ kleinMeshRelation j (y,s) (x,r) := hadj.2
  rw [forward_iff hj, forward_iff hj] at hr
  rcases hr with (⟨hs, h⟩ | ⟨hs,h⟩) | (⟨hs,h⟩ | ⟨hs,h⟩)
  · subst s
    exact ⟨0, Prod.ext h rfl⟩
  · subst s
    rcases h with h | h
    · exact ⟨1, Prod.ext (by simpa [linkVertex, high] using h) rfl⟩
    · exact ⟨2, Prod.ext (by simpa [linkVertex, high, sub_eq_add_neg] using h) rfl⟩
  · subst s
    exact ⟨3, Prod.ext (by simpa [linkVertex, mid, ← sub_eq_add_neg] using
      (eq_sub_of_add_eq h).symm) rfl⟩
  · have hsr : s = r - 1 := eq_sub_of_add_eq hs
    subst s
    let a := seam (r-1) y - (x - lowerStagger hj r)
    have ha : low hj x r a = (y,r-1) := by
      dsimp [a, low]
      rw [show x - lowerStagger hj r + (seam (r-1) y - (x - lowerStagger hj r)) =
        seam (r-1) y by abel, seam_twice]
    have hb : (kleinMesh j).Adj (low hj x r a) (mid x r 0) := by
      rw [ha, mid, add_zero]
      exact (show (kleinMesh j).Adj (x,r) (y,r-1) from hadj).symm
    rw [low_mid] at hb
    rcases hb with hzero | hone
    · exact ⟨4, (congrArg (low hj x r) hzero).symm.trans ha⟩
    · have h : a = 1 := sub_eq_zero.mp hone
      exact ⟨5, (congrArg (low hj x r) h).symm.trans ha⟩

end

private instance : DecidableRel LinkAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

/-- The six distinct neighbours of a mesh vertex, in their cyclic order.
The reflected seam uses the same order in the local three-row chart. -/
theorem chordless_six_links {j : ℕ} (hj : 4 ≤ j) (u : Fin j × Fin (2 * j)) :
    ∃ c : Fin 6 ≃ (kleinMesh j).neighborSet u,
      ∀ i k, (kleinMesh j).Adj (c i).val (c k).val ↔ LinkAdj i k := by
  have : NeZero j := ⟨by omega⟩
  have : NeZero (2 * j) := ⟨by omega⟩
  obtain ⟨x,r⟩ := u
  let m (i : Fin 6) : (kleinMesh j).neighborSet (x,r) :=
    ⟨linkVertex hj x r i, linkVertex_isNeighbour hj x r i⟩
  have hm : ∀ i k, (kleinMesh j).Adj (m i).val (m k).val ↔ LinkAdj i k :=
    linkVertex_adj hj x r
  have hi : Function.Injective m := by
    intro i k he
    exact (show ∀ a b : Fin 6, (∀ c, LinkAdj a c ↔ LinkAdj b c) → a = b by decide) i k
      (fun l => (hm i l).symm.trans (he ▸ hm k l))
  have hs : Function.Surjective m := by
    intro v
    obtain ⟨i, he⟩ := linkVertex_surjective hj x r v
    exact ⟨i, Subtype.ext he⟩
  exact ⟨Equiv.ofBijective m ⟨hi, hs⟩, hm⟩

theorem triangular_disks {j : ℕ} (hj : 4 ≤ j) :
    HegdeThomas.IsDiskSystem (HegdeThomas.TriangularDisks (kleinMesh j)) :=
  HegdeThomas.triangularDisks_isDiskSystem (chordless_six_links hj)

end Paper2.Surfaces.KleinSquareMesh
