module

public import Paper2.Surfaces.GraphArguments
public import Paper2.Surfaces.Templates

/-! Four-connectivity of the entire family of Klein-bottle quotient graphs.
Each cyclic row survives the deletion of one vertex, and each vertex has
two contacts in the next row, including across the reflected seam. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

private theorem fin_val_one {n : ℕ} [NeZero n] (hn : 2 ≤ n) : (1 : Fin n).val = 1 := by
  rw [Fin.val_one', Nat.mod_eq_of_lt (by omega)]

private theorem fin_succ_ne {n : ℕ} [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i + 1 ≠ i := by
  intro h
  have he : (1 : Fin n) = 0 := add_left_cancel (h.trans (add_zero i).symm)
  have hv := congrArg Fin.val he
  rw [fin_val_one hn] at hv
  exact Nat.one_ne_zero hv

private theorem constant_off_one {n : ℕ} [NeZero n] (hn : 2 ≤ n)
    {S : Set (Fin n)} (hs : S.Subsingleton) (P : Fin n → Prop)
    (step : ∀ i, i ∉ S → i + 1 ∉ S → (P i ↔ P (i + 1))) :
    ∀ ⦃i j⦄, i ∉ S → j ∉ S → (P i ↔ P j) := by
  obtain ⟨p, hp⟩ := (Set.ncard_le_one_iff_subset_singleton S.toFinite).mp
    (Set.ncard_le_one_iff_subsingleton.mpr hs)
  have outside {i : Fin n} (hi : i ≠ p) : i ∉ S := fun h => hi (hp h)
  have seq : ∀ (k : ℕ) (hk : k + 1 < n), P (p + (⟨k + 1, hk⟩ : Fin n)) ↔ P (p + 1) := by
    intro k
    induction k with
    | zero =>
      intro hk
      have he : (⟨0 + 1, hk⟩ : Fin n) = 1 := by
        apply Fin.ext
        rw [fin_val_one hn]
      rw [he]
    | succ k ih =>
      intro hk
      let j : Fin n := ⟨k + 1, by omega⟩
      have he : j + 1 = (⟨k + 1 + 1, hk⟩ : Fin n) := by
        apply Fin.ext
        rw [Fin.val_add, fin_val_one hn, Nat.mod_eq_of_lt (show j.val + 1 < n from hk)]
      have hp₁ : p + j ≠ p := fun h =>
        Nat.succ_ne_zero k (congrArg Fin.val (add_left_cancel (h.trans (add_zero p).symm)))
      have hp₂ : p + (j + 1) ≠ p := fun h => by
        have hz : j + 1 = 0 := add_left_cancel (h.trans (add_zero p).symm)
        rw [he] at hz
        exact Nat.succ_ne_zero _ (congrArg Fin.val hz)
      have link := step (p + j) (outside hp₁) (add_assoc p j 1 ▸ outside hp₂)
      rw [add_assoc, he] at link
      exact link.symm.trans (ih j.isLt)
  have all (i : Fin n) (hi : i ∉ S) : P i ↔ P (p + 1) := by
    by_cases h : i = p
    · subst i
      exact step p hi (outside (fin_succ_ne hn p))
    let j := i - p
    have hj : p + j = i := add_sub_cancel p i
    have hz : j.val ≠ 0 := by
      intro hv
      have hz : j = 0 := Fin.ext hv
      apply h
      simpa [hz] using hj.symm
    have he : (⟨j.val - 1 + 1, by omega⟩ : Fin n) = j := Fin.ext (by
      change j.val - 1 + 1 = j.val
      omega)
    have hh := seq (j.val - 1) (by omega)
    rw [he, hj] at hh
    exact hh
  intro i j hi hj
  exact (all i hi).trans (all j hj).symm

private theorem connected_cyclic_rows {n m : ℕ} [NeZero n] [NeZero m]
    (hn : 4 ≤ n) (hm : 2 ≤ m) {G : SimpleGraph (Fin n × Fin m)}
    (row : ∀ x r, G.Adj (x, r) (x + 1, r))
    (next : ∀ x r, ∃ y z, y ≠ z ∧ G.Adj (x, r) (y, r + 1) ∧ G.Adj (x, r) (z, r + 1)) :
    IsKConnected 4 G := by
  refine ⟨?_, ?_⟩
  · change 4 < Nat.card (Fin n × Fin m)
    rw [Nat.card_prod, Nat.card_fin, Nat.card_fin]
    exact Nat.lt_of_lt_of_le (by decide : 4 < 4 * 2) (Nat.mul_le_mul hn hm)
  intro A B hA hB hAB hsep
  by_contra h
  let S := (A ∪ B)ᶜ
  have hS : S.ncard ≤ 3 := by
    change ¬ 4 ≤ S.ncard at h
    omega
  let gone (r : Fin m) : Set (Fin n) := {x | (x, r) ∈ S}
  let Bad := {r | ¬ (gone r).Subsingleton}
  have hBad : Bad.Subsingleton := by
    intro r hr s hs
    by_contra hrs
    obtain ⟨x, hx, y, hy, hxy⟩ := Set.not_subsingleton_iff.mp hr
    obtain ⟨z, hz, w, hw, hzw⟩ := Set.not_subsingleton_iff.mp hs
    let P : Set (Fin n × Fin m) := {(x, r), (y, r)}
    let Q : Set (Fin n × Fin m) := {(z, s), (w, s)}
    have hp : P.ncard = 2 := Set.ncard_pair (fun h => hxy (congrArg Prod.fst h))
    have hq : Q.ncard = 2 := Set.ncard_pair (fun h => hzw (congrArg Prod.fst h))
    have hd : Disjoint P Q := by
      refine Set.disjoint_left.2 ?_
      intro v hv hv'
      have h₁ : v.2 = r := by
        rcases hv with rfl | h
        · rfl
        · exact congrArg Prod.snd (Set.mem_singleton_iff.mp h)
      have h₂ : v.2 = s := by
        rcases hv' with rfl | h
        · rfl
        · exact congrArg Prod.snd (Set.mem_singleton_iff.mp h)
      exact hrs (h₁.symm.trans h₂)
    have hsub : P ∪ Q ⊆ S := by
      rintro v ((rfl | h) | (rfl | h))
      · exact hx
      · exact (Set.mem_singleton_iff.mp h).symm ▸ hy
      · exact hz
      · exact (Set.mem_singleton_iff.mp h).symm ▸ hw
    have hle := Set.ncard_le_ncard hsub
    rw [Set.ncard_union_eq hd, hp, hq] at hle
    omega
  have side {v w : Fin n × Fin m} (hv : v ∉ S) (hw : w ∉ S) (hvw : G.Adj v w) :
      v ∈ A ↔ w ∈ A := by
    have hv' : v ∈ A ∨ v ∈ B := not_not.mp hv
    have hw' : w ∈ A ∨ w ∈ B := not_not.mp hw
    exact ⟨fun h => hw'.resolve_right (fun h' => hsep v h w h' hvw),
      fun h => hv'.resolve_right (fun h' => hsep w h v h' hvw.symm)⟩
  have survives {r : Fin m} (hr : r ∉ Bad) : ∃ x : Fin n, (x, r) ∉ S := by
    by_contra h
    have h' : (gone r).Subsingleton := not_not.mp hr
    have h₀ : (0 : Fin n) ∈ gone r := not_not.mp (fun hx => h ⟨0, hx⟩)
    have h₁ : (1 : Fin n) ∈ gone r := not_not.mp (fun hx => h ⟨1, hx⟩)
    have he := congrArg Fin.val (h' h₁ h₀)
    rw [fin_val_one (by omega : 2 ≤ n)] at he
    exact Nat.one_ne_zero he
  let onLeft (r : Fin m) := ∃ x : Fin n, (x, r) ∈ A
  have sameRow {r : Fin m} (hr : r ∉ Bad) {x : Fin n} (hx : (x, r) ∉ S) :
      ((x, r) ∈ A) ↔ onLeft r := by
    refine ⟨fun h => ⟨x, h⟩, ?_⟩
    rintro ⟨y, hy⟩
    have hstep (i : Fin n) (hi : i ∉ gone r) (hj : i + 1 ∉ gone r) :=
      side hi hj (row i r)
    exact (constant_off_one (by omega : 2 ≤ n) (not_not.mp hr)
      (fun i => (i, r) ∈ A) hstep hx (fun h => h (Or.inl hy))).2 hy
  have goNext {r : Fin m} (hr : r + 1 ∉ Bad) (x : Fin n) :
      ∃ y : Fin n, (y, r + 1) ∉ S ∧ G.Adj (x, r) (y, r + 1) := by
    obtain ⟨y, z, hyz, hy, hz⟩ := next x r
    by_cases h : (y, r + 1) ∈ S
    · have hh : (gone (r + 1)).Subsingleton := not_not.mp hr
      exact ⟨z, fun h' => hyz (hh h h'), hz⟩
    · exact ⟨y, h, hy⟩
  have consistent : ∀ ⦃r s⦄, r ∉ Bad → s ∉ Bad → (onLeft r ↔ onLeft s) := by
    apply constant_off_one hm hBad onLeft
    intro r hr hs
    obtain ⟨x, hx⟩ := survives hr
    obtain ⟨y, hy, hxy⟩ := goNext hs x
    exact (sameRow hr hx).symm.trans ((side hx hy hxy).trans (sameRow hs hy))
  have represent (v : Fin n × Fin m) (hv : v ∉ S) :
      ∃ r ∉ Bad, (v ∈ A ↔ onLeft r) := by
    by_cases hr : v.2 ∈ Bad
    · have hs : v.2 + 1 ∉ Bad := fun h => fin_succ_ne hm _ (hBad h hr)
      obtain ⟨y, hy, hxy⟩ := goNext hs v.1
      exact ⟨_, hs, (side hv hy hxy).trans (sameRow hs hy)⟩
    · exact ⟨_, hr, sameRow hr hv⟩
  obtain ⟨v, hv⟩ := hA
  obtain ⟨w, hw⟩ := hB
  obtain ⟨r, hr, hvr⟩ := represent v (fun h => h (Or.inl hv))
  obtain ⟨s, hs, hws⟩ := represent w (fun h => h (Or.inr hw))
  exact Set.disjoint_left.mp hAB (hws.2 ((consistent hr hs).1 (hvr.1 hv))) hw

/-- The explicit triangular lattice quotient used for the Klein bottle
is four-connected for every side length used in the enlargement proof. -/
theorem kleinMesh_fourConnected {j : ℕ} (hj : 4 ≤ j) : IsKConnected 4 (kleinMesh j) := by
  have : NeZero j := ⟨by omega⟩
  have : NeZero (2 * j) := ⟨by omega⟩
  apply connected_cyclic_rows hj (by omega)
  · intro x r
    refine ⟨fun h => fin_succ_ne (by omega) x (congrArg Prod.fst h).symm, Or.inl (Or.inl ⟨rfl, ?_⟩)⟩
    rw [Fin.val_add, fin_val_one (by omega : 2 ≤ j)]
  · intro x r
    let s := r + 1
    let a : Fin j := ⟨(x.val + r.val % 2) % j, Nat.mod_lt _ (by omega)⟩
    let b : Fin j := ⟨(x.val + r.val % 2 + j - 1) % j, Nat.mod_lt _ (by omega)⟩
    have hba : b + 1 = a := by
      apply Fin.ext
      rw [Fin.val_add, fin_val_one (by omega : 2 ≤ j)]
      change ((x.val + r.val % 2 + j - 1) % j + 1) % j = (x.val + r.val % 2) % j
      rw [Nat.mod_add_mod, show x.val + r.val % 2 + j - 1 + 1 = x.val + r.val % 2 + j by omega]
      simp
    have hab : a ≠ b := fun h => fin_succ_ne (by omega) b (hba.trans h)
    let col (u : Fin j) := if r.val + 1 = 2 * j then -u else u
    have hcol : Function.Injective col := by
      intro u v h
      by_cases ht : r.val + 1 = 2 * j
      · have h' : -u = -v := by simpa only [col, ht, ite_true] using h
        exact neg_injective h'
      · simpa only [col, ht, ite_false] using h
    have hSeam (u : Fin j) :
        (if r.val + 1 = 2 * j then (j - (col u).val) % j else (col u).val) = u.val := by
      by_cases ht : r.val + 1 = 2 * j
      · simp only [col, ht, ite_true, Fin.val_neg]
        by_cases hu : u = 0
        · simp [hu]
        · have hn := u.isLt
          simp only [hu, ite_false]
          rw [Nat.sub_sub_self (Nat.le_of_lt hn), Nat.mod_eq_of_lt hn]
      · simp only [col, ht, ite_false]
    have hrow : (r.val + 1) % (2 * j) = s.val := by
      rw [Fin.val_add, fin_val_one (by omega : 2 ≤ 2 * j)]
    have hne (u : Fin j) : (x, r) ≠ (col u, s) :=
      fun h => fin_succ_ne (by omega) r (congrArg Prod.snd h).symm
    exact ⟨col a, col b, fun h => hab (hcol h),
      ⟨hne a, Or.inl (Or.inr ⟨hrow, Or.inl (hSeam a)⟩)⟩,
      ⟨hne b, Or.inl (Or.inr ⟨hrow, Or.inr (hSeam b)⟩)⟩⟩

end Paper2.Surfaces
