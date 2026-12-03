module

public import Paper2.Surfaces.KleinMeshLinks
import Mathlib.Data.List.ChainOfFn

/-! The integer lattice lift of the staggered Klein-bottle mesh. -/

public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set

private def residue (n : ℕ) (hn : 0 < n) (a : ℤ) : Fin n :=
  ⟨(a % (n : ℤ)).toNat, by
    have h₀ := Int.emod_nonneg a (show (n : ℤ) ≠ 0 by exact_mod_cast hn.ne')
    have h₁ := Int.emod_lt_of_pos a (show 0 < (n : ℤ) by exact_mod_cast hn)
    omega⟩

private theorem residue_val (n : ℕ) (hn : 0 < n) (a : ℤ) :
    ((residue n hn a).val : ℤ) = a % (n : ℤ) :=
  Int.toNat_of_nonneg (Int.emod_nonneg a (by exact_mod_cast hn.ne'))

private theorem residue_eq {n : ℕ} (hn : 0 < n) {a b : ℤ} :
    residue n hn a = residue n hn b ↔ a % (n : ℤ) = b % (n : ℤ) := by
  rw [← residue_val n hn a, ← residue_val n hn b]
  omega

private theorem residue_nat {n : ℕ} (hn : 0 < n) (i : Fin n) :
    residue n hn i.val = i := by
  apply Fin.ext
  have hi : (i.val : ℤ) < (n : ℤ) := by exact_mod_cast i.isLt
  have he := residue_val n hn i.val
  rw [Int.emod_eq_of_lt (by positivity) hi] at he
  exact_mod_cast he

private theorem residue_add {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    residue n hn (a+b) = residue n hn a + residue n hn b := by
  apply Fin.ext
  have he := residue_val n hn (a+b)
  rw [Int.add_emod, ← residue_val n hn a, ← residue_val n hn b, ← Fin.coe_int_add_eq_mod] at he
  exact_mod_cast he

private theorem residue_neg {n : ℕ} (hn : 0 < n) (a : ℤ) :
    residue n hn (-a) = -residue n hn a := by
  have : NeZero n := ⟨hn.ne'⟩
  apply eq_neg_of_add_eq_zero_left
  rw [← residue_add, neg_add_cancel]
  exact residue_nat hn (0 : Fin n)

private theorem residue_sub {n : ℕ} (hn : 0 < n) (a b : ℤ) :
    residue n hn (a-b) = residue n hn a - residue n hn b := by
  have : NeZero n := ⟨hn.ne'⟩
  rw [sub_eq_add_neg, residue_add, residue_neg, sub_eq_add_neg]

private theorem residue_one {n : ℕ} (hn : 1 < n) [NeZero n] : residue n (by omega) 1 = 1 := by
  apply Fin.ext
  have he := residue_val n (by omega) 1
  rw [Int.emod_eq_of_lt (by decide) (by exact_mod_cast hn)] at he
  rw [Fin.val_one', Nat.mod_eq_of_lt hn]
  exact_mod_cast he

private theorem residue_period {n : ℕ} (hn : 0 < n) (a : ℤ) :
    residue n hn (a + n) = residue n hn a := by
  apply (residue_eq hn).mpr
  simp

private theorem eq_of_residue_eq_of_close {n : ℕ} (hn : 0 < n) {a b : ℤ}
    (he : residue n hn a = residue n hn b) (h₁ : -(n : ℤ) < a-b) (h₂ : a-b < n) :
    a = b := by
  have h := Int.dvd_of_emod_eq_zero
    ((Int.emod_eq_emod_iff_emod_sub_eq_zero).mp ((residue_eq hn).mp he))
  obtain ⟨k,hk⟩ := h
  rcases lt_trichotomy k 0 with hneg | rfl | hpos
  · have hle : (n : ℤ) * k ≤ (n : ℤ) * (-1) :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega
  · simp at hk
    exact sub_eq_zero.mp hk
  · have hle : (n : ℤ) * 1 ≤ (n : ℤ) * k :=
      Int.mul_le_mul_of_nonneg_left (by omega) (by positivity)
    omega

private def band (j : ℕ) (y : ℤ) : ℤ := y / ((2*j : ℕ) : ℤ)

private def foldColumn (b x y : ℤ) : ℤ :=
  if b % 2 = 0 then x else -x - y % 2

/-- Reduction in staggered coordinates. After crossing an odd number of
horizontal seams, the half-column displacement of an odd row is reflected
as well as the whole-column displacement. -/
def latticeProjection {j : ℕ} (hj : 0 < j) (p : ℤ × ℤ) : Fin j × Fin (2*j) :=
  (residue j hj (foldColumn (band j p.2) p.1 p.2), residue (2*j) (by omega) p.2)

theorem latticeProjection_fundamental {j : ℕ} (hj : 0 < j) (u : Fin j × Fin (2*j)) :
    latticeProjection hj (u.1.val, u.2.val) = u := by
  have hb : band j (u.2.val : ℤ) = 0 := by
    apply Int.ediv_eq_zero_of_lt
    · positivity
    · exact_mod_cast u.2.isLt
  exact Prod.ext (by simp [latticeProjection, hb, foldColumn, residue_nat])
    (residue_nat (by omega) _)

theorem latticeProjection_surjective {j : ℕ} (hj : 0 < j) :
    Function.Surjective (latticeProjection hj) :=
  fun u => ⟨(u.1.val,u.2.val), latticeProjection_fundamental hj u⟩

theorem latticeProjection_translate {j : ℕ} (hj : 0 < j) (x y : ℤ) :
    latticeProjection hj (x + j, y) = latticeProjection hj (x,y) := by
  refine Prod.ext ?_ rfl
  change residue j hj (foldColumn (band j y) (x+j) y) =
    residue j hj (foldColumn (band j y) x y)
  unfold foldColumn
  split
  · exact residue_period hj x
  · rw [show -(x+(j:ℤ))-y%2 = (-x-y%2)-(j:ℤ) by ring]
    have h := residue_period hj (-x-y%2-j)
    rw [sub_add_cancel] at h
    exact h.symm

theorem latticeProjection_glide {j : ℕ} (hj : 0 < j) (x y : ℤ) :
    latticeProjection hj (-x-y%2, y + ((2*j : ℕ) : ℤ)) = latticeProjection hj (x,y) := by
  have hperiod : (((2*j : ℕ) : ℤ) : ℤ) ≠ 0 := by positivity
  have hb : band j (y + ((2*j : ℕ) : ℤ)) = band j y + 1 := by
    unfold band
    rw [Int.add_ediv_of_dvd_right (dvd_refl _), Int.ediv_self hperiod]
  refine Prod.ext ?_ (residue_period (by omega) _)
  change residue j hj (foldColumn (band j (y + ((2*j : ℕ) : ℤ))) (-x-y%2)
    (y + ((2*j : ℕ) : ℤ))) = residue j hj (foldColumn (band j y) x y)
  rw [hb]
  unfold foldColumn
  by_cases h : band j y % 2 = 0
  · have h' : (band j y + 1) % 2 ≠ 0 := by omega
    simp [h,h']
  · have h' : (band j y + 1) % 2 = 0 := by omega
    simp [h,h']

/-- A rectangle smaller than both periods embeds injectively at its lattice
vertices, including when it straddles a reflected seam. -/
theorem latticeProjection_eq_of_close {j : ℕ} (hj : 0 < j) {p q : ℤ × ℤ}
    (h : latticeProjection hj p = latticeProjection hj q)
    (hx₁ : -(j : ℤ) < p.1-q.1) (hx₂ : p.1-q.1 < j)
    (hy₁ : -((2*j : ℕ) : ℤ) < p.2-q.2) (hy₂ : p.2-q.2 < ((2*j : ℕ) : ℤ)) :
    p = q := by
  obtain ⟨x,y⟩ := p
  obtain ⟨x',y'⟩ := q
  have hy : y = y' := eq_of_residue_eq_of_close (n := 2*j) (by omega)
    (congrArg Prod.snd h) hy₁ hy₂
  subst y'
  refine Prod.ext ?_ rfl
  have he : residue j hj (foldColumn (band j y) x y) =
      residue j hj (foldColumn (band j y) x' y) := congrArg Prod.fst h
  unfold foldColumn at he
  split at he
  · exact eq_of_residue_eq_of_close hj he hx₁ hx₂
  · have he' := eq_of_residue_eq_of_close hj he (by omega) (by omega)
    omega

private theorem band_succ (n : ℤ) (hn : 0 < n) (y : ℤ) :
    (y+1) / n = if y % n + 1 = n then y / n + 1 else y / n := by
  have hy := Int.emod_add_mul_ediv y n
  have h₀ := Int.emod_nonneg y hn.ne'
  have h₁ := Int.emod_lt_of_pos y hn
  split
  · rename_i he
    have h : (y+1) / n = y / n + 1 ∧ (y+1) % n = 0 :=
      (Int.ediv_emod_unique hn).mpr ⟨by rw [mul_add, mul_one, zero_add]; omega, by omega, hn⟩
    exact h.1
  · rename_i he
    have h : (y+1) / n = y / n ∧ (y+1) % n = y%n+1 :=
      (Int.ediv_emod_unique hn).mpr ⟨by omega, by omega, by omega⟩
    exact h.1

private theorem band_parity {j : ℕ} (y : ℤ) :
    (y % ((2*j : ℕ) : ℤ)) % 2 = y % 2 := by
  apply Int.emod_emod_of_dvd
  exact ⟨j, by push_cast; ring⟩

private theorem residue_row_stagger {j : ℕ} (hj : 4 ≤ j) (y : ℤ) :
    stagger hj (residue (2*j) (by omega) y) = residue j (by omega) (y%2) := by
  apply Fin.ext
  have h₀ := residue_val (2*j) (by omega) y
  have h₁ := residue_val j (by omega) (y%2)
  rw [Int.emod_eq_of_lt (Int.emod_nonneg y (by decide)) (by omega)] at h₁
  change (residue (2*j) (by omega) y).val % 2 = (residue j (by omega) (y%2)).val
  have h₂ : (((residue (2*j) (by omega) y).val % 2 : ℕ) : ℤ) = y%2 := by
    push_cast
    rw [h₀, band_parity]
  exact_mod_cast h₂.trans h₁.symm

private theorem projection_right {j : ℕ} (hj : 4 ≤ j) (x y : ℤ) :
    (kleinMesh j).Adj (latticeProjection (by omega) (x,y))
      (latticeProjection (by omega) (x+1,y)) := by
  have : NeZero j := ⟨by omega⟩
  have : NeZero (2*j) := ⟨by omega⟩
  unfold latticeProjection
  apply (in_row hj _ _ _).mpr
  unfold foldColumn
  by_cases h : band j y % 2 = 0
  · simp only [h, ite_true]
    exact Or.inl (by rw [residue_add, residue_one (by omega)])
  · simp only [h, ite_false]
    right
    rw [show -(x+1)-y%2 = (-x-y%2)-1 by ring, residue_sub, residue_one (by omega),
      sub_add_cancel]

private theorem projection_up {j : ℕ} (hj : 4 ≤ j) (x x' y : ℤ)
    (hcol : x' = x+y%2 ∨ x' = x+y%2-1) :
    (kleinMesh j).Adj (latticeProjection (by omega) (x,y))
      (latticeProjection (by omega) (x',y+1)) := by
  have : NeZero j := ⟨by omega⟩
  have : NeZero (2*j) := ⟨by omega⟩
  let n : ℤ := ((2*j : ℕ) : ℤ)
  let r := residue (2*j) (by omega) y
  have hn : 0 < n := by dsimp [n]; positivity
  have hr : (r.val : ℤ) = y%n := residue_val _ _ _
  have hrows : residue (2*j) (by omega) (y+1) = r+1 := by
    rw [residue_add, residue_one (by omega)]
  have hseam : (r.val + 1 = 2*j) ↔ y%n+1 = n := by
    rw [← hr]
    change r.val + 1 = 2*j ↔ (r.val : ℤ) + 1 = ((2*j : ℕ) : ℤ)
    norm_cast
  have hfold :
      residue j (by omega) (foldColumn (band j (y+1)) x' (y+1)) =
        seam r (residue j (by omega) (foldColumn (band j y) x' (y+1))) := by
    have hstep : band j (y+1) =
      if r.val+1 = 2*j then band j y+1 else band j y := by
      simpa only [hseam, band, n] using band_succ n hn y
    by_cases h : r.val+1 = 2*j
    · have hzero : (y+1)%2 = 0 := by
        have he := hseam.mp h
        have hpar := band_parity (j := j) y
        have heven : n % 2 = 0 := by dsimp [n]; omega
        change (y%n)%2 = y%2 at hpar
        omega
      rw [hstep, ite_eq_left h, seam, ite_eq_left h, ← residue_neg]
      unfold foldColumn
      by_cases hb : band j y % 2 = 0
      · have hb' : (band j y+1)%2 ≠ 0 := by omega
        simp [hb,hb',hzero]
      · have hb' : (band j y+1)%2 = 0 := by omega
        simp [hb,hb',hzero]
    · rw [hstep, ite_eq_right h, seam, ite_eq_right h]
  have he :
      foldColumn (band j y) x' (y+1) = foldColumn (band j y) x y + y%2 ∨
      foldColumn (band j y) x' (y+1) = foldColumn (band j y) x y + y%2-1 := by
    unfold foldColumn
    split
    · exact hcol
    · omega
  unfold latticeProjection
  rw [hrows, hfold, next_row hj, residue_row_stagger hj y]
  rcases he with he | he
  · left
    rw [he, residue_add]
  · right
    rw [he, residue_sub, residue_add, residue_one (by omega)]

/-- Integer coordinates in the equilateral basis, before the even and odd
rows are straightened in square coordinates. -/
def axialProjection {j : ℕ} (hj : 0 < j) (p : ℤ × ℤ) : Fin j × Fin (2*j) :=
  latticeProjection hj (p.1 + p.2/2, p.2)

@[expose] def axialDirection (i : Fin 6) : ℤ × ℤ :=
  ![(1,0), (0,1), (-1,1), (-1,0), (0,-1), (1,-1)] i

/-- Every unit lattice step projects to an edge, also across either seam. -/
theorem axialProjection_step {j : ℕ} (hj : 4 ≤ j) (p : ℤ × ℤ) (i : Fin 6) :
    (kleinMesh j).Adj (axialProjection (by omega) p)
      (axialProjection (by omega) (p + axialDirection i)) := by
  obtain ⟨x,y⟩ := p
  have east (x y : ℤ) : (kleinMesh j).Adj (axialProjection (by omega) (x,y))
      (axialProjection (by omega) (x+1,y)) := by
    unfold axialProjection
    rw [show x+1+y/2 = x+y/2+1 by ring]
    exact projection_right hj _ _
  have north (x y : ℤ) : (kleinMesh j).Adj (axialProjection (by omega) (x,y))
      (axialProjection (by omega) (x,y+1)) := by
    unfold axialProjection
    apply projection_up hj
    left
    omega
  have northwest (x y : ℤ) : (kleinMesh j).Adj (axialProjection (by omega) (x,y))
      (axialProjection (by omega) (x-1,y+1)) := by
    unfold axialProjection
    apply projection_up hj
    right
    omega
  fin_cases i
  · simpa [axialDirection] using east x y
  · simpa [axialDirection] using north x y
  · simpa [axialDirection, sub_eq_add_neg] using northwest x y
  · simpa [axialDirection, sub_eq_add_neg] using (east (x-1) y).symm
  · simpa [axialDirection, sub_eq_add_neg] using (north x (y-1)).symm
  · simpa [axialDirection, sub_eq_add_neg] using (northwest (x+1) (y-1)).symm

/-- An axial chart is injective on any box of radius less than one fourth
of the horizontal period. The centre of the box can be any lattice point. -/
theorem axialProjection_injectiveOn_box {j : ℕ} (hj : 0 < j) (u : ℤ × ℤ)
    {r : ℤ} (hr : 4*r < j) : Set.InjOn (axialProjection hj)
      {p | u.1-r ≤ p.1 ∧ p.1 ≤ u.1+r ∧ u.2-r ≤ p.2 ∧ p.2 ≤ u.2+r} := by
  intro p hp q hq h
  obtain ⟨x,y⟩ := p
  obtain ⟨x',y'⟩ := q
  rcases hp with ⟨hpx,hpx',hpy,hpy'⟩
  rcases hq with ⟨hqx,hqx',hqy,hqy'⟩
  have he := latticeProjection_eq_of_close hj h (by dsimp; omega) (by dsimp; omega)
    (by dsimp; omega) (by dsimp; omega)
  have hy : y = y' := congrArg Prod.snd he
  have hx : x+y/2 = x'+y'/2 := congrArg Prod.fst he
  exact Prod.ext (by omega) hy

private theorem path_of_coordinates {V : Type} {G : SimpleGraph V} {n : ℕ}
    (f : Fin (n+1) → V) (step : ∀ (i : ℕ) (hi : i+1 < n+1),
      G.Adj (f ⟨i, by omega⟩) (f ⟨i+1, hi⟩))
    (hinj : Function.Injective f) :
    ∃ w : G.Walk (f 0) (f (Fin.last n)), w.IsPath ∧
      {x | x ∈ w.support} = Set.range f := by
  have hn : List.ofFn f ≠ [] := mt List.ofFn_eq_nil_iff.mp (Nat.succ_ne_zero _)
  have hc : (List.ofFn f).IsChain G.Adj := List.isChain_ofFn.mpr step
  have hh : (List.ofFn f).head hn = f 0 := by simp
  have hl : (List.ofFn f).getLast hn = f (Fin.last n) := List.getLast_ofFn_succ f
  have proof : ∃ w : G.Walk ((List.ofFn f).head hn) ((List.ofFn f).getLast hn),
      w.IsPath ∧ {x | x ∈ w.support} = Set.range f := by
    refine ⟨Walk.ofSupport _ hn hc, ?_, ?_⟩
    · rw [Walk.isPath_def, Walk.support_ofSupport]
      exact List.nodup_ofFn_ofInjective hinj
    · ext x
      rw [Set.mem_ofPred_eq, Walk.support_ofSupport, List.mem_ofFn']
  rwa [hh, hl] at proof

private def jumpCoords (u : ℤ × ℤ) (a b : ℤ) (k : ℕ) (i : ℕ) : ℤ × ℤ :=
  if i ≤ k then (u.1+(i : ℤ)-k,u.2)
  else (u.1+a+(i : ℤ)-(k+1),u.2+b)

private def crossingCoords (u : ℤ × ℤ) (k : ℕ) (i : ℕ) : ℤ × ℤ :=
  (u.1+1+(i : ℤ)-k,u.2-(i : ℤ)+k)

/-- The local type 1 jump supplies two disjoint paths in the quotient mesh.
The four ends are on the two outgoing horizontal rays and the two rays
through the intermediate column in the `(e,e-f)` basis. -/
theorem jump_paths_in_axial_chart {j : ℕ} (hj : 4 ≤ j) (u : ℤ × ℤ)
    (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hgap : 2 ≤ a+b) (k : ℕ)
    (hsize : 4*(a+b+k+1) < j) :
    let project := axialProjection (j := j) (show 0 < j by omega)
    let F := HegdeThomas.addEdge (kleinMesh j) (project u) (project (u.1+a,u.2+b))
    ∃ (p : F.Walk (project (u.1-k,u.2)) (project (u.1+a+k,u.2+b)))
      (q : F.Walk (project (u.1+1-k,u.2+k)) (project (u.1+1+k,u.2-k))),
      p.IsPath ∧ q.IsPath ∧ Disjoint {x | x ∈ p.support} {x | x ∈ q.support} := by
  classical
  let project := axialProjection (j := j) (show 0 < j by omega)
  let F := HegdeThomas.addEdge (kleinMesh j) (project u) (project (u.1+a,u.2+b))
  change ∃ (p : F.Walk _ _) (q : F.Walk _ _), _
  let left : Fin (2*k+1+1) → ℤ × ℤ := fun i => jumpCoords u a b k i.val
  let right : Fin (2*k+1) → ℤ × ℤ := fun i => crossingCoords u k i.val
  let box : Set (ℤ × ℤ) := {p | u.1-(a+b+k+1) ≤ p.1 ∧ p.1 ≤ u.1+(a+b+k+1) ∧
    u.2-(a+b+k+1) ≤ p.2 ∧ p.2 ≤ u.2+(a+b+k+1)}
  have left_box (i : Fin (2*k+1+1)) : left i ∈ box := by
    have := i.isLt
    simp only [left, jumpCoords, box, Set.mem_ofPred_eq]
    split <;> dsimp <;> omega
  have right_box (i : Fin (2*k+1)) : right i ∈ box := by
    have := i.isLt
    dsimp [right, crossingCoords, box]
    omega
  have hinj : Set.InjOn project box := axialProjection_injectiveOn_box _ _ hsize
  have left_inj : Function.Injective (project ∘ left) := by
    intro i i' he
    have he' := hinj (left_box i) (left_box i') he
    have he'' := congrArg (fun p : ℤ × ℤ => p.1+p.2) he'
    apply Fin.ext
    by_cases h : i.val ≤ k <;> by_cases h' : i'.val ≤ k <;>
      simp [left, jumpCoords, h, h'] at he'' <;> omega
  have right_inj : Function.Injective (project ∘ right) := by
    intro i i' he
    have he' := congrArg Prod.fst (hinj (right_box i) (right_box i') he)
    apply Fin.ext
    dsimp [right, crossingCoords] at he'
    omega
  have left_step (i : ℕ) (hi : i+1 < 2*k+1+1) :
      F.Adj (project (left ⟨i, by omega⟩)) (project (left ⟨i+1, hi⟩)) := by
    rcases lt_trichotomy i k with h | rfl | h
    · have he : left ⟨i+1,hi⟩ = left ⟨i,by omega⟩ + axialDirection 0 := by
        dsimp [left]
        rw [jumpCoords, ite_eq_left (by omega), jumpCoords, ite_eq_left (by omega)]
        simp [axialDirection]
        ring
      rw [he]
      exact Or.inl (axialProjection_step hj _ 0)
    · have h₀ : left ⟨i,by omega⟩ = u := by
        simp [left, jumpCoords]
      have h₁ : left ⟨i+1,hi⟩ = (u.1+a,u.2+b) := by
        simp [left, jumpCoords, ite_eq_right (show ¬ i+1 ≤ i by omega)]
      have hne : project u ≠ project (u.1+a,u.2+b) := by
        intro he
        have he' : (project ∘ left) ⟨i,by omega⟩ = (project ∘ left) ⟨i+1,hi⟩ := by
          simpa only [Function.comp_apply,h₀,h₁] using he
        have hval : i = i+1 := congrArg Fin.val (left_inj he')
        omega
      rw [h₀, h₁]
      exact Or.inr ⟨hne, Or.inl ⟨rfl,rfl⟩⟩
    · have he : left ⟨i+1,hi⟩ = left ⟨i,by omega⟩ + axialDirection 0 := by
        dsimp [left]
        rw [jumpCoords, ite_eq_right (by omega), jumpCoords, ite_eq_right (by omega)]
        simp [axialDirection]
        ring
      rw [he]
      exact Or.inl (axialProjection_step hj _ 0)
  have right_step (i : ℕ) (hi : i+1 < 2*k+1) :
      F.Adj (project (right ⟨i,by omega⟩)) (project (right ⟨i+1,hi⟩)) := by
    have he : right ⟨i+1,hi⟩ = right ⟨i,by omega⟩ + axialDirection 5 := by
      apply Prod.ext <;> simp [right, crossingCoords, axialDirection] <;> omega
    rw [he]
    exact Or.inl (axialProjection_step hj _ 5)
  obtain ⟨p, hp, hps⟩ := path_of_coordinates (project ∘ left) left_step left_inj
  obtain ⟨q, hq, hqs⟩ := path_of_coordinates (project ∘ right) right_step right_inj
  have hd : Disjoint {x | x ∈ p.support} {x | x ∈ q.support} := by
    rw [hps,hqs,Set.disjoint_left]
    rintro _ ⟨i,rfl⟩ ⟨i',he⟩
    have he' := hinj (right_box i') (left_box i) he
    have he'' := congrArg (fun p : ℤ × ℤ => p.1+p.2) he'
    by_cases h : i.val ≤ k <;>
      simp [left, right, jumpCoords, crossingCoords, h] at he'' <;> omega
  have p₀ : left 0 = (u.1-k,u.2) := by simp [left, jumpCoords]
  have p₁ : left (Fin.last (2*k+1)) = (u.1+a+k,u.2+b) := by
    have h : ¬ 2*k+1 ≤ k := by omega
    simp [left, jumpCoords, h]
    ring
  have q₀ : right 0 = (u.1+1-k,u.2+k) := by simp [right, crossingCoords]
  have q₁ : right (Fin.last (2*k)) = (u.1+1+k,u.2-k) := by
    apply Prod.ext <;> simp [right, crossingCoords] <;> omega
  have hlift : ∃ (p : F.Walk (project (left 0)) (project (left (Fin.last (2*k+1)))))
      (q : F.Walk (project (right 0)) (project (right (Fin.last (2*k))))),
      p.IsPath ∧ q.IsPath ∧ Disjoint {x | x ∈ p.support} {x | x ∈ q.support} :=
    ⟨p,q,hp,hq,hd⟩
  rwa [p₀,p₁,q₀,q₁] at hlift

end Paper2.Surfaces.KleinSquareMesh
