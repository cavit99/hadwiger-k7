module

public import Paper2.CylinderAngle

@[expose] public section

namespace Paper2.ClockwiseCircleOrder

open Complex

variable {m : ℕ} {r : ℝ} {p : Fin m → ℂ}

theorem reverse_conj_angles (θ : Fin m → ℝ)
    (inc : StrictMono θ) (span : ∀ i j, θ i < θ j + 2 * Real.pi)
    (angles : ∀ i, p i = (r : ℂ) * Complex.exp (-(θ i : ℂ) * Complex.I)) :
    StrictMono (fun i : Fin m => -θ i.rev) ∧
      (∀ i j : Fin m, -θ i.rev < -θ j.rev + 2 * Real.pi) ∧
      ∀ i : Fin m, star (p i.rev) = (r : ℂ) * Complex.exp (-(↑(-θ i.rev) : ℂ) * Complex.I) := by
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    exact neg_lt_neg (inc (Fin.rev_lt_rev.mpr hij))
  · intro i j
    have h := span j.rev i.rev
    linarith
  · intro i
    rw [angles]
    change (starRingEnd ℂ) ((r : ℂ) * Complex.exp (-(θ i.rev : ℂ) * Complex.I)) = _
    rw [map_mul, ← Complex.exp_conj]
    simp

/-- Reverse the indexing and reflect the circle. -/
theorem reverse_conj (h : ClockwiseCircleOrder r p) :
    ClockwiseCircleOrder r (fun i => star (p i.rev)) := by
  obtain ⟨θ, inc, span, angles⟩ := h
  exact ⟨fun i => -θ i.rev, reverse_conj_angles θ inc span angles⟩

noncomputable def rotatedAngle (θ : Fin m → ℝ) (k i : Fin m) : ℝ :=
  θ (i + k) + if m ≤ i.val + k.val then 2 * Real.pi else 0

theorem rotate_angles (θ : Fin m → ℝ) (k : Fin m)
    (inc : StrictMono θ) (span : ∀ i j, θ i < θ j + 2 * Real.pi)
    (angles : ∀ i, p i = (r : ℂ) * Complex.exp (-(θ i : ℂ) * Complex.I)) :
    StrictMono (rotatedAngle θ k) ∧
      (∀ i j, rotatedAngle θ k i < rotatedAngle θ k j + 2 * Real.pi) ∧
      ∀ i, p (i + k) = (r : ℂ) * Complex.exp (-(rotatedAngle θ k i : ℂ) * Complex.I) := by
  let ψ := rotatedAngle θ k
  have val_unwrapped (i : Fin m) (hi : ¬ m ≤ i.val + k.val) :
      (i + k).val = i.val + k.val := Fin.val_add_eq_of_add_lt (lt_of_not_ge hi)
  have val_wrapped (i : Fin m) (hi : m ≤ i.val + k.val) :
      (i + k).val = i.val + k.val - m := by
    have hi' := i.isLt
    have hk' := k.isLt
    change (i.val + k.val) % m = i.val + k.val - m
    rw [Nat.mod_eq_sub_mod hi, Nat.mod_eq_of_lt (by omega)]
  have mixed (i j : Fin m) (hi : m ≤ i.val + k.val) (hj : ¬ m ≤ j.val + k.val) :
      i + k < j + k := by
    change (i + k).val < (j + k).val
    rw [val_wrapped i hi, val_unwrapped j hj]
    have := i.isLt
    omega
  refine ⟨?_, ?_, ?_⟩
  · intro i j hij
    have hij' : i.val < j.val := hij
    by_cases hi : m ≤ i.val + k.val <;> by_cases hj : m ≤ j.val + k.val
    · have h' : i + k < j + k := by
        change (i + k).val < (j + k).val
        rw [val_wrapped i hi, val_wrapped j hj]
        omega
      simpa [rotatedAngle, hi, hj] using inc h'
    · omega
    · simpa [rotatedAngle, hi, hj] using span (i + k) (j + k)
    · have h' : i + k < j + k := by
        change (i + k).val < (j + k).val
        rw [val_unwrapped i hi, val_unwrapped j hj]
        omega
      simpa [rotatedAngle, hi, hj] using inc h'
  · intro i j
    have h := span (i + k) (j + k)
    have hturn : 0 < 2 * Real.pi := by positivity
    by_cases hi : m ≤ i.val + k.val <;> by_cases hj : m ≤ j.val + k.val
    · simp only [rotatedAngle, ite_eq_left hi, ite_eq_left hj]
      linarith
    · simpa [rotatedAngle, hi, hj] using inc (mixed i j hi hj)
    · simpa [rotatedAngle, hi, hj] using (h.trans (lt_add_of_pos_right _ hturn))
    · simpa [rotatedAngle, hi, hj] using h
  · intro i
    change p (i + k) = (r : ℂ) * Complex.exp (-(↑(ψ i) : ℂ) * Complex.I)
    rw [angles]
    by_cases hi : m ≤ i.val + k.val
    · have shift : -(↑(ψ i) : ℂ) * Complex.I =
          -(↑(θ (i + k)) : ℂ) * Complex.I - 2 * (Real.pi : ℂ) * Complex.I := by
        simp only [ψ, rotatedAngle, ite_eq_left hi, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat]
        ring
      rw [shift, Complex.exp_periodic.sub_eq]
    · simp [ψ, rotatedAngle, hi]

/-- Rotate the starting index without changing the cyclic order. -/
theorem rotate (h : ClockwiseCircleOrder r p) (k : Fin m) :
    ClockwiseCircleOrder r (fun i => p (i + k)) := by
  obtain ⟨θ, inc, span, angles⟩ := h
  exact ⟨rotatedAngle θ k, rotate_angles θ k inc span angles⟩

end Paper2.ClockwiseCircleOrder

namespace Paper2.SectionRailBoundary

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {t : ℕ} (R : SectionRailBoundary G t)

def exteriorBoundary (i : Fin (t + t)) : V :=
  (finSumFinEquiv.symm i).elim (R.left ∘ Fin.rev) R.right

/-- After reflecting the strip, its points are clockwise in the
complementary order, proceeding backwards along the left portal and
forwards along the right portal. -/
theorem exteriorBoundary_clockwise_angles (ht : 0 < t) (D : R.DiscDrawing)
    (θ : Fin (t + t) → ℝ) (inc : StrictMono θ)
    (span : ∀ i j, θ i < θ j + 2 * Real.pi)
    (angles : ∀ i, D.embedding.pt (R.discBoundary i) =
      (1 : ℂ) * Complex.exp (-(θ i : ℂ) * Complex.I)) :
    let k : Fin (t + t) := ⟨t, by omega⟩
    let ψ := ClockwiseCircleOrder.rotatedAngle (fun i => -θ i.rev) k
    StrictMono ψ ∧ (∀ i j, ψ i < ψ j + 2 * Real.pi) ∧
      (∀ i, star (D.embedding.pt (R.exteriorBoundary i)) =
        (1 : ℂ) * Complex.exp (-(ψ i : ℂ) * Complex.I)) := by
  let k : Fin (t + t) := ⟨t, by omega⟩
  have equ (i : Fin (t + t)) : R.discBoundary (i + k).rev = R.exteriorBoundary i := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    rcases s with s | s
    · rw [finSumFinEquiv_apply_left]
      have hs := s.isLt
      have hv : ((Fin.castAdd t s + k).rev : Fin (t + t)) = Fin.castAdd t s.rev := by
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_add, Fin.val_castAdd]
        change t + t - ((s.val + t) % (t + t) + 1) = t - (s.val + 1)
        rw [Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hv, discBoundary, exteriorBoundary, finSumFinEquiv_symm_apply_castAdd,
        finSumFinEquiv_symm_apply_castAdd]
      rfl
    · rw [finSumFinEquiv_apply_right]
      have hs := s.isLt
      have hv : ((Fin.natAdd t s + k).rev : Fin (t + t)) = Fin.natAdd t s.rev := by
        apply Fin.ext
        simp only [Fin.val_rev, Fin.val_add, Fin.val_natAdd]
        change t + t - ((t + s.val + t) % (t + t) + 1) = t + (t - (s.val + 1))
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
      rw [hv, discBoundary, exteriorBoundary, finSumFinEquiv_symm_apply_natAdd,
        finSumFinEquiv_symm_apply_natAdd]
      simp
  obtain ⟨inc', span', angles'⟩ := ClockwiseCircleOrder.reverse_conj_angles θ inc span angles
  obtain ⟨inc'', span'', angles''⟩ := ClockwiseCircleOrder.rotate_angles _ k inc' span' angles'
  have he : (fun i => star ((D.embedding.pt ∘ R.discBoundary) (i + k).rev)) =
      (fun i => star (D.embedding.pt (R.exteriorBoundary i))) :=
    funext (fun i => congrArg (fun v => star (D.embedding.pt v)) (equ i))
  exact ⟨inc'', span'', fun i => (congrFun he i).symm.trans (angles'' i)⟩

theorem exteriorBoundary_clockwise (ht : 0 < t) (D : R.DiscDrawing) :
    ClockwiseCircleOrder 1 (fun i => star (D.embedding.pt (R.exteriorBoundary i))) := by
  obtain ⟨θ, inc, span, angles⟩ := D.boundary_order
  exact ⟨_, R.exteriorBoundary_clockwise_angles ht D θ inc span angles⟩

end Paper2.SectionRailBoundary
