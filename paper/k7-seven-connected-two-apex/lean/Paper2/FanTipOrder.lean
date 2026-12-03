module

public import Paper2.StripFanDrawing
public import Paper2.CircleOrderTransforms
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.Topology.Homotopy.Lifting

@[expose] public section

namespace Paper2.PathFan

open Set Complex Topology

variable {k : ℕ} {markers : Fin k → ℂ}

private theorem traverses_angle {f : unitInterval → ℝ} (hc : Continuous f) {v : ℝ}
    (h : f 0 < v ∧ v < f 1 ∨ f 1 < v ∧ v < f 0) :
    ∃ u ∈ Ioo (0 : unitInterval) 1, f u = v := by
  have conn := (isConnected_range hc).isPreconnected.ordConnected
  have hr : v ∈ range f := h.elim
    (fun h => conn.out (mem_range_self 0) (mem_range_self 1) ⟨h.1.le, h.2.le⟩)
    (fun h => conn.out (mem_range_self 1) (mem_range_self 0) ⟨h.1.le, h.2.le⟩)
  obtain ⟨u, hu⟩ := hr
  have h₀ : u ≠ 0 := fun e => h.elim
    (fun h => h.1.ne (e ▸ hu)) (fun h => h.2.ne (e ▸ hu).symm)
  have h₁ : u ≠ 1 := fun e => h.elim
    (fun h => h.2.ne (e ▸ hu).symm) (fun h => h.1.ne (e ▸ hu))
  exact ⟨u, ⟨lt_of_le_of_ne (show (0 : unitInterval) ≤ u from unitInterval.nonneg u) h₀.symm,
    lt_of_le_of_ne (show u ≤ (1 : unitInterval) from unitInterval.le_one u) h₁⟩, hu⟩

/-- A side arc between consecutive portal angles goes through their
common gap. A third portal in the complementary gap prevents a
continuous lift of the arc from winding the other way around. -/
theorem SideArc.interior_angle (A : SideArc markers) {lo hi other : ℝ}
    (hlo : lo < hi) (hhi : hi < other) (hwrap : other < lo + 2 * Real.pi)
    (left : A.point 0 = (Circle.exp (-lo)).val)
    (right : A.point 1 = (Circle.exp (-hi)).val)
    (p₀ : A.point 0 ∈ range markers) (p₁ : A.point 1 ∈ range markers)
    (pOther : (Circle.exp (-other)).val ∈ range markers)
    (u : unitInterval) (hu : u ∈ Ioo (0 : unitInterval) 1) :
    ∃ angle ∈ Ioo lo hi, A.point u = (Circle.exp (-angle)).val := by
  let γ : C(unitInterval, Circle) := ⟨fun s => ⟨A.point s,
    mem_sphere_zero_iff_norm.2 (A.norm_eq s)⟩,
    A.continuous.subtype_mk _⟩
  let hleft : γ 0 = Circle.exp (-lo) := Subtype.ext left
  let L := Circle.isCoveringMap_exp.liftPath γ (-lo) hleft
  have lift0 : L 0 = -lo := Circle.isCoveringMap_exp.liftPath_zero γ (-lo) hleft
  have lift (s : unitInterval) : Circle.exp (L s) = γ s :=
    congrFun (Circle.isCoveringMap_exp.liftPath_lifts γ (-lo) hleft) s
  have avoids (s : unitInterval) (hs : s ∈ Ioo (0 : unitInterval) 1) (v : ℝ)
      (h : (Circle.exp v).val ∈ range markers) : L s ≠ v := by
    intro e
    have he : (Circle.exp v).val = A.point s := congrArg Subtype.val (e ▸ lift s)
    exact A.interior_off_portals s hs.1 hs.2 (he ▸ h)
  have h1 : Circle.exp (L 1) = Circle.exp (-hi) := (lift 1).trans (Subtype.ext right)
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp h1
  have turn : 0 < 2 * Real.pi := by positivity
  have lift1 : L 1 = -hi := by
    rcases lt_trichotomy m 0 with hm₀ | hm₀ | hm₀
    · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
      have hw : L 1 < -other := by
        have h := mul_le_mul_of_nonneg_right hm' turn.le
        rw [hm]
        linarith
      obtain ⟨v, hv, he⟩ := traverses_angle L.continuous (Or.inr ⟨hw, by rw [lift0]; linarith⟩)
      exact (avoids v hv (-other) pOther he).elim
    · rw [hm, hm₀]
      simp
    · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
      have hw : -other + 2 * Real.pi < L 1 := by
        have h := mul_le_mul_of_nonneg_right hm' turn.le
        rw [hm]
        linarith
      obtain ⟨v, hv, he⟩ := traverses_angle L.continuous (Or.inl ⟨by rw [lift0]; linarith, hw⟩)
      have hp : (Circle.exp (-other + 2 * Real.pi)).val ∈ range markers := by
        rw [Circle.exp_add_two_pi]
        exact pOther
      exact (avoids v hv _ hp he).elim
  have pLo : (Circle.exp (-lo)).val ∈ range markers := left ▸ p₀
  have pHi : (Circle.exp (-hi)).val ∈ range markers := right ▸ p₁
  have after_lo : L u < -lo := by
    by_contra! h
    have conn := (isPreconnected_Icc.image L L.continuous.continuousOn :
      IsPreconnected (L '' Icc u (1 : unitInterval))).ordConnected
    have hl := conn.out
      (mem_image_of_mem L (show 1 ∈ Icc u (1 : unitInterval) from ⟨hu.2.le, le_rfl⟩))
      (mem_image_of_mem L (show u ∈ Icc u (1 : unitInterval) from ⟨le_rfl, hu.2.le⟩))
      (show -lo ∈ Icc (L 1) (L u) from ⟨by rw [lift1]; linarith, h⟩)
    obtain ⟨v, hv, he⟩ := hl
    have hv₀ : 0 < v := hu.1.trans_le hv.1
    have hv₁ : v < 1 := hv.2.lt_of_ne (fun heq => by rw [heq, lift1] at he; linarith)
    exact avoids v ⟨hv₀, hv₁⟩ _ pLo he
  have before_hi : -hi < L u := by
    by_contra! h
    have conn := (isPreconnected_Icc.image L L.continuous.continuousOn :
      IsPreconnected (L '' Icc (0 : unitInterval) u)).ordConnected
    have hl := conn.out
      (mem_image_of_mem L (show u ∈ Icc (0 : unitInterval) u from ⟨hu.1.le, le_rfl⟩))
      (mem_image_of_mem L (show 0 ∈ Icc (0 : unitInterval) u from ⟨le_rfl, hu.1.le⟩))
      (show -hi ∈ Icc (L u) (L 0) from ⟨h, by rw [lift0]; linarith⟩)
    obtain ⟨v, hv, he⟩ := hl
    have hv₀ : 0 < v := hv.1.lt_of_ne (fun heq => by rw [← heq, lift0] at he; linarith)
    have hv₁ : v < 1 := hv.2.trans_lt hu.2
    exact avoids v ⟨hv₀, hv₁⟩ _ pHi he
  refine ⟨-L u, ⟨by linarith, by linarith⟩, ?_⟩
  rw [neg_neg]
  exact (congrArg Subtype.val (lift u)).symm

end Paper2.PathFan

namespace Paper2.SectionRailBoundary

open Set SimpleGraph Complex

variable {V : Type} {G : SimpleGraph V} {t : ℕ} (R : SectionRailBoundary G t)

/-- The far-side fan tip belongs after both portal blocks in the
clockwise boundary of the reflected strip. -/
theorem far_fan_tip_clockwise (ht : 2 ≤ t) (E : R.DiscDrawing)
    (A : PathFan.SideArc (E.embedding.pt ∘ R.discBoundary))
    (left : A.point 0 = E.embedding.pt (R.left (sideRail ht 1)))
    (right : A.point 1 = E.embedding.pt (R.right (sideRail ht 1))) :
    ClockwiseCircleOrder 1
      (Fin.lastCases (star (A.point PathFan.middle))
        (fun i => star (E.embedding.pt (R.exteriorBoundary i)))) := by
  obtain ⟨θ, inc, span, angles⟩ := E.boundary_order
  let far := sideRail ht 1
  have vfar : far.val = t - 1 := by simp [far, sideRail]
  let lo := far.castAdd t
  let hi := far.rev.natAdd t
  let other : Fin (t + t) := ⟨t + 1, by omega⟩
  have lo_val : lo.val = t - 1 := vfar
  have hi_val : hi.val = t := by
    change t + far.rev.val = t
    rw [Fin.val_rev, vfar]
    omega
  have hlo : lo < hi := by change lo.val < hi.val; rw [lo_val, hi_val]; omega
  have hhi : hi < other := by change hi.val < t + 1; rw [hi_val]; omega
  have plo : E.embedding.pt (R.discBoundary lo) = A.point 0 := by
    rw [left, show lo = far.castAdd t from rfl, discBoundary, finSumFinEquiv_symm_apply_castAdd]
    rfl
  have phi : E.embedding.pt (R.discBoundary hi) = A.point 1 := by
    rw [right, show hi = far.rev.natAdd t from rfl, discBoundary, finSumFinEquiv_symm_apply_natAdd]
    simp [far]
  have angle (i : Fin (t + t)) :
      E.embedding.pt (R.discBoundary i) = (Circle.exp (-θ i)).val := by
    simpa [Circle.coe_exp, Complex.exp_neg] using angles i
  have leftAngle : A.point 0 = (Circle.exp (-θ lo)).val := by
    exact plo.symm.trans (angle lo)
  have rightAngle : A.point 1 = (Circle.exp (-θ hi)).val := by
    exact phi.symm.trans (angle hi)
  have otherAngle : (Circle.exp (-θ other)).val ∈ range (E.embedding.pt ∘ R.discBoundary) :=
    ⟨other, angle other⟩
  have mid : PathFan.middle ∈ Ioo (0 : unitInterval) 1 := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  obtain ⟨α, hα, tip⟩ := A.interior_angle (inc hlo) (inc hhi) (span other lo)
    leftAngle rightAngle ⟨lo, plo⟩ ⟨hi, phi⟩ otherAngle PathFan.middle mid
  let k : Fin (t + t) := ⟨t, by omega⟩
  let ψ := ClockwiseCircleOrder.rotatedAngle (fun i => -θ i.rev) k
  obtain ⟨ψinc, ψspan, ψangle⟩ := R.exteriorBoundary_clockwise_angles (by omega) E θ inc span angles
  let zero : Fin (t + t) := ⟨0, by omega⟩
  have ψ₀ : ψ zero = -θ lo := by
    unfold ψ ClockwiseCircleOrder.rotatedAngle
    have hno : ¬ t + t ≤ zero.val + k.val := by change ¬ t + t ≤ 0 + t; omega
    rw [ite_eq_right hno, add_zero]
    have e : (zero + k).rev = lo := by
      apply Fin.ext
      rw [Fin.val_rev, lo_val, Fin.val_add_eq_of_add_lt (by change 0 + t < t + t; omega)]
      change t + t - (0 + t + 1) = t - 1
      omega
    change -θ (zero + k).rev = -θ lo
    rw [e]
  let last : Fin (t + t) := ⟨t + t - 1, by omega⟩
  have ψlast : ψ last = -θ hi + 2 * Real.pi := by
    unfold ψ ClockwiseCircleOrder.rotatedAngle
    have hyes : t + t ≤ last.val + k.val := by change t + t ≤ (t + t - 1) + t; omega
    rw [ite_eq_left hyes]
    have e : (last + k).rev = hi := by
      apply Fin.ext
      rw [Fin.val_rev, Fin.val_add, hi_val]
      change t + t - (((t + t - 1) + t) % (t + t) + 1) = t
      rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
    change -θ (last + k).rev + _ = -θ hi + _
    rw [e]
  let α' := -α + 2 * Real.pi
  have h₁ : ψ last < α' := by rw [ψlast]; change -θ hi + _ < -α + _; linarith [hα.2]
  have h₂ : α' < ψ zero + 2 * Real.pi := by rw [ψ₀]; change -α + _ < -θ lo + _; linarith [hα.1]
  have lelast (i : Fin (t + t)) : i ≤ last := by
    change i.val ≤ t + t - 1
    have := i.isLt
    omega
  let η : Fin (t + t + 1) → ℝ := Fin.lastCases α' ψ
  refine ⟨η, ?_, ?_, ?_⟩
  · intro i j hij
    cases i using Fin.lastCases with
    | last => exact (not_lt_of_ge (Fin.le_last j) hij).elim
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [η, Fin.lastCases_castSucc, Fin.lastCases_last] using
          (ψinc.monotone (lelast i)).trans_lt h₁
      | cast j =>
        simpa only [η, Fin.lastCases_castSucc] using
          (ψinc (Fin.castSucc_lt_castSucc_iff.mp hij))
  · intro i j
    have turn : 0 < 2 * Real.pi := by positivity
    cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => simp only [η, Fin.lastCases_last]; exact lt_add_of_pos_right _ turn
      | cast j =>
        have hz : zero ≤ j := Nat.zero_le _
        have hψ : ψ zero ≤ ψ j := ψinc.monotone hz
        have h : α' < ψ j + 2 * Real.pi := by linarith
        simpa only [η, Fin.lastCases_last, Fin.lastCases_castSucc] using
          h
    | cast i =>
      cases j using Fin.lastCases with
      | last => simpa only [η, Fin.lastCases_castSucc, Fin.lastCases_last] using
          ((ψinc.monotone (lelast i)).trans_lt h₁).trans (lt_add_of_pos_right _ turn)
      | cast j => simpa only [η, Fin.lastCases_castSucc] using ψspan i j
  · intro i
    cases i using Fin.lastCases with
    | cast i => simpa only [η, Fin.lastCases_castSucc, Complex.ofReal_one] using ψangle i
    | last =>
      simp only [η, Fin.lastCases_last]
      change star (A.point PathFan.middle) = (1 : ℂ) * exp (-(α' : ℂ) * I)
      rw [tip, one_mul]
      change (starRingEnd ℂ) (exp ((-α : ℝ) * I)) = exp (-(α' : ℂ) * I)
      rw [← exp_conj]
      have e : -(α' : ℂ) * I = (α : ℂ) * I - 2 * (Real.pi : ℂ) * I := by
        unfold α'
        push_cast
        ring
      rw [e, Complex.exp_periodic.sub_eq]
      simp

end Paper2.SectionRailBoundary
