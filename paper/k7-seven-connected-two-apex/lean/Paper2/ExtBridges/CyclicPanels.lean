module

public import Paper2.ExtBridges.LinearPanels
public import Paper2.ExtBridges.CylinderCounterexample

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private noncomputable def gain (k : ℕ) : ℝ := 2 * Real.pi / k

private noncomputable def polarPoint (k : ℕ) (a y : ℝ) : ℂ :=
  ((2 - y : ℝ) : ℂ) * clockwisePoint (gain k * a)

private noncomputable def cellCoordinate (p : PanelIndex (@railCyclicNext k)) (z : ℂ) : ℝ :=
  p.first.val + 1 - z.re

private theorem gain_pos (hk : 3 ≤ k) : 0 < gain k := by
  have h : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  unfold gain
  positivity

private theorem gain_mul (hk : 3 ≤ k) : gain k * k = 2 * Real.pi := by
  have h : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  exact div_mul_cancel₀ _ h.ne'

private theorem norm_polarPoint {k : ℕ} {a y : ℝ} (hy : y ≤ 1) :
    ‖polarPoint k a y‖ = 2 - y := by
  rw [polarPoint, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
  simp [clockwisePoint, Complex.norm_exp]

private theorem polarPoint_eq (hk : 3 ≤ k) {a b y z : ℝ} (hy : y ≤ 1) (hz : z ≤ 1)
    (he : polarPoint k a y = polarPoint k b z) :
    y = z ∧ ∃ m : ℤ, a = b + m * (k : ℝ) := by
  have hnorm := congrArg norm he
  rw [norm_polarPoint hy, norm_polarPoint hz] at hnorm
  have hyz : y = z := by linarith
  subst z
  refine ⟨rfl, ?_⟩
  have hr : (((2 - y : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast (show (2 - y : ℝ) ≠ 0 by linarith)
  have hθ := mul_left_cancel₀ hr he
  have hθ' : Circle.exp (-(gain k * a)) = Circle.exp (-(gain k * b)) := by
    apply Subtype.ext
    simpa only [Circle.coe_exp, Complex.ofReal_neg, Complex.ofReal_mul, clockwisePoint] using hθ
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.mp hθ'
  refine ⟨-m, mul_left_cancel₀ (gain_pos hk).ne' ?_⟩
  calc
    gain k * a = gain k * b - m * (2 * Real.pi) := by linarith
    _ = gain k * b - m * (gain k * k) := by rw [gain_mul hk]
    _ = gain k * (b + ((-m : ℤ) : ℝ) * k) := by push_cast; ring

private theorem cyclic_last_val {i j : Fin k} (h : railCyclicNext i j) :
    i.val + 1 = j.val ∨ (i.val + 1 = k ∧ j.val = 0) := h

theorem cyclicIrrefl (hk : 3 ≤ k) (i : Fin k) : ¬ railCyclicNext i i := by
  intro h
  rcases cyclic_last_val h with h | ⟨h, h'⟩ <;> omega

private theorem cyclicAsymm (hk : 3 ≤ k) (i j : Fin k) :
    railCyclicNext i j → ¬ railCyclicNext j i := by
  intro h h'
  rcases cyclic_last_val h with h | ⟨h, h₀⟩ <;>
    rcases cyclic_last_val h' with h' | ⟨h', h'₀⟩ <;> omega

private theorem cyclicNeighbour (hk : 3 ≤ k) (i : Fin k) :
    ∃ j, railCyclicNext i j ∨ railCyclicNext j i := by
  by_cases hi : i.val + 1 < k
  · exact ⟨⟨i.val + 1, hi⟩, Or.inl (Or.inl rfl)⟩
  · have hi' := i.isLt
    exact ⟨⟨0, by omega⟩, Or.inl (Or.inr ⟨by omega, rfl⟩)⟩

private theorem cyclic_first_injective (p q : PanelIndex (@railCyclicNext k))
    (h : p.first = q.first) : p = q := by
  have he := congrArg Fin.val h
  have hp := p.last.isLt
  have hq := q.last.isLt
  have ht : p.last.val = q.last.val := by
    have hp' : railCyclicNext p.first p.last := p.property
    have hq' : railCyclicNext q.first q.last := q.property
    rcases cyclic_last_val hp' with hp₁ | ⟨hp₁, hp₀⟩ <;>
      rcases cyclic_last_val hq' with hq₁ | ⟨hq₁, hq₀⟩ <;> omega
  exact Subtype.ext (Prod.ext h (Fin.ext ht))

private theorem cellCoordinate_bounds (p : PanelIndex (@railCyclicNext k)) {z : ℂ}
    (hz : z ∈ unitSq) :
    (p.first.val : ℝ) ≤ cellCoordinate p z ∧ cellCoordinate p z ≤ (p.first.val : ℝ) + 1 := by
  have hm : z.re ∈ Icc (0 : ℝ) 1 := hz.1
  dsimp [cellCoordinate]
  constructor <;> linarith [hm.1, hm.2]

private theorem cellCoordinate_bounded (p : PanelIndex (@railCyclicNext k)) {z : ℂ}
    (hz : z ∈ unitSq) :
    0 ≤ cellCoordinate p z ∧ cellCoordinate p z ≤ k := by
  have hfirst : (p.first.val : ℝ) + 1 ≤ k :=
    by exact_mod_cast (show p.first.val + 1 ≤ k from p.first.isLt)
  exact ⟨(Nat.cast_nonneg _).trans (cellCoordinate_bounds p hz).1,
    (cellCoordinate_bounds p hz).2.trans hfirst⟩

private noncomputable def cyclicPlacement (hk : 3 ≤ k) : PanelPlacement (@railCyclicNext k) where
  cell := fun p z => polarPoint k (cellCoordinate p z) z.im
  rail := fun i y => polarPoint k i.val y
  continuousOn_cell := by
    intro p
    apply Continuous.continuousOn
    unfold polarPoint cellCoordinate clockwisePoint
    fun_prop
  injOn_cell := by
    intro p z hz w hw he
    obtain ⟨him, m, hm⟩ := polarPoint_eq hk hz.2.2 hw.2.2 he
    obtain ⟨h₀, h₁⟩ := cellCoordinate_bounds p hz
    obtain ⟨h₀', h₁'⟩ := cellCoordinate_bounds p hw
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hm₀ : m = 0 := by
      by_contra hn
      rcases lt_or_gt_of_ne hn with h | h
      · have hm' : (m : ℝ) ≤ -1 := by exact_mod_cast (show m ≤ -1 by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show (0 : ℝ) ≤ k by positivity)]
      · have hm' : (1 : ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m by omega)
        nlinarith [mul_nonneg (sub_nonneg.mpr hm') (show (0 : ℝ) ≤ k by positivity)]
    subst m
    simp only [Int.cast_zero, zero_mul, add_zero, cellCoordinate] at hm
    exact Complex.ext (by linarith) him
  first_side := by
    intro p y
    rw [show cellCoordinate p ⟨1, y⟩ = p.first.val by simp [cellCoordinate]]
  last_side := by
    intro p y
    rcases cyclic_last_val p.property with h | ⟨h, h'⟩
    · have he : cellCoordinate p ⟨0, y⟩ = p.last.val := by
        change (p.first.val : ℝ) + 1 - 0 = p.last.val
        rw [sub_zero]
        exact_mod_cast h
      rw [he]
    · have he : cellCoordinate p ⟨0, y⟩ = k := by
        change (p.first.val : ℝ) + 1 - 0 = k
        rw [sub_zero]
        exact_mod_cast h
      rw [he, h']
      simp only [polarPoint, gain_mul hk, Nat.cast_zero, mul_zero]
      have hturn := clockwisePoint_turn 0
      rw [zero_add] at hturn
      rw [hturn]
  overlap := by
    intro p q hpq z hz w hw he
    obtain ⟨_, m, hm⟩ := polarPoint_eq hk hz.2.2 hw.2.2 he
    obtain ⟨hp₀, hp₁⟩ := cellCoordinate_bounded p hz
    obtain ⟨hq₀, hq₁⟩ := cellCoordinate_bounded q hw
    have hk' : (3 : ℝ) ≤ k := by exact_mod_cast hk
    have hk₀ : (0 : ℝ) ≤ k := by positivity
    have hm₁ : m ≤ 1 := by
      by_contra! hn
      have hn' : (2 : ℝ) ≤ m := by exact_mod_cast (show 2 ≤ m by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') hk₀]
    have hm₂ : -1 ≤ m := by
      by_contra! hn
      have hn' : (m : ℝ) ≤ -2 := by exact_mod_cast (show m ≤ -2 by omega)
      nlinarith [mul_nonneg (sub_nonneg.mpr hn') hk₀]
    have hp := cellCoordinate_bounds p hz
    have hq := cellCoordinate_bounds q hw
    have hp' : (p.first.val : ℝ) + 1 ≤ k :=
      by exact_mod_cast (show p.first.val + 1 ≤ k from p.first.isLt)
    have hq' : (q.first.val : ℝ) + 1 ≤ k :=
      by exact_mod_cast (show q.first.val + 1 ≤ k from q.first.isLt)
    have last {p : PanelIndex (@railCyclicNext k)} (h : p.first.val + 1 = k) : p.last.val = 0 := by
      have hl := p.last.isLt
      have hh' : railCyclicNext p.first p.last := p.property
      rcases cyclic_last_val hh' with hh | ⟨_, hh⟩ <;> omega
    have next {p : PanelIndex (@railCyclicNext k)} (h : p.first.val + 1 < k) :
        p.last.val = p.first.val + 1 := by
      have hh' : railCyclicNext p.first p.last := p.property
      rcases cyclic_last_val hh' with hh | ⟨hh, _⟩ <;> omega
    rcases (show m = -1 ∨ m = 0 ∨ m = 1 by omega) with rfl | rfl | rfl
    · simp only [Int.cast_neg, Int.cast_one, neg_one_mul] at hm
      have hp₀' : p.first.val = 0 := by
        exact_mod_cast (show (p.first.val : ℝ) = 0 by linarith [hp.1, Nat.cast_nonneg (α := ℝ) p.first.val])
      have hqend : q.first.val + 1 = k := by
        exact_mod_cast (show (q.first.val : ℝ) + 1 = k by linarith [hq.2])
      have ha : cellCoordinate p z = 0 := by linarith
      have hpz : (p.first.val : ℝ) = 0 := by exact_mod_cast hp₀'
      dsimp [cellCoordinate] at ha
      have hz₀ : z.re = 1 := by linarith
      exact ⟨p.first, Or.inr (Fin.ext (hp₀'.trans (last hqend).symm)), Or.inl ⟨rfl, hz₀⟩⟩
    · simp only [Int.cast_zero, zero_mul, add_zero] at hm
      have hne : p.first.val ≠ q.first.val := fun h => hpq (cyclic_first_injective p q (Fin.ext h))
      rcases lt_or_gt_of_ne hne with h | h
      · have h' : (p.first.val : ℝ) + 1 ≤ q.first.val := by exact_mod_cast h
        have hre : z.re = 0 := by dsimp [cellCoordinate] at hm; linarith [hz.1.1, hw.1.2]
        have h'' : p.first.val + 1 = q.first.val := by
          exact_mod_cast (show (p.first.val : ℝ) + 1 = q.first.val by linarith [hp.2, hq.1])
        have hn := next (p := p) (h'' ▸ q.first.isLt)
        exact ⟨p.last, Or.inl (Fin.ext (hn.trans h'')), Or.inr ⟨rfl, hre⟩⟩
      · have h' : (q.first.val : ℝ) + 1 ≤ p.first.val := by exact_mod_cast h
        have hre : z.re = 1 := by dsimp [cellCoordinate] at hm; linarith [hz.1.2, hw.1.1]
        have h'' : q.first.val + 1 = p.first.val := by
          exact_mod_cast (show (q.first.val : ℝ) + 1 = p.first.val by linarith [hq.2, hp.1])
        have hn := next (p := q) (h'' ▸ p.first.isLt)
        exact ⟨p.first, Or.inr (Fin.ext (h''.symm.trans hn.symm)), Or.inl ⟨rfl, hre⟩⟩
    · simp only [Int.cast_one, one_mul] at hm
      have hq₀' : q.first.val = 0 := by
        exact_mod_cast (show (q.first.val : ℝ) = 0 by linarith [hq.1, Nat.cast_nonneg (α := ℝ) q.first.val])
      have hpend : p.first.val + 1 = k := by
        exact_mod_cast (show (p.first.val : ℝ) + 1 = k by linarith [hp.2])
      have ha : cellCoordinate p z = k := by linarith
      have hpz : (p.first.val : ℝ) + 1 = k := by exact_mod_cast hpend
      dsimp [cellCoordinate] at ha
      have hz₀ : z.re = 0 := by linarith
      exact ⟨p.last, Or.inl (Fin.ext ((last hpend).trans hq₀'.symm)), Or.inr ⟨rfl, hz₀⟩⟩

/-- Cross-free panels along a cyclic order assemble to the required
annular drawing. -/
theorem cylinderDrawing_of_crossFree_panels [Finite V] (R : SectionRailBoundary G k)
    (hk : 3 ≤ k) (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (noTriple : k = 3 → R.NoTripleBridge) (noJump : ¬ R.HasJump railCyclicNext)
    (crossFree : ∀ p : PanelIndex (@railCyclicNext k),
      ¬ (railPanelSociety R (p.ne_of_irrefl (cyclicIrrefl hk))).HasCross) :
    Nonempty R.CylinderDrawing := by
  obtain ⟨E, hE, hp, _⟩ := draw_placed_panels railCyclicNext R stable hconn (cyclicPlacement hk)
    (cyclicIrrefl hk) (cyclicAsymm hk) (cyclicNeighbour hk) noJump
    (offRail_cyclic_pair R hk hconn stable noJump noTriple) crossFree
  have hθ : StrictMono (fun i : Fin k => gain k * (i.val : ℝ)) := by
    intro i j h
    exact mul_lt_mul_of_pos_left (by exact_mod_cast (show i.val < j.val from h)) (gain_pos hk)
  have hturn (i j : Fin k) : gain k * (i.val : ℝ) < gain k * (j.val : ℝ) + 2 * Real.pi := by
    have hi : (i.val : ℝ) < k := by exact_mod_cast i.isLt
    have h₁ := mul_lt_mul_of_pos_left hi (gain_pos hk)
    have h₂ := mul_nonneg (gain_pos hk).le (Nat.cast_nonneg (α := ℝ) j.val)
    linarith [gain_mul hk]
  refine ⟨⟨E, ?_, ⟨_, hθ, hturn, ?_⟩, ⟨_, hθ, hturn, ?_⟩⟩⟩
  · intro z hz
    obtain ⟨p, w, hw, rfl⟩ := mem_iUnion.mp (hE hz)
    change 1 ≤ ‖polarPoint k (cellCoordinate p w) w.im‖ ∧
      ‖polarPoint k (cellCoordinate p w) w.im‖ ≤ 2
    rw [norm_polarPoint hw.2.2]
    exact ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩
  · intro i
    have h := hp i 0 (Nat.zero_le _)
    simp only [Walk.getVert_zero, railHeight, Nat.cast_zero, zero_div, sub_zero] at h
    rw [Function.comp_apply, h]
    norm_num [cyclicPlacement, polarPoint, clockwisePoint]
  · intro i
    have hd : ((R.walk i).length : ℝ) ≠ 0 := by
      have hn : (R.walk i).length ≠ 0 := by
        intro he
        have he' : (R.walk i).getVert ((R.walk i).length) = (R.walk i).getVert 0 := by rw [he]
        exact R.advances i (by simpa using he'.symm)
      exact_mod_cast hn
    have h := hp i (R.walk i).length le_rfl
    simp only [Walk.getVert_length, railHeight, div_self hd, sub_self] at h
    rw [Function.comp_apply, h]
    norm_num [cyclicPlacement, polarPoint, clockwisePoint]

/-- The cyclic cylinder alternative at arbitrary width when the rails
span the section. -/
theorem kntwbdtw_2_4_cyclic_of_spanning_rails [Finite V] (R : SectionRailBoundary G k)
    (hk : 3 ≤ k) (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (spanning : R.vertices ⊆ R.rails) :
    Nonempty R.CylinderDrawing ∨ R.HasJump railCyclicNext ∨ R.HasTwist railCyclicNext ∨
      R.HasTunnel railCyclicNext := by
  by_cases hj : R.HasJump railCyclicNext
  · exact Or.inr (Or.inl hj)
  by_cases ht : R.HasTwist railCyclicNext
  · exact Or.inr (Or.inr (Or.inl ht))
  have noTriple : k = 3 → R.NoTripleBridge := by
    intro _ C
    obtain ⟨y, _⟩ := C.nonempty_supp
    exact (y.property.2 (spanning y.property.1)).elim
  refine Or.inl (cylinderDrawing_of_crossFree_panels R hk stable hconn noTriple hj fun p => ?_)
  exact railPanel_no_cross_of_spanning_rails R stable spanning _ p.property ht

/-- The cylinder drawing and obstruction alternatives with cyclic
consecutiveness, including the pair across the closing seam. -/
theorem kntwbdtw_2_4_cyclic : KNTWbdtw_2_4_cyclic := by
  intro V _ G k R hk stable hconn noTriple
  by_cases hj : R.HasJump railCyclicNext
  · exact Or.inr (Or.inl hj)
  by_cases ht : R.HasTwist railCyclicNext
  · exact Or.inr (Or.inr (Or.inl ht))
  by_cases hn : R.HasTunnel railCyclicNext
  · exact Or.inr (Or.inr (Or.inr hn))
  refine Or.inl (cylinderDrawing_of_crossFree_panels R hk stable hconn noTriple hj fun p => ?_)
  refine railPanel_no_cross_of_no_obstructions R _ p.property ?_ ?_ stable hconn ht hj hn
  · intro a b l hab hbl h₁ h₂
    have he : b.val ≠ l.val := fun h => hbl (Fin.ext h)
    have h₀ := a.isLt
    have h₁' := b.isLt
    have h₂' := l.isLt
    unfold railCyclicNext railLinearNext at *
    omega
  · intro C a b hab ha hb l hl
    apply attachments_of_panel_assignment R C _ hab ha hb hl
    obtain ⟨i, j, _, _, _, h⟩ := offRail_cyclic_pair R hk hconn stable hj noTriple C
    exact ⟨i, j, h⟩

end Paper2.ExtBridges
