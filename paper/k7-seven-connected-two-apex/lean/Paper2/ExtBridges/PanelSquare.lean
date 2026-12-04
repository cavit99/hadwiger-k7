module

public import Paper2.ExtBridges.PanelArcs
public import GraphMinor.Surface.FanSquare
import GraphMinor.Surface.Polygon

public section

namespace Paper2.ExtBridges

open GraphMinor.Surface Set Metric Complex

private noncomputable def squareLoop (t : ℝ) : ℂ :=
  ⟨min 1 (max 0 (|t - 5 / 2| - 1 / 2)), min 1 (max 0 (|t - 3 / 2| - 1 / 2))⟩

private theorem squareLoop_right {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) :
    squareLoop t = ⟨1, 1 - t⟩ := by
  obtain ⟨h₀, h₁⟩ := h
  have hx : 1 ≤ -(t - 5 / 2) - 1 / 2 := by linarith
  have hy : 0 ≤ -(t - 3 / 2) - 1 / 2 := by linarith
  have hy' : -(t - 3 / 2) - 1 / 2 ≤ 1 := by linarith
  apply Complex.ext
  · simp only [squareLoop, abs_of_nonpos (show t - 5 / 2 ≤ 0 by linarith),
      max_eq_right (show 0 ≤ -(t - 5 / 2) - 1 / 2 by linarith), min_eq_left hx]
  · simp only [squareLoop, abs_of_nonpos (show t - 3 / 2 ≤ 0 by linarith),
      max_eq_right hy, min_eq_right hy']
    ring

private theorem squareLoop_bottom {t : ℝ} (h : t ∈ Icc (1 : ℝ) 2) :
    squareLoop t = ⟨2 - t, 0⟩ := by
  obtain ⟨h₁, h₂⟩ := h
  have hx : 0 ≤ -(t - 5 / 2) - 1 / 2 := by linarith
  have hx' : -(t - 5 / 2) - 1 / 2 ≤ 1 := by linarith
  have hy : |t - 3 / 2| - 1 / 2 ≤ 0 := by
    rw [sub_nonpos, abs_le]
    constructor <;> linarith
  apply Complex.ext
  · simp only [squareLoop, abs_of_nonpos (show t - 5 / 2 ≤ 0 by linarith),
      max_eq_right hx, min_eq_right hx']
    ring
  · simp only [squareLoop, max_eq_left hy, min_eq_right zero_le_one]

private theorem squareLoop_left {t : ℝ} (h : t ∈ Icc (2 : ℝ) 3) :
    squareLoop t = ⟨0, t - 2⟩ := by
  obtain ⟨h₂, h₃⟩ := h
  have hx : |t - 5 / 2| - 1 / 2 ≤ 0 := by
    rw [sub_nonpos, abs_le]
    constructor <;> linarith
  have hy : 0 ≤ t - 3 / 2 - 1 / 2 := by linarith
  have hy' : t - 3 / 2 - 1 / 2 ≤ 1 := by linarith
  apply Complex.ext
  · simp only [squareLoop, max_eq_left hx, min_eq_right zero_le_one]
  · simp only [squareLoop, abs_of_nonneg (show 0 ≤ t - 3 / 2 by linarith),
      max_eq_right hy, min_eq_right hy']
    ring

private theorem squareLoop_top {t : ℝ} (h : t ∈ Icc (3 : ℝ) 4) :
    squareLoop t = ⟨t - 3, 1⟩ := by
  obtain ⟨h₃, h₄⟩ := h
  have hx : 0 ≤ t - 5 / 2 - 1 / 2 := by linarith
  have hx' : t - 5 / 2 - 1 / 2 ≤ 1 := by linarith
  have hy : 1 ≤ t - 3 / 2 - 1 / 2 := by linarith
  apply Complex.ext
  · simp only [squareLoop, abs_of_nonneg (show 0 ≤ t - 5 / 2 by linarith),
      max_eq_right hx, min_eq_right hx']
    ring
  · simp only [squareLoop, abs_of_nonneg (show 0 ≤ t - 3 / 2 by linarith),
      max_eq_right (show 0 ≤ t - 3 / 2 - 1 / 2 by linarith), min_eq_left hy]

private theorem squareLoop_cases {t : ℝ} (h : t ∈ Icc (0 : ℝ) 4) :
    t ∈ Icc (0 : ℝ) 1 ∨ t ∈ Icc (1 : ℝ) 2 ∨
      t ∈ Icc (2 : ℝ) 3 ∨ t ∈ Icc (3 : ℝ) 4 := by
  obtain ⟨h₀, h₄⟩ := h
  rcases le_total t 1 with h | h
  · exact Or.inl ⟨h₀, h⟩
  rcases le_total t 2 with h' | h'
  · exact Or.inr (Or.inl ⟨h, h'⟩)
  rcases le_total t 3 with h'' | h''
  · exact Or.inr (Or.inr (Or.inl ⟨h', h''⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨h'', h₄⟩))

private theorem squareLoop_inj : InjOn squareLoop (Ico (0 : ℝ) 4) := by
  intro s hs t ht he
  have hs4 := hs.2
  have ht4 := ht.2
  obtain ⟨hs₀, hs₁⟩ | ⟨hs₀, hs₁⟩ | ⟨hs₀, hs₁⟩ | ⟨hs₀, hs₁⟩ :=
    squareLoop_cases (Ico_subset_Icc_self hs) <;>
  obtain ⟨ht₀, ht₁⟩ | ⟨ht₀, ht₁⟩ | ⟨ht₀, ht₁⟩ | ⟨ht₀, ht₁⟩ :=
    squareLoop_cases (Ico_subset_Icc_self ht) <;>
  first
  | rw [squareLoop_right ⟨hs₀, hs₁⟩] at he
  | rw [squareLoop_bottom ⟨hs₀, hs₁⟩] at he
  | rw [squareLoop_left ⟨hs₀, hs₁⟩] at he
  | rw [squareLoop_top ⟨hs₀, hs₁⟩] at he
  all_goals
    first
    | rw [squareLoop_right ⟨ht₀, ht₁⟩] at he
    | rw [squareLoop_bottom ⟨ht₀, ht₁⟩] at he
    | rw [squareLoop_left ⟨ht₀, ht₁⟩] at he
    | rw [squareLoop_top ⟨ht₀, ht₁⟩] at he
    have hx := congrArg Complex.re he
    have hy := congrArg Complex.im he
    linarith

private theorem square_frontier (z : ℂ) :
    z ∈ frontier unitSq ↔ z ∈ unitSq ∧ (z.re = 0 ∨ z.re = 1 ∨ z.im = 0 ∨ z.im = 1) := by
  have h : IsClosed unitSq := isClosed_Icc.reProdIm isClosed_Icc
  rw [frontier, h.closure_eq, unitSq, interior_reProdIm, interior_Icc]
  change (_ ∧ ¬ (z.re ∈ Ioo (0 : ℝ) 1 ∧ z.im ∈ Ioo (0 : ℝ) 1)) ↔ _
  constructor
  · rintro ⟨hz, hn⟩
    refine ⟨hz, ?_⟩
    by_contra! hne
    exact hn ⟨⟨lt_of_le_of_ne hz.1.1 hne.1.symm, lt_of_le_of_ne hz.1.2 hne.2.1⟩,
      ⟨lt_of_le_of_ne hz.2.1 hne.2.2.1.symm, lt_of_le_of_ne hz.2.2 hne.2.2.2⟩⟩
  · rintro ⟨hz, hb⟩
    refine ⟨hz, fun ⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩ => ?_⟩
    rcases hb with h | h | h | h <;> linarith

private theorem squareLoop_range : squareLoop '' Icc (0 : ℝ) 4 = discBd unitSq := by
  rw [unitSq_disc.2]
  ext z
  rw [square_frontier]
  constructor
  · rintro ⟨t, ht, rfl⟩
    rcases squareLoop_cases ht with h | h | h | h
    · rw [squareLoop_right h]
      exact ⟨⟨⟨by norm_num, le_rfl⟩, ⟨sub_nonneg.mpr h.2, sub_le_self _ h.1⟩⟩, Or.inr (Or.inl rfl)⟩
    · have h₁ := h.1
      rw [squareLoop_bottom h]
      exact ⟨⟨⟨sub_nonneg.mpr h.2, by dsimp; linarith⟩, ⟨le_rfl, by norm_num⟩⟩,
        Or.inr (Or.inr (Or.inl rfl))⟩
    · have h₂ := h.2
      rw [squareLoop_left h]
      exact ⟨⟨⟨le_rfl, by norm_num⟩, ⟨sub_nonneg.mpr h.1, by dsimp; linarith⟩⟩, Or.inl rfl⟩
    · have h₄ := h.2
      rw [squareLoop_top h]
      exact ⟨⟨⟨sub_nonneg.mpr h.1, by dsimp; linarith⟩, ⟨by norm_num, le_rfl⟩⟩,
        Or.inr (Or.inr (Or.inr rfl))⟩
  · rintro ⟨⟨⟨hx₀, hx₁⟩, hy₀, hy₁⟩, hs⟩
    rcases hs with h | h | h | h
    · refine ⟨z.im + 2, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squareLoop_left ⟨by linarith, by linarith⟩]
      exact Complex.ext h.symm (by dsimp; ring)
    · refine ⟨1 - z.im, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squareLoop_right ⟨by linarith, by linarith⟩]
      exact Complex.ext h.symm (by dsimp; ring)
    · refine ⟨2 - z.re, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squareLoop_bottom ⟨by linarith, by linarith⟩]
      exact Complex.ext (by dsimp; ring) h.symm
    · refine ⟨z.re + 3, ⟨by linarith, by linarith⟩, ?_⟩
      rw [squareLoop_top ⟨by linarith, by linarith⟩]
      exact Complex.ext (by dsimp; ring) h.symm

/-- A chart from the unit disc to the square that traverses each side
clockwise at constant speed. -/
structure ClockwiseSquareChart where
  toSquare : ℂ → ℂ
  toDisc : ℂ → ℂ
  squares : MapsTo toSquare (closedBall 0 1) unitSq
  discs : MapsTo toDisc unitSq (closedBall 0 1)
  left_inv : LeftInvOn toDisc toSquare (closedBall 0 1)
  right_inv : RightInvOn toDisc toSquare unitSq
  continuousOn_toSquare : ContinuousOn toSquare (closedBall 0 1)
  continuousOn_toDisc : ContinuousOn toDisc unitSq
  right_side : ∀ t ∈ Icc (0 : ℝ) 1, toSquare (clockwisePoint (Real.pi / 2 * t)) = ⟨1, 1 - t⟩
  bottom_side : ∀ t ∈ Icc (0 : ℝ) 1, toSquare (clockwisePoint (Real.pi / 2 * (2 - t))) = ⟨t, 0⟩
  left_side : ∀ t ∈ Icc (0 : ℝ) 1, toSquare (clockwisePoint (Real.pi / 2 * (t + 2))) = ⟨0, t⟩
  top_side : ∀ t ∈ Icc (0 : ℝ) 1, toSquare (clockwisePoint (Real.pi / 2 * (t + 3))) = ⟨t, 1⟩

theorem exists_clockwise_square_chart : Nonempty ClockwiseSquareChart := by
  have hc : Continuous squareLoop := by
    let b (t : ℝ) := (min 1 (max 0 (|t - 5 / 2| - 1 / 2)),
      min 1 (max 0 (|t - 3 / 2| - 1 / 2)))
    change Continuous (Complex.equivRealProdCLM.toHomeomorph.symm ∘ b)
    exact Complex.equivRealProdCLM.toHomeomorph.symm.continuous.comp (by unfold b; fun_prop)
  have h₀ : squareLoop 0 = squareLoop 4 := by
    rw [squareLoop_right (by norm_num : (0 : ℝ) ∈ Icc 0 1),
      squareLoop_top (by norm_num : (4 : ℝ) ∈ Icc 3 4)]
    apply Complex.ext <;> norm_num
  obtain ⟨f, g, hfg, hβ⟩ := exists_polygon_map unitSq_disc.1 (by decide : 0 < 4)
    (β := squareLoop) hc.continuousOn squareLoop_inj h₀ squareLoop_range
  have hm : MapsTo (starRingEnd ℂ) (closedBall 0 1) (closedBall 0 1) := by
    intro z hz
    have hnorm : ‖(starRingEnd ℂ) z‖ = ‖z‖ := Complex.norm_conj z
    rwa [mem_closedBall_zero_iff, hnorm, ← mem_closedBall_zero_iff]
  have hparam (t : ℝ) : (starRingEnd ℂ) (clockwisePoint (Real.pi / 2 * t)) = per 4 t := by
    rw [clockwisePoint, per, cis', ← Complex.exp_conj]
    congr 1
    simp only [map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
    push_cast
    ring
  refine ⟨{
    toSquare := f ∘ starRingEnd ℂ
    toDisc := starRingEnd ℂ ∘ g
    squares := hfg.1.comp hm
    discs := hm.comp hfg.2.1
    left_inv := ?_
    right_inv := ?_
    continuousOn_toSquare := hfg.2.2.2.2.1.comp Complex.continuous_conj.continuousOn hm
    continuousOn_toDisc := Complex.continuous_conj.continuousOn.comp hfg.2.2.2.2.2 hfg.2.1
    right_side := ?_
    bottom_side := ?_
    left_side := ?_
    top_side := ?_ }⟩
  · intro z hz
    change (starRingEnd ℂ) (g (f ((starRingEnd ℂ) z))) = z
    rw [hfg.2.2.1 (hm hz)]
    exact star_star z
  · intro z hz
    change f ((starRingEnd ℂ) ((starRingEnd ℂ) (g z))) = z
    have he : (starRingEnd ℂ) ((starRingEnd ℂ) (g z)) = g z := star_star _
    rw [he, hfg.2.2.2.1 hz]
  · intro t ht
    change f ((starRingEnd ℂ) (clockwisePoint (Real.pi / 2 * t))) = _
    rw [hparam, hβ t (by norm_num; exact ⟨ht.1, ht.2.trans (by norm_num)⟩), squareLoop_right ht]
  · intro t ht
    have h : 2 - t ∈ Icc (1 : ℝ) 2 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    change f ((starRingEnd ℂ) (clockwisePoint (Real.pi / 2 * (2 - t)))) = _
    rw [hparam, hβ _ (by norm_num; exact ⟨by linarith [h.1], by linarith [h.2]⟩), squareLoop_bottom h]
    apply Complex.ext <;> simp
  · intro t ht
    have h : t + 2 ∈ Icc (2 : ℝ) 3 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change f ((starRingEnd ℂ) (clockwisePoint (Real.pi / 2 * (t + 2)))) = _
    rw [hparam, hβ _ (by norm_num; exact ⟨by linarith [h.1], by linarith [h.2]⟩), squareLoop_left h]
    apply Complex.ext <;> norm_num
  · intro t ht
    have h : t + 3 ∈ Icc (3 : ℝ) 4 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
    change f ((starRingEnd ℂ) (clockwisePoint (Real.pi / 2 * (t + 3)))) = _
    rw [hparam, hβ _ (by norm_num; exact ⟨by linarith [h.1], h.2⟩), squareLoop_top h]
    apply Complex.ext <;> simp

end Paper2.ExtBridges
