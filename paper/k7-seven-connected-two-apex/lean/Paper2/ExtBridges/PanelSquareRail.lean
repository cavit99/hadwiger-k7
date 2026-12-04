module

public import Paper2.ExtBridges.PanelSquare
public import Paper2.ExtBridges.RailPanels
import Mathlib.Combinatorics.SimpleGraph.Walk.Traversal

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 GraphMinor.Surface Set Metric SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private theorem rail_length_pos (R : SectionRailBoundary G k) (i : Fin k) :
    0 < (R.walk i).length := by
  by_contra! h
  have he : (R.walk i).getVert ((R.walk i).length) = (R.walk i).getVert 0 := by
    rw [Nat.eq_zero_of_le_zero h]
  exact R.advances i (by simpa using he.symm)

/-- The height of the vertex at index `n` on a rail, from top to bottom. -/
@[expose] noncomputable def railHeight (R : SectionRailBoundary G k) (i : Fin k) (n : ℕ) : ℝ :=
  1 - n / ((R.walk i).length : ℝ)

theorem railHeight_decreases (R : SectionRailBoundary G k) (i : Fin k) :
    StrictAnti (railHeight R i) := by
  intro a b h
  have h' : (a : ℝ) < b := by exact_mod_cast h
  have hd : (0 : ℝ) < (R.walk i).length := by exact_mod_cast rail_length_pos R i
  dsimp [railHeight]
  linarith [(div_lt_div_iff_of_pos_right hd).mpr h']

/-- A vertical segment of the square. -/
@[expose] def verticalSegment (x a b : ℝ) : Set ℂ := (fun y : ℝ => (⟨x, y⟩ : ℂ)) '' Icc a b

private theorem clockwiseArc_image_affine {f : ℂ → ℂ} {x a b c d : ℝ}
    (h : ∀ t ∈ Icc a b, f (clockwisePoint (Real.pi / 2 * t)) = ⟨x, c * t + d⟩) :
    f '' clockwiseArc (Real.pi / 2 * a) (Real.pi / 2 * b) =
      (fun t : ℝ => (⟨x, c * t + d⟩ : ℂ)) '' Icc a b := by
  have hπ : 0 < Real.pi / 2 := by positivity
  ext z
  constructor
  · rintro ⟨_, ⟨θ, hθ, rfl⟩, rfl⟩
    let t := θ / (Real.pi / 2)
    have ht : t ∈ Icc a b := ⟨(le_div_iff₀ hπ).2 (by linarith [hθ.1]),
      (div_le_iff₀ hπ).2 (by linarith [hθ.2])⟩
    have ht' : Real.pi / 2 * t = θ := by dsimp [t]; field_simp
    exact ⟨t, ht, (h t ht).symm.trans (congrArg (f ∘ clockwisePoint) ht')⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨clockwisePoint (Real.pi / 2 * t), ⟨_, ?_, rfl⟩, h t ht⟩
    exact ⟨mul_le_mul_of_nonneg_left ht.1 hπ.le, mul_le_mul_of_nonneg_left ht.2 hπ.le⟩

private theorem affine_segment_decreasing {x a b : ℝ} :
    (fun t : ℝ => (⟨x, -1 * t + 1⟩ : ℂ)) '' Icc a b =
      verticalSegment x (1 - b) (1 - a) := by
  ext z
  constructor
  · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, Complex.ext rfl (by dsimp; ring)⟩
  · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
    exact ⟨1 - t, ⟨by linarith, by linarith⟩, Complex.ext rfl (by dsimp; ring)⟩

private theorem affine_segment_increasing {x a b : ℝ} :
    (fun t : ℝ => (⟨x, 1 * t + (-2)⟩ : ℂ)) '' Icc a b =
      verticalSegment x (a - 2) (b - 2) := by
  ext z
  constructor
  · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
    exact ⟨t - 2, ⟨by linarith, by linarith⟩, Complex.ext rfl (by dsimp; ring)⟩
  · rintro ⟨t, ⟨hta, htb⟩, rfl⟩
    exact ⟨t + 2, ⟨by linarith, by linarith⟩, Complex.ext rfl (by dsimp; ring)⟩

/-- A cross-free panel has a square drawing in which its two rails have
prescribed vertex heights and their edges are straight vertical segments. -/
theorem exists_square_panel [Finite V] (R : SectionRailBoundary G k)
    (hconn : R.PortalFourConnected) {i j : Fin k} (hne : i ≠ j)
    (hcross : ¬ (railPanelSociety R hne).HasCross) :
    ∃ E : PlaneEmbedding G (railPanel R i j), E.U ⊆ unitSq ∧
      (∀ n ≤ (R.walk i).length, E.pt ((R.walk i).getVert n) = ⟨1, railHeight R i n⟩) ∧
      (∀ n ≤ (R.walk j).length, E.pt ((R.walk j).getVert n) = ⟨0, railHeight R j n⟩) ∧
      (∀ n < (R.walk i).length,
        E.line ((R.walk i).getVert n) ((R.walk i).getVert (n + 1)) =
          verticalSegment 1 (railHeight R i (n + 1)) (railHeight R i n)) ∧
      (∀ n < (R.walk j).length,
        E.line ((R.walk j).getVert n) ((R.walk j).getVert (n + 1)) =
          verticalSegment 0 (railHeight R j (n + 1)) (railHeight R j n)) := by
  let S := railPanelSociety R hne
  let p := R.walk i
  let q := R.walk j
  let m := (railPanelBoundary R i j).length
  have hm : m = p.length + 1 + (q.length + 1) := by simp [m, p, q, railPanelBoundary]
  have hpi : 0 < Real.pi / 2 := by positivity
  have hp : (0 : ℝ) < p.length := by exact_mod_cast rail_length_pos R i
  have hq : (0 : ℝ) < q.length := by exact_mod_cast rail_length_pos R j
  let t (l : Fin m) : ℝ := if l.val ≤ p.length then l.val / (p.length : ℝ)
    else 2 + (l.val - (p.length + 1) : ℕ) / (q.length : ℝ)
  have hr (l : Fin m) (hl : l.val ≤ p.length) : t l ∈ Icc (0 : ℝ) 1 := by
    simp only [t, ite_eq_left hl]
    exact ⟨by positivity, (div_le_one hp).2 (by exact_mod_cast hl)⟩
  have hl (l : Fin m) (h : p.length < l.val) : t l - 2 ∈ Icc (0 : ℝ) 1 := by
    have hb : l.val - (p.length + 1) ≤ q.length := by have := l.isLt; omega
    simp only [t, ite_eq_right (not_le_of_gt h), add_sub_cancel_left]
    exact ⟨by positivity, (div_le_one hq).2 (by exact_mod_cast hb)⟩
  have ht : StrictMono t := by
    intro a b hab
    change a.val < b.val at hab
    by_cases ha : a.val ≤ p.length
    · by_cases hb : b.val ≤ p.length
      · simpa only [t, ite_eq_left ha, ite_eq_left hb, div_lt_div_iff_of_pos_right hp] using
          (show (a.val : ℝ) < b.val by exact_mod_cast hab)
      · linarith [(hr a ha).2, (hl b (lt_of_not_ge hb)).1]
    · have hb : ¬ b.val ≤ p.length := by omega
      have h' : a.val - (p.length + 1) < b.val - (p.length + 1) := by omega
      simpa only [t, ite_eq_right ha, ite_eq_right hb, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hq]
        using (show ((a.val - (p.length + 1) : ℕ) : ℝ) < (b.val - (p.length + 1) : ℕ) by
          exact_mod_cast h')
  have ht_all (l : Fin m) : 0 ≤ t l ∧ t l ≤ 3 := by
    by_cases h : l.val ≤ p.length
    · exact ⟨(hr l h).1, (hr l h).2.trans (by norm_num)⟩
    · have h' := hl l (lt_of_not_ge h)
      exact ⟨by linarith [h'.1], by linarith [h'.2]⟩
  let θ (l : Fin m) : ℝ := Real.pi / 2 * t l
  have hθ : StrictMono θ := fun _ _ h => mul_lt_mul_of_pos_left (ht h) hpi
  have hturn (a b : Fin m) : θ a < θ b + 2 * Real.pi := by
    have ha := mul_le_mul_of_nonneg_left (ht_all a).2 hpi.le
    have hb := mul_nonneg hpi.le (ht_all b).1
    dsimp [θ]
    linarith
  obtain ⟨F, hpts, hF, _, harcs, _⟩ := rural_embedding_prescribed_arcs S (by omega)
    (railPanelSociety_fourConnected R hconn hne) hcross θ hθ hturn
  obtain ⟨chart⟩ := exists_clockwise_square_chart
  let f := chart.toSquare
  have hfc := chart.continuousOn_toSquare
  have hfi := chart.left_inv.injOn
  have hfr := chart.right_side
  have hfl := chart.left_side
  obtain ⟨E, hU, hEpt, hEline⟩ := lift_induced_embedding F
  have hEF : E.U ⊆ closedBall (0 : ℂ) 1 := hU ▸ hF
  let D := mapPlaneEmbedding E hEF f hfc hfi
  let forward (n : ℕ) (hn : n ≤ p.length) : Fin m := ⟨n, by omega⟩
  let backward (n : ℕ) (hn : n ≤ q.length) : Fin m :=
    ⟨p.length + 1 + (q.length - n), by omega⟩
  have firstRail (n : ℕ) (hn : n ≤ p.length) :
      (S.boundary (forward n hn)).val = p.getVert n := by
    have hnp : n < p.support.length := by rw [Walk.length_support]; omega
    have hb : n < (p.support ++ q.support.reverse).length := (forward n hn).isLt
    change (p.support ++ q.support.reverse)[n]'hb = p.getVert n
    rw [List.getElem_append_left hnp, p.getVert_eq_support_getElem hn]
  have lastRail (n : ℕ) (hn : n ≤ q.length) :
      (S.boundary (backward n hn)).val = q.getVert n := by
    have hnp : p.support.length ≤ p.length + 1 + (q.length - n) := by
      rw [Walk.length_support]; omega
    change (p.support ++ q.support.reverse)[p.length + 1 + (q.length - n)] = q.getVert n
    rw [List.getElem_append_right hnp, List.getElem_reverse, q.getVert_eq_support_getElem hn]
    apply getElem_congr rfl
    simp only [Walk.length_support]
    omega
  have t_right (n : ℕ) (hn : n ≤ p.length) :
      t (forward n hn) = n / (p.length : ℝ) := ite_eq_left hn
  have t_left (n : ℕ) (hn : n ≤ q.length) :
      t (backward n hn) = 2 + railHeight R j n := by
    simp only [t, backward, ite_eq_right (show ¬ p.length + 1 + (q.length - n) ≤ p.length by omega),
      Nat.add_sub_cancel_left, railHeight]
    rw [Nat.cast_sub hn, sub_div, div_self hq.ne']
  have hptD (l : Fin m) : D.pt (S.boundary l).val = f (clockwisePoint (θ l)) := by
    change f (E.pt (S.boundary l).val) = _
    rw [hEpt _ (S.boundary l).property, hpts l]
  have hlineD (a b : Fin m) (h : a.val + 1 = b.val) :
      D.line (S.boundary a).val (S.boundary b).val = f '' clockwiseArc (θ a) (θ b) := by
    change f '' E.line (S.boundary a).val (S.boundary b).val = _
    rw [hEline _ _ (S.boundary a).property (S.boundary b).property, harcs a b h]
  refine ⟨D, ?_, ?_, ?_, ?_, ?_⟩
  · rw [mapPlaneEmbedding_U]
    exact (image_mono hEF).trans chart.squares.image_subset
  · intro n hn
    rw [← firstRail n hn, hptD]
    simpa only [θ, t_right n hn, railHeight] using hfr _ (hr (forward n hn) hn)
  · intro n hn
    rw [← lastRail n hn, hptD]
    have h : p.length < (backward n hn).val := by dsimp [backward]; omega
    have hh : railHeight R j n ∈ Icc (0 : ℝ) 1 := by
      simpa only [t_left n hn, add_sub_cancel_left] using hl (backward n hn) h
    simpa only [θ, t_left n hn, add_comm (2 : ℝ)] using hfl _ hh
  · intro n hn
    change n < p.length at hn
    let a := forward n hn.le
    let b := forward (n + 1) (by omega)
    rw [← firstRail n hn.le, ← firstRail (n + 1) (by omega), hlineD a b rfl]
    change f '' clockwiseArc (Real.pi / 2 * t a) (Real.pi / 2 * t b) = _
    rw [clockwiseArc_image_affine (c := -1) (d := 1) (x := 1), affine_segment_decreasing]
    · rw [show t a = n / (p.length : ℝ) from t_right n hn.le,
        show t b = (n + 1 : ℕ) / (p.length : ℝ) from t_right (n + 1) (by omega)]
      rfl
    · intro x hx
      have ha : t a ∈ Icc (0 : ℝ) 1 := hr a hn.le
      have hb : t b ∈ Icc (0 : ℝ) 1 := hr b (by dsimp [b, forward]; omega)
      simpa only [neg_one_mul, neg_add_eq_sub] using hfr x ⟨ha.1.trans hx.1, hx.2.trans hb.2⟩
  · intro n hn
    change n < q.length at hn
    let a := backward (n + 1) (by omega)
    let b := backward n hn.le
    have h : a.val + 1 = b.val := by dsimp [a, b, backward]; omega
    rw [← lastRail n hn.le, ← lastRail (n + 1) (by omega), D.line_comm, hlineD a b h]
    change f '' clockwiseArc (Real.pi / 2 * t a) (Real.pi / 2 * t b) = _
    rw [clockwiseArc_image_affine (c := 1) (d := -2) (x := 0), affine_segment_increasing]
    · rw [show t a = 2 + railHeight R j (n + 1) from t_left (n + 1) (by omega),
        show t b = 2 + railHeight R j n from t_left n hn.le, add_sub_cancel_left, add_sub_cancel_left]
    · intro x hx
      have ha := hl a (show p.length < a.val by dsimp [a, backward]; omega)
      have hb := hl b (show p.length < b.val by dsimp [b, backward]; omega)
      have hx' : x - 2 ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.1, hx.1], by linarith [hb.2, hx.2]⟩
      have he := hfl (x - 2) hx'
      rw [sub_add_cancel] at he
      simpa only [one_mul, sub_eq_add_neg] using he

end Paper2.ExtBridges
