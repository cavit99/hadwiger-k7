module

public import GraphMinor.Surface.SphereDisc
public import GraphMinor.Surface.CircleMove
import GraphMinor.Surface.Cap

@[expose] public section

namespace Paper2.ExtNT2016

open Set Topology Metric GraphMinor Surface

/-- The angle, in turns, of a rung of the circular ladder. The final
endpoint of the last cell uses angle one. -/
noncomputable def ladderAngle (i : ℕ) : ℝ := (i : ℝ) / 104

private theorem ladderAngle_strictMono : StrictMono ladderAngle := by
  intro i j hij
  exact div_lt_div_of_pos_right (by exact_mod_cast hij) (by norm_num)

private theorem ladderAngle_mem {i : ℕ} (hi : i ≤ 104) : ladderAngle i ∈ Icc (0 : ℝ) 1 := by
  change 0 ≤ (i : ℝ) / 104 ∧ (i : ℝ) / 104 ≤ 1
  have him : (i : ℝ) ≤ 104 := by exact_mod_cast hi
  exact ⟨by positivity, (div_le_one (by norm_num)).2 him⟩

private theorem ladderAngle_step (i : ℕ) :
    ladderAngle (i + 1) - ladderAngle i = 1 / 104 := by
  simp [ladderAngle, Nat.cast_add, add_div]

/-- Map angle and radius coordinates to the sphere. The domain stores
the angle in the real part and the radius in the imaginary part. -/
noncomputable def ladderPolar (z : ℂ) : OnePoint EuclideanPlane :=
  sph (z.im • (ee z.re : ℂ))

theorem continuous_ladderPolar : Continuous ladderPolar := by
  have h : Continuous (fun t : ℝ => (ee t : ℂ)) := continuous_subtype_val.comp continuous_ee
  exact isOpenEmbedding_sph.continuous.comp (Complex.continuous_im.smul (h.comp Complex.continuous_re))

theorem ladderPolar_coordinates {z w : ℂ} (hz : 0 < z.im) (hw : 0 < w.im)
    (h : ladderPolar z = ladderPolar w) : z.im = w.im ∧ ∃ m : ℤ, z.re = w.re + m := by
  have he : z.im • (ee z.re : ℂ) = w.im • (ee w.re : ℂ) := isOpenEmbedding_sph.injective h
  have hr := congrArg norm he
  simp only [norm_smul, Real.norm_eq_abs, abs_of_pos hz, abs_of_pos hw, Circle.norm_coe, mul_one] at hr
  have hmul : (z.im : ℂ) * (ee z.re : ℂ) = (w.im : ℂ) * (ee w.re : ℂ) := by
    simpa only [Complex.real_smul] using he
  rw [← hr] at hmul
  have hc := mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hz.ne') hmul
  exact ⟨hr, ee_eq_iff.mp (Circle.ext hc)⟩

/-- The angular and radial rectangle of a cell between successive rungs. -/
noncomputable def ladderCellBox (i : Fin 104) : Set ℂ :=
  Icc (ladderAngle i.val) (ladderAngle (i.val + 1)) ×ℂ Icc (1 : ℝ) 2

/-- The closed sector for the cell with its designated pair of rungs. -/
noncomputable def ladderPolarCell (i : Fin 104) : Set (OnePoint EuclideanPlane) :=
  ladderPolar '' ladderCellBox i

theorem ladderPolar_injOn_cell (i : Fin 104) : InjOn ladderPolar (ladderCellBox i) := by
  intro z hz w hw h
  obtain ⟨hr, m, hm⟩ := ladderPolar_coordinates (zero_lt_one.trans_le hz.2.1)
    (zero_lt_one.trans_le hw.2.1) h
  have hs := ladderAngle_step i.val
  have hml : (-1 : ℝ) < m := by linarith [hz.1.1, hw.1.2]
  have hmh : (m : ℝ) < 1 := by linarith [hz.1.2, hw.1.1]
  have hml' : (-1 : ℤ) < m := by exact_mod_cast hml
  have hmh' : m < (1 : ℤ) := by exact_mod_cast hmh
  have hm' : m = 0 := by omega
  exact Complex.ext (by simpa [hm'] using hm) hr

/-- The sector is a closed disc, with boundary the image of the four
sides of the angular and radial rectangle. -/
theorem ladderPolarCell_closed (i : Fin 104) : IsClosedDisc (ladderPolarCell i) ∧
    discBd (ladderPolarCell i) = ladderPolar '' frontier (ladderCellBox i) := by
  obtain ⟨hD, hbd⟩ := isClosedDisc_rect
    (ladderAngle_strictMono (Nat.lt_succ_self i.val)) (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨g, hgc, hgi⟩ := exists_inv_of_compact hD.isCompact continuous_ladderPolar (ladderPolar_injOn_cell i)
  obtain ⟨hdisc, hdiscBd⟩ := hD.image continuous_ladderPolar.continuousOn hgc hgi
  exact ⟨hdisc, hdiscBd.trans (congrArg (ladderPolar '' ·) hbd)⟩

private theorem ladderCellBox_interior (i : Fin 104) :
    interior (ladderCellBox i) =
      Ioo (ladderAngle i.val) (ladderAngle (i.val + 1)) ×ℂ Ioo (1 : ℝ) 2 := by
  let e : ℂ ≃ₜ (ℝ × ℝ) := Complex.equivRealProdCLM.toHomeomorph
  change interior (e ⁻¹' (Icc (ladderAngle i.val) (ladderAngle (i.val + 1)) ×ˢ Icc (1 : ℝ) 2)) =
    e ⁻¹' (Ioo (ladderAngle i.val) (ladderAngle (i.val + 1)) ×ˢ Ioo (1 : ℝ) 2)
  rw [← e.preimage_interior, interior_prod_eq, interior_Icc, interior_Icc]

private theorem ladderCellBox_frontier (i : Fin 104) :
    frontier (ladderCellBox i) = ladderCellBox i \ interior (ladderCellBox i) := by
  exact (isCompact_Icc.reProdIm isCompact_Icc).isClosed.frontier_eq

private theorem ladderCellBox_angle {i : Fin 104} {z : ℂ} (hz : z ∈ ladderCellBox i) :
    z.re ∈ Icc (0 : ℝ) 1 :=
  ⟨(ladderAngle_mem (Nat.le_of_lt i.isLt)).1.trans hz.1.1,
    hz.1.2.trans (ladderAngle_mem i.isLt).2⟩

private theorem ladderCellBox_interior_angle {i : Fin 104} {z : ℂ} (hz : z ∈ interior (ladderCellBox i)) :
    z.re ∈ Ioo (0 : ℝ) 1 := by
  rw [ladderCellBox_interior] at hz
  exact ⟨lt_of_le_of_lt (ladderAngle_mem (Nat.le_of_lt i.isLt)).1 hz.1.1,
    lt_of_lt_of_le hz.1.2 (ladderAngle_mem i.isLt).2⟩

private theorem ladderPolar_eq_interior {z w : ℂ} (hz : z.re ∈ Ioo (0 : ℝ) 1)
    (hw : w.re ∈ Icc (0 : ℝ) 1) (hzr : 0 < z.im) (hwr : 0 < w.im)
    (h : ladderPolar z = ladderPolar w) : z = w := by
  obtain ⟨hr, m, hm⟩ := ladderPolar_coordinates hzr hwr h
  have hlo : (-1 : ℝ) < m := by linarith [hz.1, hw.2]
  have hhi : (m : ℝ) < 1 := by linarith [hz.2, hw.1]
  have hml : (-1 : ℤ) < m := by exact_mod_cast hlo
  have hmh : m < (1 : ℤ) := by exact_mod_cast hhi
  have hzero : m = 0 := by omega
  exact Complex.ext (by simpa [hzero] using hm) hr

private theorem ladderCellBox_index {i j : Fin 104} {z : ℂ}
    (hi : z ∈ interior (ladderCellBox i)) (hj : z ∈ ladderCellBox j) : i = j := by
  rw [ladderCellBox_interior] at hi
  apply Fin.ext
  by_contra h
  rcases lt_or_gt_of_ne h with hij | hji
  · have hle := ladderAngle_strictMono.monotone (Nat.succ_le_of_lt hij)
    exact (not_lt_of_ge (hle.trans hj.1.1)) hi.1.2
  · have hle := ladderAngle_strictMono.monotone (Nat.succ_le_of_lt hji)
    exact (not_lt_of_ge (hj.1.2.trans hle)) hi.1.1

/-- Distinct ladder sectors meet only along their boundaries, including
the common radial segment of the first and last sectors. -/
theorem ladderPolarCell_inter {i j : Fin 104} (hne : i ≠ j) :
    ladderPolarCell i ∩ ladderPolarCell j ⊆ discBd (ladderPolarCell i) ∩ discBd (ladderPolarCell j) := by
  have oneSide {a b : Fin 104} (hab : a ≠ b) :
      ladderPolarCell a ∩ ladderPolarCell b ⊆ discBd (ladderPolarCell a) := by
    rintro x ⟨⟨z, hz, rfl⟩, ⟨w, hw, he⟩⟩
    rw [(ladderPolarCell_closed a).2, ladderCellBox_frontier]
    refine ⟨z, ⟨hz, fun hzi => ?_⟩, rfl⟩
    have hzw := ladderPolar_eq_interior (ladderCellBox_interior_angle hzi) (ladderCellBox_angle hw)
      (zero_lt_one.trans_le hz.2.1) (zero_lt_one.trans_le hw.2.1) he.symm
    exact hab (ladderCellBox_index hzi (hzw.symm ▸ hw))
  exact fun _ h => ⟨oneSide hne h, oneSide hne.symm ⟨h.2, h.1⟩⟩

/-- The two rim circles and the radial rungs of the polar ladder. -/
noncomputable def ladderPolarFrame : Set (OnePoint EuclideanPlane) :=
  ladderPolar '' {z | (z.re ∈ Icc (0 : ℝ) 1 ∧ (z.im = 1 ∨ z.im = 2)) ∨
    (∃ i : Fin 105, z.re = ladderAngle i.val ∧ z.im ∈ Icc (1 : ℝ) 2)}

/-- The polar ladder frame meets each sector only along the sector's boundary. -/
theorem ladderPolarFrame_inter_cell (i : Fin 104) :
    ladderPolarFrame ∩ ladderPolarCell i ⊆ discBd (ladderPolarCell i) := by
  rintro x ⟨⟨w, hw, he⟩, ⟨z, hz, rfl⟩⟩
  rw [(ladderPolarCell_closed i).2, ladderCellBox_frontier]
  refine ⟨z, ⟨hz, fun hzi => ?_⟩, rfl⟩
  have hzi' := hzi
  rw [ladderCellBox_interior] at hzi'
  have hwin : w.re ∈ Icc (0 : ℝ) 1 ∧ 1 ≤ w.im := by
    rcases hw with ⟨hwa, hwr | hwr⟩ | ⟨j, hwa, hwr⟩
    · exact ⟨hwa, hwr.ge⟩
    · exact ⟨hwa, by rw [hwr]; norm_num⟩
    · exact ⟨hwa.symm ▸ ladderAngle_mem (Nat.le_of_lt_succ j.isLt), hwr.1⟩
  have hzw := ladderPolar_eq_interior (ladderCellBox_interior_angle hzi) hwin.1
    (zero_lt_one.trans_le hz.2.1) (zero_lt_one.trans_le hwin.2) he.symm
  subst w
  rcases hw with ⟨_, hzr | hzr⟩ | ⟨j, hza, _⟩
  · exact (ne_of_gt hzi'.2.1) hzr
  · exact (ne_of_lt hzi'.2.2) hzr
  · rcases le_or_gt j.val i.val with hji | hij
    · exact (not_lt_of_ge (hza.symm ▸ ladderAngle_strictMono.monotone hji)) hzi'.1.1
    · exact (not_lt_of_ge (hza.symm ▸ ladderAngle_strictMono.monotone (Nat.succ_le_of_lt hij))) hzi'.1.2

/-- The cap inside the first rim. -/
noncomputable def ladderPolarInnerCap : Set (OnePoint EuclideanPlane) := sph '' closedBall 0 1

/-- Inversion parametrises the cap outside the second rim, including infinity. -/
noncomputable def ladderPolarOuterCap : Set (OnePoint EuclideanPlane) := rsph '' closedBall 0 (1 / 2)

theorem ladderPolarInnerCap_closed : IsClosedDisc ladderPolarInnerCap ∧
    discBd ladderPolarInnerCap = sph '' sphere 0 1 := by
  obtain ⟨g, hgc, hgi⟩ := exists_inv_of_compact (isCompact_closedBall (0 : ℂ) 1)
    isOpenEmbedding_sph.continuous isOpenEmbedding_sph.injective.injOn
  obtain ⟨hD, hB⟩ := isClosedDisc_closedBall.1.image isOpenEmbedding_sph.continuous.continuousOn hgc hgi
  exact ⟨hD, hB.trans (congrArg (sph '' ·) isClosedDisc_closedBall.2)⟩

theorem ladderPolarOuterCap_closed : IsClosedDisc ladderPolarOuterCap ∧
    discBd ladderPolarOuterCap = rsph '' sphere 0 (1 / 2) := by
  have hr : (0 : ℝ) < 1 / 2 := by norm_num
  have hc := isCompact_closedBall (0 : ℂ) (1 / 2)
  have hi : (interior (closedBall (0 : ℂ) (1 / 2))).Nonempty :=
    ⟨0, mem_interior.mpr ⟨ball 0 (1 / 2), ball_subset_closedBall, isOpen_ball, mem_ball_self hr⟩⟩
  obtain ⟨hD, hB⟩ := isClosedDisc_of_convex (convex_closedBall (0 : ℂ) (1 / 2)) hi hc.isBounded hc.isClosed
  obtain ⟨g, hgc, hgi⟩ := exists_inv_of_compact hc continuous_rsph rsph_injective.injOn
  obtain ⟨hcap, hcapBd⟩ := hD.image continuous_rsph.continuousOn hgc hgi
  rw [hB, frontier_closedBall _ hr.ne'] at hcapBd
  exact ⟨hcap, hcapBd⟩

private theorem norm_ladderPolarRepr {z : ℂ} (hz : 0 ≤ z.im) :
    ‖z.im • (ee z.re : ℂ)‖ = z.im := by
  rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hz, Circle.norm_coe, mul_one]

private theorem ladderPolarInnerCap_contact {z : ℂ} (hz : 1 ≤ z.im)
    (h : ladderPolar z ∈ ladderPolarInnerCap) :
    z.im = 1 ∧ ladderPolar z ∈ discBd ladderPolarInnerCap := by
  obtain ⟨w, hw, he⟩ := h
  have he' : sph w = sph (z.im • (ee z.re : ℂ)) := he
  have hn : ‖w‖ = z.im := (congrArg norm (isOpenEmbedding_sph.injective he')).trans
    (norm_ladderPolarRepr (zero_le_one.trans hz))
  have hw' : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hw
  have hr := le_antisymm (hn ▸ hw') hz
  rw [ladderPolarInnerCap_closed.2]
  exact ⟨hr, ⟨w, mem_sphere_zero_iff_norm.mpr (hn.trans hr), he⟩⟩

private theorem ladderPolarOuterCap_repr {z : ℂ} (h : sph z ∈ ladderPolarOuterCap) :
    ∃ w ∈ closedBall (0 : ℂ) (1 / 2), rsph w = sph z ∧ ‖z‖ * ‖w‖ = 1 ∧ 2 ≤ ‖z‖ := by
  obtain ⟨w, hw, he⟩ := h
  have hne : w ≠ 0 := by
    intro hzero
    rw [hzero, rsph_zero] at he
    exact sph_ne_infty _ he.symm
  have hn : ‖w‖⁻¹ = ‖z‖ := by
    have hr : sph w⁻¹ = sph z := (rsph_of_ne hne).symm.trans he
    simpa only [norm_inv] using congrArg norm (isOpenEmbedding_sph.injective hr)
  have hp := norm_pos_iff.mpr hne
  have hmul : ‖z‖ * ‖w‖ = 1 := (eq_div_iff hp.ne').mp (by simpa only [one_div] using hn.symm)
  have hm : ‖w‖ ≤ 1 / 2 := by simpa [mem_closedBall, dist_eq_norm] using hw
  refine ⟨w, hw, he, hmul, ?_⟩
  have hle := mul_le_mul_of_nonneg_left hm (norm_nonneg z)
  linarith

private theorem ladderPolarOuterCap_contact {z : ℂ} (hz : 0 ≤ z.im) (hz' : z.im ≤ 2)
    (h : ladderPolar z ∈ ladderPolarOuterCap) :
    z.im = 2 ∧ ladderPolar z ∈ discBd ladderPolarOuterCap := by
  obtain ⟨w, _, he, hm, hn⟩ := ladderPolarOuterCap_repr (z := z.im • (ee z.re : ℂ)) h
  rw [norm_ladderPolarRepr hz] at hm hn
  have hr := le_antisymm hz' hn
  have hw : ‖w‖ = 1 / 2 := by rw [hr] at hm; linarith
  rw [ladderPolarOuterCap_closed.2]
  exact ⟨hr, ⟨w, mem_sphere_zero_iff_norm.mpr hw, he⟩⟩

theorem ladderPolarCaps_disjoint : Disjoint ladderPolarInnerCap ladderPolarOuterCap := by
  rw [Set.disjoint_left]
  rintro _ ⟨w, hw, rfl⟩ h
  have hle : ‖w‖ ≤ 1 := by simpa [mem_closedBall, dist_eq_norm] using hw
  obtain ⟨_, _, _, _, hge⟩ := ladderPolarOuterCap_repr h
  linarith

private theorem ladderPolarCell_radial_boundary {i : Fin 104} {z : ℂ}
    (hz : z ∈ ladderCellBox i) (h : z.im = 1 ∨ z.im = 2) :
    ladderPolar z ∈ discBd (ladderPolarCell i) := by
  rw [(ladderPolarCell_closed i).2, ladderCellBox_frontier]
  refine ⟨z, ⟨hz, fun hi => ?_⟩, rfl⟩
  rw [ladderCellBox_interior] at hi
  exact h.elim (ne_of_gt hi.2.1) (ne_of_lt hi.2.2)

/-- Each cap meets the sectors only along their respective boundaries. -/
theorem ladderPolarCell_inter_caps (i : Fin 104) :
    (ladderPolarCell i ∩ ladderPolarInnerCap ⊆
      discBd (ladderPolarCell i) ∩ discBd ladderPolarInnerCap) ∧
    (ladderPolarCell i ∩ ladderPolarOuterCap ⊆
      discBd (ladderPolarCell i) ∩ discBd ladderPolarOuterCap) := by
  constructor
  · rintro _ ⟨⟨z, hz, rfl⟩, hcap⟩
    obtain ⟨hr, hb⟩ := ladderPolarInnerCap_contact hz.2.1 hcap
    exact ⟨ladderPolarCell_radial_boundary hz (Or.inl hr), hb⟩
  · rintro _ ⟨⟨z, hz, rfl⟩, hcap⟩
    obtain ⟨hr, hb⟩ := ladderPolarOuterCap_contact (zero_le_one.trans hz.2.1) hz.2.2 hcap
    exact ⟨ladderPolarCell_radial_boundary hz (Or.inr hr), hb⟩

private theorem ladderPolarFrame_radial {z : ℂ}
    (hz : (z.re ∈ Icc (0 : ℝ) 1 ∧ (z.im = 1 ∨ z.im = 2)) ∨
      (∃ i : Fin 105, z.re = ladderAngle i.val ∧ z.im ∈ Icc (1 : ℝ) 2)) :
    z.im ∈ Icc (1 : ℝ) 2 := by
  rcases hz with ⟨_, h | h⟩ | ⟨_, _, h⟩
  · rw [h]
    norm_num
  · rw [h]
    norm_num
  · exact h

/-- Each cap meets the polar ladder frame only along its boundary. -/
theorem ladderPolarFrame_inter_caps :
    (ladderPolarFrame ∩ ladderPolarInnerCap ⊆ discBd ladderPolarInnerCap) ∧
    (ladderPolarFrame ∩ ladderPolarOuterCap ⊆ discBd ladderPolarOuterCap) := by
  constructor
  · rintro _ ⟨⟨z, hz, rfl⟩, hcap⟩
    exact (ladderPolarInnerCap_contact (ladderPolarFrame_radial hz).1 hcap).2
  · rintro _ ⟨⟨z, hz, rfl⟩, hcap⟩
    obtain ⟨hlo, hhi⟩ := ladderPolarFrame_radial hz
    exact (ladderPolarOuterCap_contact (zero_le_one.trans hlo) hhi hcap).2

private theorem lineWithEnds_image_Icc {X : Type} [TopologicalSpace X] [T2Space X]
    {a b : ℝ} (hab : a < b) {f : ℝ → X} (hf : ContinuousOn f (Icc a b))
    (hi : InjOn f (Icc a b)) : IsLineWithEnds (f '' Icc a b) (f a) (f b) := by
  let : CompactSpace (Icc a b) := isCompact_iff_compactSpace.mp isCompact_Icc
  let g (t : Icc a b) := f t.1
  have hgc : Continuous g := continuousOn_iff_continuous_domRestrict.mp hf
  have hgi : Function.Injective g := fun x y h => Subtype.ext (hi x.2 y.2 h)
  have hge := (hgc.isClosedEmbedding hgi).isEmbedding
  have hrange : range g = f '' Icc a b := by
    ext x
    constructor
    · rintro ⟨t, rfl⟩
      exact ⟨t.1, t.2, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      exact ⟨⟨t, ht⟩, rfl⟩
  let e := (iccHomeoI a b hab).symm.trans (hge.toHomeomorph.trans (Homeomorph.setCongr hrange))
  refine ⟨e, ?_, ?_⟩
  · change f (((iccHomeoI a b hab).symm 0).1) = f a
    simp
  · change f (((iccHomeoI a b hab).symm 1).1) = f b
    simp

/-- The branch point common to a rung and a rim at a specified index. -/
noncomputable def ladderPolarBranch (s : Fin 2) (i : Fin 104) : OnePoint EuclideanPlane :=
  ladderPolar ⟨ladderAngle i.val, 1 + s.val⟩

/-- The closed line supporting one replacement path on a rim. -/
noncomputable def ladderPolarRimLine (s : Fin 2) (i : Fin 104) : Set (OnePoint EuclideanPlane) :=
  (fun t : ℝ => ladderPolar ⟨t, 1 + s.val⟩) '' Icc (ladderAngle i.val) (ladderAngle (i.val + 1))

/-- The closed line supporting one replacement path on a rung. -/
noncomputable def ladderPolarRungLine (i : Fin 104) : Set (OnePoint EuclideanPlane) :=
  (fun r : ℝ => ladderPolar ⟨ladderAngle i.val, r⟩) '' Icc (1 : ℝ) 2

private theorem ladder_rim_radius (s : Fin 2) : (1 : ℝ) + s.val ∈ Icc (1 : ℝ) 2 := by
  fin_cases s <;> norm_num

private theorem ladderPolar_rim_seam (r : ℝ) :
    ladderPolar ⟨ladderAngle 104, r⟩ = ladderPolar ⟨ladderAngle 0, r⟩ := by
  have h : ee (ladderAngle 104) = ee (ladderAngle 0) :=
    ee_eq_iff.mpr ⟨1, by norm_num [ladderAngle]⟩
  change sph (r • (ee (ladderAngle 104) : ℂ)) = sph (r • (ee (ladderAngle 0) : ℂ))
  rw [h]

theorem ladderPolarRimLine_isLine (s : Fin 2) (i : Fin 104) :
    IsLineWithEnds (ladderPolarRimLine s i) (ladderPolarBranch s i) (ladderPolarBranch s (i + 1)) := by
  let f (t : ℝ) := ladderPolar ⟨t, 1 + s.val⟩
  have hp : Continuous (fun t : ℝ => (t, (1 : ℝ) + s.val)) := continuous_id.prodMk continuous_const
  have hfc : Continuous f := continuous_ladderPolar.comp (Complex.equivRealProdCLM.symm.continuous.comp hp)
  have hfi : InjOn f (Icc (ladderAngle i.val) (ladderAngle (i.val + 1))) := by
    intro a ha b hb he
    exact congrArg Complex.re
      (ladderPolar_injOn_cell i ⟨ha, ladder_rim_radius s⟩ ⟨hb, ladder_rim_radius s⟩ he)
  have he : f (ladderAngle (i.val + 1)) = ladderPolarBranch s (i + 1) := by
    change ladderPolar ⟨ladderAngle (i.val + 1), 1 + s.val⟩ =
      ladderPolar ⟨ladderAngle ((i.val + 1) % 104), 1 + s.val⟩
    by_cases hi : i.val + 1 < 104
    · rw [Nat.mod_eq_of_lt hi]
    · have h := i.isLt
      have hlast : i.val + 1 = 104 := by omega
      rw [hlast, Nat.mod_self]
      exact ladderPolar_rim_seam _
  exact he ▸ lineWithEnds_image_Icc (ladderAngle_strictMono (Nat.lt_succ_self i.val)) hfc.continuousOn hfi

theorem ladderPolarRungLine_isLine (i : Fin 104) :
    IsLineWithEnds (ladderPolarRungLine i) (ladderPolarBranch 0 i) (ladderPolarBranch 1 i) := by
  let f (r : ℝ) := ladderPolar ⟨ladderAngle i.val, r⟩
  have hp : Continuous (fun r : ℝ => (ladderAngle i.val, r)) := continuous_const.prodMk continuous_id
  have hfc : Continuous f := continuous_ladderPolar.comp (Complex.equivRealProdCLM.symm.continuous.comp hp)
  have hfi : InjOn f (Icc (1 : ℝ) 2) := by
    intro a ha b hb he
    have hx : ladderAngle i.val ∈ Icc (ladderAngle i.val) (ladderAngle (i.val + 1)) :=
      ⟨le_rfl, ladderAngle_strictMono.monotone (Nat.le_succ i.val)⟩
    exact congrArg Complex.im (ladderPolar_injOn_cell i ⟨hx, ha⟩ ⟨hx, hb⟩ he)
  simpa [ladderPolarBranch, ladderPolarRungLine, f, one_add_one_eq_two] using
    lineWithEnds_image_Icc (show (1 : ℝ) < 2 by norm_num) hfc.continuousOn hfi

end Paper2.ExtNT2016
