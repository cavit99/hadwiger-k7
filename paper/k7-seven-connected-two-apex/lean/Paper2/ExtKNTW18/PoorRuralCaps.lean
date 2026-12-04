module

public import Paper2.ExtKNTW18.PoorRuralTruncations
public import Paper2.ExtKNTW18.PoorRuralRings
public import Paper2.ExtKNTW18.RegionConnectivity
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.BoundaryAlignment
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM07.Section8
import GraphMinor.GM09.RuralClean
import GraphMinor.GM09.Restriction
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section10
import GraphMinor.GM19.FeatureOrient
import GraphMinor.Surface.PolyMoves

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Function Topology Graph GraphMinor GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type}

private noncomputable def capHalfStep (σ h : ℝ) (z : ℂ) : ℂ :=
  ⟨z.re, (z.im + h * σ * Real.sqrt (1 - z.re ^ 2)) / (1 + h ^ 2)⟩

private noncomputable def capHalfHomeo (σ h : ℝ) : EuclideanPlane ≃ₜ EuclideanPlane :=
  let F : ℂ ≃ₜ ℂ := {
    toFun := capHalfStep σ h
    invFun := fun z : ℂ => ⟨z.re, z.im * (1 + h ^ 2) - h * σ * Real.sqrt (1 - z.re ^ 2)⟩
    left_inv := by
      intro z
      apply Complex.ext
      · rfl
      · change (z.im + h * σ * Real.sqrt (1 - z.re ^ 2)) / (1 + h ^ 2) * (1 + h ^ 2) -
          h * σ * Real.sqrt (1 - z.re ^ 2) = z.im
        rw [div_mul_cancel₀ _ (by positivity)]
        ring
    right_inv := by
      intro z
      apply Complex.ext
      · rfl
      · change (z.im * (1 + h ^ 2) - h * σ * Real.sqrt (1 - z.re ^ 2) +
            h * σ * Real.sqrt (1 - z.re ^ 2)) / (1 + h ^ 2) = z.im
        rw [sub_add_cancel, mul_div_cancel_right₀ _ (by positivity)]
    continuous_toFun := by
      unfold capHalfStep
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_re.prodMk (by fun_prop))
    continuous_invFun := by
      exact Complex.equivRealProdCLM.symm.continuous.comp
        (Complex.continuous_re.prodMk (by fun_prop)) }
  complexPlane.symm.toHomeomorph.trans (F.trans complexPlane.toHomeomorph)

private theorem capHalfHomeo_image (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    capHalfHomeo σ 1 '' ClosedUnitDisc = complexPlane '' halfD σ := by
  have hc (z : ℂ) : complexPlane z ∈ ClosedUnitDisc ↔ z ∈ Metric.closedBall (0 : ℂ) 1 := by
    rw [ClosedUnitDisc, Metric.mem_closedBall, Metric.mem_closedBall,
      dist_zero_right, dist_zero_right, LinearIsometryEquiv.norm_map]
  have hhalf (z : ℂ) : capHalfStep σ 1 z ∈ halfD σ ↔ z ∈ Metric.closedBall (0 : ℂ) 1 := by
    change (‖capHalfStep σ 1 z‖ ≤ 1 ∧ 0 ≤ σ * (capHalfStep σ 1 z).im) ↔ _
    have hb : ‖capHalfStep σ 1 z‖ ≤ 1 ↔ capHalfStep σ 1 z ∈ Metric.closedBall (0 : ℂ) 1 := by
      simp [Metric.mem_closedBall, dist_zero_right]
    rw [hb, mem_closedBall_unit_iff, mem_closedBall_unit_iff]
    change (z.re ∈ Icc (-1 : ℝ) 1 ∧
        -Real.sqrt (1 - z.re ^ 2) ≤ (z.im + 1 * σ * Real.sqrt (1 - z.re ^ 2)) / (1 + (1 : ℝ) ^ 2) ∧
        (z.im + 1 * σ * Real.sqrt (1 - z.re ^ 2)) / (1 + (1 : ℝ) ^ 2) ≤ Real.sqrt (1 - z.re ^ 2)) ∧
        0 ≤ σ * ((z.im + 1 * σ * Real.sqrt (1 - z.re ^ 2)) / (1 + (1 : ℝ) ^ 2)) ↔ _
    have ha := Real.sqrt_nonneg (1 - z.re ^ 2)
    generalize Real.sqrt (1 - z.re ^ 2) = a at *
    rcases hσ with rfl | rfl <;> norm_num
    all_goals
      constructor
      · rintro ⟨⟨hr, hl, hu⟩, hs⟩
        exact ⟨hr, by linarith, by linarith⟩
      · rintro ⟨hr, hl, hu⟩
        exact ⟨⟨hr, by linarith, by linarith⟩, by linarith⟩
  ext v
  constructor
  · rintro ⟨x, hx, rfl⟩
    obtain ⟨z, rfl⟩ := complexPlane.surjective x
    exact ⟨capHalfStep σ 1 z, (hhalf z).mpr ((hc z).mp hx), by simp [capHalfHomeo]⟩
  · rintro ⟨z, hz, rfl⟩
    let x := (capHalfHomeo σ 1).symm (complexPlane z)
    obtain ⟨w, hw⟩ := complexPlane.surjective x
    have he : capHalfStep σ 1 w = z := by
      apply complexPlane.injective
      calc
        _ = capHalfHomeo σ 1 (complexPlane w) := by simp [capHalfHomeo]
        _ = complexPlane z := hw ▸ (capHalfHomeo σ 1).apply_symm_apply _
    exact ⟨complexPlane w, (hc w).mpr ((hhalf w).mp (he.symm ▸ hz)), by simp [capHalfHomeo, he]⟩

private theorem exists_capHalfCoordinates (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ φ : Circle ≃ₜ subBd (complexPlane '' halfD σ),
      IsClockwiseDiscHomeo (complexPlane '' halfD σ) φ ∧
      ∀ z : Circle, (φ z).val = complexPlane (capHalfStep σ 1 (z : ℂ)) := by
  let D := ClosedUnitDisc
  let e := capHalfHomeo σ 1
  have hD : IsClosedDisc D := ⟨Homeomorph.refl _⟩
  obtain ⟨hI, hbd⟩ := GM19.homeo_image_disc e hD
  have hb : e '' subBd D = subBd (e '' D) := by
    rw [subBd_eq_discBd_plane hD, subBd_eq_discBd_plane hI, hbd]
  let φ := circleHomeomorphSubBdClosedUnitDisc
  let ψ := φ.trans ((e.image (subBd D)).trans (Homeomorph.setCongr hb))
  have hψ : IsClockwiseDiscHomeo (e '' D) ψ := by
    apply isClockwiseDiscHomeo_of_homotopy hD Subset.rfl (e.image_interior D).symm rfl φ ψ
      (fun _ => rfl) (Ψ_hom := fun u v => capHalfHomeo σ u v)
    · change ContinuousOn (fun p : ℝ × EuclideanPlane =>
        complexPlane (capHalfStep σ p.1 (complexPlane.symm p.2))) _
      apply Continuous.continuousOn
      apply complexPlane.continuous.comp
      change Continuous (Complex.equivRealProdCLM.symm ∘ fun p : ℝ × EuclideanPlane =>
        ((complexPlane.symm p.2).re,
          ((complexPlane.symm p.2).im + p.1 * σ * Real.sqrt (1 - (complexPlane.symm p.2).re ^ 2)) /
            (1 + p.1 ^ 2)))
      apply Complex.equivRealProdCLM.symm.continuous.comp
      have hr := (Complex.continuous_re.comp complexPlane.symm.continuous).comp
        (continuous_snd : Continuous (Prod.snd : ℝ × EuclideanPlane → EuclideanPlane))
      have hi := (Complex.continuous_im.comp complexPlane.symm.continuous).comp
        (continuous_snd : Continuous (Prod.snd : ℝ × EuclideanPlane → EuclideanPlane))
      exact hr.prodMk ((hi.add ((continuous_fst.mul continuous_const).mul
        (Real.continuous_sqrt.comp (continuous_const.sub (hr.pow 2))))).div
          (continuous_const.add (continuous_fst.pow 2)) fun p => by positivity)
    · intro x _
      apply complexPlane.symm.injective
      apply Complex.ext <;> simp [capHalfHomeo, capHalfStep]
    · exact fun _ _ => rfl
    · exact fun u => (capHalfHomeo σ u).injective.injOn
    · exact isClockwiseDiscHomeo_closedUnitDisc
  rw [← capHalfHomeo_image σ hσ]
  refine ⟨ψ, hψ, fun z => ?_⟩
  change capHalfHomeo σ 1 (complexPlane (z : ℂ)) = complexPlane (capHalfStep σ 1 (z : ℂ))
  simp [capHalfHomeo]

private theorem orbit_of_full_clockwise {Ω : CyclicPerm V} {L : List V}
    (h : Ω.IsClockwiseSeq L) (hbar : {v | v ∈ L} = Ω.bar) (hne : L ≠ []) :
    Ω.IsOrbitList L := by
  refine ⟨h.1, hne, hbar, fun i hi => ?_⟩
  have hv : L[i] ∈ Ω.bar := h.2.1 _ (List.getElem_mem hi)
  have ht : Ω.FirstHitIn Ω.bar L[i] (Ω L[i]) := by
    refine ⟨1, le_rfl, rfl, Ω.toFun_mem hv, ?_⟩
    intro j hj hj'
    omega
  exact ht.unique (hbar ▸ h.2.2 i hi)

private theorem clockwise_of_orbit {Ω : CyclicPerm V} {L : List V}
    (h : Ω.IsOrbitList L) : Ω.IsClockwiseSeq L := by
  refine ⟨h.1, fun v hv => h.2.2.1 ▸ hv, fun i hi => ?_⟩
  refine ⟨1, le_rfl, ?_, List.getElem_mem _, ?_⟩
  · exact h.2.2.2 i hi
  · intro j hj hj'
    omega

private theorem exists_split_angles {A B : List V}
    (hL : (A ++ B).Nodup) :
    ∃ θ : V → ℝ, IsValidAngle (A ++ B) θ ∧
      (∀ a ∈ A, 0 < θ a ∧ θ a < Real.pi) ∧
      ∀ b ∈ B, Real.pi < θ b ∧ θ b < 2 * Real.pi := by
  classical
  let L := A ++ B
  let t (i : ℕ) : ℝ := if i < A.length then
    Real.pi * ((i : ℝ) + 1) / ((A.length : ℝ) + 1)
    else Real.pi + Real.pi * (((i - A.length : ℕ) : ℝ) + 1) / ((B.length : ℝ) + 1)
  let θ (v : V) := t (L.idxOf v)
  have htA {i : ℕ} (hi : i < A.length) : 0 < t i ∧ t i < Real.pi := by
    rw [show t i = _ from ite_eq_left hi]
    have hi' : (i : ℝ) < A.length := by exact_mod_cast hi
    constructor
    · positivity
    · apply (div_lt_iff₀ (by positivity : 0 < (A.length : ℝ) + 1)).mpr
      exact mul_lt_mul_of_pos_left (by linarith) Real.pi_pos
  have htB {i : ℕ} (ha : A.length ≤ i) (hi : i < L.length) :
      Real.pi < t i ∧ t i < 2 * Real.pi := by
    rw [show t i = _ from ite_eq_right (not_lt_of_ge ha)]
    have h' : i - A.length < B.length := by simp only [L, List.length_append] at hi; omega
    have hi' : ((i - A.length : ℕ) : ℝ) < B.length := by exact_mod_cast h'
    have hp : 0 < Real.pi * (((i - A.length : ℕ) : ℝ) + 1) / ((B.length : ℝ) + 1) := by positivity
    have hl : Real.pi * (((i - A.length : ℕ) : ℝ) + 1) / ((B.length : ℝ) + 1) < Real.pi :=
      (div_lt_iff₀ (by positivity)).mpr (mul_lt_mul_of_pos_left (by linarith) Real.pi_pos)
    exact ⟨by linarith, by linarith⟩
  have hget (i : ℕ) (hi : i < L.length) : θ L[i] = t i := by
    have he := List.Nodup.idxOf_getElem hL i hi
    exact congrArg t he
  have hbnd (i : ℕ) (hi : i < L.length) : 0 < t i ∧ t i < 2 * Real.pi := by
    by_cases ha : i < A.length
    · obtain ⟨hp, hlt⟩ := htA ha
      exact ⟨hp, by linarith [Real.pi_pos]⟩
    · obtain ⟨hp, hlt⟩ := htB (Nat.le_of_not_gt ha) hi
      exact ⟨by linarith [Real.pi_pos], hlt⟩
  refine ⟨θ, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro i j hi hj hij
    change θ L[i] < θ L[j]
    rw [hget i hi, hget j hj]
    by_cases hjA : j < A.length
    · have hiA := hij.trans hjA
      rw [show t i = _ from ite_eq_left hiA, show t j = _ from ite_eq_left hjA]
      apply div_lt_div_of_pos_right _ (by positivity)
      exact mul_lt_mul_of_pos_left (by exact_mod_cast Nat.succ_lt_succ hij) Real.pi_pos
    by_cases hiA : i < A.length
    · exact (htA hiA).2.trans (htB (Nat.le_of_not_gt hjA) hj).1
    rw [show t i = _ from ite_eq_right hiA, show t j = _ from ite_eq_right hjA]
    apply add_lt_add_right
    apply div_lt_div_of_pos_right _ (by positivity)
    apply mul_lt_mul_of_pos_left _ Real.pi_pos
    have hdiff : i - A.length < j - A.length := by omega
    exact_mod_cast Nat.succ_lt_succ hdiff
  · intro i hi
    have h0 : 0 < L.length := Nat.zero_lt_of_lt hi
    change θ L[i] < θ L[0] + 2 * Real.pi
    rw [hget i hi, hget 0 h0]
    linarith [(hbnd i hi).2, (hbnd 0 h0).1]
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ha
    have hiL : i < L.length := by simp [L]; omega
    have he : L[i] = A[i] := List.getElem_append_left hi
    rw [← he, hget i hiL]
    exact htA hi
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hb
    have hiL : A.length + i < L.length := by simp [L, hi]
    have he : L[A.length + i] = B[i] := by
      change (A ++ B)[A.length + i] = B[i]
      rw [List.getElem_append_right (by omega)]
      simp
    rw [← he, hget _ hiL]
    exact htB (by omega) hiL

private theorem capHalfStep_circle (z : Circle) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    capHalfStep σ 1 (z : ℂ) =
      if 0 ≤ σ * (z : ℂ).im then (z : ℂ) else ⟨(z : ℂ).re, 0⟩ := by
  have hz : ‖(z : ℂ)‖ = 1 := Circle.norm_coe _
  have hsq : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
    have hn := Complex.normSq_eq_norm_sq (z : ℂ)
    rw [Complex.normSq_apply, hz] at hn
    nlinarith
  have hroot : Real.sqrt (1 - (z : ℂ).re ^ 2) = |(z : ℂ).im| := by
    rw [show 1 - (z : ℂ).re ^ 2 = (z : ℂ).im ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  rcases hσ with rfl | rfl
  · simp only [one_mul]
    split_ifs with h <;> apply Complex.ext
    · rfl
    · change ((z : ℂ).im + 1 * 1 * Real.sqrt (1 - (z : ℂ).re ^ 2)) / (1 + (1 : ℝ) ^ 2) = _
      rw [hroot, abs_of_nonneg h]
      ring
    · rfl
    · change ((z : ℂ).im + 1 * 1 * Real.sqrt (1 - (z : ℂ).re ^ 2)) / (1 + (1 : ℝ) ^ 2) = 0
      rw [hroot, abs_of_nonpos (le_of_not_ge h)]
      ring
  · simp only [neg_one_mul, neg_nonneg]
    split_ifs with h <;> apply Complex.ext
    · rfl
    · change ((z : ℂ).im + 1 * (-1) * Real.sqrt (1 - (z : ℂ).re ^ 2)) / (1 + (1 : ℝ) ^ 2) = _
      rw [hroot, abs_of_nonpos h]
      ring
    · rfl
    · change ((z : ℂ).im + 1 * (-1) * Real.sqrt (1 - (z : ℂ).re ^ 2)) / (1 + (1 : ℝ) ^ 2) = 0
      rw [hroot, abs_of_nonneg (le_of_not_ge h)]
      ring

private theorem angles_of_two_blocks {L M : List V} {θ : V → ℝ}
    (hL : L.Pairwise fun a b => θ a < θ b) (hM : M.Pairwise fun a b => θ a < θ b)
    (hl : ∀ v ∈ L, 0 < θ v ∧ θ v < Real.pi)
    (hm : ∀ v ∈ M, Real.pi < θ v ∧ θ v < 2 * Real.pi) :
    IsValidAngle (L ++ M) θ := by
  have hlm : (L ++ M).Pairwise fun a b => θ a < θ b :=
    List.pairwise_append.mpr ⟨hL, hM, fun a ha b hb => (hl a ha).2.trans (hm b hb).1⟩
  refine ⟨fun i j hi hj hij => List.pairwise_iff_getElem.mp hlm i j hi hj hij, ?_⟩
  intro i hi
  have hp (a : V) (ha : a ∈ L ++ M) : 0 < θ a ∧ θ a < 2 * Real.pi := by
    rcases List.mem_append.mp ha with ha | ha
    · have h := hl a ha
      exact ⟨h.1, by linarith [h.2, Real.pi_pos]⟩
    · have h := hm a ha
      exact ⟨by linarith [h.1, Real.pi_pos], h.2⟩
  linarith [(hp _ (List.getElem_mem hi)).2,
    (hp _ (List.getElem_mem (Nat.zero_lt_of_lt hi))).1]

private theorem angles_agree_on_disc {Ω : CyclicPerm V} {H : Set EuclideanPlane}
    {φ : Circle ≃ₜ H} {L : List V} (hL : Ω.IsClockwiseSeq L)
    (hbar : {v | v ∈ L} = Ω.bar)
    {θ : V → ℝ} (hθ : IsValidAngle L θ) {p : V → EuclideanPlane}
    (hp : ∀ v ∈ Ω.bar, (φ (Circle.exp (θ v))).val = p v) :
    AgreesWithOArcHomeo p Ω H φ := by
  refine ⟨fun v hv => hp v hv ▸ (φ _).property, fun a b c habc => ?_⟩
  have horbit := orbit_of_full_clockwise hL hbar (by
    rintro rfl
    have ha := (Ω.isClockwise3_iff.mp habc).2.2.2.1
    rw [← hbar] at ha
    exact List.not_mem_nil ha)
  exact exists_angles_of_isClockwise3 horbit hθ (T := fun v => {p v})
    (f := fun t => (φ (Circle.exp t)).val) (fun t => by simp only [circle_exp_add_two_pi])
    (fun v hv => hp v (hbar ▸ hv)) habc

private theorem angles_mark_injective {Ω : CyclicPerm V} {H : Set EuclideanPlane}
    {φ : Circle ≃ₜ H} {L : List V} (hL : Ω.IsClockwiseSeq L)
    (hbar : {v | v ∈ L} = Ω.bar)
    {θ : V → ℝ} (hθ : IsValidAngle L θ) {p : V → EuclideanPlane}
    (hp : ∀ v ∈ Ω.bar, (φ (Circle.exp (θ v))).val = p v) :
    InjOn p Ω.bar := by
  intro a ha b hb he
  have horbit := orbit_of_full_clockwise hL hbar (by
    rintro rfl
    rw [← hbar] at ha
    exact List.not_mem_nil ha)
  apply injOn_circle_exp_of_isValidAngle horbit hθ ha hb
  exact congrArg Subtype.val (φ.injective (Subtype.ext ((hp a ha).trans (he.trans (hp b hb).symm))))

/-- Realise a rural cap separated from the retained outer vertices by an
ordered interface. The two boundary orders use opposite directions
along the interface, as required by the two sides of the common chord. -/
theorem rural_neighborhood_of_split_cap {N : Neighborhood V E} {A : Society V E}
    (hA : A.IsRuralSociety) (hAN : A.G ≤ N.G) {L K M : List V}
    (hcap : A.Ω.IsClockwiseSeq (L ++ K.reverse)) (hcapBar : {v | v ∈ L ++ K.reverse} = A.Ω.bar)
    (houter : N.Ω.IsClockwiseSeq (L ++ M)) (houterBar : {v | v ∈ L ++ M} = N.Ω.bar)
    (hinner : N.Ω₀.IsClockwiseSeq (K ++ M)) (hinnerBar : {v | v ∈ K ++ M} = N.Ω₀.bar)
    (hV : V(N.G) = V(A.G) ∪ {v | v ∈ M}) (hE : E(N.G) = E(A.G))
    (hdis : Disjoint V(A.G) {v | v ∈ M}) : N.IsRural := by
  classical
  let D := ClosedUnitDisc
  let C := complexPlane '' halfD 1
  let I := complexPlane '' halfD (-1)
  let φ := circleHomeomorphSubBdClosedUnitDisc
  obtain ⟨ψ, hψ, hψp⟩ := exists_capHalfCoordinates 1 (Or.inl rfl)
  obtain ⟨ξ, hξ, hξp⟩ := exists_capHalfCoordinates (-1) (Or.inr rfl)
  obtain ⟨θ, hθ, hθL, hθM⟩ := exists_split_angles houter.1
  obtain ⟨δ, hδ, hδK, _⟩ := exists_split_angles hinner.1
  let α (v : V) := if v ∈ K then 2 * Real.pi - δ v else θ v
  let β (v : V) := if v ∈ K then δ v else θ v
  have noK_L {v : V} (hv : v ∈ L) : v ∉ K := fun h =>
    (List.nodup_append.mp hcap.1).2.2 v hv v (List.mem_reverse.mpr h) rfl
  have noK_M {v : V} (hv : v ∈ M) : v ∉ K := fun h =>
    (List.nodup_append.mp hinner.1).2.2 v h v hv rfl
  have hpθ : (L ++ M).Pairwise fun v w => θ v < θ w :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => hθ.1 i j hi hj hij
  have hpδ : (K ++ M).Pairwise fun v w => δ v < δ w :=
    List.pairwise_iff_getElem.mpr fun i j hi hj hij => hδ.1 i j hi hj hij
  have hα : IsValidAngle (L ++ K.reverse) α := by
    apply angles_of_two_blocks
    · exact (List.pairwise_append.mp hpθ).1.imp_of_mem fun ha hb h =>
        by simpa only [α, ite_eq_right (noK_L ha), ite_eq_right (noK_L hb)] using h
    · rw [List.pairwise_reverse]
      exact (List.pairwise_append.mp hpδ).1.imp_of_mem fun ha hb h =>
        by simp only [α, ite_eq_left ha, ite_eq_left hb]; linarith
    · intro v hv
      simpa only [α, ite_eq_right (noK_L hv)] using hθL v hv
    · intro v hv
      have hv' := List.mem_reverse.mp hv
      obtain ⟨hp, hq⟩ := hδK v hv'
      simp only [α, ite_eq_left hv']
      exact ⟨by linarith, by linarith⟩
  have hβ : IsValidAngle (K ++ M) β := by
    apply angles_of_two_blocks
    · exact (List.pairwise_append.mp hpδ).1.imp_of_mem fun ha hb h =>
        by simpa only [β, ite_eq_left ha, ite_eq_left hb] using h
    · exact (List.pairwise_append.mp hpθ).2.1.imp_of_mem fun ha hb h =>
        by simpa only [β, ite_eq_right (noK_M ha), ite_eq_right (noK_M hb)] using h
    · intro v hv
      simpa only [β, ite_eq_left hv] using hδK v hv
    · intro v hv
      simpa only [β, ite_eq_right (noK_M hv)] using hθM v hv
  let p (v : V) : EuclideanPlane :=
    if v ∈ K then (ξ (Circle.exp (δ v))).val else (φ (Circle.exp (θ v))).val
  have rexp (r : ℝ) : ((Circle.exp r : Circle) : ℂ).re = Real.cos r := by simp [Circle.coe_exp]
  have iexp (r : ℝ) : ((Circle.exp r : Circle) : ℂ).im = Real.sin r := by simp [Circle.coe_exp]
  have negsin {r : ℝ} (h₁ : Real.pi < r) (h₂ : r < 2 * Real.pi) : Real.sin r < 0 := by
    rw [show r = r - Real.pi + Real.pi by ring, Real.sin_add_pi]
    exact neg_neg_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  have hLpos {v : V} (hv : v ∈ L) : 0 < (complexPlane.symm (p v)).im := by
    rw [show p v = _ from ite_eq_right (noK_L hv)]
    change 0 < (complexPlane.symm (complexPlane (Circle.exp (θ v) : ℂ))).im
    rw [complexPlane.symm_apply_apply, iexp]
    exact Real.sin_pos_of_pos_of_lt_pi (hθL v hv).1 (hθL v hv).2
  have hMneg {v : V} (hv : v ∈ M) : (complexPlane.symm (p v)).im < 0 := by
    rw [show p v = _ from ite_eq_right (noK_M hv)]
    change (complexPlane.symm (complexPlane (Circle.exp (θ v) : ℂ))).im < 0
    rw [complexPlane.symm_apply_apply, iexp]
    exact negsin (hθM v hv).1 (hθM v hv).2
  have hpK {v : V} (hv : v ∈ K) : p v = complexPlane ⟨Real.cos (δ v), 0⟩ := by
    rw [show p v = (ξ (Circle.exp (δ v))).val from ite_eq_left hv, hξp]
    congr 1
    rw [capHalfStep_circle _ _ (Or.inr rfl), iexp, rexp]
    exact ite_eq_right (by have h := Real.sin_pos_of_pos_of_lt_pi (hδK v hv).1 (hδK v hv).2; linarith)
  have hKD {v : V} (hv : v ∈ K) : p v ∉ subBd D := by
    rw [hpK hv, show subBd D = UnitCircle from subBd_closedUnitDisc_eq_unitCircle, UnitCircle]
    intro h
    have hcos : ‖(⟨Real.cos (δ v), 0⟩ : ℂ)‖ = 1 := by
      rwa [Metric.mem_sphere, dist_zero_right, LinearIsometryEquiv.norm_map] at h
    have hs := Real.sin_pos_of_pos_of_lt_pi (hδK v hv).1 (hδK v hv).2
    have hsq := Complex.normSq_eq_norm_sq (⟨Real.cos (δ v), 0⟩ : ℂ)
    rw [Complex.normSq_apply, hcos] at hsq
    change Real.cos (δ v) * Real.cos (δ v) + 0 * 0 = (1 : ℝ) ^ 2 at hsq
    nlinarith [Real.sin_sq_add_cos_sq (δ v)]
  have out {v : V} (hv : v ∈ N.Ω.bar) : (φ (Circle.exp (θ v))).val = p v := by
    have hh : v ∈ L ∨ v ∈ M := List.mem_append.mp
      (show v ∈ {v | v ∈ L ++ M} from houterBar.symm ▸ hv)
    rw [show p v = _ from ite_eq_right (hh.elim noK_L noK_M)]
  have upper {v : V} (hv : v ∈ A.Ω.bar) : (ψ (Circle.exp (α v))).val = p v := by
    rcases List.mem_append.mp (show v ∈ {v | v ∈ L ++ K.reverse} from hcapBar.symm ▸ hv) with h | h
    · rw [show α v = θ v from ite_eq_right (noK_L h), hψp, capHalfStep_circle _ _ (Or.inl rfl)]
      rw [ite_eq_left (by rw [one_mul, iexp]; exact (Real.sin_pos_of_pos_of_lt_pi (hθL v h).1 (hθL v h).2).le)]
      exact out (houterBar ▸ List.mem_append_left _ h)
    · have hk := List.mem_reverse.mp h
      rw [show α v = 2 * Real.pi - δ v from ite_eq_left hk, hψp, hpK hk]
      congr 1
      rw [capHalfStep_circle _ _ (Or.inl rfl), one_mul, iexp, rexp,
        Real.sin_sub, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
      have hh := Real.sin_pos_of_pos_of_lt_pi (hδK v hk).1 (hδK v hk).2
      split_ifs with ht
      · linarith
      · congr 1
        ring
  have lower {v : V} (hv : v ∈ N.Ω₀.bar) : (ξ (Circle.exp (β v))).val = p v := by
    rcases List.mem_append.mp (show v ∈ {v | v ∈ K ++ M} from hinnerBar.symm ▸ hv) with h | h
    · rw [show β v = δ v from ite_eq_left h, show p v = _ from ite_eq_left h]
    · rw [show β v = θ v from ite_eq_right (noK_M h), hξp, capHalfStep_circle _ _ (Or.inr rfl)]
      rw [ite_eq_left (by rw [neg_one_mul, neg_nonneg, iexp]; exact (negsin (hθM v h).1 (hθM v h).2).le)]
      exact out (houterBar ▸ List.mem_append_right _ h)
  have hagO := angles_agree_on_disc houter houterBar hθ (fun _ => out)
  have hagA := angles_agree_on_disc hcap hcapBar hα (fun _ => upper)
  have hagI := angles_agree_on_disc hinner hinnerBar hβ (fun _ => lower)
  have hpinjA := angles_mark_injective hcap hcapBar hα (fun _ => upper)
  have hpinjO := angles_mark_injective houter houterBar hθ (fun _ => out)
  have hD : IsClosedDisc D := ⟨Homeomorph.refl _⟩
  have hhalf {σ : ℝ} (hσ : σ ≠ 0) :
      IsClosedDisc (complexPlane '' halfD σ) ∧
      discBd (complexPlane '' halfD σ) = complexPlane '' discBd (halfD σ) :=
    (isClosedDisc_halfD hσ).1.image complexPlane.continuous.continuousOn
      complexPlane.symm.continuous.continuousOn (fun z _ => complexPlane.symm_apply_apply z)
  have hC : IsClosedDisc C := (hhalf one_ne_zero).1
  have hI : IsClosedDisc I := (hhalf (by norm_num : (-1 : ℝ) ≠ 0)).1
  have inD (σ : ℝ) : complexPlane '' halfD σ ⊆ D := by
    rintro _ ⟨z, hz, rfl⟩
    simpa [D, ClosedUnitDisc, Metric.mem_closedBall, dist_zero_right] using hz.1
  have sign {σ : ℝ} {x : EuclideanPlane} (hx : x ∈ complexPlane '' halfD σ) :
      0 ≤ σ * (complexPlane.symm x).im := by
    obtain ⟨z, hz, rfl⟩ := hx
    simpa using hz.2
  have onSeam {σ : ℝ} (hσ : σ ≠ 0) {x : EuclideanPlane}
      (hx : x ∈ complexPlane '' halfD σ) (h0 : (complexPlane.symm x).im = 0) :
      x ∈ subBd (complexPlane '' halfD σ) := by
    rw [subBd_eq_discBd_plane (hhalf hσ).1, (hhalf hσ).2, (isClosedDisc_halfD hσ).2]
    obtain ⟨z, hz, rfl⟩ := hx
    exact mem_image_of_mem _ (Or.inr ⟨hz.1, by simpa using h0⟩)
  let F := Graph.noEdge {v | v ∈ M} E
  have hF : F ≤ N.G := noEdge_le_iff.mpr (hV.symm ▸ subset_union_right)
  have hMouter {v : V} (hv : v ∈ M) : v ∈ N.Ω.bar :=
    houterBar ▸ List.mem_append_right _ hv
  have hMinner {v : V} (hv : v ∈ M) : v ∈ N.Ω₀.bar :=
    hinnerBar ▸ List.mem_append_right _ hv
  have hLcap {v : V} (hv : v ∈ L) : v ∈ A.Ω.bar :=
    hcapBar ▸ List.mem_append_left _ hv
  have hKcap {v : V} (hv : v ∈ K) : v ∈ A.Ω.bar :=
    hcapBar ▸ List.mem_append_right _ (List.mem_reverse.mpr hv)
  obtain ⟨_, _, _, hAr⟩ := hA
  obtain ⟨P, hclean, _, _⟩ := hAr.exists_clean
  obtain ⟨η, hη, hagη⟩ := P.agrees_Δ
  have hag := agreesWithOArcHomeo_of_drawingAgreesWithOArcHomeo P.Γ A.bar_subset
    (fun v hv => (vertexEquiv_eq_vertexPt P.Γ ⟨v, hv⟩).symm) hagη
  obtain ⟨f, hf, hmatch, _⟩ := exists_plane_alignment P.isClosedDisc_Δ hC hη hψ hag hagA
    ((vertexPt_injOn P.Γ).mono A.bar_subset) hpinjA
  have hPΔ : P.Γ.drawing.U ⊆ P.Δ := P.U_subset.trans sdiff_subset
  have hcompact := P.isClosedDisc_Δ.isCompact.of_isClosed_subset P.Γ.drawing.isClosed_U hPΔ
  obtain ⟨ΓA, hUA, _, hνA, _, _, _⟩ :=
    GraphDrawing.transportOn P.Γ hcompact f.continuous.continuousOn f.injective.injOn
  have hAC : ΓA.drawing.U ⊆ C := hUA ▸ hf ▸ image_mono hPΔ
  have hAbd : ΓA.drawing.U ∩ subBd C ⊆ p '' A.Ω.bar := by
    have hsub : f '' subBd P.Δ = subBd C := by
      obtain ⟨hd, hb⟩ := GM19.homeo_image_disc f P.isClosedDisc_Δ
      rw [subBd_eq_discBd_plane P.isClosedDisc_Δ, ← hb, ← subBd_eq_discBd_plane hd, hf]
    rw [hUA, ← hsub, ← image_inter f.injective, hclean]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp hx
    rw [vertexSet_eq_vertexPt P.Γ (A.bar_subset hv), mem_singleton_iff] at hxv
    exact ⟨v, hv, hxv.symm ▸ (hmatch v hv).symm⟩
  obtain ⟨ΓF, hUF, hνF⟩ := GraphDrawing.of_edgeless (G := F) (ν := p)
    M.finite_toSet rfl (hpinjO.mono fun _ h => hMouter h)
  let ν (v : V) := if v ∈ V(A.G) then f (vertexPt P.Γ v) else p v
  have hν₁ {v : V} (hv : v ∈ V(A.G)) : ν v = f (vertexPt P.Γ v) := ite_eq_left hv
  have hν₂ {v : V} (hv : v ∈ M) : ν v = p v := ite_eq_right fun h => Set.disjoint_left.mp hdis h hv
  have hνA' (v : V(A.G)) : (ΓA.iso.vertexEquiv v).val = ν v := by
    rw [hνA v, vertexEquiv_eq_vertexPt P.Γ, hν₁ v.property]
  have hνF' (v : V(F)) : (ΓF.iso.vertexEquiv v).val = ν v := by
    rw [hνF v, hν₂ (show v.val ∈ M from v.property)]
  have hνU {v : V} (hv : v ∈ V(A.G)) : ν v ∈ ΓA.drawing.U :=
    hνA' ⟨v, hv⟩ ▸ ΓA.drawing.V_subset_U (ΓA.iso.vertexEquiv ⟨v, hv⟩).property
  have hνC {v : V} (hv : v ∈ V(A.G)) : 0 ≤ (complexPlane.symm (ν v)).im := by
    simpa using sign (hAC (hνU hv))
  have hinj : InjOn ν V(N.G) := by
    intro u hu v hv he
    rcases (hV ▸ hu : u ∈ V(A.G) ∪ {v | v ∈ M}) with hu | hu <;>
      rcases (hV ▸ hv : v ∈ V(A.G) ∪ {v | v ∈ M}) with hv | hv
    · exact vertexPt_injOn P.Γ hu hv (f.injective (by simpa only [hν₁ hu, hν₁ hv] using he))
    · exact (not_lt_of_ge (hν₂ hv ▸ he ▸ hνC hu) (hMneg hv)).elim
    · exact (not_lt_of_ge (hν₂ hu ▸ he.symm ▸ hνC hv) (hMneg hu)).elim
    · exact hpinjO (hMouter hu) (hMouter hv) (by simpa only [hν₂ hu, hν₂ hv] using he)
  obtain ⟨Γ, hU, hν⟩ := GraphDrawing.glue hAN hF hV.symm
    (by rw [hE]; change _ ∪ (∅ : Set E) = _; exact union_empty _)
    (disjoint_empty _) hinj ΓA ΓF hνA' hνF' (by
      rintro x ⟨hx, hy⟩
      rw [hUF] at hy
      obtain ⟨v, hv, rfl⟩ := hy
      have h := sign (hAC hx)
      exact (not_lt_of_ge (by simpa using h) (hMneg hv)).elim)
  have hνset {v : V} (hv : v ∈ V(N.G)) : graphDrawingVertexSet Γ v = {ν v} := by
    rw [graphDrawingVertexSet_eq_singleton Γ hv, hν ⟨v, hv⟩]
  have markA {v : V} (hv : v ∈ A.Ω.bar) : ν v = p v :=
    (hν₁ (A.bar_subset hv)).trans (hmatch v hv)
  have markO {v : V} (hv : v ∈ N.Ω.bar) : ν v = p v :=
    (List.mem_append.mp (show v ∈ {v | v ∈ L ++ M} from houterBar.symm ▸ hv)).elim
      (fun h => markA (hLcap h)) hν₂
  have markI {v : V} (hv : v ∈ N.Ω₀.bar) : ν v = p v :=
    (List.mem_append.mp (show v ∈ {v | v ∈ K ++ M} from hinnerBar.symm ▸ hv)).elim
      (fun h => markA (hKcap h)) hν₂
  have hiD : I ⊆ D := inD (-1)
  have hCd : C ⊆ D := inD 1
  have hUs : Γ.drawing.U ⊆ D \ interior I := by
    rw [hU]
    rintro x (hx | hx)
    · refine ⟨hCd (hAC hx), fun hi => ?_⟩
      have hs := sign (interior_subset hi : x ∈ I)
      have hc := sign (hAC hx)
      have h0 : (complexPlane.symm x).im = 0 := by linarith
      have hbd := onSeam (by norm_num : (-1 : ℝ) ≠ 0) (interior_subset hi : x ∈ I) h0
      rw [subBd_eq_diff_interior_of_isClosed hI.isCompact.isClosed] at hbd
      exact hbd.2 hi
    · rw [hUF] at hx
      obtain ⟨v, hv, rfl⟩ := hx
      have h := hagI.1 v (hMinner hv)
      rw [subBd_eq_diff_interior_of_isClosed hI.isCompact.isClosed] at h
      exact ⟨hiD h.1, h.2⟩
  have outer' (v : V) (hv : v ∈ V(N.G)) : ν v ∈ subBd D ↔ v ∈ N.Ω.bar := by
    refine ⟨fun h => ?_, fun h => markO h ▸ hagO.1 v h⟩
    rcases (hV ▸ hv : v ∈ V(A.G) ∪ {v | v ∈ M}) with hvA | hvM
    · have hvC := inter_subBd_subset_subBd hCd ⟨hAC (hνU hvA), h⟩
      obtain ⟨u, hu, he⟩ := hAbd ⟨hνU hvA, hvC⟩
      have huv := hinj (hAN.vertexSet_mono (A.bar_subset hu)) hv ((markA hu).trans he)
      subst v
      exact (List.mem_append.mp (show u ∈ {v | v ∈ L ++ K.reverse} from hcapBar.symm ▸ hu)).elim
        (fun h => houterBar ▸ List.mem_append_left _ h)
        (fun hk => (hKD (List.mem_reverse.mp hk) (markA hu ▸ h)).elim)
    · exact hMouter hvM
  have inner' (v : V) (hv : v ∈ V(N.G)) : ν v ∈ subBd I ↔ v ∈ N.Ω₀.bar := by
    refine ⟨fun h => ?_, fun h => markI h ▸ hagI.1 v h⟩
    rcases (hV ▸ hv : v ∈ V(A.G) ∪ {v | v ∈ M}) with hvA | hvM
    · have hs := sign (subBd_subset_of_isClosed hI.isCompact.isClosed h)
      have h0 : (complexPlane.symm (ν v)).im = 0 := by linarith [hνC hvA]
      have hvC := onSeam one_ne_zero (hAC (hνU hvA)) h0
      obtain ⟨u, hu, he⟩ := hAbd ⟨hνU hvA, hvC⟩
      have huv := hinj (hAN.vertexSet_mono (A.bar_subset hu)) hv ((markA hu).trans he)
      subst v
      exact (List.mem_append.mp (show u ∈ {v | v ∈ L ++ K.reverse} from hcapBar.symm ▸ hu)).elim
        (fun hl => (ne_of_gt (hLpos hl) (markA hu ▸ h0)).elim)
        (fun hk => hinnerBar ▸ List.mem_append_left _ (List.mem_reverse.mp hk))
    · exact hMinner hvM
  have agrees {Ω : CyclicPerm V} {J : Set EuclideanPlane} {ι : Circle ≃ₜ J}
      (hbar : Ω.bar ⊆ V(N.G)) (hm : ∀ v ∈ Ω.bar, ν v = p v)
      (hh : AgreesWithOArcHomeo p Ω J ι) : DrawingAgreesWithOArcHomeo Γ Ω J ι := by
    have hv (v : V) (h : v ∈ Ω.bar) : graphDrawingVertexSet Γ v = {p v} := by
      rw [hνset (hbar h), hm v h]
    refine ⟨fun v h => hv v h ▸ singleton_subset_iff.mpr (hh.1 v h), fun a b c h => ?_⟩
    obtain ⟨r, s, t, hrs, hst, htr, hr, hs, ht⟩ := hh.2 a b c h
    refine ⟨r, s, t, hrs, hst, htr, ?_, ?_, ?_⟩
    · rw [hv a (h.2.1 a (by simp)), hr]
      exact mem_singleton _
    · rw [hv b (h.2.1 b (by simp)), hs]
      exact mem_singleton _
    · rw [hv c (h.2.1 c (by simp)), ht]
      exact mem_singleton _
  refine ⟨Γ, D, I, hD, hiD, hUs, ?_, ?_,
    ⟨φ, isClockwiseDiscHomeo_closedUnitDisc, agrees N.bar_subset (fun _ => markO) hagO⟩,
    Or.inr ⟨hI, ξ, hξ, agrees N.bar₀_subset (fun _ => markI) hagI⟩⟩
  · intro v hv
    rw [hνset hv, singleton_subset_iff]
    exact outer' v hv
  · intro v hv
    rw [hνset hv, singleton_subset_iff]
    exact inner' v hv

/-- An unattached, vertex-disjoint rural part can be removed when its
outer roots form one interval of the boundary. The retained boundary
has its original order, and its linkage consists of singleton paths. -/
theorem exists_strictly_smaller_ordered_truncation_of_disjoint_rural_cap
    {S A : Society V E} {B : Graph V E} (hsep : IsGraphSeparation S.G A.G B)
    (hdis : Disjoint V(A.G) V(B)) (hA : A.IsRuralSociety)
    (hΩ : S.Ω.IsRestriction V(A.G) A.Ω) (hne : V(A.G).Nonempty)
    {L M : List V} (hLM : S.Ω.IsOrbitList (L ++ M))
    (hL : {v | v ∈ L} = A.Ω.bar) (hM : {v | v ∈ M} = S.Ω.bar ∩ V(B)) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = B ∧ S.Ω.IsRestriction V(A.G)ᶜ W.Ω ∧ V(W.G).ncard < V(S.G).ncard := by
  classical
  let Y := S.Ω.bar ∩ V(B)
  let Ω' := S.Ω.restrict Y inter_subset_left
  have hY : Ω'.bar = Y := S.Ω.restrict_bar inter_subset_left
  let W : Society V E := ⟨B, Ω', S.finite_V.subset hsep.2.1.vertexSet_mono,
    S.finite_E.subset hsep.2.1.edgeSet_mono, hY.symm ▸ inter_subset_right⟩
  have hb : W.Ω.bar = Y := hY
  have hWΩ : S.Ω.IsRestriction Y W.Ω := S.Ω.isRestriction_restrict inter_subset_left
  have hWs : S.Ω.IsRestriction V(A.G)ᶜ W.Ω := by
    refine ⟨hb.trans (subset_antisymm ?_ ?_), hWΩ.2⟩
    · rintro v ⟨hv, hvB⟩
      exact ⟨hv, fun hvA => Set.disjoint_left.mp hdis hvA hvB⟩
    · rintro v ⟨hv, hvA⟩
      exact ⟨hv, (show v ∈ V(A.G) ∪ V(B) from hsep.2.2.1.symm ▸ S.bar_subset hv).resolve_left hvA⟩
  have hbar : S.Ω.bar = A.Ω.bar ∪ Y := by
    rw [← hLM.2.2.1]
    ext v
    change (v ∈ L ++ M) ↔ v ∈ A.Ω.bar ∪ Y
    rw [List.mem_append]
    exact or_congr (show v ∈ {a | a ∈ L} ↔ v ∈ A.Ω.bar by rw [hL])
      (show v ∈ {a | a ∈ M} ↔ v ∈ Y by rw [hM])
  let F := Graph.noEdge Y E
  have hF : F ≤ S.G := noEdge_le_iff.mpr (inter_subset_right.trans hsep.2.1.vertexSet_mono)
  let G := subgraphUnion S.G A.G F
  have hG : G ≤ S.G := subgraphUnion_le hsep.1 hF
  have hGA : A.G ≤ G := le_subgraphUnion_left hsep.1 hF
  have hGF : F ≤ G := le_subgraphUnion_right hsep.1 hF
  have hGV : V(G) = V(A.G) ∪ Y := vertexSet_subgraphUnion _ _ _
  have hGE : E(G) = E(A.G) := by
    rw [edgeSet_subgraphUnion hsep.1 hF]
    exact union_empty _
  let N : Neighborhood V E := ⟨G, S.Ω, Ω', S.finite_V.subset hG.vertexSet_mono,
    S.finite_E.subset hG.edgeSet_mono,
    hbar.symm ▸ hGV.symm ▸ union_subset_union A.bar_subset Subset.rfl,
    hY.symm ▸ hGV.symm ▸ subset_union_right⟩
  have hVN : V(W.G) ∩ V(N.G) = W.Ω.bar := by
    change V(B) ∩ V(G) = Ω'.bar
    rw [hGV, hY, inter_union_distrib_left, hdis.symm.inter_eq, empty_union]
    exact inter_eq_right.mpr inter_subset_right
  have hcomp : S.IsComposition W N := by
    refine ⟨⟨⟨hsep.2.1, hG, ?_, ?_, ?_⟩, N.bar_subset⟩, rfl, rfl, hVN.symm⟩
    · change V(B) ∪ V(G) = V(S.G)
      rw [hGV, ← union_assoc, union_comm V(B), hsep.2.2.1]
      exact union_eq_left.mpr (inter_subset_right.trans hsep.2.1.vertexSet_mono)
    · change E(B) ∪ E(G) = E(S.G)
      rw [hGE, union_comm, hsep.2.2.2.1]
    · change Disjoint E(B) E(G)
      rw [hGE]
      exact hsep.2.2.2.2.symm
  have hcw := clockwise_of_orbit hLM
  have hleft : S.Ω.IsClockwiseSeq L := hcw.sublist (List.sublist_append_left L M)
  have hright : S.Ω.IsClockwiseSeq M := hcw.sublist (List.sublist_append_right L M)
  have hrural : N.IsRural := by
    apply rural_neighborhood_of_split_cap hA hGA (L := L) (K := []) (M := M)
    · simpa using hΩ.isClockwiseSeq_iff.mpr
        ⟨fun v hv => hL ▸ hv, hleft⟩
    · simpa using hL
    · exact hcw
    · exact hLM.2.2.1
    · simpa using hWΩ.isClockwiseSeq_iff.mpr
        ⟨fun v hv => hb.symm ▸
          (show v ∈ S.Ω.bar ∩ V(B) from hM ▸ (show v ∈ {w | w ∈ M} from hv)), hright⟩
    · simpa using hM.trans hb.symm
    · exact hGV.trans (congrArg (V(A.G) ∪ ·) hM.symm)
    · exact hGE
    · exact hM.symm ▸ hdis.mono_right inter_subset_right
  have hlt : V(B).ncard < V(S.G).ncard := by
    obtain ⟨v, hv⟩ := hne
    exact ncard_lt_ncard
      ⟨hsep.2.1.vertexSet_mono,
        fun h => Set.disjoint_left.mp hdis hv (h (hsep.1.vertexSet_mono hv))⟩ S.finite_V
  refine ⟨W, N, isPlanarTruncation_of_composition hcomp hrural, ?_, rfl, hWs, hlt⟩
  let P (v : V) := if hv : v ∈ Y then walkSubgraph (GraphWalk.nil (S.bar_subset hv.1)) else B
  have hpV (v : V) (hv : v ∈ Y) : V(P v) = {v} := by
    rw [show P v = _ from dite_eq_left hv]
    simp [vertexSet_walkSubgraph, GraphWalk.support]
  refine ⟨id, P, ?_, ?_, ?_⟩
  · intro v hv
    have hv' := hb ▸ hv
    refine ⟨hv'.1, ?_, ?_, ?_⟩
    · rw [show P v = _ from dite_eq_left hv']
      exact isGraphPathWithEnds_walkSubgraph (List.nodup_singleton v)
    · rw [hpV v hv']
      exact inter_eq_left.mpr (singleton_subset_iff.mpr hv'.2)
    · rw [hpV v hv']
      exact inter_eq_left.mpr (singleton_subset_iff.mpr hv'.1)
  · intro u hu v hv hn
    rw [hpV u (hb ▸ hu), hpV v (hb ▸ hv), disjoint_singleton]
    exact hn
  · intro l hl
    simpa using (hWΩ.isClockwiseSeq_iff (L := l)).trans (and_iff_right hl)

/-- With no strict attachment, restoring the deleted vertices leaves a
separation with the same interface. Edges of the cap joining interface
vertices stay on its side of the separation. -/
theorem unattached_cap_separation {S T : Society V E} {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) {A B : Graph V E}
    (hsep : IsGraphSeparation T.G A B)
    (hattach : regionInteriorAttachments S A B Z = ∅) :
    IsGraphSeparation S.G A
      ((deleteVertices S.G (V(A) \ V(B))).deleteEdges E(A)) := by
  let C := deleteVertices S.G (V(A) \ V(B))
  have hA : A ≤ S.G := hsep.1.trans (hTG ▸ deleteVertices_le _ _)
  have hAZ {v : V} (hv : v ∈ V(A)) : v ∉ Z := (hTG ▸ hsep.1.vertexSet_mono hv :
    v ∈ V(deleteVertices S.G Z)).2
  have inside {e : E} {a b : V} (he : S.G.IsLink e a b) (ha : a ∈ V(A) \ V(B)) :
      A.IsLink e a b := by
    have hbZ : b ∉ Z := by
      intro hb
      have hh : b ∈ regionInteriorAttachments S A B Z :=
        ⟨hb, a, ha, e, he⟩
      exact (hattach ▸ hh : b ∈ (∅ : Set V)).elim
    have heT : T.G.IsLink e a b := hTG.symm ▸ (deleteVertices_isLink _ _).mpr ⟨he, hAZ ha.1, hbZ⟩
    have hm : e ∈ E(A) ∪ E(B) := hsep.2.2.2.1.symm ▸ heT.edge_mem
    exact (hsep.1.isLink_iff (hm.resolve_right (fun heB =>
      ha.2 ((hsep.2.1.isLink_iff heB).mpr heT).left_mem))).mpr heT
  have hC : C.deleteEdges E(A) ≤ S.G := deleteEdges_le.trans (deleteVertices_le _ _)
  refine ⟨hA, hC, ?_, ?_, ?_⟩
  · refine (union_subset hA.vertexSet_mono hC.vertexSet_mono).antisymm ?_
    intro v hv
    by_cases ha : v ∈ V(A)
    · exact Or.inl ha
    · exact Or.inr ⟨hv, fun hh => ha hh.1⟩
  · refine (union_subset hA.edgeSet_mono hC.edgeSet_mono).antisymm ?_
    intro e he
    by_cases heA : e ∈ E(A)
    · exact Or.inl heA
    obtain ⟨a, b, hab⟩ := S.G.exists_isLink_of_mem_edgeSet he
    refine Or.inr ⟨((deleteVertices_isLink _ _).mpr ⟨hab, ?_, ?_⟩).edge_mem, heA⟩
    · exact fun ha => heA (inside hab ha).edge_mem
    · exact fun hb => heA (inside hab.symm hb).edge_mem
  · apply Set.disjoint_left.mpr
    exact fun _ heA heC => heC.2 heA

private theorem disjoint_cap_separation {S T : Society V E} {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) {A B : Graph V E}
    (hsep : IsGraphSeparation T.G A B) (hdis : Disjoint V(A) V(B))
    (hattach : regionInteriorAttachments S A B Z = ∅) :
    IsGraphSeparation S.G A (deleteVertices S.G V(A)) := by
  have h := unattached_cap_separation hTG hsep hattach
  rw [sdiff_eq_left.mpr hdis] at h
  have he : (deleteVertices S.G V(A)).deleteEdges E(A) = deleteVertices S.G V(A) := by
    refine (Compatible.of_le_le (G := deleteVertices S.G V(A)) deleteEdges_le le_rfl).ext
      (vertexSet_deleteEdges _ _) ?_
    refine sdiff_eq_left.mpr (Set.disjoint_left.mpr fun e he heA => ?_)
    obtain ⟨a, b, hl⟩ := A.exists_isLink_of_mem_edgeSet heA
    have hl' := ((deleteVertices_le S.G V(A)).isLink_iff he).mpr (hl.mono h.1)
    exact ((deleteVertices_isLink _ _).mp hl').2.1 hl.left_mem
  rwa [he] at h

/-- The cap side of a minimum separation links its whole interface to
the original boundary. All original boundary vertices retained on the
other side can use singleton paths in the same linkage. -/
theorem OrderedMinimumBumpRegions.linkage_across_cap {S T : Society V E}
    {Z : Set V} {k r : ℕ} (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) :
    let W := V(S.G) \ (V(R.left i) \ V(R.right i))
    let Y := W ∩ (V(R.left i) ∪ S.Ω.bar)
    ∃ (f : V → V) (P : V → Graph V E),
      (∀ v ∈ Y, f v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P v) v (f v) ∧
        V(P v) ∩ W = {v} ∧ V(P v) ∩ S.Ω.bar = {f v} ∧
        (v ∈ S.Ω.bar → f v = v)) ∧
      Y.Pairwise (fun v w => Disjoint V(P v) V(P w)) := by
  classical
  dsimp only
  let A := R.left i
  let B := R.right i
  let W := V(S.G) \ (V(A) \ V(B))
  let Y := W ∩ (V(A) ∪ S.Ω.bar)
  let D := V(B) ∩ (V(A) ∪ T.Ω.bar)
  have hTS : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have hsep := R.separation i
  obtain ⟨g, L, hL, hd⟩ := exterior_linkage_of_minimum_separation
    (IsGraphSeparation.symm hsep) (R.complement_right i) (R.roots_left i) (R.roots_boundary i)
    (fun G H hs hG hH => by
      rw [inter_comm V(B), inter_comm V(G)]
      exact R.minimum i H G (IsGraphSeparation.symm hs) hH hG)
  have hAW {v : V} (hv : v ∈ W) (ha : v ∈ V(A)) : v ∈ V(B) := by
    by_contra hb
    exact hv.2 ⟨ha, hb⟩
  have hD {v : V} (hv : v ∈ Y) (hb : v ∉ S.Ω.bar) : v ∈ D := by
    have ha := hv.2.resolve_right hb
    exact ⟨hAW hv.1 ha, Or.inl ha⟩
  have hex (v : V) (hv : v ∈ Y) : ∃ (u : V) (Q : Graph V E), u ∈ S.Ω.bar ∧
      IsGraphPathWithEnds S.G Q v u ∧ V(Q) ∩ W = {v} ∧ V(Q) ∩ S.Ω.bar = {u} ∧
      (v ∈ S.Ω.bar → u = v ∧ V(Q) = {v}) ∧ (v ∉ S.Ω.bar → Q ≤ L v) := by
    by_cases hb : v ∈ S.Ω.bar
    · let Q := walkSubgraph (GraphWalk.nil (S.bar_subset hb))
      have hQ : V(Q) = {v} := by simp [Q, vertexSet_walkSubgraph, GraphWalk.support]
      refine ⟨v, Q, hb, isGraphPathWithEnds_walkSubgraph (List.nodup_singleton v),
        ?_, ?_, fun _ => ⟨rfl, hQ⟩, fun hn => (hn hb).elim⟩
      · rw [hQ]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hv.1)
      · rw [hQ]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hb)
    · obtain ⟨hg, hp, hcut⟩ := hL v (hD hv hb)
      obtain ⟨u, hu, Q, hQL, hQ, hQbar, _⟩ := hp.exists_first_hit
        (show (V(L v) ∩ S.Ω.bar).Nonempty from ⟨g v, hp.right_mem, hΩ.bar_subset hg⟩)
      refine ⟨u, Q, hu.2, hQ.mono (hp.le.trans hTS), ?_, hQbar,
        fun hv' => (hb hv').elim, fun _ => hQL⟩
      refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hQ.left_mem, hv.1⟩)
      rintro w ⟨hwQ, hw⟩
      have hwL := hQL.vertexSet_mono hwQ
      have hwB : w ∈ V(B) :=
        (hsep.2.2.1.symm ▸ hp.le.vertexSet_mono hwL : w ∈ V(A) ∪ V(B)).elim (hAW hw) id
      exact hcut ▸ ⟨hwL, hwB⟩
  choose g' P' hP using hex
  let f (v : V) := if hv : v ∈ Y then g' v hv else v
  let P (v : V) := if hv : v ∈ Y then P' v hv else S.G
  have info {v : V} (hv : v ∈ Y) : f v ∈ S.Ω.bar ∧
      IsGraphPathWithEnds S.G (P v) v (f v) ∧ V(P v) ∩ W = {v} ∧ V(P v) ∩ S.Ω.bar = {f v} ∧
      (v ∈ S.Ω.bar → f v = v ∧ V(P v) = {v}) ∧ (v ∉ S.Ω.bar → P v ≤ L v) := by
    simpa only [f, P, dite_eq_left hv] using hP v hv
  refine ⟨f, P, fun v hv => ⟨(info hv).1, (info hv).2.1, (info hv).2.2.1, (info hv).2.2.2.1,
    fun hb => ((info hv).2.2.2.2.1 hb).1⟩, ?_⟩
  intro v hv w hw hne
  have singleton_disjoint {v w : V} (hv : v ∈ Y) (hw : w ∈ Y)
      (hne : v ≠ w) (hb : v ∈ S.Ω.bar) : Disjoint V(P v) V(P w) := by
    rw [((info hv).2.2.2.2.1 hb).2, disjoint_singleton_left]
    intro hvP
    exact hne (mem_singleton_iff.mp ((info hw).2.2.1 ▸ ⟨hvP, hv.1⟩))
  by_cases hvb : v ∈ S.Ω.bar
  · exact singleton_disjoint hv hw hne hvb
  by_cases hwb : w ∈ S.Ω.bar
  · exact (singleton_disjoint hw hv hne.symm hwb).symm
  exact (hd (hD hv hvb) (hD hw hwb) hne).mono
    ((info hv).2.2.2.2.2 hvb).vertexSet_mono ((info hw).2.2.2.2.2 hwb).vertexSet_mono

private theorem exists_ordered_cap_composition {S : Society V E} {A B : Graph V E}
    (hs : IsGraphSeparation S.G A B) {f : V → V} {P : V → Graph V E}
    (hP : ∀ v ∈ V(B) ∩ (V(A) ∪ S.Ω.bar),
      f v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P v) v (f v) ∧
        V(P v) ∩ V(B) = {v} ∧ V(P v) ∩ S.Ω.bar = {f v})
    (hdis : (V(B) ∩ (V(A) ∪ S.Ω.bar)).Pairwise (fun v w => Disjoint V(P v) V(P w))) :
    ∃ (W : Society V E) (N : Neighborhood V E),
      S.IsComposition W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = B ∧ N.G = subgraphUnion S.G A (Graph.noEdge (S.Ω.bar ∩ V(B)) E) ∧
      W.Ω.bar = V(B) ∩ (V(A) ∪ S.Ω.bar) ∧
      ∀ L, (∀ v ∈ L, v ∈ V(B) ∩ (V(A) ∪ S.Ω.bar)) →
        (W.Ω.IsClockwiseSeq L ↔ S.Ω.IsClockwiseSeq (L.map f)) := by
  let Y := V(B) ∩ (V(A) ∪ S.Ω.bar)
  have hf : InjOn f Y := by
    intro v hv w hw he
    by_contra hne
    exact Set.disjoint_left.mp (hdis hv hw hne) (hP v hv).2.1.right_mem
      (he.symm ▸ (hP w hw).2.1.right_mem)
  obtain ⟨Ω', hbar, horder⟩ := exists_boundary_pullback S.Ω
    (S.finite_V.subset (inter_subset_left.trans hs.2.1.vertexSet_mono)) f hf
    (fun v hv => (hP v hv).1)
  let W : Society V E := ⟨B, Ω', S.finite_V.subset hs.2.1.vertexSet_mono,
    S.finite_E.subset hs.2.1.edgeSet_mono, hbar ▸ inter_subset_left⟩
  let F := Graph.noEdge (S.Ω.bar ∩ V(B)) E
  let G := subgraphUnion S.G A F
  have hF : F ≤ S.G := noEdge_le_iff.mpr (inter_subset_left.trans S.bar_subset)
  have hG : G ≤ S.G := subgraphUnion_le hs.1 hF
  have hGV : V(G) = V(A) ∪ (S.Ω.bar ∩ V(B)) := vertexSet_subgraphUnion _ _ _
  have hGE : E(G) = E(A) := (edgeSet_subgraphUnion hs.1 hF).trans (union_empty _)
  have houter : S.Ω.bar ⊆ V(G) := by
    intro v hv
    rcases (hs.2.2.1.symm ▸ S.bar_subset hv : v ∈ V(A) ∪ V(B)) with hvA | hvB
    · exact hGV ▸ Or.inl hvA
    · exact hGV ▸ Or.inr ⟨hv, hvB⟩
  have hinner : V(B) ∩ V(G) = Y := by
    rw [hGV]
    ext v
    constructor
    · rintro ⟨hv, hvA | hvF⟩
      · exact ⟨hv, Or.inl hvA⟩
      · exact ⟨hv, Or.inr hvF.1⟩
    · rintro ⟨hv, hvA | hvΩ⟩
      · exact ⟨hv, Or.inl hvA⟩
      · exact ⟨hv, Or.inr ⟨hvΩ, hv⟩⟩
  let N : Neighborhood V E := ⟨G, S.Ω, Ω', S.finite_V.subset hG.vertexSet_mono,
    S.finite_E.subset hG.edgeSet_mono, houter, hbar.trans hinner.symm ▸ inter_subset_right⟩
  refine ⟨W, N, ?_, ?_, rfl, rfl, hbar, horder⟩
  · refine ⟨⟨⟨hs.2.1, hG, ?_, ?_, ?_⟩, houter⟩, rfl, rfl, hbar.trans hinner.symm⟩
    · change V(B) ∪ V(G) = V(S.G)
      rw [hGV, ← union_assoc, union_comm V(B), hs.2.2.1]
      exact union_eq_left.mpr (inter_subset_left.trans S.bar_subset)
    · change E(B) ∪ E(G) = E(S.G)
      rw [hGE, union_comm, hs.2.2.2.1]
    · change Disjoint E(B) E(G)
      rw [hGE]
      exact hs.2.2.2.2.symm
  · exact ⟨f, P, fun v hv => ⟨(hP v (hbar ▸ hv)).1, (hP v (hbar ▸ hv)).2.1,
      (hP v (hbar ▸ hv)).2.2.1, (hP v (hbar ▸ hv)).2.2.2⟩,
      hbar.symm ▸ hdis, fun L hL => horder L (fun v hv => hbar ▸ hL v hv)⟩

/-- Restore an unattached cap as a composition with the cyclic order
induced by its disjoint linkage to the original boundary. -/
theorem OrderedMinimumBumpRegions.ordered_cap_composition {S T : Society V E}
    {Z : Set V} {k r : ℕ} (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z = ∅) :
    ∃ (W : Society V E) (N : Neighborhood V E),
      S.IsComposition W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = (deleteVertices S.G (V(R.left i) \ V(R.right i))).deleteEdges E(R.left i) ∧
      N.G = subgraphUnion S.G (R.left i) (Graph.noEdge (S.Ω.bar ∩ V(W.G)) E) ∧
      V(W.G).ncard < V(S.G).ncard := by
  classical
  let A := R.left i
  let B := (deleteVertices S.G (V(A) \ V(R.right i))).deleteEdges E(A)
  have hs : IsGraphSeparation S.G A B := unattached_cap_separation hTG (R.separation i) ha
  have hB : V(B) = V(S.G) \ (V(A) \ V(R.right i)) := rfl
  obtain ⟨f, P, hP, hdis⟩ := R.linkage_across_cap i hTG hΩ
  rw [← hB] at hP hdis
  obtain ⟨W, N, hcomp, hlink, hWG, hNG, _, _⟩ :=
    exists_ordered_cap_composition hs (fun v hv => ⟨(hP v hv).1, (hP v hv).2.1,
      (hP v hv).2.2.1, (hP v hv).2.2.2.1⟩) hdis
  refine ⟨W, N, hcomp, hlink, hWG, hWG.symm ▸ hNG, ?_⟩
  rw [hWG]
  obtain ⟨Q, a, _, hQ, hQA, hQB⟩ := R.interior_bump i
  have hleft : a ∈ V(A) \ V(R.right i) :=
    ⟨hQA.vertexSet_mono hQ.1.1.left_mem, fun h => Set.disjoint_left.mp hQB hQ.1.1.left_mem h⟩
  exact ncard_lt_ncard ⟨hs.2.1.vertexSet_mono, fun h =>
    (show a ∉ V(A) \ V(R.right i) from (hB ▸ h (hs.1.vertexSet_mono hleft.1)).2) hleft⟩ S.finite_V

/-- A sole interface vertex off the original boundary can replace the
interval of outer roots of an unattached rural cap. Its place in the
inner order follows from the existing ordered linkage. -/
private theorem OrderedMinimumBumpRegions.strict_truncation_of_drawn_single_gate_cap
    {S T A : Society V E} {Z : Set V} {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z = ∅)
    (hA : A.G = R.left i) (hr : A.IsRuralSociety)
    {w : V} (hw : w ∉ S.Ω.bar) (hgate : V(A.G) ∩ V(R.right i) = {w})
    {L M : List V} (hLM : S.Ω.IsOrbitList (L ++ M))
    (hcap : A.Ω.IsClockwiseSeq (L ++ [w])) (hcapBar : {v | v ∈ L ++ [w]} = A.Ω.bar)
    (hL : {v | v ∈ L} = S.Ω.bar ∩ V(A.G)) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = (deleteVertices S.G (V(A.G) \ V(R.right i))).deleteEdges E(A.G) ∧
      V(W.G).ncard < V(S.G).ncard := by
  classical
  let B := (deleteVertices S.G (V(A.G) \ V(R.right i))).deleteEdges E(A.G)
  let Y := V(B) ∩ (V(A.G) ∪ S.Ω.bar)
  have hB : V(B) = V(S.G) \ (V(A.G) \ V(R.right i)) := rfl
  have hs : IsGraphSeparation S.G A.G B := by
    dsimp only [B]
    rw [hA]
    exact unattached_cap_separation hTG (R.separation i) ha
  have hAB : V(A.G) ∩ V(B) = {w} := by
    rw [← hgate, hB]
    ext v
    constructor
    · rintro ⟨hvA, hvB⟩
      exact ⟨hvA, by by_contra hn; exact hvB.2 ⟨hvA, hn⟩⟩
    · rintro ⟨hvA, hvB⟩
      exact ⟨hvA, hs.1.vertexSet_mono hvA, fun h => h.2 hvB⟩
  have hwAB : w ∈ V(A.G) ∩ V(B) := hAB.symm ▸ mem_singleton w
  have inL (v : V) : v ∈ L ↔ v ∈ S.Ω.bar ∩ V(A.G) := by
    change v ∈ {v | v ∈ L} ↔ _
    rw [hL]
  have inLM (v : V) : v ∈ L ∨ v ∈ M ↔ v ∈ S.Ω.bar := by
    rw [← List.mem_append]
    change v ∈ {v | v ∈ L ++ M} ↔ _
    rw [hLM.2.2.1]
  have inM (v : V) : v ∈ M ↔ v ∈ S.Ω.bar ∩ V(B) := by
    constructor
    · intro h
      have hvbar := (inLM v).mp (Or.inr h)
      refine ⟨hvbar, S.bar_subset hvbar, fun hv => ?_⟩
      exact (List.nodup_append.mp hLM.1).2.2 v ((inL v).mpr ⟨hvbar, hv.1⟩) v h rfl
    · rintro ⟨hvbar, hvB⟩
      refine ((inLM v).mpr hvbar).resolve_left fun h => ?_
      have hvw : v = w := mem_singleton_iff.mp (hAB ▸ ⟨((inL v).mp h).2, hvB⟩)
      exact hw (hvw ▸ hvbar)
  have hY : {v | v ∈ w :: M} = Y := by
    ext v
    change v ∈ w :: M ↔ _
    rw [List.mem_cons, inM]
    constructor
    · rintro (rfl | ⟨hv, hvB⟩)
      · exact ⟨hwAB.2, Or.inl hwAB.1⟩
      · exact ⟨hvB, Or.inr hv⟩
    · rintro ⟨hvB, hvA | hvbar⟩
      · exact Or.inl (mem_singleton_iff.mp (hAB ▸ ⟨hvA, hvB⟩))
      · exact Or.inr ⟨hvbar, hvB⟩
  obtain ⟨f, P, hP, hdis⟩ := R.linkage_across_cap i hTG hΩ
  rw [← hA, ← hB] at hP hdis
  have hP' (v : V) (hv : v ∈ Y) := hP v hv
  have hwY : w ∈ Y := ⟨hwAB.2, Or.inl hwAB.1⟩
  have hfw : f w ∈ L := by
    have h := hP' w hwY
    refine ((inLM (f w)).mpr h.1).resolve_right fun hM => hw ?_
    have he : f w = w := mem_singleton_iff.mp
      (h.2.2.1 ▸ ⟨h.2.1.right_mem, ((inM (f w)).mp hM).2⟩)
    exact he ▸ h.1
  have hmap : M.map f = M := by
    calc
      M.map f = M.map id := List.map_congr_left fun v hv =>
        let h := (inM v).mp hv
        (hP' v ⟨h.2, Or.inr h.1⟩).2.2.2.2 h.1
      _ = M := List.map_id M
  obtain ⟨W, N, hcomp, hlink, hWG, hNG, hbar, horder⟩ :=
    exists_ordered_cap_composition hs (fun v hv => ⟨(hP' v hv).1, (hP' v hv).2.1,
      (hP' v hv).2.2.1, (hP' v hv).2.2.2.1⟩) hdis
  have hinner : W.Ω.IsClockwiseSeq (w :: M) := by
    apply (horder _ (fun v hv => (show v ∈ Y from hY ▸ (show v ∈ {x | x ∈ w :: M} from hv)))).mpr
    rw [List.map_cons, hmap]
    exact (clockwise_of_orbit hLM).sublist
      (List.Sublist.append (List.singleton_sublist.mpr hfw) (List.Sublist.refl M))
  have hm : {v | v ∈ M} = S.Ω.bar ∩ V(B) := Set.ext inM
  have hAn : A.G ≤ N.G := hNG.symm ▸ le_subgraphUnion_left hs.1
    (noEdge_le_iff.mpr (inter_subset_left.trans S.bar_subset))
  have hN : N.IsRural := by
    refine rural_neighborhood_of_split_cap hr hAn (L := L) (K := [w]) (M := M) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
    · simpa using hcap
    · simpa using hcapBar
    · exact hcomp.2.1.symm ▸ clockwise_of_orbit hLM
    · exact hLM.2.2.1.trans (congrArg CyclicPerm.bar hcomp.2.1.symm)
    · exact hcomp.2.2.1.symm ▸ hinner
    · exact hY.trans (hbar.symm.trans (congrArg CyclicPerm.bar hcomp.2.2.1.symm))
    · rw [hNG, vertexSet_subgraphUnion, hm]
      rfl
    · rw [hNG, edgeSet_subgraphUnion hs.1 (noEdge_le_iff.mpr (inter_subset_left.trans S.bar_subset))]
      exact union_empty _
    · refine Set.disjoint_left.mpr fun v hvA hvM => ?_
      have hv := (inM v).mp hvM
      have hvAB : v ∈ V(A.G) ∩ V(B) := ⟨hvA, hv.2⟩
      exact hw ((mem_singleton_iff.mp (hAB ▸ hvAB)) ▸ hv.1)
  obtain ⟨Q, a, _, hQ, hQA, hQB⟩ := R.interior_bump i
  have hav : a ∈ V(A.G) \ V(R.right i) :=
    ⟨hA.symm ▸ hQA.vertexSet_mono hQ.1.1.left_mem, fun h => Set.disjoint_left.mp hQB hQ.1.1.left_mem h⟩
  refine ⟨W, N, isPlanarTruncation_of_composition hcomp hN, hlink, hWG, ?_⟩
  rw [hWG]
  exact ncard_lt_ncard ⟨hs.2.1.vertexSet_mono, fun h =>
    (show a ∉ V(A.G) \ V(R.right i) from (hB ▸ h (hs.1.vertexSet_mono hav.1)).2) hav⟩ S.finite_V

/-- In the cross-free deletion, an unattached cap with one nonboundary
interface vertex and a full interval of outer roots gives a strictly
smaller planar truncation with ordered boundary linkage. -/
theorem OrderedMinimumBumpRegions.strict_truncation_of_single_gate_rural_cap
    {S T : Society V E} {Z : Set V} {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G))
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z = ∅)
    {w : V} (hw : w ∉ S.Ω.bar) (hgate : V(R.left i) ∩ V(R.right i) = {w})
    {L M : List V} (hLM : S.Ω.IsOrbitList (L ++ M))
    (hL : {v | v ∈ L} = S.Ω.bar ∩ V(R.left i)) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = (deleteVertices S.G (V(R.left i) \ V(R.right i))).deleteEdges E(R.left i) ∧
      V(W.G).ncard < V(S.G).ncard := by
  classical
  let G := R.left i
  let H := R.right i
  let D := V(G) ∩ (V(H) ∪ T.Ω.bar)
  have hs := R.separation i
  have hGZ {v : V} (hv : v ∈ V(G)) : v ∉ Z :=
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hs.1.vertexSet_mono hv).2
  have hL' : {v | v ∈ L} = V(G) ∩ T.Ω.bar := by
    rw [hL, hΩ.1, inter_comm S.Ω.bar]
    exact subset_antisymm (fun v hv => ⟨hv.1, hv.2, hGZ hv.1⟩) (fun v hv => ⟨hv.1, hv.2.1⟩)
  have hwD : w ∈ D := by
    have h : w ∈ V(G) ∩ V(H) := hgate.symm ▸ mem_singleton w
    exact ⟨h.1, Or.inl h.2⟩
  have hD : {v | v ∈ L ++ [w]} = D := by
    ext v
    change v ∈ L ++ [w] ↔ v ∈ V(G) ∩ (V(H) ∪ T.Ω.bar)
    rw [List.mem_append, List.mem_singleton, inter_union_distrib_left, hgate, union_comm]
    exact or_congr (show v ∈ {x | x ∈ L} ↔ _ by rw [hL']) Iff.rfl
  obtain ⟨g, Q, hQ, _⟩ := exterior_linkage_of_minimum_separation hs
    (R.roots_left i) (R.complement_right i) sdiff_subset (R.minimum i)
  have hg : g w ∉ V(G) := by
    intro h
    have he : g w = w := mem_singleton_iff.mp
      ((hQ w hwD).2.2 ▸ ⟨(hQ w hwD).2.1.right_mem, h⟩)
    exact hw (he ▸ hΩ.bar_subset (hQ w hwD).1)
  have hgM : g w ∈ M := by
    have h : g w ∈ L ++ M := show g w ∈ {x | x ∈ L ++ M} from
      hLM.2.2.1.symm ▸ hΩ.bar_subset (hQ w hwD).1
    exact (List.mem_append.mp h).resolve_left fun hv =>
      hg (show g w ∈ S.Ω.bar ∩ V(G) from hL ▸ (show g w ∈ {x | x ∈ L} from hv)).2
  let f (v : V) := if v = w then g w else v
  let P (v : V) := if v = w then Q w else
    if hv : v ∈ V(T.G) then walkSubgraph (GraphWalk.nil hv) else T.G
  have hp {v : V} (hv : v ∈ D) (hne : v ≠ w) : V(P v) = {v} := by
    simp [P, hne, hs.1.vertexSet_mono hv.1, vertexSet_walkSubgraph, GraphWalk.support]
  have hP (v : V) (hv : v ∈ D) : f v ∈ T.Ω.bar ∧
      IsGraphPathWithEnds T.G (P v) v (f v) ∧ V(P v) ∩ V(G) = {v} := by
    by_cases h : v = w
    · subst v
      simpa [P, f] using hQ w hwD
    · have hT : v ∈ T.Ω.bar := hv.2.resolve_left fun hm =>
        h (mem_singleton_iff.mp (hgate ▸ ⟨hv.1, hm⟩))
      refine ⟨by simpa [f, h] using hT, ?_, ?_⟩
      · simpa only [P, f, ite_eq_right h, dite_eq_left (T.bar_subset hT)] using
          (isGraphPathWithEnds_walkSubgraph (W := GraphWalk.nil (T.bar_subset hT)) (List.nodup_singleton v))
      · rw [hp hv h]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hv.1)
  have hdis : D.Pairwise (fun a b => Disjoint V(P a) V(P b)) := by
    have dis {a b : V} (ha : a ∈ D) (hb : b ∈ D) (hn : a ≠ b) (hw : a ≠ w) :
        Disjoint V(P a) V(P b) := by
      rw [hp ha hw, disjoint_singleton_left]
      intro hin
      exact hn (mem_singleton_iff.mp ((hP b hb).2.2 ▸ ⟨hin, ha.1⟩))
    intro a aa b hb hn
    by_cases he : a = w
    · exact (dis hb aa hn.symm (he ▸ hn.symm)).symm
    · exact dis aa hb hn he
  have hinj : InjOn f D := by
    intro a ha b hb he
    by_contra hn
    exact Set.disjoint_left.mp (hdis ha hb hn) (hP a ha).2.1.right_mem
      (he.symm ▸ (hP b hb).2.1.right_mem)
  obtain ⟨Ω', hbar, horder⟩ := exists_boundary_pullback T.Ω
    (T.finite_V.subset (inter_subset_left.trans hs.1.vertexSet_mono)) f hinj (fun v hv => (hP v hv).1)
  let A : Society V E := ⟨G, Ω', T.finite_V.subset hs.1.vertexSet_mono,
    T.finite_E.subset hs.1.edgeSet_mono, hbar ▸ inter_subset_left⟩
  have hAbar : A.Ω.bar = D := hbar
  have hr : A.IsRuralSociety := by
    have inD {v : V} (hv : v ∈ A.Ω.bar) : v ∈ D := hAbar ▸ hv
    refine rural_region_of_two_attachments_and_boundary_linkage hc hZ hTG hs ?_
      (by rw [ha, ncard_empty]; decide) hnc f P (fun v hv => (hP v (inD hv)).1) ?_
      (fun v hv => (hP v (inD hv)).2.1) (fun v hv => (hP v (inD hv)).2.2.subset)
      (hAbar.symm ▸ hdis)
    · rw [hAbar]
      rintro v ⟨hvG, hvH | hvΩ⟩
      · exact ⟨hvG, Or.inl hvH⟩
      · exact ⟨hvG, Or.inr (hΩ.1.symm ▸ ⟨hvΩ, hGZ hvG⟩)⟩
    · intro a b c d h
      exact h.elim (fun h => Or.inl ((horder _ (fun v hv => inD (h.2.1 v hv))).mp h))
        (fun h => Or.inr ((horder _ (fun v hv => inD (h.2.1 v hv))).mp h))
  have hcap : A.Ω.IsClockwiseSeq (L ++ [w]) := by
    apply (horder _ (fun v hv => (show v ∈ D from hD ▸ (show v ∈ {x | x ∈ L ++ [w]} from hv)))).mpr
    have hfL : L.map f = L := by
      calc
        L.map f = L.map id := List.map_congr_left fun v hv => by
          have h : v ∈ S.Ω.bar ∩ V(G) := hL ▸ (show v ∈ {x | x ∈ L} from hv)
          exact ite_eq_right (show v ≠ w from fun he => hw (he ▸ h.1))
        _ = L := List.map_id L
    rw [List.map_append, hfL, List.map_singleton, show f w = g w from ite_eq_left rfl]
    apply hΩ.isClockwiseSeq_iff.mpr
    refine ⟨?_, (clockwise_of_orbit hLM).sublist
      ((List.Sublist.refl L).append (List.singleton_sublist.mpr hgM))⟩
    intro v hv
    rcases List.mem_append.mp hv with hv | hv
    · exact (show v ∈ V(G) ∩ T.Ω.bar from hL' ▸ (show v ∈ {x | x ∈ L} from hv)).2
    · exact (List.mem_singleton.mp hv).symm ▸ (hQ w hwD).1
  exact R.strict_truncation_of_drawn_single_gate_cap i hTG hΩ ha rfl hr hw hgate hLM hcap
    (hD.trans hAbar.symm) hL

/-- A cap bump cannot alternate with two retained outer roots. The two
retained vertices lie on the inner disc, where a chord would cross the bump. -/
theorem not_crosses_retained_roots_of_cap_bump {S W : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition W N) (hr : N.IsRural) {P : Graph V E} {a b c d : V}
    (hP : IsBump S P a b) (hPN : P ≤ N.G) (hc : c ∈ W.Ω.bar) (hd : d ∈ W.Ω.bar) :
    ¬ S.Ω.Crosses a b c d := by
  intro hcross
  obtain ⟨Γ, D, I, hD, hID, hU, _, hinner, ⟨φ, _, hφ⟩, hI⟩ := hr
  have hcN : c ∈ N.Ω₀.bar := hcomp.2.2.1.symm ▸ hc
  have hdN : d ∈ N.Ω₀.bar := hcomp.2.2.1.symm ▸ hd
  have hIdisc : IsClosedDisc I := hI.elim (fun h => (show c ∈ (∅ : Set V) from h.2 ▸ hcN).elim) And.left
  have hpath := hP.1.1.of_le hPN
  have hPD : graphDrawingSubgraphU Γ P ⊆ D \ interior I :=
    (graphDrawingSubgraphU_subset_U' Γ P).trans hU
  obtain ⟨hcompact, hconn, ⟨pa, ha, haP⟩, ⟨pb, hb, hbP⟩⟩ :=
    isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hD hpath (hPD.trans sdiff_subset)
  obtain ⟨pc, hpc⟩ := graphDrawingVertexSet_nonempty Γ (N.bar₀_subset hcN)
  obtain ⟨pd, hpd⟩ := graphDrawingVertexSet_nonempty Γ (N.bar₀_subset hdN)
  have hcI := (hinner c (N.bar₀_subset hcN)).mpr hcN hpc
  have hdI := (hinner d (N.bar₀_subset hdN)).mpr hdN hpd
  have hpoints := pairsCrossOn_of_crosses hφ (hcomp.2.1.symm ▸ hcross) ha hb hpc hpd
  rw [← discBd_eq_subBd hIdisc] at hcI hdI
  obtain ⟨F, hF, hFI, hFbd⟩ := exists_chord hIdisc hcI hdI hpoints.2.2.2.2.2.1
  obtain ⟨p, hpP, hpF⟩ := disc_crossing D (graphDrawingSubgraphU Γ P) F pa pb pc pd hD
    (hPD.trans sdiff_subset) (hFI.trans hID) hcompact hF.isCompact
    hconn (GraphMinor.GM07.IsLineWithEnds.isConnected hF) haP hbP hF.left_mem hF.right_mem
    (discBd_eq_subBd hD ▸ hpoints)
  have hpI : p ∈ discBd I := by
    rw [discBd_eq_subBd hIdisc, subBd_eq_diff_interior_of_isClosed hIdisc.isCompact.isClosed]
    exact ⟨hFI hpF, (hPD hpP).2⟩
  have hmarks {v : V} (hv : v ∈ N.Ω₀.bar) (hq : p ∈ graphDrawingVertexSet Γ v)
      (hv' : v ∈ S.Ω.bar) (hvab : v ∉ ({a, b} : Set V)) : False := by
    let Fv := Graph.noEdge {v} E
    have hFv : Fv ≤ N.G := noEdge_le_iff.mpr (singleton_subset_iff.mpr (N.bar₀_subset hv))
    have hvF : p ∈ graphDrawingSubgraphU Γ Fv :=
      graphDrawingVertexSet_subset_subgraphU_of_mem Γ (mem_singleton v) hq
    obtain ⟨w, hwP, hwF⟩ :=
      nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hPN hFv ⟨p, hpP, hvF⟩
    exact hvab (hP.2 ⟨(mem_singleton_iff.mp hwF) ▸ hwP, hv'⟩)
  rcases (hFbd ▸ ⟨hpF, hpI⟩ : p ∈ ({pc, pd} : Set EuclideanPlane)) with rfl | rfl
  · exact hmarks hcN hpc (hcross.elim (fun h => h.2.1 _ (by simp)) (fun h => h.2.1 _ (by simp)))
      (fun h => (S.Ω.crosses_iff_interval.mp hcross).elim (fun hi => hi.1.1.2 h)
        (fun hi => hi.2.1.2 (by simpa only [mem_insert_iff, mem_singleton_iff, or_comm] using h)))
  · exact hmarks hdN hpd (hcross.elim (fun h => h.2.1 _ (by simp)) (fun h => h.2.1 _ (by simp)))
      (fun h => (S.Ω.crosses_iff_interval.mp hcross).elim
        (fun hi => hi.2.1.2 (by simpa only [mem_insert_iff, mem_singleton_iff, or_comm] using h))
        (fun hi => hi.1.1.2 h))

/-- The restored cap has no retained outer root between the ends of a
strict interior bump, along the linear interval of the cap. A root in
that interval would give a cross before restoring the deletion. -/
theorem OrderedMinimumBumpRegions.no_retained_root_between_interior_bump_ends
    {S T : Society V E} {Z : Set V} {k r n : ℕ} (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    {t : Fin n → V} (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (htbar : range t = S.Ω.bar)
    {l u a b : Fin n} (hroots : R.roots i = t '' Icc l u) (hab : a < b)
    (ha : a ∈ Icc l u) (hb : b ∈ Icc l u) (hout : (T.Ω.bar \ R.roots i).Nonempty)
    {P : Graph V E} (hP : IsBump T P (t a) (t b)) (hPR : Disjoint V(P) V(R.right i)) :
    Disjoint (S.Ω.interval (t a) (t b)) (V(S.G) \ (V(R.left i) \ V(R.right i))) := by
  refine Set.disjoint_left.mpr fun c hc hcW => ?_
  obtain ⟨j, rfl⟩ := (htbar.symm ▸ hc.1.1 : c ∈ range t)
  have hj := (mem_interval_iff_indices ht hab).mp hc
  have hjroot : t j ∈ R.roots i := hroots.symm ▸ ⟨j, ⟨ha.1.trans hj.1.le, hj.2.le.trans hb.2⟩, rfl⟩
  have hjbar := R.roots_boundary i hjroot
  have hjR : t j ∈ V(R.right i) := by
    by_contra hn
    exact hcW.2 ⟨R.roots_left i hjroot, hn⟩
  obtain ⟨d, hd, hdout⟩ := hout
  have hda : d ≠ t a := fun h => hdout (h.symm ▸ (hroots.symm ▸ ⟨a, ha, rfl⟩))
  have hdb : d ≠ t b := fun h => hdout (h.symm ▸ (hroots.symm ▸ ⟨b, hb, rfl⟩))
  have hdaway : d ∉ S.Ω.interval (t a) (t b) := by
    intro h
    obtain ⟨p, rfl⟩ := (htbar.symm ▸ h.1.1 : d ∈ range t)
    have hp := (mem_interval_iff_indices ht hab).mp h
    exact hdout (hroots.symm ▸ ⟨p, ⟨ha.1.trans hp.1.le, hp.2.le.trans hb.2⟩, rfl⟩)
  have hds : d ∈ S.Ω.interval (t b) (t a) :=
    (S.Ω.mem_interval_or_interval_swap (hΩ.bar_subset hP.1.2.2.1) (hΩ.bar_subset hP.1.2.2.2)
      (hΩ.bar_subset hd) hP.1.2.1 hda hdb).resolve_left hdaway
  have hcT := hΩ.crosses_iff.mpr ⟨hP.1.2.2.1, hP.1.2.2.2, hjbar, hd,
    S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hc, hds⟩)⟩
  exact R.not_crosses_right_roots_of_interior_bump i hnc hP hPR
    ⟨hjbar, hjR⟩ ⟨hd, R.complement_right i ⟨hd, hdout⟩⟩ hcT

/-- In the cross-free deletion, an unattached minimum region with empty
interface gives a strict linked truncation if its roots are a boundary
interval. Its rural order is the restriction of the original boundary. -/
theorem OrderedMinimumBumpRegions.strict_truncation_of_disjoint_rural_cap
    {S T : Society V E} {Z : Set V} {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G))
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (hK : V(R.left i) ∩ V(R.right i) = ∅)
    (hattach : regionInteriorAttachments S (R.left i) (R.right i) Z = ∅)
    {L M : List V} (hLM : S.Ω.IsOrbitList (L ++ M))
    (hL : {v | v ∈ L} = S.Ω.bar ∩ V(R.left i)) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = deleteVertices S.G V(R.left i) ∧ S.Ω.IsRestriction V(R.left i)ᶜ W.Ω ∧
      V(W.G).ncard < V(S.G).ncard := by
  let A := R.left i
  let B := R.right i
  have hdis : Disjoint V(A) V(B) := Set.disjoint_iff_inter_eq_empty.mpr hK
  have hsep := R.separation i
  have hsepS := disjoint_cap_separation hTG hsep hdis hattach
  let X := T.Ω.bar ∩ V(A)
  let D : Society V E := ⟨A, T.Ω.restrict X inter_subset_left,
    T.finite_V.subset hsep.1.vertexSet_mono, T.finite_E.subset hsep.1.edgeSet_mono,
    (T.Ω.restrict_bar inter_subset_left).symm ▸ inter_subset_right⟩
  have hDbar : D.Ω.bar = X := T.Ω.restrict_bar inter_subset_left
  have hDΩ : T.Ω.IsRestriction X D.Ω := T.Ω.isRestriction_restrict inter_subset_left
  have hAZ {v : V} (hv : v ∈ V(A)) : v ∉ Z :=
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hsep.1.vertexSet_mono hv).2
  have hSX : S.Ω.bar ∩ V(A) = X := by
    refine subset_antisymm ?_ (inter_subset_inter_left _ hΩ.bar_subset)
    exact fun v ⟨hvb, hvA⟩ => ⟨hΩ.1.symm ▸ ⟨hvb, hAZ hvA⟩, hvA⟩
  have hsΩ : S.Ω.IsRestriction V(A) D.Ω := by
    refine ⟨hDbar.trans hSX.symm, fun v hv => ?_⟩
    exact CyclicPerm.firstHitIn_of_forall_firstHitIn hΩ.2 hDΩ.bar_subset (hDΩ.bar_subset hv) (hDΩ.2 v hv)
  have hconn : D.IsKConnected 4 := by
    refine region_connected_of_few_attachments (S := S) (B := B) (a := 0) hc hZ (by decide)
      (hTG ▸ hsep) ?_ (by rw [hattach, ncard_empty])
    rintro v ⟨hvA, hvB | hvΩ⟩
    · exact (Set.disjoint_left.mp hdis hvA hvB).elim
    · exact hDbar.symm ▸ hSX ▸ ⟨hvΩ, hvA⟩
  have hr : D.IsRuralSociety := by
    apply rural_of_no_cross hconn
    rintro ⟨P, Q, hdis, a, b, c, d, hP, hQ, hor⟩
    have lift {K : Graph V E} {u v : V} (h : D.IsOmegaPathWithEnds K u v) :
        T.IsOmegaPathWithEnds K u v :=
      ⟨h.1.mono hsep.1, h.2.1, hDΩ.bar_subset h.2.2.1, hDΩ.bar_subset h.2.2.2⟩
    exact hnc ⟨P, Q, hdis, a, b, c, d, lift hP, lift hQ, (hDΩ.crosses_iff.mp hor).2.2.2.2⟩
  have hm : {v | v ∈ M} = S.Ω.bar ∩ V(deleteVertices S.G V(A)) := by
    ext v
    have hvL : v ∈ L ↔ v ∈ S.Ω.bar ∩ V(A) := by
      change v ∈ {w | w ∈ L} ↔ _
      rw [hL]
    have hvLM : v ∈ L ++ M ↔ v ∈ S.Ω.bar := by
      change v ∈ {w | w ∈ L ++ M} ↔ _
      rw [hLM.2.2.1]
    rw [List.mem_append] at hvLM
    change v ∈ M ↔ _
    constructor
    · intro hv
      have hvb := hvLM.mp (Or.inr hv)
      refine ⟨hvb, S.bar_subset hvb, fun hvA => ?_⟩
      exact (List.nodup_append.mp hLM.1).2.2 v (hvL.mpr ⟨hvb, hvA⟩) v hv rfl
    · rintro ⟨hvb, _, hvA⟩
      exact (hvLM.mpr hvb).resolve_left fun h => hvA (hvL.mp h).2
  obtain ⟨P, a, b, hP, hPA, _⟩ := R.interior_bump i
  exact exists_strictly_smaller_ordered_truncation_of_disjoint_rural_cap hsepS disjoint_sdiff_right
    hr hsΩ ⟨a, hPA.vertexSet_mono hP.1.1.left_mem⟩ hLM (hL.trans (hSX.trans hDbar.symm)) hm

/-- Among more unattached, empty-interface regions than displayed rings,
one can be removed while retaining the nest, provided its outer roots
are consecutive. Thus such a family is excluded by nested minimality. -/
theorem OrderedMinimumBumpRegions.strict_nested_truncation_of_many_disjoint_rural_caps
    {S T : Society V E} {Z : Set V} {k r s : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (hs : 0 < s) (hm : s < r)
    (hn : IsNestedSociety S s) (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G))
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (hK : ∀ i, V(R.left i) ∩ V(R.right i) = ∅)
    (hattach : ∀ i, regionInteriorAttachments S (R.left i) (R.right i) Z = ∅)
    (hint : ∀ i, ∃ L M : List V, S.Ω.IsOrbitList (L ++ M) ∧
      {v | v ∈ L} = S.Ω.bar ∩ V(R.left i)) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      IsNestedSociety W s ∧ V(W.G).ncard < V(S.G).ncard := by
  classical
  obtain ⟨U, N, htr, D, C, hdisc, hN⟩ := hn
  obtain ⟨U', hcomp, hUΩ, hUle⟩ := htr.exists_composition
  have hmiss : ∃ i, ∀ j, Disjoint V(R.left i) V(C j) := by
    by_contra! hall
    have hit (i : Fin r) : ∃ j : Fin s, (V(C j) ∩ V(R.left i)).Nonempty := by
      obtain ⟨j, hj⟩ := hall i
      exact ⟨j, inter_comm _ _ ▸ Set.not_disjoint_iff_nonempty_inter.mp hj⟩
    choose f hf using hit
    have hinj : Function.Injective f := by
      intro i j he
      have card (a : Fin r) : (regionInteriorAttachments S (R.left a) (R.right a) Z).ncard ≤ 1 := by
        rw [hattach, ncard_empty]
        exact Nat.zero_le _
      exact R.disjoint_poor_regions_meet_circuit_at_most_once hTG
        ⟨(hN.1 (f i)).1.trans htr.2.1, (hN.1 (f i)).2⟩ (hK i) (hK j) (card i)
        (hf i) (he.symm ▸ hf j)
    exact (not_le_of_gt hm) (by simpa using Fintype.card_le_of_injective f hinj)
  obtain ⟨i, hi⟩ := hmiss
  obtain ⟨L, M, hLM, hL⟩ := hint i
  obtain ⟨W, I, hWI, hlink, hWG, hWΩ, hlt⟩ := R.strict_truncation_of_disjoint_rural_cap
    i hc hZ hTG hΩ hnc (hK i) (hattach i) hLM hL
  have hdis := (R.left_outside_core_of_misses_ring i hTG hΩ (hK i) hcomp hN (hi ⟨0, hs⟩)).2
  exact ⟨W, I, hWI, hlink,
    nested_of_deletion_disjoint_from_core_and_rings hcomp hdisc hN hWG hWΩ hdis.symm (fun j => (hi j).symm),
    hlt⟩

private theorem separation_of_component_union {G : Graph V E} {X : Set V}
    (hX : X ⊆ V(G))
    (hclosed : ∀ {e u v}, G.IsLink e u v → (u ∈ X ↔ v ∈ X)) :
    IsGraphSeparation G (G.induce X) (deleteVertices G X) := by
  refine ⟨induce_le hX, deleteVertices_le _ _, ?_, ?_, ?_⟩
  · change X ∪ (V(G) \ X) = V(G)
    rw [union_sdiff_self, union_eq_right.mpr hX]
  · refine (union_subset (induce_le hX).edgeSet_mono (deleteVertices_le _ _).edgeSet_mono).antisymm ?_
    intro e he
    obtain ⟨u, v, huv⟩ := G.exists_isLink_of_mem_edgeSet he
    by_cases hu : u ∈ X
    · exact Or.inl ((induce_isLink _ _ _ _ _).mpr ⟨huv, hu, (hclosed huv).mp hu⟩).edge_mem
    · exact Or.inr ((deleteVertices_isLink _ _).mpr ⟨huv, hu, fun hv => hu ((hclosed huv).mpr hv)⟩).edge_mem
  · apply Set.disjoint_left.mpr
    intro e hea heb
    obtain ⟨u, v, hu⟩ := (G.induce X).exists_isLink_of_mem_edgeSet hea
    have hv := ((deleteVertices_le G X).isLink_iff heb).mpr (hu.mono (induce_le hX))
    exact ((deleteVertices_isLink _ _).mp hv).2.1 hu.left_mem

private theorem component_meets_boundary {S : Society V E} (hc : S.IsKConnected 1)
    {A : Graph V E} (hA : IsGraphComponent A S.G) : (S.Ω.bar ∩ V(A)).Nonempty := by
  by_contra! h
  have hsep := separation_of_component_union hA.1.vertexSet_mono
    (fun he => mem_graphComponent_iff_of_isLink hA he)
  apply hc 0 (by decide) _ _ ⟨⟨hsep, ?_⟩, ?_, ?_⟩
  · intro v hv
    exact ⟨S.bar_subset hv, fun hA' => (h ▸ ⟨hv, hA'⟩ : v ∈ (∅ : Set V)).elim⟩
  · change (V(A) ∩ (V(S.G) \ V(A))).ncard ≤ 0
    rw [Set.disjoint_iff_inter_eq_empty.mp disjoint_sdiff_right, ncard_empty]
  · intro he
    obtain ⟨v, hv⟩ := hA.2.1.1
    exact (show v ∈ V(deleteVertices S.G V(A)) from he.symm ▸ hA.1.vertexSet_mono hv).2 hv

private theorem split_at_first {L : List V} (p : V → Prop) [DecidablePred p]
    (hex : ∃ x ∈ L, p x) :
    ∃ A x B, L = A ++ x :: B ∧ p x ∧ ∀ v ∈ A, ¬ p v := by
  induction L with
  | nil => simp at hex
  | cons x L ih =>
    by_cases hx : p x
    · exact ⟨[], x, L, rfl, hx, by simp⟩
    · have hL : ∃ z ∈ L, p z := by
        obtain ⟨z, hz, h⟩ := hex
        exact ⟨z, (List.mem_cons.mp hz).resolve_left (fun he => hx (he ▸ h)), h⟩
      obtain ⟨A, a, B, h, ha, hA⟩ := ih hL
      refine ⟨x :: A, a, B, by rw [h]; rfl, ha, ?_⟩
      intro v hv
      exact (List.mem_cons.mp hv).elim (fun he => he.symm ▸ hx) (hA v)

private theorem exists_gap_of_component {Ω : CyclicPerm V} {K : Set V} {x a b : V}
    (hx : x ∈ Ω.bar \ K) (ha : a ∈ Ω.bar ∩ K) (hb : b ∈ Ω.bar ∩ K) (hab : a ≠ b) :
    ∃ (L M : List V) (u v : V), Ω.IsOrbitList (L ++ M) ∧ x ∈ L ∧
      (∀ z ∈ L, z ∉ K) ∧ u ∈ Ω.bar ∩ K ∧ v ∈ Ω.bar ∩ K ∧
      ∀ z ∈ L, ∀ y ∈ M, y ∉ K → Ω.Crosses z y u v := by
  classical
  obtain ⟨H, _, hbar, hhead, hc⟩ := Ω.exists_isClockwiseSeq_of_subset_bar Subset.rfl hx.1
  have memH {y : V} (h : y ∈ Ω.bar) : y ∈ H := by
    change y ∈ {v | v ∈ H}
    rwa [hbar]
  obtain ⟨A, u, B, hH, hu, hA⟩ := split_at_first (· ∈ K) ⟨a, memH ha.1, ha.2⟩
  have hB : ∃ y ∈ B.reverse, y ∈ K := by
    have memB {y : V} (h : y ∈ Ω.bar ∩ K) (hne : y ≠ u) : y ∈ B.reverse := by
      have := memH h.1
      rw [hH, List.mem_append, List.mem_cons] at this
      exact List.mem_reverse.mpr ((this.resolve_left fun hy => hA _ hy h.2).resolve_left hne)
    by_cases he : a = u
    · exact ⟨b, memB hb (fun h => hab (he.trans h.symm)), hb.2⟩
    · exact ⟨a, memB ha he, ha.2⟩
  obtain ⟨C, v, D, hrev, hv, hC⟩ := split_at_first (· ∈ K) hB
  have hB' : B = (D.reverse ++ [v]) ++ C.reverse := by
    simpa only [List.reverse_reverse, List.reverse_append, List.reverse_cons, List.append_assoc]
      using congrArg List.reverse hrev
  let M := u :: (D.reverse ++ [v])
  let L := C.reverse ++ A
  have hH' : H = (A ++ M) ++ C.reverse := by
    simp only [M, hH, hB', List.append_assoc, List.cons_append]
  have hcw : Ω.IsClockwiseSeq (L ++ M) := by
    rw [hH'] at hc
    simpa only [L, List.append_assoc] using hc.append_comm
  have hxA : x ∈ A := by
    have hHd : H.head? = some x := by
      rw [List.head?_eq_getElem?]
      exact (List.getElem?_eq_some_iff).mpr
        ⟨List.length_pos_of_mem (memH hx.1), hhead _⟩
    cases A with
    | nil =>
      have he : u = x := by simpa [hH] using hHd
      exact (hx.2 (he ▸ hu)).elim
    | cons w A =>
      have he : w = x := by simpa [hH] using hHd
      exact List.mem_cons.mpr (Or.inl he.symm)
  have hxL : x ∈ L := List.mem_append_right _ hxA
  have hrot : {w | w ∈ L ++ M} = Ω.bar := by
    rw [← hbar, hH']
    ext w
    simp only [L, mem_ofPred_eq, List.mem_append]
    tauto
  have huB : u ∈ Ω.bar := hcw.2.1 _ (List.mem_append_right L List.mem_cons_self)
  have hvB : v ∈ Ω.bar := hcw.2.1 _ (List.mem_append_right L (List.mem_cons_of_mem _
    (List.mem_append_right _ (by simp))))
  refine ⟨L, M, u, v, orbit_of_full_clockwise hcw hrot
    (List.ne_nil_of_mem (List.mem_append_left M hxL)), hxL, ?_, ⟨huB, hu⟩, ⟨hvB, hv⟩, ?_⟩
  · intro y hy
    exact (List.mem_append.mp hy).elim (fun h => hC y (List.mem_reverse.mp h)) (hA y)
  · intro z hz y hy hyK
    have hyD : y ∈ D.reverse := ((List.mem_cons.mp hy).resolve_left
      (fun h => hyK (h.symm ▸ hu)) |> List.mem_append.mp).resolve_right
        (fun h => hyK ((List.mem_singleton.mp h).symm ▸ hv))
    have hsub : [u, y, v].Sublist M := by
      refine List.Sublist.cons_cons _ ?_
      exact List.Sublist.append (List.singleton_sublist.mpr hyD) (List.Sublist.refl [v])
    exact Or.inl (hcw.sublist ((List.singleton_sublist.mpr hz).append hsub))

private theorem component_contains_walk_support {G A H : Graph V E}
    (hA : IsGraphComponent A G) (hH : H ≤ G) {u v a : V}
    (W : GraphWalk H u v) (haW : a ∈ W.support) (ha : a ∈ V(A)) :
    ∀ b ∈ W.support, b ∈ V(A) := by
  obtain ⟨W', hW', _⟩ := exists_walk_up_of_le hH W
  rw [isGraphComponent_eq_reachableComponent hA ha]
  have reach {u v : V} (W : GraphWalk G u v) (h : a ∈ W.support) :
      Nonempty (GraphWalk G u a) := by
    induction W with
    | nil hv =>
      have he : a = _ := List.mem_singleton.mp h
      subst a
      exact ⟨GraphWalk.nil hv⟩
    | cons he W ih =>
      rcases List.mem_cons.mp h with rfl | h
      · exact ⟨GraphWalk.nil he.left_mem⟩
      · obtain ⟨P⟩ := ih h
        exact ⟨GraphWalk.cons he P⟩
  obtain ⟨Wa⟩ := reach W' (hW'.symm ▸ haW)
  have hu : u ∈ V(reachableComponent G a) := by
    rw [vertexSet_reachableComponent]
    exact ⟨W'.mem_vertexSet_of_mem_support W'.start_mem_support, ⟨Wa.reverse⟩⟩
  exact fun b hb => walk_support_subset_reachableComponent hu W' b (hW'.symm ▸ hb)

private theorem component_contains_path {G A P : Graph V E} {a b : V}
    (hA : IsGraphComponent A G) (hP : IsGraphPathWithEnds G P a b)
    (h : (V(P) ∩ V(A)).Nonempty) : V(P) ⊆ V(A) := by
  obtain ⟨w, hw, hwA⟩ := h
  obtain ⟨W, _, hV, _⟩ := hP.2
  have mem {x : V} (hx : x ∈ V(P)) : x ∈ W.support :=
    (show x ∈ {y | y ∈ W.support} from hV ▸ hx)
  exact fun y hy => component_contains_walk_support hA hP.le W (mem hw) hwA y (mem hy)

private theorem component_boundary_path {S : Society V E} {A : Graph V E}
    (hA : IsGraphComponent A S.G) {u v : V} (hu : u ∈ S.Ω.bar ∩ V(A))
    (hv : v ∈ S.Ω.bar ∩ V(A)) (hne : u ≠ v) :
    ∃ P, S.IsOmegaPathWithEnds P u v ∧ V(P) ⊆ V(A) := by
  obtain ⟨W⟩ := hA.2.1.2 u hu.2 v hv.2
  obtain ⟨P, hP, _, _⟩ := exists_isGraphPathWithEnds_of_walk W
  exact ⟨P, ⟨hP.mono hA.1, hne, hu.1, hv.1⟩,
    hP.le.vertexSet_mono⟩

/-- In a nested society with a cross, any component outside the component
of the cross can be removed together with all components in its boundary
gap. The smaller ordered linked truncation retains the displayed nest. -/
theorem strict_nested_truncation_of_detached_component {S : Society V E} {s : ℕ}
    (hs : 0 < s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 6)
    {P Q : Graph V E} (hcross : S.IsCross P Q)
    {x : V} (hx : x ∈ S.Ω.bar) (hdis : Disjoint V(reachableComponent S.G x) V(P)) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      IsNestedSociety W s ∧ V(W.G).ncard < V(S.G).ncard := by
  classical
  obtain ⟨U, N, htr, D, C, hdisc, hnest⟩ := hn
  obtain ⟨U', hcomp, _, _⟩ := htr.exists_composition
  have hcross' := hcross
  obtain ⟨_, a, b, _, _, hp, _, _⟩ := hcross'
  let K := reachableComponent S.G a
  have ha := self_mem_reachableComponent (S.bar_subset hp.2.2.1)
  have hK : IsGraphComponent K S.G := isGraphComponent_reachableComponent (S.bar_subset hp.2.2.1)
  have hPK := component_contains_path hK hp.1 ⟨a, hp.1.left_mem, ha⟩
  have hCK (i : Fin s) : V(C i) ⊆ V(K) := by
    obtain ⟨v, hvP, hvC⟩ := (cross_meets_each_ring hcross hcomp htr.2.2.2.2.2.2 hnest i).1
    have hCS := (hnest.1 i).1.trans htr.2.1
    obtain ⟨w, W, _, _, hV, _⟩ := (hnest.1 i).2
    have mem {x : V} (hx : x ∈ V(C i)) : x ∈ W.support :=
      (show x ∈ {y | y ∈ W.support} from hV ▸ hx)
    exact fun y hy => component_contains_walk_support hK hCS W (mem hvC) (hPK hvP) y (mem hy)
  have hUK : V(U'.G) ⊆ V(K) := by
    intro u hu
    let B := reachableComponent S.G u
    have huS := hcomp.1.1.1.vertexSet_mono hu
    have hB : IsGraphComponent B S.G := isGraphComponent_reachableComponent huS
    obtain ⟨w, hw, hwB⟩ := component_meets_boundary (fun j hj => hc j (by omega)) hB
    obtain ⟨W⟩ := hB.2.1.2 w hwB u (self_mem_reachableComponent huS)
    obtain ⟨W', hW', _⟩ := exists_walk_up_of_le hB.1 W
    obtain ⟨f, _, g, _, F, _, hF, hFg⟩ := exists_isFromToPathWithEnds_of_walk W' hw hu
    obtain ⟨y, hyF, hyC⟩ := nonempty_inter_circuit_of_isFromToPath_comp hcomp Subset.rfl hnest
      ⟨0, hs⟩ ⟨f, g, hFg⟩
    have hyW : y ∈ W.support := hW' ▸ hF hyF
    have he := isGraphComponent_eq_of_mem_inter hB hK
      ⟨y, W.mem_vertexSet_of_mem_support hyW, hCK _ hyC⟩
    exact he ▸ (self_mem_reachableComponent huS : u ∈ V(B))
  have hxK : x ∉ V(K) := by
    intro hh
    have he := isGraphComponent_eq_of_mem_inter (isGraphComponent_reachableComponent (S.bar_subset hx))
      hK ⟨x, self_mem_reachableComponent (S.bar_subset hx), hh⟩
    exact Set.disjoint_left.mp hdis (he.symm ▸ ha) hp.1.left_mem
  obtain ⟨L, M, u, v, hLM, hxL, hLK, hu, hv, hcrossing⟩ := exists_gap_of_component
    ⟨hx, hxK⟩ ⟨hp.2.2.1, ha⟩ ⟨hp.2.2.2, hPK hp.1.right_mem⟩ hp.2.1
  have bar {y : V} (hy : y ∈ L ++ M) : y ∈ S.Ω.bar :=
    hLM.2.2.1 ▸ (show y ∈ {w | w ∈ L ++ M} from hy)
  have off {z : V} (hz : z ∈ L) :
      Disjoint V(reachableComponent S.G z) V(K) := by
    have hKz := isGraphComponent_reachableComponent (S.bar_subset (bar (List.mem_append_left M hz)))
    refine Set.disjoint_left.mpr fun y hy hyK => hLK z hz ?_
    exact (isGraphComponent_eq_of_mem_inter hKz hK ⟨y, hy, hyK⟩) ▸
      self_mem_reachableComponent (S.bar_subset (bar (List.mem_append_left M hz)))
  have contained {z y : V} (hz : z ∈ L) (hy : y ∈ S.Ω.bar)
      (hyC : y ∈ V(reachableComponent S.G z)) : y ∈ L := by
    have hyLM : y ∈ L ++ M := by
      change y ∈ {w | w ∈ L ++ M}
      rwa [hLM.2.2.1]
    by_contra hyL
    have hyM := (List.mem_append.mp hyLM).resolve_left hyL
    have hzB := bar (List.mem_append_left M hz)
    have hzG := S.bar_subset hzB
    have hCy := isGraphComponent_reachableComponent hzG
    have hzy : z ≠ y := fun h => hyL (h ▸ hz)
    have hor := hcrossing z hz y hyM (fun h => Set.disjoint_left.mp (off hz) hyC h)
    have huv : u ≠ v := by
      intro he
      subst v
      rcases hor with h | h <;> have hh := h.1 <;> simp at hh
    obtain ⟨F, hF, hFC⟩ := component_boundary_path hCy ⟨hzB, self_mem_reachableComponent hzG⟩
      ⟨hy, hyC⟩ hzy
    obtain ⟨H, hH, hHK⟩ := component_boundary_path hK hu hv huv
    have hFH : S.IsCross F H :=
      ⟨(off hz).mono hFC hHK, z, y, u, v, hF, hH, hor⟩
    obtain ⟨f, hfF, hfC⟩ := (cross_meets_each_ring hFH hcomp htr.2.2.2.2.2.2 hnest ⟨0, hs⟩).1
    exact Set.disjoint_left.mp (off hz) (hFC hfF) (hCK _ hfC)
  let X : Set V := ⋃ z : {z // z ∈ L}, V(reachableComponent S.G z.val)
  have hX : X ⊆ V(S.G) := fun _ hy => by
    obtain ⟨z, hz⟩ := mem_iUnion.mp hy
    exact (reachableComponent_le S.G z.val).vertexSet_mono hz
  have hXK : Disjoint X V(K) := Set.disjoint_left.mpr fun _ hy hK' => by
    obtain ⟨z, hz⟩ := mem_iUnion.mp hy
    exact Set.disjoint_left.mp (off z.property) hz hK'
  have hXbar : {z | z ∈ L} = S.Ω.bar ∩ X := by
    refine subset_antisymm ?_ ?_
    · intro y hy
      have hb := bar (List.mem_append_left M hy)
      exact ⟨hb, mem_iUnion.mpr ⟨⟨y, hy⟩, self_mem_reachableComponent (S.bar_subset hb)⟩⟩
    · rintro y ⟨hy, hyX⟩
      obtain ⟨z, hz⟩ := mem_iUnion.mp hyX
      exact contained z.property hy hz
  have hsep := separation_of_component_union hX (fun {e p q} he => by
    refine ⟨?_, ?_⟩ <;> intro hh <;> obtain ⟨z, hz⟩ := mem_iUnion.mp hh
    · exact mem_iUnion.mpr ⟨z, (mem_graphComponent_iff_of_isLink
        (isGraphComponent_reachableComponent (S.bar_subset (bar (List.mem_append_left M z.property)))) he).mp hz⟩
    · exact mem_iUnion.mpr ⟨z, (mem_graphComponent_iff_of_isLink
        (isGraphComponent_reachableComponent (S.bar_subset (bar (List.mem_append_left M z.property)))) he).mpr hz⟩)
  have hR := S.Ω.isRestriction_restrict (show S.Ω.bar ∩ X ⊆ S.Ω.bar from inter_subset_left)
  let A : Society V E := ⟨S.G.induce X, S.Ω.restrict (S.Ω.bar ∩ X) inter_subset_left,
    S.finite_V.subset hsep.1.vertexSet_mono, S.finite_E.subset hsep.1.edgeSet_mono,
    by rw [S.Ω.restrict_bar inter_subset_left]; exact inter_subset_right⟩
  have hAb : A.Ω.bar = S.Ω.bar ∩ X :=
    S.Ω.restrict_bar inter_subset_left
  have hAΩ : S.Ω.IsRestriction X A.Ω := ⟨hAb, hR.2⟩
  have hcA : A.IsKConnected 4 := by
    have he : deleteVertices S.G (∅ : Set V) = S.G := by
      refine (Compatible.of_le_le (deleteVertices_le _ _) le_rfl).ext ?_ ?_
      · exact sdiff_empty
      · ext e
        constructor
        · intro h
          exact (deleteVertices_le S.G (∅ : Set V)).edgeSet_mono h
        · intro h
          obtain ⟨p, q, he⟩ := S.G.exists_isLink_of_mem_edgeSet h
          exact ((deleteVertices_isLink _ _).mpr ⟨he, notMem_empty p, notMem_empty q⟩).edge_mem
    refine region_connected_of_few_attachments (S := S) (B := deleteVertices S.G X)
      (a := 0) hc (empty_subset _) (by decide) (he.symm ▸ hsep) ?_ ?_
    · rintro y ⟨hy, hyB | hyS⟩
      · exact (hyB.2 hy).elim
      · exact hAb.symm ▸ ⟨hyS, hy⟩
    · rw [subset_empty_iff.mp (show regionInteriorAttachments S A.G
        (deleteVertices S.G X) ∅ ⊆ ∅ from fun _ hv => hv.1)]
      exact le_of_eq (ncard_empty _)
  have hr : A.IsRuralSociety := by
    apply rural_of_no_cross hcA
    rintro ⟨F, H, hd, p, q, u, v, hp, hq, hx⟩
    have lift {J : Graph V E} {u v : V} (h : A.IsOmegaPathWithEnds J u v) :
        S.IsOmegaPathWithEnds J u v :=
      ⟨h.1.mono hsep.1, h.2.1, hAΩ.bar_subset h.2.2.1, hAΩ.bar_subset h.2.2.2⟩
    have hcr : S.IsCross F H := ⟨hd, p, q, u, v, lift hp, lift hq,
      (hAΩ.crosses_iff.mp hx).2.2.2.2⟩
    obtain ⟨w, hwF, hwC⟩ := (cross_meets_each_ring hcr hcomp htr.2.2.2.2.2.2 hnest ⟨0, hs⟩).1
    exact Set.disjoint_left.mp hXK (hp.1.le.vertexSet_mono hwF) (hCK _ hwC)
  have hM : {z | z ∈ M} = S.Ω.bar ∩ V(deleteVertices S.G X) := by
    ext y
    refine ⟨fun hy => ?_, fun ⟨hy, _, hn⟩ => ?_⟩
    · have hy' := bar (List.mem_append_right L hy)
      refine ⟨hy', S.bar_subset hy', fun hX => ?_⟩
      have hyL : y ∈ L := by
        change y ∈ {z | z ∈ L}
        rw [hXbar]
        exact ⟨hy', hX⟩
      exact (List.nodup_append.mp hLM.1).2.2 y hyL y hy rfl
    · have hh : y ∈ L ++ M := by
        change y ∈ {z | z ∈ L ++ M}
        rwa [hLM.2.2.1]
      exact (List.mem_append.mp hh).resolve_left fun h => hn (show y ∈ S.Ω.bar ∩ X from
        hXbar ▸ h).2
  obtain ⟨W, I, ht, hl, hG, hΩ, hlt⟩ := exists_strictly_smaller_ordered_truncation_of_disjoint_rural_cap
    hsep disjoint_sdiff_right hr hAΩ ⟨x, (hXbar ▸ hxL : x ∈ S.Ω.bar ∩ X).2⟩ hLM
    (hXbar.trans hAb.symm) hM
  exact ⟨W, I, ht, hl, nested_of_deletion_disjoint_from_core_and_rings hcomp hdisc hnest hG hΩ
    (hXK.symm.mono_left hUK) (fun i => hXK.symm.mono_left (hCK i)), hlt⟩

/-- In a nested society, an unattached region with empty interface that
misses a ring yields near-rurality or a strict ordered linked descent.
Its original roots may occupy several boundary intervals. -/
theorem OrderedMinimumBumpRegions.nearlyRural_or_strict_nested_truncation_of_empty_interface
    {S T : Society V E} {Z : Set V} {k r s : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) (j : Fin s)
    (hc : S.IsKConnected 6) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hK : V(R.left i) ∩ V(R.right i) = ∅)
    (hattach : regionInteriorAttachments S (R.left i) (R.right i) Z = ∅)
    {U : Society V E} {N : Neighborhood V E} (htr : IsPlanarTruncation S U N)
    {D : Presentation N} (hdisc : IsClosedDisc D.Δ₀) {C : Fin s → Graph V E}
    (hn : N.IsNest D C) (hmiss : Disjoint V(R.left i) V(C j)) :
    IsNearlyRural S ∨
      ∃ W N', IsPlanarTruncation S W N' ∧ HasOrderedTruncationLinkage S W ∧
        IsNestedSociety W s ∧ V(W.G).ncard < V(S.G).ncard := by
  classical
  let A := R.left i
  have hsep := disjoint_cap_separation hTG (R.separation i)
    (Set.disjoint_iff_inter_eq_empty.mpr hK) hattach
  obtain ⟨B, a, b, hB, hBA, _⟩ := R.interior_bump i
  have haA : a ∈ V(A) := hBA.vertexSet_mono hB.1.1.left_mem
  have ha : a ∈ S.Ω.bar := hΩ.bar_subset hB.1.2.2.1
  by_cases hnr : IsNearlyRural S
  · exact Or.inl hnr
  have hc' : S.IsKConnected 5 := fun k hk => hc k (by omega)
  obtain ⟨P, Q, hPQ⟩ : ∃ P Q, S.IsCross P Q := by
    by_contra hh
    apply hnr
    exact (nearlyRural_iff_has_cross_transversal hc').mpr
      ⟨a, S.bar_subset ha, fun P Q h => (hh ⟨P, Q, h⟩).elim⟩
  obtain ⟨U', hcomp, _, _⟩ := htr.exists_composition
  have hC : Disjoint V(A) V(U'.G) := (R.left_outside_core_of_misses_ring i hTG hΩ hK hcomp hn hmiss).2
  have hPdis : Disjoint V(A) V(P) := by
    refine Set.disjoint_left.mpr fun v hvA hvP => ?_
    have hp := hPQ
    obtain ⟨_, p, q, _, _, hPath, _, _⟩ := hp
    have hdisG : Disjoint V(P) (V(deleteVertices S.G V(A)) ∩ V(A)) :=
      Set.disjoint_left.mpr fun _ _ hw => hw.1.2 hw.2
    have hpA := Society.connected_subset_right_of_avoids_inter (IsGraphSeparation.symm hsep)
      hPath.1.le hPath.1.isGraphConnected hdisG ⟨v, hvP, hvA⟩
    obtain ⟨w, hwP, hwC⟩ := (cross_meets_core hPQ hcomp htr.2.2.2.2.2.2).1
    exact Set.disjoint_left.mp hC (hpA hwP).1 hwC
  have haComp := self_mem_reachableComponent (S.bar_subset ha)
  have haSub : V(reachableComponent S.G a) ⊆ V(A) := by
    have hd : Disjoint V(reachableComponent S.G a) (V(deleteVertices S.G V(A)) ∩ V(A)) :=
      Set.disjoint_left.mpr fun _ _ hw => hw.1.2 hw.2
    exact fun v hv => (Society.connected_subset_right_of_avoids_inter (IsGraphSeparation.symm hsep)
      (reachableComponent_le _ _) (isGraphConnected_reachableComponent (S.bar_subset ha))
      hd ⟨a, haComp, haA⟩ hv).1
  exact Or.inr (strict_nested_truncation_of_detached_component (by have := j.isLt; omega)
    ⟨U, N, htr, D, C, hdisc, hn⟩ hc hPQ ha (hPdis.mono_left haSub))

/-- More unattached, empty-interface regions than rings contradict the
minimality of a nested ordered linked truncation unless it is nearly rural. -/
theorem OrderedMinimumBumpRegions.nearlyRural_of_many_unattached_empty_interfaces
    {S T : Society V E} {Z : Set V} {k r n s : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (e : Fin n ↪o Fin r)
    (hm : s < n) (hs : 0 < s) (hn : IsNestedSociety S s) (hc : S.IsKConnected 6)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hK : ∀ i, V(R.left (e i)) ∩ V(R.right (e i)) = ∅)
    (ha : ∀ i, regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z = ∅)
    (hmin : ∀ W N, IsNestedSociety W s → IsPlanarTruncation S W N →
      HasOrderedTruncationLinkage S W → V(S.G).ncard ≤ V(W.G).ncard) :
    IsNearlyRural S := by
  classical
  obtain ⟨U, N, htr, D, C, hdisc, hnest⟩ := hn
  have hmiss : ∃ i, ∀ j, Disjoint V(R.left (e i)) V(C j) := by
    by_contra! hall
    have hit (i : Fin n) : ∃ j : Fin s, (V(C j) ∩ V(R.left (e i))).Nonempty := by
      obtain ⟨j, hj⟩ := hall i
      exact ⟨j, inter_comm _ _ ▸ Set.not_disjoint_iff_nonempty_inter.mp hj⟩
    choose f hf using hit
    have hinj : Function.Injective f := by
      intro i j he
      have hcard : (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z).ncard ≤ 1 := by
        rw [ha, ncard_empty]
        exact Nat.zero_le _
      exact e.injective (R.disjoint_poor_regions_meet_circuit_at_most_once hTG
        ⟨(hnest.1 (f i)).1.trans htr.2.1, (hnest.1 (f i)).2⟩
        (hK i) (hK j) hcard (hf i) (he.symm ▸ hf j))
    exact (not_le_of_gt hm) (by simpa using Fintype.card_le_of_injective f hinj)
  obtain ⟨i, hi⟩ := hmiss
  let j : Fin s := ⟨0, hs⟩
  rcases R.nearlyRural_or_strict_nested_truncation_of_empty_interface (e i) j hc hTG hΩ
      (hK i) (ha i) htr hdisc hnest (hi j) with hr | ⟨W, I, ht, hl, hn', hlt⟩
  · exact hr
  · exact (not_lt_of_ge (hmin W I hn' ht hl) hlt).elim

end Paper2.ExtKNTW18
