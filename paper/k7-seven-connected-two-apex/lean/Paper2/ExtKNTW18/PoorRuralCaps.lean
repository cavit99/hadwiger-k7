module

public import Paper2.ExtKNTW18.PoorRuralTruncations
public import Paper2.ExtKNTW18.PoorRuralRings
public import Paper2.ExtKNTW18.RegionConnectivity
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.BoundaryAlignment
import Paper2.ExtKNTW18.WindmillPlacement
import Paper2.ExtKNTW18.FanRegions
import GraphMinor.GM07.Section8
import GraphMinor.GM09.RuralClean
import GraphMinor.GM09.Restriction
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section10
import GraphMinor.GM09.Section11b
import GraphMinor.GM21.Section6Disc
import GraphMinor.Surface.Crossing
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

private theorem pair_sublist_iff_indices [DecidableEq V] {L : List V} (hL : L.Nodup)
    {x y : V} (hx : x ∈ L) (hy : y ∈ L) :
    ([x, y].Sublist L) ↔ L.idxOf x < L.idxOf y := by
  constructor
  · intro h
    obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp h
    have hx' : L[(e 0).val] = x := by simpa using (he 0).symm
    have hy' : L[(e 1).val] = y := by simpa using (he 1).symm
    rw [← hx', ← hy', hL.idxOf_getElem, hL.idxOf_getElem]
    exact e.strictMono (show (0 : Fin [x, y].length) < 1 from Nat.zero_lt_one)
  · intro h
    let a : Fin L.length := ⟨L.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩
    let b : Fin L.length := ⟨L.idxOf y, List.idxOf_lt_length_iff.mpr hy⟩
    let e : Fin 2 → Fin L.length := ![a, b]
    have he : StrictMono e := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [e, a, b]
    rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
    exact ⟨OrderEmbedding.ofStrictMono e he, fun i => by
      fin_cases i <;> simp [e, a, b]⟩

private theorem reverse_sublist_of_noninterleaving {D : Set V} {L M : List V}
    (hL : L.Nodup) (hM : M.Nodup) {f g : V → V}
    (hf : ∀ x ∈ D, f x ∈ L) (hg : ∀ x ∈ D, g x ∈ M)
    (hfi : InjOn f D) (hgi : InjOn g D)
    (hno : ∀ x ∈ D, ∀ y ∈ D, ([f x, f y].Sublist L) → ¬ [g x, g y].Sublist M) :
    ∃ K : List V, {v | v ∈ K} = D ∧ (K.map f).Sublist L ∧ (K.reverse.map g).Sublist M := by
  classical
  let F := L.filter (fun a => a ∈ f '' D)
  let inv (a : V) := if h : ∃ x ∈ D, f x = a then h.choose else a
  have hpre {a : V} (ha : a ∈ F) : inv a ∈ D ∧ f (inv a) = a := by
    have h : ∃ x ∈ D, f x = a := by simpa [F] using (List.mem_filter.mp ha).2
    simpa only [inv, dite_eq_left h] using h.choose_spec
  let K := F.map inv
  have hK : {v | v ∈ K} = D := by
    ext v
    change v ∈ F.map inv ↔ v ∈ D
    constructor
    · rintro h
      obtain ⟨a, ha, rfl⟩ := List.mem_map.mp h
      exact (hpre ha).1
    · intro hv
      have ha : f v ∈ F := by
        exact List.mem_filter.mpr ⟨hf v hv, decide_eq_true (mem_image_of_mem f hv)⟩
      exact List.mem_map.mpr ⟨f v, ha, hfi (hpre ha).1 hv (hpre ha).2⟩
  have hs : (K.map f).Sublist L := by
    rw [show K.map f = F from List.map_map.trans (by
      simpa only [List.map_id, Function.comp_def] using
        List.map_congr_left (l := F) (g := id) (fun _ ha => (hpre ha).2))]
    exact List.filter_sublist
  refine ⟨K, hK, hs, ?_⟩
  have hget (i : Fin (K.reverse.map g).length) : (K.reverse.map g)[i] ∈ M := by
    obtain ⟨v, hv, he⟩ := List.mem_map.mp (List.getElem_mem i.isLt : (K.reverse.map g)[i] ∈ _)
    exact he ▸ hg v (hK ▸ List.mem_reverse.mp hv)
  let e (i : Fin (K.reverse.map g).length) : Fin M.length :=
    ⟨M.idxOf (K.reverse.map g)[i], List.idxOf_lt_length_iff.mpr (hget i)⟩
  have hmono : StrictMono e := by
    intro i j hij
    let x := K.reverse[i.val]'(by simpa using i.isLt)
    let y := K.reverse[j.val]'(by simpa using j.isLt)
    have hx : x ∈ D := hK ▸ List.mem_reverse.mp (List.getElem_mem _)
    have hy : y ∈ D := hK ▸ List.mem_reverse.mp (List.getElem_mem _)
    have hxy : [x, y].Sublist K.reverse := by
      rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
      let q : Fin 2 → Fin K.reverse.length := ![⟨i.val, by simpa using i.isLt⟩,
        ⟨j.val, by simpa using j.isLt⟩]
      have hq : StrictMono q := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp_all [q]
      exact ⟨OrderEmbedding.ofStrictMono q hq, fun a => by fin_cases a <;> rfl⟩
    have hyx : [f y, f x].Sublist L := by
      apply (List.Sublist.trans _ hs)
      simpa only [List.reverse_cons, List.reverse_nil, List.nil_append,
        List.cons_append, List.reverse_reverse, List.map_cons, List.map_nil, List.singleton_append]
        using hxy.reverse.map f
    have hne : g x ≠ g y := fun h => (by simpa using hL.sublist hyx : f y ≠ f x)
      (congrArg f (hgi hx hy h).symm)
    have hn := hno y hy x hx hyx
    rw [pair_sublist_iff_indices hM (hg y hy) (hg x hx)] at hn
    have hneq : M.idxOf (g x) ≠ M.idxOf (g y) := fun h =>
      hne (by
        rw [← List.getElem_idxOf (x := g x) (xs := M) (List.idxOf_lt_length_iff.mpr (hg x hx)),
          ← List.getElem_idxOf (x := g y) (xs := M) (List.idxOf_lt_length_iff.mpr (hg y hy))]
        exact congrArg M.get (Fin.ext h))
    change M.idxOf (K.reverse.map g)[i.val] < M.idxOf (K.reverse.map g)[j.val]
    simp only [List.getElem_map]
    change M.idxOf (g x) < M.idxOf (g y)
    omega
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  exact ⟨OrderEmbedding.ofStrictMono e hmono, fun i =>
    (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hget i))).symm⟩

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

private theorem angles_of_split_with_corners {C₀ L C₁ M : List V} {θ : V → ℝ}
    (hc₀ : C₀.length ≤ 1) (hc₁ : C₁.length ≤ 1)
    (hpL : L.Pairwise fun v w => θ v < θ w) (hpM : M.Pairwise fun v w => θ v < θ w)
    (h₀ : ∀ v ∈ C₀, θ v = 0) (h₁ : ∀ v ∈ C₁, θ v = Real.pi)
    (hL : ∀ v ∈ L, 0 < θ v ∧ θ v < Real.pi)
    (hM : ∀ v ∈ M, Real.pi < θ v ∧ θ v < 2 * Real.pi) :
    IsValidAngle (C₀ ++ (L ++ (C₁ ++ M))) θ := by
  let B := C₀ ++ (L ++ (C₁ ++ M))
  have hp : B.Pairwise (fun v w => θ v < θ w) := by
    have hc (C : List V) (h : C.length ≤ 1) : C.Pairwise (fun v w => θ v < θ w) :=
      List.pairwise_iff_getElem.mpr fun i j hi hj hij => (by omega)
    simp only [B, List.pairwise_append]
    refine ⟨hc _ hc₀, ⟨hpL, ⟨hc _ hc₁, hpM, ?_⟩, ?_⟩, ?_⟩
    · intro v hv w hw
      rw [h₁ v hv]
      exact (hM w hw).1
    · intro v hv w hw
      rcases List.mem_append.mp hw with h | h
      · rw [h₁ w h]
        exact (hL v hv).2
      · exact (hL v hv).2.trans (hM w h).1
    · intro v hv w hw
      rw [h₀ v hv]
      rcases List.mem_append.mp hw with h | h
      · exact (hL w h).1
      rcases List.mem_append.mp h with h | h
      · rw [h₁ w h]
        exact Real.pi_pos
      · exact Real.pi_pos.trans (hM w h).1
  have hb (v : V) (hv : v ∈ B) : 0 ≤ θ v ∧ θ v < 2 * Real.pi := by
    rcases List.mem_append.mp hv with h | h
    · rw [h₀ v h]
      exact ⟨le_rfl, by linarith [Real.pi_pos]⟩
    rcases List.mem_append.mp h with h | h
    · exact ⟨(hL v h).1.le, by linarith [(hL v h).2, Real.pi_pos]⟩
    rcases List.mem_append.mp h with h | h
    · rw [h₁ v h]
      exact ⟨Real.pi_pos.le, by linarith [Real.pi_pos]⟩
    · exact ⟨(Real.pi_pos.trans (hM v h).1).le, (hM v h).2⟩
  refine ⟨List.pairwise_iff_getElem.mp hp, fun i hi => ?_⟩
  linarith [(hb _ (List.getElem_mem hi)).2,
    (hb _ (List.getElem_mem (Nat.zero_lt_of_lt hi))).1]

private theorem exists_split_angles_with_corners {C₀ L C₁ M : List V}
    (hc₀ : C₀.length ≤ 1) (hc₁ : C₁.length ≤ 1) (hn : (C₀ ++ (L ++ (C₁ ++ M))).Nodup) :
    ∃ θ : V → ℝ, IsValidAngle (C₀ ++ (L ++ (C₁ ++ M))) θ ∧
      (∀ v ∈ C₀, θ v = 0) ∧ (∀ v ∈ C₁, θ v = Real.pi) ∧
      (∀ v ∈ L, 0 < θ v ∧ θ v < Real.pi) ∧
      (∀ v ∈ M, Real.pi < θ v ∧ θ v < 2 * Real.pi) := by
  classical
  have hn' := List.nodup_append.mp hn
  have hn'' := List.nodup_append.mp hn'.2.1
  have hn''' := List.nodup_append.mp hn''.2.1
  have hLM : (L ++ M).Nodup := by
    exact hn.sublist (((List.Sublist.refl L).append (List.sublist_append_right C₁ M)).trans
      (List.sublist_append_right C₀ _))
  obtain ⟨θ, hθ, hL, hM⟩ := exists_split_angles hLM
  let φ (v : V) := if v ∈ C₀ then 0 else if v ∈ C₁ then Real.pi else θ v
  have hφ₀ (v : V) (hv : v ∈ C₀) : φ v = 0 := ite_eq_left hv
  have hφ₁ (v : V) (hv : v ∈ C₁) : φ v = Real.pi := by
    have hv' : v ∉ C₀ := fun h => hn'.2.2 v h v (by simp [hv]) rfl
    simp [φ, hv, hv']
  have hφL (v : V) (hv : v ∈ L) : φ v = θ v := by
    have h₀ : v ∉ C₀ := fun h => hn'.2.2 v h v (by simp [hv]) rfl
    have h₁ : v ∉ C₁ := fun h => hn''.2.2 v hv v (by simp [h]) rfl
    simp [φ, h₀, h₁]
  have hφM (v : V) (hv : v ∈ M) : φ v = θ v := by
    have h₀ : v ∉ C₀ := fun h => hn'.2.2 v h v (by simp [hv]) rfl
    have h₁ : v ∉ C₁ := fun h => hn'''.2.2 v h v hv rfl
    simp [φ, h₀, h₁]
  have hp : (L ++ M).Pairwise (fun v w => θ v < θ w) :=
    List.pairwise_iff_getElem.mpr hθ.1
  refine ⟨φ, angles_of_split_with_corners hc₀ hc₁ ?_ ?_ hφ₀ hφ₁ ?_ ?_, hφ₀, hφ₁, ?_, ?_⟩
  · exact (List.pairwise_append.mp hp).1.imp_of_mem fun ha hb hh => by rwa [hφL _ ha, hφL _ hb]
  · exact (List.pairwise_append.mp hp).2.1.imp_of_mem fun ha hb hh => by rwa [hφM _ ha, hφM _ hb]
  all_goals
    intro v hv
    first | simpa only [hφL v hv] using hL v hv | simpa only [hφM v hv] using hM v hv

/-- Realise a rural cap separated from the retained outer vertices by an
ordered interface. The two boundary orders use opposite directions
along the interface, as required by the two sides of the common chord. -/
theorem rural_neighborhood_of_split_cap_with_corners {N : Neighborhood V E} {A : Society V E}
    (hA : A.IsRuralSociety) (hAN : A.G ≤ N.G) {C₀ L C₁ K M : List V}
    (hc₀ : C₀.length ≤ 1) (hc₁ : C₁.length ≤ 1)
    (hcap : A.Ω.IsClockwiseSeq (C₀ ++ (L ++ (C₁ ++ K.reverse))))
    (hcapBar : {v | v ∈ C₀ ++ (L ++ (C₁ ++ K.reverse))} = A.Ω.bar)
    (houter : N.Ω.IsClockwiseSeq (C₀ ++ (L ++ (C₁ ++ M))))
    (houterBar : {v | v ∈ C₀ ++ (L ++ (C₁ ++ M))} = N.Ω.bar)
    (hinner : N.Ω₀.IsClockwiseSeq (C₀ ++ (K ++ (C₁ ++ M))))
    (hinnerBar : {v | v ∈ C₀ ++ (K ++ (C₁ ++ M))} = N.Ω₀.bar)
    (hV : V(N.G) = V(A.G) ∪ {v | v ∈ M}) (hE : E(N.G) = E(A.G))
    (hdis : Disjoint V(A.G) {v | v ∈ M}) : N.IsRural := by
  classical
  let D := ClosedUnitDisc
  let C := complexPlane '' halfD 1
  let I := complexPlane '' halfD (-1)
  let φ := circleHomeomorphSubBdClosedUnitDisc
  obtain ⟨ψ, hψ, hψp⟩ := exists_capHalfCoordinates 1 (Or.inl rfl)
  obtain ⟨ξ, hξ, hξp⟩ := exists_capHalfCoordinates (-1) (Or.inr rfl)
  obtain ⟨θ, hθ, hθ₀, hθ₁, hθL, hθM⟩ := exists_split_angles_with_corners hc₀ hc₁ houter.1
  obtain ⟨δ, hδ, _, _, hδK, _⟩ := exists_split_angles_with_corners hc₀ hc₁ hinner.1
  let α (v : V) := if v ∈ K then 2 * Real.pi - δ v else θ v
  let β (v : V) := if v ∈ K then δ v else θ v
  have hcapTail := (List.nodup_append.mp hcap.1).2.1
  have hinnerTail := (List.nodup_append.mp hinner.1).2.1
  have noK₀ {v : V} (hv : v ∈ C₀) : v ∉ K := fun h =>
    (List.nodup_append.mp hinner.1).2.2 v hv v (List.mem_append_left _ h) rfl
  have noK₁ {v : V} (hv : v ∈ C₁) : v ∉ K := fun h =>
    (List.nodup_append.mp hinnerTail).2.2 v h v (List.mem_append_left _ hv) rfl
  have noK_L {v : V} (hv : v ∈ L) : v ∉ K := fun h =>
    (List.nodup_append.mp hcapTail).2.2 v hv v (List.mem_append_right _ (List.mem_reverse.mpr h)) rfl
  have noK_M {v : V} (hv : v ∈ M) : v ∉ K := fun h =>
    (List.nodup_append.mp hinnerTail).2.2 v h v (List.mem_append_right _ hv) rfl
  have hpθ : (C₀ ++ (L ++ (C₁ ++ M))).Pairwise fun v w => θ v < θ w :=
    List.pairwise_iff_getElem.mpr hθ.1
  have hpδ : (C₀ ++ (K ++ (C₁ ++ M))).Pairwise fun v w => δ v < δ w :=
    List.pairwise_iff_getElem.mpr hδ.1
  have hpθ' := (List.pairwise_append.mp hpθ).2.1
  have hpδ' := (List.pairwise_append.mp hpδ).2.1
  have hα : IsValidAngle (C₀ ++ (L ++ (C₁ ++ K.reverse))) α := by
    apply angles_of_split_with_corners hc₀ hc₁
    · exact (List.pairwise_append.mp hpθ').1.imp_of_mem fun ha hb h =>
        by simpa only [α, ite_eq_right (noK_L ha), ite_eq_right (noK_L hb)] using h
    · rw [List.pairwise_reverse]
      exact (List.pairwise_append.mp hpδ').1.imp_of_mem fun ha hb h =>
        by simp only [α, ite_eq_left ha, ite_eq_left hb]; linarith
    · exact fun v hv => (ite_eq_right (noK₀ hv)).trans (hθ₀ v hv)
    · exact fun v hv => (ite_eq_right (noK₁ hv)).trans (hθ₁ v hv)
    · intro v hv
      simpa only [α, ite_eq_right (noK_L hv)] using hθL v hv
    · intro v hv
      have hv' := List.mem_reverse.mp hv
      obtain ⟨hp, hq⟩ := hδK v hv'
      simp only [α, ite_eq_left hv']
      exact ⟨by linarith, by linarith⟩
  have hβ : IsValidAngle (C₀ ++ (K ++ (C₁ ++ M))) β := by
    apply angles_of_split_with_corners hc₀ hc₁
    · exact (List.pairwise_append.mp hpδ').1.imp_of_mem fun ha hb h =>
        by simpa only [β, ite_eq_left ha, ite_eq_left hb] using h
    · exact (List.pairwise_append.mp (List.pairwise_append.mp hpθ').2.1).2.1.imp_of_mem fun ha hb h =>
        by simpa only [β, ite_eq_right (noK_M ha), ite_eq_right (noK_M hb)] using h
    · exact fun v hv => (ite_eq_right (noK₀ hv)).trans (hθ₀ v hv)
    · exact fun v hv => (ite_eq_right (noK₁ hv)).trans (hθ₁ v hv)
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
  have capMem {v : V} (hv : v ∈ A.Ω.bar) : v ∈ C₀ ∨ v ∈ L ∨ v ∈ C₁ ∨ v ∈ K := by
    simpa only [mem_ofPred_eq, List.mem_append, List.mem_reverse] using
      (show v ∈ {v | v ∈ C₀ ++ (L ++ (C₁ ++ K.reverse))} from hcapBar.symm ▸ hv)
  have outMem {v : V} (hv : v ∈ N.Ω.bar) : v ∈ C₀ ∨ v ∈ L ∨ v ∈ C₁ ∨ v ∈ M := by
    simpa only [mem_ofPred_eq, List.mem_append] using
      (show v ∈ {v | v ∈ C₀ ++ (L ++ (C₁ ++ M))} from houterBar.symm ▸ hv)
  have inMem {v : V} (hv : v ∈ N.Ω₀.bar) : v ∈ C₀ ∨ v ∈ K ∨ v ∈ C₁ ∨ v ∈ M := by
    simpa only [mem_ofPred_eq, List.mem_append] using
      (show v ∈ {v | v ∈ C₀ ++ (K ++ (C₁ ++ M))} from hinnerBar.symm ▸ hv)
  have out {v : V} (hv : v ∈ N.Ω.bar) : (φ (Circle.exp (θ v))).val = p v := by
    rw [show p v = _ from ite_eq_right ((outMem hv).elim noK₀ (fun h =>
      h.elim noK_L (fun h => h.elim noK₁ noK_M)))]
  have upper {v : V} (hv : v ∈ A.Ω.bar) : (ψ (Circle.exp (α v))).val = p v := by
    have keep (hK : v ∉ K) (hθ : 0 ≤ Real.sin (θ v)) :
        (ψ (Circle.exp (α v))).val = p v := by
      rw [show α v = θ v from ite_eq_right hK, hψp, capHalfStep_circle _ _ (Or.inl rfl)]
      rw [ite_eq_left (by rw [one_mul, iexp]; exact hθ)]
      rw [show p v = _ from ite_eq_right hK]
      rfl
    rcases capMem hv with h | h | h | hk
    · exact keep (noK₀ h) (by simp [hθ₀ v h])
    · exact keep (noK_L h) (Real.sin_pos_of_pos_of_lt_pi (hθL v h).1 (hθL v h).2).le
    · exact keep (noK₁ h) (by simp [hθ₁ v h])
    · rw [show α v = 2 * Real.pi - δ v from ite_eq_left hk, hψp, hpK hk]
      congr 1
      rw [capHalfStep_circle _ _ (Or.inl rfl), one_mul, iexp, rexp,
        Real.sin_sub, Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]
      have hh := Real.sin_pos_of_pos_of_lt_pi (hδK v hk).1 (hδK v hk).2
      split_ifs with ht
      · linarith
      · congr 1
        ring
  have lower {v : V} (hv : v ∈ N.Ω₀.bar) : (ξ (Circle.exp (β v))).val = p v := by
    have keep (hK : v ∉ K) (hθ : Real.sin (θ v) ≤ 0) :
        (ξ (Circle.exp (β v))).val = p v := by
      rw [show β v = θ v from ite_eq_right hK, hξp, capHalfStep_circle _ _ (Or.inr rfl)]
      rw [ite_eq_left (by rw [neg_one_mul, neg_nonneg, iexp]; exact hθ)]
      rw [show p v = _ from ite_eq_right hK]
      rfl
    rcases inMem hv with h | h | h | h
    · exact keep (noK₀ h) (by simp [hθ₀ v h])
    · rw [show β v = δ v from ite_eq_left h, show p v = _ from ite_eq_left h]
    · exact keep (noK₁ h) (by simp [hθ₁ v h])
    · exact keep (noK_M h) (negsin (hθM v h).1 (hθM v h).2).le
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
    houterBar ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hv))
  have hMinner {v : V} (hv : v ∈ M) : v ∈ N.Ω₀.bar :=
    hinnerBar ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hv))
  have hC₀cap {v : V} (hv : v ∈ C₀) : v ∈ A.Ω.bar :=
    hcapBar ▸ List.mem_append_left _ hv
  have hC₁cap {v : V} (hv : v ∈ C₁) : v ∈ A.Ω.bar :=
    hcapBar ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hv))
  have hLcap {v : V} (hv : v ∈ L) : v ∈ A.Ω.bar :=
    hcapBar ▸ List.mem_append_right _ (List.mem_append_left _ hv)
  have hKcap {v : V} (hv : v ∈ K) : v ∈ A.Ω.bar :=
    hcapBar ▸ List.mem_append_right _ (List.mem_append_right _
      (List.mem_append_right _ (List.mem_reverse.mpr hv)))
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
  have markO {v : V} (hv : v ∈ N.Ω.bar) : ν v = p v := by
    rcases outMem hv with h | h | h | h
    · exact markA (hC₀cap h)
    · exact markA (hLcap h)
    · exact markA (hC₁cap h)
    · exact hν₂ h
  have markI {v : V} (hv : v ∈ N.Ω₀.bar) : ν v = p v := by
    rcases inMem hv with h | h | h | h
    · exact markA (hC₀cap h)
    · exact markA (hKcap h)
    · exact markA (hC₁cap h)
    · exact hν₂ h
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
      rcases capMem hu with hc | hl | hc | hk
      · exact houterBar ▸ List.mem_append_left _ hc
      · exact houterBar ▸ List.mem_append_right _ (List.mem_append_left _ hl)
      · exact houterBar ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))
      · exact (hKD hk (markA hu ▸ h)).elim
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
      rcases capMem hu with hc | hl | hc | hk
      · exact hinnerBar ▸ List.mem_append_left _ hc
      · exact (ne_of_gt (hLpos hl) (markA hu ▸ h0)).elim
      · exact hinnerBar ▸ List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hc))
      · exact hinnerBar ▸ List.mem_append_right _ (List.mem_append_left _ hk)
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

/-- Realise a rural cap across the chord of a rural neighbourhood drawing. -/
theorem rural_neighborhood_of_split_cap {N : Neighborhood V E} {A : Society V E}
    (hA : A.IsRuralSociety) (hAN : A.G ≤ N.G) {L K M : List V}
    (hcap : A.Ω.IsClockwiseSeq (L ++ K.reverse)) (hcapBar : {v | v ∈ L ++ K.reverse} = A.Ω.bar)
    (houter : N.Ω.IsClockwiseSeq (L ++ M)) (houterBar : {v | v ∈ L ++ M} = N.Ω.bar)
    (hinner : N.Ω₀.IsClockwiseSeq (K ++ M)) (hinnerBar : {v | v ∈ K ++ M} = N.Ω₀.bar)
    (hV : V(N.G) = V(A.G) ∪ {v | v ∈ M}) (hE : E(N.G) = E(A.G))
    (hdis : Disjoint V(A.G) {v | v ∈ M}) : N.IsRural := by
  refine rural_neighborhood_of_split_cap_with_corners hA hAN (C₀ := []) (C₁ := []) (L := L)
    (K := K) (M := M) (by simp) (by simp) ?_ ?_ ?_ ?_ ?_ ?_ hV hE hdis
  · simpa using hcap
  · simpa using hcapBar
  · simpa using houter
  · simpa using houterBar
  · simpa using hinner
  · simpa using hinnerBar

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

/-- A rural side gives strict linked descent when its new interface
vertices are linked in order to the discarded outer interval. Up to
two vertices may be retained at the ends of that interval. -/
theorem exists_strictly_smaller_ordered_truncation_of_split_rural_cap_with_corners
    {S A : Society V E} {B : Graph V E} (hs : IsGraphSeparation S.G A.G B)
    (hr : A.IsRuralSociety) (hproper : (V(A.G) \ V(B)).Nonempty)
    {C₀ L C₁ K M : List V} (hc₀ : C₀.length ≤ 1) (hc₁ : C₁.length ≤ 1)
    (houter : S.Ω.IsClockwiseSeq (C₀ ++ (L ++ (C₁ ++ M))))
    (houterBar : {v | v ∈ C₀ ++ (L ++ (C₁ ++ M))} = S.Ω.bar)
    (hcap : A.Ω.IsClockwiseSeq (C₀ ++ (L ++ (C₁ ++ K.reverse))))
    (hcapBar : {v | v ∈ C₀ ++ (L ++ (C₁ ++ K.reverse))} = A.Ω.bar)
    (hK : {v | v ∈ C₀ ∨ v ∈ K ∨ v ∈ C₁} = V(A.G) ∩ V(B))
    (hM : {v | v ∈ C₀ ∨ v ∈ C₁ ∨ v ∈ M} = S.Ω.bar ∩ V(B))
    (hdisM : Disjoint V(A.G) {v | v ∈ M})
    {f : V → V} {P : V → Graph V E}
    (hP : ∀ v ∈ V(B) ∩ (V(A.G) ∪ S.Ω.bar),
      f v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P v) v (f v) ∧
        V(P v) ∩ V(B) = {v} ∧ V(P v) ∩ S.Ω.bar = {f v})
    (hdis : (V(B) ∩ (V(A.G) ∪ S.Ω.bar)).Pairwise (fun v w => Disjoint V(P v) V(P w)))
    (hmap : (K.map f).Sublist L) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = B ∧ V(W.G).ncard < V(S.G).ncard := by
  let Y := V(B) ∩ (V(A.G) ∪ S.Ω.bar)
  have inK (v : V) : v ∈ C₀ ∨ v ∈ K ∨ v ∈ C₁ ↔ v ∈ V(A.G) ∩ V(B) := by
    change v ∈ ({v | v ∈ C₀ ∨ v ∈ K ∨ v ∈ C₁} : Set V) ↔ _
    rw [hK]
  have inM (v : V) : v ∈ C₀ ∨ v ∈ C₁ ∨ v ∈ M ↔ v ∈ S.Ω.bar ∩ V(B) := by
    change v ∈ ({v | v ∈ C₀ ∨ v ∈ C₁ ∨ v ∈ M} : Set V) ↔ _
    rw [hM]
  have hY : {v | v ∈ C₀ ++ (K ++ (C₁ ++ M))} = Y := by
    ext v
    change v ∈ C₀ ++ (K ++ (C₁ ++ M)) ↔ v ∈ V(B) ∩ (V(A.G) ∪ S.Ω.bar)
    simp only [List.mem_append, mem_inter_iff, mem_union]
    have hk := inK v
    have hm := inM v
    simp only [mem_inter_iff] at hk hm
    tauto
  have fixMap (J : List V) (hJ : ∀ v ∈ J, v ∈ S.Ω.bar ∩ V(B)) : J.map f = J := by
    calc
      J.map f = J.map id := List.map_congr_left fun v hv => by
        obtain ⟨hvbar, hvB⟩ := hJ v hv
        have hvP := hP v ⟨hvB, Or.inr hvbar⟩
        exact (mem_singleton_iff.mp (hvP.2.2.2 ▸ ⟨hvP.2.1.left_mem, hvbar⟩)).symm
      _ = J := List.map_id J
  obtain ⟨W, N, hcomp, hlink, hWG, hNG, hbar, horder⟩ :=
    exists_ordered_cap_composition hs hP hdis
  have hinner : W.Ω.IsClockwiseSeq (C₀ ++ (K ++ (C₁ ++ M))) := by
    apply (horder _ (fun v hv => (show v ∈ Y from hY ▸ hv))).mpr
    simp only [List.map_append, fixMap C₀ (fun v hv => (inM v).mp (Or.inl hv)),
      fixMap C₁ (fun v hv => (inM v).mp (Or.inr (Or.inl hv))),
      fixMap M (fun v hv => (inM v).mp (Or.inr (Or.inr hv)))]
    exact houter.sublist ((List.Sublist.refl C₀).append
      (hmap.append (List.Sublist.refl (C₁ ++ M))))
  have hF : Graph.noEdge (S.Ω.bar ∩ V(B)) E ≤ S.G :=
    noEdge_le_iff.mpr (inter_subset_left.trans S.bar_subset)
  have hAn : A.G ≤ N.G := hNG.symm ▸ le_subgraphUnion_left hs.1 hF
  have hN : N.IsRural := by
    refine rural_neighborhood_of_split_cap_with_corners hr hAn hc₀ hc₁ hcap hcapBar
      (hcomp.2.1.symm ▸ houter) (houterBar.trans (congrArg CyclicPerm.bar hcomp.2.1.symm))
      (hcomp.2.2.1.symm ▸ hinner)
      (hY.trans (hbar.symm.trans (congrArg CyclicPerm.bar hcomp.2.2.1.symm))) ?_ ?_ hdisM
    · rw [hNG, vertexSet_subgraphUnion]
      ext v
      change v ∈ V(A.G) ∨ v ∈ S.Ω.bar ∩ V(B) ↔ v ∈ V(A.G) ∨ v ∈ M
      rw [← inM]
      have hk := inK v
      simp only [mem_inter_iff] at hk
      tauto
    · rw [hNG, edgeSet_subgraphUnion hs.1 hF]
      exact union_empty _
  obtain ⟨v, hvA, hvB⟩ := hproper
  have hlt : V(B).ncard < V(S.G).ncard :=
    ncard_lt_ncard ⟨hs.2.1.vertexSet_mono, fun h => hvB (h (hs.1.vertexSet_mono hvA))⟩ S.finite_V
  exact ⟨W, N, isPlanarTruncation_of_composition hcomp hN, hlink, hWG, hWG.symm ▸ hlt⟩

/-- A rural side with a split boundary order gives strict descent when
the interface is linked in that order to the discarded outer interval. -/
theorem exists_strictly_smaller_ordered_truncation_of_split_rural_cap
    {S A : Society V E} {B : Graph V E} (hs : IsGraphSeparation S.G A.G B)
    (hr : A.IsRuralSociety) (hproper : (V(A.G) \ V(B)).Nonempty)
    {L K M : List V} (houter : S.Ω.IsClockwiseSeq (L ++ M))
    (houterBar : {v | v ∈ L ++ M} = S.Ω.bar)
    (hcap : A.Ω.IsClockwiseSeq (L ++ K.reverse))
    (hcapBar : {v | v ∈ L ++ K.reverse} = A.Ω.bar)
    (hK : {v | v ∈ K} = V(A.G) ∩ V(B))
    (hM : {v | v ∈ M} = S.Ω.bar ∩ V(B))
    (hdisM : Disjoint V(A.G) {v | v ∈ M})
    {f : V → V} {P : V → Graph V E}
    (hP : ∀ v ∈ V(B) ∩ (V(A.G) ∪ S.Ω.bar),
      f v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P v) v (f v) ∧
        V(P v) ∩ V(B) = {v} ∧ V(P v) ∩ S.Ω.bar = {f v})
    (hdis : (V(B) ∩ (V(A.G) ∪ S.Ω.bar)).Pairwise (fun v w => Disjoint V(P v) V(P w)))
    (hmap : (K.map f).Sublist L) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = B ∧ V(W.G).ncard < V(S.G).ncard := by
  refine exists_strictly_smaller_ordered_truncation_of_split_rural_cap_with_corners hs hr hproper
    (C₀ := []) (C₁ := []) (K := K) (L := L) (M := M) (by simp) (by simp)
    ?_ ?_ ?_ ?_ ?_ ?_ hdisM hP hdis hmap
  · simpa using houter
  · simpa using houterBar
  · simpa using hcap
  · simpa using hcapBar
  · simpa using hK
  · simpa using hM

/-- A boundary vertex whose sole distinct neighbour is interior can be
removed, moving the mark to that neighbour and linking it back by the edge. -/
theorem exists_strict_linked_truncation_of_boundary_leaf {S : Society V E} {v w : V}
    (hv : v ∈ S.Ω.bar) (hw : w ∉ S.Ω.bar) (he : S.G.Adj v w)
    (hunique : ∀ x, S.G.Adj v x → x ≠ v → x = w) :
    ∃ U N, IsPlanarTruncation S U N ∧ HasOrderedTruncationLinkage S U ∧
      V(U.G).ncard < V(S.G).ncard := by
  classical
  obtain ⟨e, he⟩ := he
  have hne : v ≠ w := fun h => hw (h ▸ hv)
  have hsub : ({v, w} : Set V) ⊆ V(S.G) := by
    rintro x (rfl | rfl)
    exacts [he.left_mem, he.right_mem]
  let A := S.G.induce {v, w}
  let B := (deleteVertices S.G {v}).deleteEdges E(A)
  have hAV : V(A) = {v, w} := rfl
  have hBV : V(B) = V(S.G) \ {v} := rfl
  have hA : A ≤ S.G := induce_le hsub
  have hB : B ≤ S.G := deleteEdges_le.trans (deleteVertices_le _ _)
  have inside {d : E} {x : V} (hd : S.G.IsLink d v x) : d ∈ E(A) := by
    have h : x ∈ ({v, w} : Set V) := by
      by_cases hx : x = v
      · exact Or.inl hx
      · exact Or.inr (hunique x ⟨d, hd⟩ hx)
    exact ((induce_isLink _ _ _ _ _).mpr ⟨hd, Or.inl rfl, h⟩).edge_mem
  have hsep : IsGraphSeparation S.G A B := by
    refine ⟨hA, hB, ?_, ?_, Set.disjoint_left.mpr (fun _ ha hb => hb.2 ha)⟩
    · refine (union_subset hA.vertexSet_mono hB.vertexSet_mono).antisymm ?_
      intro x hx
      by_cases hvx : x = v
      · exact Or.inl (hAV.symm ▸ Or.inl hvx)
      · exact Or.inr ⟨hx, hvx⟩
    · refine (union_subset hA.edgeSet_mono hB.edgeSet_mono).antisymm ?_
      intro d hd
      by_cases ha : d ∈ E(A)
      · exact Or.inl ha
      obtain ⟨x, y, he'⟩ := S.G.exists_isLink_of_mem_edgeSet hd
      have hx : x ∉ ({v} : Set V) := fun h => ha (inside (mem_singleton_iff.mp h ▸ he'))
      have hy : y ∉ ({v} : Set V) := fun h => ha (inside (mem_singleton_iff.mp h ▸ he'.symm))
      exact Or.inr ⟨((deleteVertices_isLink _ _).mpr ⟨he', hx, hy⟩).edge_mem, ha⟩
  have hbar : {x | x ∈ [v, w]} = ({v, w} : Set V) := by ext x; simp
  have hnodup : ([v, w] : List V).Nodup := by simp [hne]
  let Ω := CyclicPerm.ofNodupList [v, w] hnodup (by simp)
  let C : Society V E := ⟨A, Ω, S.finite_V.subset hA.vertexSet_mono,
    S.finite_E.subset hA.edgeSet_mono, by rw [CyclicPerm.ofNodupList_bar, hbar, ← hAV]⟩
  have hCbar : C.Ω.bar = V(C.G) :=
    (CyclicPerm.ofNodupList_bar [v, w] hnodup (by simp)).trans (hbar.trans hAV.symm)
  have hc : C.IsKConnected 4 := by
    intro k hk F H h
    exact h.2.2 ((h.1.1.2.1.vertexSet_mono).antisymm (hCbar ▸ h.1.2))
  have hnc : ¬ ∃ P Q, C.IsCross P Q := by
    rintro ⟨P, Q, hdis, a, b, c, d, hp, hq, ho⟩
    have bad (L : List V) (hl : L.length = 4) (hcw : C.Ω.IsClockwiseSeq L) : False := by
      have hd : L.toFinset ⊆ ({v, w} : Finset V) := by
        intro x hx
        have hx' := hAV ▸ (hCbar ▸ hcw.2.1 x (List.mem_toFinset.mp hx))
        simpa only [Finset.mem_insert, Finset.mem_singleton, mem_insert_iff, mem_singleton_iff] using hx'
      have h := (Finset.card_le_card hd).trans (Finset.card_insert_le _ _)
      rw [List.toFinset_card_of_nodup hcw.1, hl, Finset.card_singleton] at h
      omega
    exact ho.elim (bad _ rfl) (bad _ rfl)
  obtain ⟨L, hL, hfirst⟩ := S.Ω.exists_isOrbitList_starting_at hv
  cases L with
  | nil => exact (hL.2.1 rfl).elim
  | cons v' M =>
    have hv' : v' = v := hfirst (by simp)
    subst v'
    have houter : S.Ω.IsClockwiseSeq ([v] ++ M) := clockwise_of_orbit hL
    have hM : {x | x ∈ M} = S.Ω.bar ∩ V(B) := by
      ext x
      constructor
      · intro hx
        have hb : x ∈ S.Ω.bar := hL.2.2.1 ▸ List.mem_cons_of_mem _ hx
        refine ⟨hb, S.bar_subset hb, ?_⟩
        exact fun h => (List.nodup_cons.mp hL.1).1 (mem_singleton_iff.mp h ▸ hx)
      · rintro ⟨hx, _, hvx⟩
        have hm : x ∈ {y | y ∈ v :: M} := hL.2.2.1.symm ▸ hx
        exact (List.mem_cons.mp hm).resolve_left hvx
    have hK : {x | x ∈ [w]} = V(C.G) ∩ V(B) := by
      change _ = V(A) ∩ V(B)
      rw [hAV, hBV]
      ext x
      have hwG := he.right_mem
      simp only [List.mem_singleton, mem_ofPred_eq, mem_inter_iff,
        mem_insert_iff, mem_singleton_iff, mem_sdiff]
      constructor
      · rintro rfl
        exact ⟨Or.inr rfl, hwG, hne.symm⟩
      · rintro ⟨rfl | h, _, hn⟩
        exacts [(hn rfl).elim, h]
    have hdisM : Disjoint V(C.G) {x | x ∈ M} := by
      rw [hM]
      refine Set.disjoint_left.mpr ?_
      intro x hx h
      rcases (show x ∈ ({v,w} : Set V) from hx) with rfl | rfl
      · exact h.2.2 rfl
      · exact hw h.1
    let f (x : V) := if x = w then v else x
    let P (x : V) := if x = w then singleEdgeSubgraph S.G e
      else if hx : x ∈ V(S.G) then walkSubgraph (GraphWalk.nil hx) else S.G
    have hPw : V(P w) = ({v, w} : Set V) := by
      simp only [P, ite_eq_left rfl, vertexSet_singleEdgeSubgraph_eq_pair he]
    have hPsingle {x : V} (hx : x ∈ V(B)) (hxw : x ≠ w) : V(P x) = {x} := by
      simp [P, hxw, hB.vertexSet_mono hx, vertexSet_walkSubgraph, GraphWalk.support]
    have info (x : V) (hx : x ∈ V(B) ∩ (V(C.G) ∪ S.Ω.bar)) :
        f x ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P x) x (f x) ∧
        V(P x) ∩ V(B) = {x} ∧ V(P x) ∩ S.Ω.bar = {f x} := by
      by_cases hxw : x = w
      · subst x
        rw [show f w = v by simp [f]]
        refine ⟨hv, ?_, ?_, ?_⟩
        · simpa only [P, ite_eq_left rfl] using
            (isGraphPathWithEnds_singleEdgeSubgraph hne he).symm.mono (singleEdgeSubgraph_le _ _)
        · rw [hPw, ← hAV, ← hK]
          ext x
          simp
        · rw [hPw]
          ext x
          simp only [mem_inter_iff, mem_insert_iff, mem_singleton_iff]
          exact ⟨fun h => h.1.resolve_right (fun hx => hw (hx ▸ h.2)),
            fun h => ⟨Or.inl h, h.symm ▸ hv⟩⟩
      · have hxb : x ∈ S.Ω.bar := hx.2.resolve_left (fun h =>
          hxw (List.mem_singleton.mp (show x ∈ {y | y ∈ [w]} from hK.symm ▸ ⟨h, hx.1⟩)))
        rw [show f x = x from ite_eq_right hxw]
        refine ⟨hxb, ?_, ?_, ?_⟩
        · simpa only [P, ite_eq_right hxw, dite_eq_left (hB.vertexSet_mono hx.1)] using
            (isGraphPathWithEnds_walkSubgraph
              (W := GraphWalk.nil (hB.vertexSet_mono hx.1)) (List.nodup_singleton x))
        · rw [hPsingle hx.1 hxw]
          exact inter_eq_left.mpr (singleton_subset_iff.mpr hx.1)
        · rw [hPsingle hx.1 hxw]
          exact inter_eq_left.mpr (singleton_subset_iff.mpr hxb)
    have hd : (V(B) ∩ (V(C.G) ∪ S.Ω.bar)).Pairwise fun x y => Disjoint V(P x) V(P y) := by
      intro x hx y hy hxy
      have one {x y : V} (hx : x ∈ V(B)) (hy : y ∈ V(B) ∩ (V(C.G) ∪ S.Ω.bar))
          (hne : x ≠ y) (hw : x ≠ w) : Disjoint V(P x) V(P y) := by
        rw [hPsingle hx hw, disjoint_singleton_left]
        exact fun hp => hne (mem_singleton_iff.mp ((info y hy).2.2.1 ▸ ⟨hp, hx⟩))
      by_cases hxw : x = w
      · exact (one hy.1 hx hxy.symm (fun h => hxy (hxw.trans h.symm))).symm
      · exact one hx.1 hy hxy hxw
    obtain ⟨U, N, ht, hlink, _, hlt⟩ :=
      exists_strictly_smaller_ordered_truncation_of_split_rural_cap (A := C) hsep (rural_of_no_cross hc hnc)
        ⟨v, Or.inl rfl, fun hx => hx.2 (mem_singleton v)⟩
        (L := [v]) (K := [w]) (M := M) houter hL.2.2.1
        (clockwise_of_orbit (CyclicPerm.isOrbitList_ofNodupList _ hnodup (by simp)))
        (hbar.trans (hAV.symm.trans hCbar.symm)) hK hM hdisM info hd (by simp [f])
    exact ⟨U, N, ht, hlink, hlt⟩

section

variable {C : Society V E} {z : V}

private theorem path_le_delete_attachment {H P : Graph V E} (hP : P ≤ H) (hz : z ∉ V(P)) :
    P ≤ deleteVertices H {z} := by
  refine ⟨fun _ hv => ⟨hP.vertexSet_mono hv, fun he => hz (he ▸ hv)⟩, ?_⟩
  intro e x y he
  exact (deleteVertices_isLink _ _).mpr ⟨he.mono hP,
    fun h => hz (h ▸ he.left_mem), fun h => hz (h ▸ he.right_mem)⟩

private theorem path_after_first_hub_edge {H P : Graph V E} {a : V}
    (hp : IsGraphPathWithEnds H P z a) (ha : z ≠ a) :
    ∃ y, H.Adj z y ∧ ∃ R ≤ P, IsGraphPathWithEnds (deleteVertices H {z}) R y a := by
  obtain ⟨hp, W, hW, _, _⟩ := hp
  cases W with
  | nil _ => exact (ha rfl).elim
  | @cons _ y _ e he W =>
      have hsep : z ∉ W.support ∧ W.support.Nodup := List.nodup_cons.mp hW
      let R := walkSubgraph W
      have hR : R ≤ P := walkSubgraph_le W
      have hzR : z ∉ V(R) := vertexSet_walkSubgraph W ▸ hsep.1
      exact ⟨y, ⟨e, he.mono hp⟩, R, hR,
        (isGraphPathWithEnds_walkSubgraph hsep.2).of_le (path_le_delete_attachment (hR.trans hp) hzR)⟩

private theorem rural_of_no_shortened_cross (hc : C.IsKConnected 4) (hz : z ∈ C.Ω.bar)
    (hnc : ¬ ∃ P Q, (C.deleteBarVertex z).IsCross P Q)
    (hshort : ∀ {y a b c : V} {R Q : Graph V E}, C.G.Adj z y → C.Ω.Crosses z a b c →
      IsGraphPathWithEnds (C.deleteBarVertex z).G R y a →
      IsGraphPathWithEnds (C.deleteBarVertex z).G Q b c → ¬ Disjoint V(R) V(Q)) :
    C.IsRuralSociety := by
  apply rural_of_no_cross hc
  rintro ⟨P, Q, hd, a, b, c, d, hP, hQ, hcross⟩
  obtain ⟨P', _, Q', _, a', b', c', d', hp, hq, hd', ho⟩ :=
    ExtLinkages.exists_clean_cross_subpaths hP hQ hd hcross
  have hz' : z ∈ V(P') ∪ V(Q') := by
    by_contra hz'
    exact hnc ⟨P', Q', isCross_deleteBarVertex_iff.mpr
      ⟨⟨hd', a', b', c', d', hp.1, hq.1, ho⟩, hz'⟩⟩
  have obstruct {P Q : Graph V E} {a b c : V}
      (hp : C.IsOmegaPathWithEnds P z a) (hq : C.IsOmegaPathWithEnds Q b c)
      (hd : Disjoint V(P) V(Q)) (ho : C.Ω.Crosses z a b c) : False := by
    obtain ⟨y, hy, R, hRP, hR⟩ := path_after_first_hub_edge hp.1 hp.2.1
    have hQ' : Q ≤ (C.deleteBarVertex z).G := path_le_delete_attachment hq.1.le
      (Set.disjoint_left.mp hd hp.1.left_mem)
    exact hshort hy ho hR (hq.1.of_le hQ') (hd.mono_left hRP.vertexSet_mono)
  have findHub {P Q : Graph V E} {a b c d : V}
      (hP : ExtLinkages.IsCleanBoundaryPath C P a b) (hQ : C.IsOmegaPathWithEnds Q c d)
      (hd : Disjoint V(P) V(Q)) (ho : C.Ω.Crosses a b c d) (h : z ∈ V(P)) : False := by
    rcases (hP.2 ▸ ⟨h, hz⟩ : z ∈ ({a, b} : Set V)) with he | he
    · exact obstruct (he.symm ▸ hP.1) hQ hd (he.symm ▸ ho)
    · exact obstruct (he.symm ▸ hP.1.symm C) hQ hd (he.symm ▸ ho.swap_left)
  exact hz'.elim (findHub hp hq.1 hd' ho) (findHub hq hp.1 hd'.symm ho.symm)

/-- In a cap drawing, the neighbours of the restored vertex can be
unmarked boundary points. Alternation after replacing the hub's mark by
such a point rules out a cross and establishes rurality. -/
private theorem rural_of_neighbour_points_in_disc (hc : C.IsKConnected 4) (hz : z ∈ C.Ω.bar)
    {D : Set EuclideanPlane} {φ : Circle ≃ₜ subBd D}
    (Γ : GraphDrawing (C.deleteBarVertex z).G EuclideanPlane)
    (hD : IsClosedDisc D) (hU : Γ.drawing.U ⊆ D)
    (hagrees : DrawingAgreesWithOArcHomeo Γ (C.deleteBarVertex z).Ω (subBd D) φ)
    (hmarks : ∀ {y a b c : V} {p q r s : EuclideanPlane}, C.G.Adj z y → C.Ω.Crosses z a b c → y ≠ b → y ≠ c →
      p ∈ graphDrawingVertexSet Γ y → q ∈ graphDrawingVertexSet Γ a →
      r ∈ graphDrawingVertexSet Γ b → s ∈ graphDrawingVertexSet Γ c →
      PairsCrossOn (subBd D) p q r s) : C.IsRuralSociety := by
  have drawn (P : Graph V E) : graphDrawingSubgraphU Γ P ⊆ D :=
    (graphDrawingSubgraphU_subset_U' Γ P).trans hU
  apply rural_of_no_shortened_cross hc hz
  · rintro ⟨P, Q, hd, a, b, c, d, hP, hQ, hx⟩
    obtain ⟨x, hxP, hxQ⟩ := nonempty_inter_of_crosses_in_disc hD hagrees hP.1 hQ.1 (drawn P) (drawn Q) hx
    exact Set.disjoint_left.mp hd hxP hxQ
  · intro y a b c R Q hy ho hR hQ hd
    obtain ⟨hRc, hRconn, ⟨p, hp, hpR⟩, ⟨q, hq, hqR⟩⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hD hR (drawn R)
    obtain ⟨hQc, hQconn, ⟨r, hr, hrQ⟩, ⟨s, hs, hsQ⟩⟩ :=
      isCompact_and_isConnected_subgraphU_of_isGraphPathWithEnds hD hQ (drawn Q)
    have hyb : y ≠ b := fun he => Set.disjoint_left.mp hd hR.left_mem (he.symm ▸ hQ.left_mem)
    have hyc : y ≠ c := fun he => Set.disjoint_left.mp hd hR.left_mem (he.symm ▸ hQ.right_mem)
    have hx : PairsCrossOn (discBd D) p q r s := discBd_eq_subBd hD ▸ hmarks hy ho hyb hyc hp hq hr hs
    have hi := disc_crossing D (graphDrawingSubgraphU Γ R) (graphDrawingSubgraphU Γ Q)
      p q r s hD (drawn R) (drawn Q) hRc hQc hRconn hQconn hpR hqR hrQ hsQ hx
    obtain ⟨x, hxR, hxQ⟩ := nonempty_inter_vertexSet_of_nonempty_inter_subgraphU' Γ hR.le hQ.le hi
    exact Set.disjoint_left.mp hd hxR hxQ

/-- In angular coordinates cut at the hub's intended position, its
neighbours may precede all the old marks or follow all of them. Both
ends of the same gap may be used. -/
theorem rural_of_neighbours_in_disc_gap (hc : C.IsKConnected 4) (hz : z ∈ C.Ω.bar)
    {D : Set EuclideanPlane} {φ : Circle ≃ₜ subBd D}
    (Γ : GraphDrawing (C.deleteBarVertex z).G EuclideanPlane)
    (hD : IsClosedDisc D) (hU : Γ.drawing.U ⊆ D)
    (hagrees : DrawingAgreesWithOArcHomeo Γ (C.deleteBarVertex z).Ω (subBd D) φ)
    (θ : V → ℝ)
    (hangle : ∀ v ∈ C.Ω.bar \ {z}, 0 ≤ θ v ∧ θ v < 2 * Real.pi ∧
      (φ (Circle.exp (θ v))).val ∈ graphDrawingVertexSet Γ v)
    (horder : ∀ {a b}, C.Ω.IsClockwise3 z a b → θ a < θ b)
    (hgap : ∀ y, C.G.Adj z y → (φ (Circle.exp (θ y))).val ∈ graphDrawingVertexSet Γ y ∧
      ((0 ≤ θ y ∧ ∀ v ∈ C.Ω.bar \ {z}, θ y ≤ θ v) ∨
        (θ y < 2 * Real.pi ∧ ∀ v ∈ C.Ω.bar \ {z}, θ v ≤ θ y))) : C.IsRuralSociety := by
  apply rural_of_neighbour_points_in_disc hc hz Γ hD hU hagrees
  intro y a b c p q r s hy ho hyb hyc hp hq hr hs
  obtain ⟨hyPt, hyGap⟩ := hgap y hy
  have finish {b c r s} (h : C.Ω.IsClockwiseSeq [z, b, a, c]) (hyb : y ≠ b) (hyc : y ≠ c)
      (hr : r ∈ graphDrawingVertexSet Γ b) (hs : s ∈ graphDrawingVertexSet Γ c) :
      PairsCrossOn (subBd D) p q r s := by
    have hold {v : V} (hv : v ∈ [b, a, c]) : v ∈ C.Ω.bar \ {z} := by
      refine ⟨h.2.1 v (List.mem_cons_of_mem _ hv), ?_⟩
      rintro rfl
      exact (List.nodup_cons.mp h.1).1 hv
    have ha := hangle a (hold (by simp))
    have hb := hangle b (hold (by simp))
    have hc := hangle c (hold (by simp))
    have hab := horder (show C.Ω.IsClockwise3 z b a from h.sublist (by simp))
    have hac := horder (show C.Ω.IsClockwise3 z a c from h.sublist (by simp))
    have heq {v : V} {u : EuclideanPlane} (hu : u ∈ graphDrawingVertexSet Γ v)
        (hv : (φ (Circle.exp (θ v))).val ∈ graphDrawingVertexSet Γ v) :
        GraphMinor.GM19.cuffPoint φ (θ v) = u := hv.2.symm.trans hu.2
    have hp' := heq hp hyPt
    have hq' := heq hq ha.2.2
    have hr' := heq hr hb.2.2
    have hs' := heq hs hc.2.2
    rcases hyGap with ⟨hy0, hmin⟩ | ⟨hyP, hmax⟩
    · have hlt : θ y < θ b := lt_of_le_of_ne (hmin b (hold (by simp))) (fun he =>
        hyb (graphDrawingVertexSet_inj Γ hyPt (he.symm ▸ hb.2.2)))
      have hh := GraphMinor.GM21.pairsCrossOn_of_angles φ hlt hab hac (by linarith [hc.2.1])
      rwa [hp', hq', hr', hs'] at hh
    · have hlt : θ c < θ y := lt_of_le_of_ne (hmax c (hold (by simp))) (fun he =>
        hyc (graphDrawingVertexSet_inj Γ hyPt (he ▸ hc.2.2)))
      have hh := GraphMinor.GM21.pairsCrossOn_of_angles φ
        (show θ y < θ b + 2 * Real.pi by linarith [hb.1])
        (show θ b + 2 * Real.pi < θ a + 2 * Real.pi by linarith)
        (show θ a + 2 * Real.pi < θ c + 2 * Real.pi by linarith) (by linarith)
      rwa [GraphMinor.GM17.cuffPoint_add_two_pi, GraphMinor.GM17.cuffPoint_add_two_pi,
        GraphMinor.GM17.cuffPoint_add_two_pi, hp', hq', hr', hs'] at hh
  rcases ho with ho | ho
  · exact finish ho hyb hyc hr hs
  · have ho' : C.Ω.IsClockwiseSeq ([c, a, b] ++ [z]) := ho
    obtain ⟨hp, hs, hq, hr, hpq, hsr, hps, hpr, hqs, hqr, hh⟩ := finish ho'.append_comm hyc hyb hs hr
    exact ⟨hp, hr, hq, hs, hpq, hsr.symm, hpr, hps, hqr, hqs, hh.symm⟩

end

private theorem pair_sublist_of_idxOf_lt [DecidableEq V] {L : List V} {x y : V}
    (hx : x ∈ L) (hy : y ∈ L) (h : L.idxOf x < L.idxOf y) : [x, y].Sublist L := by
  let a : Fin L.length := ⟨L.idxOf x, List.idxOf_lt_length_iff.mpr hx⟩
  let b : Fin L.length := ⟨L.idxOf y, List.idxOf_lt_length_iff.mpr hy⟩
  let e : Fin 2 → Fin L.length := ![a, b]
  have he : StrictMono e := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [e, a, b]
  rw [List.sublist_iff_exists_fin_orderEmbedding_get_eq]
  exact ⟨OrderEmbedding.ofStrictMono e he, fun i => by fin_cases i <;> simp [e, a, b]⟩

/-- Inside a drawn cap, disjoint paths from the inner interface to the
outer marks induce the same order on the inner and outer intervals. -/
theorem interface_linkage_sublist_of_rural_cap {A : Society V E} (hr : A.IsRuralSociety)
    {C₀ L C₁ K : List V} (hcap : A.Ω.IsClockwiseSeq (C₀ ++ (L ++ (C₁ ++ K.reverse))))
    {f : V → V} {P : V → Graph V E}
    (hP : ∀ v ∈ K, f v ∈ L ∧ IsGraphPathWithEnds A.G (P v) v (f v))
    (hdis : ∀ u ∈ K, ∀ v ∈ K, u ≠ v → Disjoint V(P u) V(P v)) : (K.map f).Sublist L := by
  classical
  have hnK := List.nodup_reverse.mp
    (List.nodup_append.mp (List.nodup_append.mp (List.nodup_append.mp hcap.1).2.1).2.1).2.1
  have hmk (i : Fin (K.map f).length) : (K.map f)[i.val] ∈ L := by
    obtain ⟨v, hv, he⟩ := List.mem_map.mp (List.getElem_mem i.isLt : (K.map f)[i.val] ∈ _)
    exact he ▸ (hP v hv).1
  let e (i : Fin (K.map f).length) : Fin L.length :=
    ⟨L.idxOf (K.map f)[i.val], List.idxOf_lt_length_iff.mpr (hmk i)⟩
  refine List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    ⟨OrderEmbedding.ofStrictMono e ?_, fun i => (List.getElem_idxOf (List.idxOf_lt_length_iff.mpr (hmk i))).symm⟩
  intro i j hij
  let x := K[i.val]'(by simpa using i.isLt)
  let y := K[j.val]'(by simpa using j.isLt)
  have hx : x ∈ K := List.getElem_mem _
  have hy : y ∈ K := List.getElem_mem _
  have hne : x ≠ y := List.Nodup.getElem_inj_iff hnK |>.not.mpr (ne_of_lt hij)
  have hfne : f x ≠ f y := fun h =>
    Set.disjoint_left.mp (hdis x hx y hy hne) (hP x hx).2.right_mem (h.symm ▸ (hP y hy).2.right_mem)
  change L.idxOf (K.map f)[i.val] < L.idxOf (K.map f)[j.val]
  simp only [List.getElem_map]
  change L.idxOf (f x) < L.idxOf (f y)
  by_contra! hn
  have hidx : L.idxOf (f y) < L.idxOf (f x) := by
    refine lt_of_le_of_ne hn fun he => hfne ?_
    have h₁ := List.getElem_idxOf (xs := L) (x := f x) (List.idxOf_lt_length_iff.mpr (hP x hx).1)
    have h₂ := List.getElem_idxOf (xs := L) (x := f y) (List.idxOf_lt_length_iff.mpr (hP y hy).1)
    have he' : L[List.idxOf (f x) L]'(List.idxOf_lt_length_iff.mpr (hP x hx).1) =
        L[List.idxOf (f y) L]'(List.idxOf_lt_length_iff.mpr (hP y hy).1) :=
      congrArg L.get (Fin.ext he.symm)
    exact h₁.symm.trans (he'.trans h₂)
  have hfx : [f y, f x].Sublist L := pair_sublist_of_idxOf_lt (hP y hy).1 (hP x hx).1 hidx
  have hyx : [y, x].Sublist K.reverse := by
    have ht : [x, y].Sublist K := by
      apply pair_sublist_of_idxOf_lt hx hy
      change K.idxOf (K[i.val]'_) < K.idxOf (K[j.val]'_)
      rw [hnK.idxOf_getElem, hnK.idxOf_getElem]
      exact hij
    simpa using ht.reverse
  have ho : A.Ω.IsClockwiseSeq [f y, f x, y, x] := by
    have hsub := (List.nil_sublist C₀).append (hfx.append ((List.nil_sublist C₁).append hyx))
    simpa using hcap.sublist hsub
  obtain ⟨I, _, _, hr⟩ := hr
  exact not_omegaPathsCross_of_isRural hr
    ⟨(hdis x hx y hy hne).symm, f y, y, f x, x,
      ⟨(hP y hy).2.symm, fun h => (List.nodup_cons.mp ho.1).1 (h.symm ▸ (by simp : y ∈ [f x, y, x])),
        ho.2.1 _ (by simp), ho.2.1 _ (by simp)⟩,
      ⟨(hP x hx).2.symm, fun h => (List.nodup_cons.mp (List.nodup_cons.mp ho.1).2).1
        (h.symm ▸ (by simp : x ∈ [y, x])), ho.2.1 _ (by simp), ho.2.1 _ (by simp)⟩, Or.inl ho⟩

/-- A sole attachment can be restored in a gap of the cap drawing.
The disjoint paths through the cap determine the order used for descent. -/
theorem exists_strictly_smaller_ordered_truncation_of_disc_gap
    {S A : Society V E} {B : Graph V E} {z : V} (hsep : IsGraphSeparation S.G A.G B)
    (hproper : (V(A.G) \ V(B)).Nonempty) (hc : A.IsKConnected 4) (hz : z ∈ A.Ω.bar)
    {D : Set EuclideanPlane} {φ : Circle ≃ₜ subBd D}
    (Γ : GraphDrawing (A.deleteBarVertex z).G EuclideanPlane) (hD : IsClosedDisc D)
    (hU : Γ.drawing.U ⊆ D)
    (hagrees : DrawingAgreesWithOArcHomeo Γ (A.deleteBarVertex z).Ω (subBd D) φ)
    (θ : V → ℝ)
    (hangle : ∀ v ∈ A.Ω.bar \ {z}, 0 ≤ θ v ∧ θ v < 2 * Real.pi ∧
      (φ (Circle.exp (θ v))).val ∈ graphDrawingVertexSet Γ v)
    (horder : ∀ {a b}, A.Ω.IsClockwise3 z a b → θ a < θ b)
    (hgap : ∀ y, A.G.Adj z y → (φ (Circle.exp (θ y))).val ∈ graphDrawingVertexSet Γ y ∧
      ((0 ≤ θ y ∧ ∀ v ∈ A.Ω.bar \ {z}, θ y ≤ θ v) ∨
        (θ y < 2 * Real.pi ∧ ∀ v ∈ A.Ω.bar \ {z}, θ v ≤ θ y)))
    {L K M : List V} (houter : S.Ω.IsClockwiseSeq (L ++ M))
    (houterBar : {v | v ∈ L ++ M} = S.Ω.bar)
    (hcap : A.Ω.IsClockwiseSeq (L ++ K.reverse)) (hcapBar : {v | v ∈ L ++ K.reverse} = A.Ω.bar)
    (hK : {v | v ∈ K} = V(A.G) ∩ V(B)) (hM : {v | v ∈ M} = S.Ω.bar ∩ V(B))
    (hdisM : Disjoint V(A.G) {v | v ∈ M})
    {f : V → V} {P : V → Graph V E}
    (hP : ∀ v ∈ V(B) ∩ (V(A.G) ∪ S.Ω.bar),
      f v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P v) v (f v) ∧
        V(P v) ∩ V(B) = {v} ∧ V(P v) ∩ S.Ω.bar = {f v})
    (hinside : ∀ v ∈ K, f v ∈ L ∧ (P v) ≤ A.G)
    (hdis : (V(B) ∩ (V(A.G) ∪ S.Ω.bar)).Pairwise (fun v w => Disjoint V(P v) V(P w))) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = B ∧ V(W.G).ncard < V(S.G).ncard := by
  have hr := rural_of_neighbours_in_disc_gap hc hz Γ hD hU hagrees θ hangle horder hgap
  have hgate (v : V) (hv : v ∈ K) : v ∈ V(B) ∩ (V(A.G) ∪ S.Ω.bar) := by
    have h : v ∈ V(A.G) ∩ V(B) := hK ▸ (show v ∈ {w | w ∈ K} from hv)
    exact ⟨h.2, Or.inl h.1⟩
  have hmap := interface_linkage_sublist_of_rural_cap hr (C₀ := []) (C₁ := [])
    (by simpa using hcap) (f := f)
    (fun v hv => ⟨(hinside v hv).1, (hP v (hgate v hv)).2.1.of_le (hinside v hv).2⟩)
    (fun u hu v hv => hdis (hgate u hu) (hgate v hv))
  exact exists_strictly_smaller_ordered_truncation_of_split_rural_cap hsep hr hproper houter houterBar
    hcap hcapBar hK hM hdisM hP hdis hmap

private theorem clean_paths_out_of_minimum_cap {T : Society V E} {A B : Graph V E}
    {X Y : Set V} (hs : IsGraphSeparation T.G A B) (hX : X ⊆ V(A)) (hY : Y ⊆ V(B))
    (hYΩ : Y ⊆ T.Ω.bar) (hXY : X ∪ Y = T.Ω.bar)
    (hKΩ : Disjoint (V(A) ∩ V(B)) T.Ω.bar)
    (hmin : ∀ G H, IsGraphSeparation T.G G H → X ⊆ V(G) → Y ⊆ V(H) →
      (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard) :
    ∃ (f : V → V) (P : V → Graph V E),
      (∀ v ∈ V(A) ∩ V(B), f v ∈ Y ∧
        IsGraphPathWithEnds T.G (P v) v (f v) ∧ V(P v) ∩ V(A) = {v} ∧
        V(P v) ∩ T.Ω.bar = {f v}) ∧
      (V(A) ∩ V(B)).Pairwise (fun v w => Disjoint V(P v) V(P w)) := by
  classical
  let K := V(A) ∩ V(B)
  let U : Society V E := ⟨T.G, T.Ω.restrict Y hYΩ, T.finite_V, T.finite_E,
    (T.Ω.restrict_bar hYΩ).symm ▸ hYΩ.trans T.bar_subset⟩
  have hU : U.Ω.bar = Y := T.Ω.restrict_bar hYΩ
  obtain ⟨g, Q, hQ, hdis⟩ := exterior_linkage_of_minimum_separation
    (U := U) hs hX hY hU.symm.subset hmin
  have domain {v : V} (hv : v ∈ K) : v ∈ V(A) ∩ (V(B) ∪ U.Ω.bar) := ⟨hv.1, Or.inl hv.2⟩
  have hex (v : K) : ∃ u ∈ Y, ∃ P : Graph V E, P ≤ Q v ∧
      IsGraphPathWithEnds T.G P v u ∧ V(P) ∩ V(A) = {v.val} ∧ V(P) ∩ T.Ω.bar = {u} := by
    have hq := hQ v (domain v.property)
    obtain ⟨u, ⟨_, hu⟩, P, hPQ, hP, hb, _⟩ := hq.2.1.exists_first_hit
      (show (V(Q v) ∩ Y).Nonempty from ⟨g v, hq.2.1.right_mem, hU ▸ hq.1⟩)
    have hPA : V(P) ∩ V(A) = {v.val} := by
      refine subset_antisymm (fun w hw => ?_) (singleton_subset_iff.mpr ⟨hP.left_mem, v.property.1⟩)
      exact hq.2.2 ▸ ⟨hPQ.vertexSet_mono hw.1, hw.2⟩
    refine ⟨u, hu, P, hPQ, hP.mono hq.2.1.le, hPA, ?_⟩
    rw [← hXY, inter_union_distrib_left, hb]
    refine union_eq_right.mpr fun w hw => ?_
    have h : w = v.val := mem_singleton_iff.mp
      (hPA ▸ (show w ∈ V(P) ∩ V(A) from ⟨hw.1, hX hw.2⟩))
    exact (Set.disjoint_left.mp hKΩ v.property (h ▸ hXY ▸ Or.inl hw.2)).elim
  choose f hf P₀ hsub hpath hmeet hbar using hex
  let f' (v : V) := if hv : v ∈ K then f ⟨v, hv⟩ else v
  let P (v : V) := if hv : v ∈ K then P₀ ⟨v, hv⟩ else T.G
  have get (v : K) : f' v = f v ∧ P v = P₀ v := by simp [f', P, v.property]
  refine ⟨f', P, ?_, ?_⟩
  · intro v hv
    let w : K := ⟨v, hv⟩
    rw [(get w).1, (get w).2]
    exact ⟨hf w, hpath w, hmeet w, hbar w⟩
  · intro v hv w hw hne
    let a : K := ⟨v, hv⟩
    let b : K := ⟨w, hw⟩
    rw [(get a).2, (get b).2]
    exact (hdis (domain hv) (domain hw) hne).mono (hsub a).vertexSet_mono (hsub b).vertexSet_mono

private theorem extend_clean_interface_linkage {S : Society V E} {A B : Graph V E}
    (hKΩ : Disjoint (V(A) ∩ V(B)) S.Ω.bar) {f : V → V} {P : V → Graph V E}
    (hP : ∀ v ∈ V(A) ∩ V(B), f v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P v) v (f v) ∧
      V(P v) ∩ V(B) = {v} ∧ V(P v) ∩ S.Ω.bar = {f v})
    (hdis : (V(A) ∩ V(B)).Pairwise (fun v w => Disjoint V(P v) V(P w))) :
    ∃ (f' : V → V) (P' : V → Graph V E),
      (∀ v ∈ V(A) ∩ V(B), f' v = f v) ∧
      (∀ v ∈ V(B) ∩ (V(A) ∪ S.Ω.bar), f' v ∈ S.Ω.bar ∧
        IsGraphPathWithEnds S.G (P' v) v (f' v) ∧
        V(P' v) ∩ V(B) = {v} ∧ V(P' v) ∩ S.Ω.bar = {f' v}) ∧
      (V(B) ∩ (V(A) ∪ S.Ω.bar)).Pairwise (fun v w => Disjoint V(P' v) V(P' w)) := by
  classical
  let f' (v : V) := if v ∈ S.Ω.bar then v else f v
  let P' (v : V) := if hv : v ∈ S.Ω.bar then walkSubgraph (GraphWalk.nil (S.bar_subset hv)) else P v
  have hsingle {v : V} (hv : v ∈ S.Ω.bar) : V(P' v) = {v} := by
    simp [P', hv, vertexSet_walkSubgraph, GraphWalk.support]
  have info (v : V) (hv : v ∈ V(B) ∩ (V(A) ∪ S.Ω.bar)) :
      f' v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P' v) v (f' v) ∧
        V(P' v) ∩ V(B) = {v} ∧ V(P' v) ∩ S.Ω.bar = {f' v} := by
    by_cases h : v ∈ S.Ω.bar
    · rw [show f' v = v from ite_eq_left h]
      refine ⟨h, ?_, ?_, ?_⟩
      · simpa only [P', dite_eq_left h] using
          (isGraphPathWithEnds_walkSubgraph (W := GraphWalk.nil (S.bar_subset h)) (List.nodup_singleton v))
      · rw [hsingle h]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hv.1)
      · rw [hsingle h]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr h)
    · simpa only [f', P', ite_eq_right h, dite_eq_right h] using hP v ⟨hv.2.resolve_right h, hv.1⟩
  refine ⟨f', P', fun v hv => ite_eq_right (Set.disjoint_left.mp hKΩ hv), info, ?_⟩
  intro v hv w hw hne
  have sing {x y : V} (hx : x ∈ V(B)) (hy : y ∈ V(B) ∩ (V(A) ∪ S.Ω.bar))
      (hxy : x ≠ y) (hb : x ∈ S.Ω.bar) : Disjoint V(P' x) V(P' y) := by
    rw [hsingle hb, disjoint_singleton_left]
    exact fun hxP => hxy (mem_singleton_iff.mp ((info y hy).2.2.1 ▸ ⟨hxP, hx⟩))
  by_cases hvb : v ∈ S.Ω.bar
  · exact sing hv.1 hw hne hvb
  by_cases hwb : w ∈ S.Ω.bar
  · exact (sing hw.1 hv hne.symm hwb).symm
  simpa only [P', dite_eq_right hvb, dite_eq_right hwb] using
    hdis ⟨hv.2.resolve_right hvb, hv.1⟩ ⟨hw.2.resolve_right hwb, hw.1⟩ hne

/-- A rural enlarged cap with interface off the outer boundary descends
using a spoke disjoint from the inward linkage of its old interface. -/
theorem OrderedMinimumBumpRegions.strict_truncation_of_rural_augmented_interface
    {k r : ℕ} (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    {A : Society V E} {B : Graph V E} {Z : Set V} {z a : V} {Q : Graph V E} {P : V → Graph V E}
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hzZ : z ∈ Z)
    (hsep : IsGraphSeparation S.G A.G B)
    (hAV : V(A.G) = insert z V(R.left i)) (hAG : R.left i ≤ A.G)
    (hK : V(A.G) ∩ V(B) = insert z (V(R.left i) ∩ V(R.right i)))
    (hKΩ : Disjoint (V(A.G) ∩ V(B)) S.Ω.bar)
    (ha : a ∈ R.roots i) (hQ : IsGraphPathWithEnds S.G Q z a)
    (hQΩ : V(Q) ∩ S.Ω.bar ⊆ {z, a})
    (hQV : V(Q) \ {z} ⊆ V(R.left i) \ V(R.right i))
    (hP : ∀ w ∈ V(R.left i) ∩ V(R.right i), (∃ b ∈ R.roots i,
      IsFromToPathWithEnds (R.left i) (P w) (R.roots i) (V(R.left i) ∩ V(R.right i)) b w) ∧
      Disjoint V(Q) V(P w))
    (hPP : (V(R.left i) ∩ V(R.right i)).Pairwise fun w v => Disjoint V(P w) V(P v))
    {L K M : List V} (houter : S.Ω.IsClockwiseSeq (L ++ M)) (houterBar : {v | v ∈ L ++ M} = S.Ω.bar)
    (hL : {v | v ∈ L} = R.roots i) (hKL : {v | v ∈ K} = V(A.G) ∩ V(B))
    (hcap : A.Ω.IsClockwiseSeq (L ++ K.reverse)) (hcapBar : {v | v ∈ L ++ K.reverse} = A.Ω.bar)
    (hr : A.IsRuralSociety) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      V(W.G).ncard < V(S.G).ncard := by
  classical
  let J := V(R.left i) ∩ V(R.right i)
  let I := V(A.G) ∩ V(B)
  change I = insert z J at hK
  change Disjoint I S.Ω.bar at hKΩ
  change {v | v ∈ K} = I at hKL
  have hOldG := (R.separation i).1
  have hOldZ {v : V} (hv : v ∈ V(R.left i)) : v ∉ Z :=
    (hTG ▸ hOldG.vertexSet_mono hv : v ∈ V(deleteVertices S.G Z)).2
  have hzA : z ∉ V(R.left i) := fun h => hOldZ h hzZ
  have hzΩ : z ∉ S.Ω.bar := Set.disjoint_left.mp hKΩ (hK.symm ▸ mem_insert z J)
  have hJΩ : Disjoint J S.Ω.bar := hKΩ.mono_left (hK.symm ▸ subset_insert z J)
  have hroots {v : V} (hv : v ∈ V(R.left i)) (hbar : v ∈ S.Ω.bar) : v ∈ R.roots i := by
    by_contra h
    exact Set.disjoint_left.mp hJΩ ⟨hv, R.complement_right i ⟨hΩ.1.symm ▸ ⟨hbar, hOldZ hv⟩, h⟩⟩ hbar
  have hzB : z ∈ V(B) := (hK.symm ▸ mem_insert z J : z ∈ I).2
  have hAB {v : V} (hv : v ∈ V(R.left i) \ V(R.right i)) : v ∉ V(B) := by
    intro hB
    rcases mem_insert_iff.mp (hK ▸ (show v ∈ I from ⟨hAG.vertexSet_mono hv.1, hB⟩)) with he | h
    · exact hzA (he ▸ hv.1)
    · exact hv.2 h.2
  have haΩ := hΩ.bar_subset (R.roots_boundary i ha)
  have hQb : V(Q) ∩ V(B) = {z} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hQ.left_mem, hzB⟩)
    intro v hv
    by_contra hn
    exact hAB (hQV ⟨hv.1, hn⟩) hv.2
  have hQo : V(Q) ∩ S.Ω.bar = {a} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hQ.right_mem, haΩ⟩)
    intro v hv
    exact (hQΩ hv).resolve_left (fun he => hzΩ (he ▸ hv.2))
  have hQA : Q ≤ A.G := by
    refine ⟨fun v hv => ?_, ?_⟩
    · by_cases e : v = z
      · exact hAV.symm ▸ mem_insert_iff.mpr (Or.inl e)
      · exact hAG.vertexSet_mono (hQV ⟨hv, e⟩).1
    · intro e u v h
      have heA : e ∈ E(A.G) := by
        rcases (show e ∈ E(A.G) ∪ E(B) from hsep.2.2.2.1.symm ▸ hQ.le.edgeSet_mono h.edge_mem) with he | he
        · exact he
        have hB : B.IsLink e u v := (hsep.2.1.isLink_iff he).mpr (h.mono hQ.le)
        by_cases hu : u = z
        · by_cases hv : v = z
          · subst u v
            exact (hQ.not_isLoopAt h.edge_mem z (h.mono hQ.le)).elim
          · exact (hAB (hQV ⟨h.right_mem, hv⟩) hB.right_mem).elim
        · exact (hAB (hQV ⟨h.left_mem, hu⟩) hB.left_mem).elim
      exact (hsep.1.isLink_iff heA).mpr (h.mono hQ.le)
  choose b hbR hbPath using fun w : J => ((hP w w.property).1)
  let f (w : V) := if hw : w ∈ J then b ⟨w, hw⟩ else a
  let F (w : V) := if w ∈ J then P w else Q
  have hf (w : J) : f w = b w := dite_eq_left w.property
  have hF (w : J) : F w = P w := ite_eq_left w.property
  have hfz : f z = a := dite_eq_right (fun h => hzA h.1)
  have hFz : F z = Q := ite_eq_right (fun h => hzA h.1)
  have allP (v : V) (hv : v ∈ I) :
      f v ∈ R.roots i ∧ IsGraphPathWithEnds A.G (F v) v (f v) ∧
        V(F v) ∩ V(B) = {v} ∧ V(F v) ∩ S.Ω.bar = {f v} := by
    rcases mem_insert_iff.mp (hK ▸ hv) with rfl | hvJ
    · rw [hfz, hFz]
      exact ⟨ha, hQ.of_le hQA, hQb, hQo⟩
    let w : J := ⟨v, hvJ⟩
    rw [show f v = b w from hf w, show F v = P v from hF w]
    have hw := hbPath w
    have hwC := hw.1.le.trans hAG
    refine ⟨hbR w, hw.1.symm.mono hAG, ?_, ?_⟩
    · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hw.1.right_mem, hv.2⟩)
      intro u hu
      have huI : u ∈ insert z J := hK ▸ (show u ∈ I from ⟨hwC.vertexSet_mono hu.1, hu.2⟩)
      have huJ := (mem_insert_iff.mp huI).resolve_left
        (fun he => hzA (he ▸ hw.1.le.vertexSet_mono hu.1))
      exact hw.eq_right_of_mem_Y hu.1 huJ
    · refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hw.1.left_mem, hΩ.bar_subset (R.roots_boundary i (hbR w))⟩)
      intro u hu
      exact hw.eq_left_of_mem_X hu.1 (hroots (hw.1.le.vertexSet_mono hu.1) hu.2)
  have hdis : I.Pairwise (fun v w => Disjoint V(F v) V(F w)) := by
    intro v hv w hw hne
    rcases mem_insert_iff.mp (hK ▸ hv) with rfl | hvJ
    · rcases mem_insert_iff.mp (hK ▸ hw) with rfl | hwJ
      · exact (hne rfl).elim
      rw [hFz, show F w = P w from hF ⟨w, hwJ⟩]
      exact (hP _ hwJ).2
    rcases mem_insert_iff.mp (hK ▸ hw) with rfl | hwJ
    · rw [hFz, show F v = P v from hF ⟨v, hvJ⟩]
      exact (hP _ hvJ).2.symm
    · rw [show F v = P v from hF ⟨v, hvJ⟩, show F w = P w from hF ⟨w, hwJ⟩]
      exact hPP hvJ hwJ hne
  obtain ⟨f', F', hfe, hFext, hdis'⟩ := extend_clean_interface_linkage hKΩ
    (fun v hv => ⟨hΩ.bar_subset (R.roots_boundary i (allP _ hv).1),
      (allP _ hv).2.1.mono hsep.1, (allP _ hv).2.2⟩) hdis
  have hmem {v : V} (hv : v ∈ K) : v ∈ I := hKL ▸ (show v ∈ {w | w ∈ K} from hv)
  have hmap : (K.map f').Sublist L := by
    rw [List.map_congr_left (fun v hv => hfe v (hmem hv))]
    exact interface_linkage_sublist_of_rural_cap hr (C₀ := []) (C₁ := [])
      (by simpa using hcap)
      (fun v hv => ⟨(show f v ∈ {w | w ∈ L} from hL.symm ▸
        (allP _ (hKL ▸ (show v ∈ {w | w ∈ K} from hv))).1),
        (allP _ (hKL ▸ (show v ∈ {w | w ∈ K} from hv))).2.1⟩)
      (fun v hv w hw => hdis (hKL ▸ (show v ∈ {u | u ∈ K} from hv))
        (hKL ▸ (show w ∈ {u | u ∈ K} from hw)))
  have hM : {v | v ∈ M} = S.Ω.bar ∩ V(B) := by
    ext v
    constructor
    · intro hv
      have hvΩ := houterBar ▸ (show v ∈ {u | u ∈ L ++ M} from List.mem_append_right L hv)
      by_contra h
      have hvB : v ∉ V(B) := fun hb => h ⟨hvΩ, hb⟩
      have hvA := (show v ∈ V(A.G) ∪ V(B) from hsep.2.2.1.symm ▸ S.bar_subset hvΩ).resolve_right hvB
      have hvA' : v ∈ insert z V(R.left i) := hAV ▸ hvA
      have hvOld := (mem_insert_iff.mp hvA').resolve_left (fun he => hzΩ (he ▸ hvΩ))
      have hvL : v ∈ {w | w ∈ L} := hL.symm ▸ hroots hvOld hvΩ
      exact (List.nodup_append.mp houter.1).2.2 v hvL v hv rfl
    · rintro ⟨hvΩ, hvB⟩
      have hvm : v ∈ {u | u ∈ L ++ M} := houterBar.symm ▸ hvΩ
      refine (List.mem_append.mp hvm).resolve_left (fun h => ?_)
      exact Set.disjoint_left.mp hKΩ ⟨hAG.vertexSet_mono (R.roots_left i (hL ▸ h)), hvB⟩ hvΩ
  have hdisM : Disjoint V(A.G) {v | v ∈ M} :=
    Set.disjoint_left.mpr fun v hv h => Set.disjoint_left.mp hKΩ ⟨hv, (hM ▸ h).2⟩ (hM ▸ h).1
  obtain ⟨W, N, ht, hl, _, hlt⟩ := exists_strictly_smaller_ordered_truncation_of_split_rural_cap
    hsep hr ⟨a, hAG.vertexSet_mono (R.roots_left i ha), hAB (hQV ⟨hQ.right_mem,
      fun he => hzΩ (he ▸ haΩ)⟩)⟩ houter houterBar hcap hcapBar hKL hM hdisM hFext hdis' hmap
  exact ⟨W, N, ht, hl, hlt⟩

private theorem cross_free_cap_interface_order {S T : Society V E} {Z : Set V}
    {A B : Graph V E} (hs : IsGraphSeparation T.G A B)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    {X Y : Set V} (hX : X ⊆ T.Ω.bar) (hY : Y ⊆ T.Ω.bar) (hXY : Disjoint X Y)
    {L M : List V} (hLM : S.Ω.IsClockwiseSeq (L ++ M))
    (hL : {v | v ∈ L} = X) (hM : Y ⊆ {v | v ∈ M})
    {f g : V → V} {P Q : V → Graph V E}
    (hP : ∀ v ∈ V(A) ∩ V(B), f v ∈ X ∧ IsGraphPathWithEnds T.G (P v) v (f v) ∧
      V(P v) ∩ V(B) = {v} ∧ V(P v) ∩ T.Ω.bar = {f v})
    (hQ : ∀ v ∈ V(A) ∩ V(B), g v ∈ Y ∧ IsGraphPathWithEnds T.G (Q v) v (g v) ∧
      V(Q v) ∩ V(A) = {v} ∧ V(Q v) ∩ T.Ω.bar = {g v})
    (hdP : (V(A) ∩ V(B)).Pairwise (fun v w => Disjoint V(P v) V(P w)))
    (hdQ : (V(A) ∩ V(B)).Pairwise (fun v w => Disjoint V(Q v) V(Q w))) :
    ∃ K : List V, {v | v ∈ K} = V(A) ∩ V(B) ∧ (K.map f).Sublist L ∧ (K.reverse.map g).Sublist M := by
  let I := V(A) ∩ V(B)
  let R (v : V) := subgraphUnion T.G (P v) (Q v)
  have crossMeet {v w x : V} (hv : v ∈ I) (hw : w ∈ I) (hxP : x ∈ V(P v)) (hxQ : x ∈ V(Q w)) :
      x = v ∧ x = w := by
    have hB : x ∈ V(B) := by
      rcases (hs.2.2.1.symm ▸ (hQ w hw).2.1.le.vertexSet_mono hxQ : x ∈ V(A) ∪ V(B)) with h | h
      · have he : x = w := mem_singleton_iff.mp ((hQ w hw).2.2.1 ▸ ⟨hxQ, h⟩)
        exact he.symm ▸ hw.2
      · exact h
    have exv : x = v := mem_singleton_iff.mp ((hP v hv).2.2.1 ▸ ⟨hxP, hB⟩)
    exact ⟨exv, mem_singleton_iff.mp ((hQ w hw).2.2.1 ▸ ⟨hxQ, exv.symm ▸ hv.1⟩)⟩
  have hp (v : V) (hv : v ∈ I) : T.IsOmegaPathWithEnds (R v) (f v) (g v) := by
    have h := (hP v hv).2.1.symm.subgraphUnion (hQ v hv).2.1
      (subset_antisymm (fun _ hx => (crossMeet hv hv hx.1 hx.2).1)
        (singleton_subset_iff.mpr ⟨(hP v hv).2.1.left_mem, (hQ v hv).2.1.left_mem⟩))
    exact ⟨h, fun he => Set.disjoint_left.mp hXY (hP v hv).1 (he.symm ▸ (hQ v hv).1),
      hX (hP v hv).1, hY (hQ v hv).1⟩
  have hRd : I.Pairwise (fun v w => Disjoint V(R v) V(R w)) := by
    intro v hv w hw hne
    change Disjoint (V(subgraphUnion T.G (P v) (Q v))) (V(subgraphUnion T.G (P w) (Q w)))
    rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, disjoint_union_left,
      disjoint_union_right, disjoint_union_right]
    refine ⟨⟨hdP hv hw hne, Set.disjoint_left.mpr fun x hx hy => ?_⟩,
      ⟨Set.disjoint_left.mpr fun x hx hy => ?_, hdQ hv hw hne⟩⟩
    · obtain ⟨ex, ey⟩ := crossMeet hv hw hx hy
      exact hne (ex.symm.trans ey)
    · obtain ⟨ex, ey⟩ := crossMeet hw hv hy hx
      exact hne (ey.symm.trans ex)
  apply reverse_sublist_of_noninterleaving (List.nodup_append.mp hLM.1).1
    (List.nodup_append.mp hLM.1).2.1 (f := f) (g := g)
    (fun v hv => (show f v ∈ {a | a ∈ L} from hL.symm ▸ (hP v hv).1)) (fun v hv => hM (hQ v hv).1)
  · intro v hv w hw he
    by_contra hne
    exact Set.disjoint_left.mp (hRd hv hw hne) (hp v hv).1.left_mem (he.symm ▸ (hp w hw).1.left_mem)
  · intro v hv w hw he
    by_contra hne
    exact Set.disjoint_left.mp (hRd hv hw hne) (hp v hv).1.right_mem (he.symm ▸ (hp w hw).1.right_mem)
  · intro v hv w hw hfw hgw
    have hne : v ≠ w := fun he => by
      have hn := (List.nodup_append.mp hLM.1).1.sublist hfw
      simp [he] at hn
    have horder : S.Ω.IsClockwiseSeq [f v, f w, g v, g w] := hLM.sublist (hfw.append hgw)
    have horder' : T.Ω.IsClockwiseSeq [f v, f w, g v, g w] := hΩ.isClockwiseSeq_iff.mpr
      ⟨by
        intro a ha
        simp only [mem_ofPred_eq, List.mem_cons, List.mem_nil_iff, or_false] at ha
        rcases ha with rfl | rfl | rfl | rfl
        · exact (hp v hv).2.2.1
        · exact (hp w hw).2.2.1
        · exact (hp v hv).2.2.2
        · exact (hp w hw).2.2.2,
      horder⟩
    exact hnc ⟨R v, R w, hRd hv hw hne, f v, g v, f w, g w, hp v hv, hp w hw, Or.inl horder'⟩

/-- A minimum unattached rural cap with an interval of roots and an
interface off the original boundary gives strict ordered linked descent. -/
theorem OrderedMinimumBumpRegions.strict_truncation_of_rural_cap_of_disjoint_interface
    {S T : Society V E} {Z : Set V} {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r)
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G))
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z = ∅)
    (hk : Disjoint (V(R.left i) ∩ V(R.right i)) S.Ω.bar)
    {L M : List V} (hLM : S.Ω.IsOrbitList (L ++ M))
    (hL : {v | v ∈ L} = R.roots i) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      W.G = (deleteVertices S.G (V(R.left i) \ V(R.right i))).deleteEdges E(R.left i) ∧
      V(W.G).ncard < V(S.G).ncard := by
  classical
  let A := R.left i
  let B := R.right i
  let C := (deleteVertices S.G (V(A) \ V(B))).deleteEdges E(A)
  let I := V(A) ∩ V(B)
  let X := R.roots i
  let Y := T.Ω.bar \ X
  have hs := R.separation i
  have hsc : IsGraphSeparation S.G A C := unattached_cap_separation hTG hs ha
  have hTC : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have hCB : V(C) = V(S.G) \ (V(A) \ V(B)) := rfl
  have hAC : V(A) ∩ V(C) = I := by
    rw [hCB]
    ext v
    exact ⟨fun h => ⟨h.1, by by_contra hn; exact h.2.2 ⟨h.1, hn⟩⟩,
      fun h => ⟨h.1, hsc.1.vertexSet_mono h.1, fun hv => hv.2 h.2⟩⟩
  have hX := R.roots_boundary i
  have hY : Y ⊆ T.Ω.bar := sdiff_subset
  have hXY : X ∪ Y = T.Ω.bar := by
    exact (union_subset hX hY).antisymm fun v hv => by
      by_cases hx : v ∈ X
      · exact Or.inl hx
      · exact Or.inr ⟨hv, hx⟩
  have hkt : Disjoint I T.Ω.bar := hk.mono_right hΩ.bar_subset
  have ht := clockwise_of_orbit hLM
  have inL (v : V) : v ∈ L ↔ v ∈ X := by
    change v ∈ ({v | v ∈ L} : Set V) ↔ v ∈ X
    rw [hL]
  have inLM (v : V) : v ∈ L ++ M ↔ v ∈ S.Ω.bar := by
    change v ∈ ({v | v ∈ L ++ M} : Set V) ↔ _
    rw [hLM.2.2.1]
  have hAL : V(A) ∩ S.Ω.bar = X := by
    refine subset_antisymm ?_ (subset_inter (R.roots_left i) (hX.trans hΩ.bar_subset))
    rintro v ⟨hvA, hv⟩
    have hvT : v ∈ T.Ω.bar := hΩ.1.symm ▸ ⟨hv,
      (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hs.1.vertexSet_mono hvA).2⟩
    by_contra h
    exact Set.disjoint_left.mp hk ⟨hvA, R.complement_right i ⟨hvT, h⟩⟩ hv
  have hM : {v | v ∈ M} = S.Ω.bar ∩ V(C) := by
    ext v
    change v ∈ M ↔ _
    constructor
    · intro hv
      have hb := ht.2.1 v (List.mem_append_right _ hv)
      refine ⟨hb, S.bar_subset hb, fun h => ?_⟩
      exact (List.nodup_append.mp ht.1).2.2 v ((inL v).mpr (hAL ▸ ⟨h.1, hb⟩)) v hv rfl
    · rintro ⟨hv, hvC⟩
      rcases List.mem_append.mp ((inLM v).mpr hv) with hin | hin
      · have hvI : v ∈ I := hAC ▸ ⟨R.roots_left i ((inL v).mp hin), hvC⟩
        exact (Set.disjoint_left.mp (show Disjoint I S.Ω.bar from hk) hvI hv).elim
      · exact hin
  have hdisM : Disjoint V(A) {v | v ∈ M} := Set.disjoint_left.mpr fun v hvA hvM => by
    have hv := show v ∈ S.Ω.bar ∩ V(C) from hM ▸ hvM
    exact Set.disjoint_left.mp (show Disjoint I S.Ω.bar from hk) (hAC ▸ ⟨hvA, hv.2⟩) hv.1
  obtain ⟨f, P, hP, hdP⟩ := clean_paths_out_of_minimum_cap (IsGraphSeparation.symm hs)
    (R.complement_right i) (R.roots_left i) hX (by rw [union_comm]; exact hXY)
    (by rw [inter_comm]; exact hkt) (fun G H hsep hG hH => by
      rw [inter_comm V(B), inter_comm V(G)]
      exact R.minimum i H G (IsGraphSeparation.symm hsep) hH hG)
  rw [inter_comm V(B) V(A)] at hP hdP
  obtain ⟨g, Q, hQ, hdQ⟩ := clean_paths_out_of_minimum_cap hs (R.roots_left i) (R.complement_right i)
    hY hXY hkt (R.minimum i)
  have hYM : Y ⊆ {v | v ∈ M} := by
    intro v hv
    exact (List.mem_append.mp ((inLM v).mpr (hΩ.bar_subset hv.1))).resolve_left
      fun hvL => hv.2 ((inL v).mp hvL)
  obtain ⟨K, hK, hf, hg⟩ :=
    cross_free_cap_interface_order hs hΩ hnc hX hY disjoint_sdiff_right ht hL hYM hP hQ hdP hdQ
  have inK (v : V) : v ∈ K ↔ v ∈ I := by
    change v ∈ ({v | v ∈ K} : Set V) ↔ _
    rw [hK]
  obtain ⟨g', Q', hg', hQ', hdQ'⟩ := extend_clean_interface_linkage
    (S := T) (A := B) (B := A) (by rw [inter_comm]; exact hkt)
    (fun v hv => let h := hQ v (inter_comm V(B) V(A) ▸ hv); ⟨hY h.1, h.2⟩)
    (by rw [inter_comm]; exact hdQ)
  let D := V(A) ∩ (V(B) ∪ T.Ω.bar)
  have hcapBar : {v | v ∈ L ++ K.reverse} = D := by
    ext v
    change v ∈ L ++ K.reverse ↔ v ∈ _
    rw [List.mem_append, List.mem_reverse]
    rw [inL, inK, ← hAL]
    exact ⟨fun h => h.elim (fun hv => ⟨hv.1, Or.inr
      (hΩ.1.symm ▸ ⟨hv.2, (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hs.1.vertexSet_mono hv.1).2⟩)⟩)
      (fun hv => ⟨hv.1, Or.inl hv.2⟩),
      fun h => h.2.elim (fun hv => Or.inr ⟨h.1, hv⟩)
        (fun hv => Or.inl ⟨h.1, hΩ.bar_subset hv⟩)⟩
  have hgi : InjOn g' D := by
    intro a ha b hb he
    by_contra hne
    exact Set.disjoint_left.mp (hdQ' ha hb hne) (hQ' a ha).2.1.right_mem
      (he.symm ▸ (hQ' b hb).2.1.right_mem)
  obtain ⟨Ω', hbar, horder⟩ := exists_boundary_pullback T.Ω
    (T.finite_V.subset (inter_subset_left.trans hs.1.vertexSet_mono)) g' hgi (fun v hv => (hQ' v hv).1)
  let U : Society V E := ⟨A, Ω', T.finite_V.subset hs.1.vertexSet_mono,
    T.finite_E.subset hs.1.edgeSet_mono, hbar ▸ inter_subset_left⟩
  have hr : U.IsRuralSociety := by
    refine rural_region_of_two_attachments_and_boundary_linkage hc hZ hTG hs ?_
      (by rw [ha, ncard_empty]; decide) hnc g' Q' (fun v hv => (hQ' v (hbar ▸ hv)).1) ?_
      (fun v hv => (hQ' v (hbar ▸ hv)).2.1) (fun v hv => (hQ' v (hbar ▸ hv)).2.2.1.subset)
      (hbar.symm ▸ hdQ')
    · rintro v ⟨hvA, hvB | hvΩ⟩
      · exact hbar.symm ▸ ⟨hvA, Or.inl hvB⟩
      · exact hbar.symm ▸ ⟨hvA, Or.inr (hΩ.1.symm ▸
          ⟨hvΩ, (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hs.1.vertexSet_mono hvA).2⟩)⟩
    · intro a b c d h
      exact h.elim (fun h => Or.inl ((horder _ (fun v hv => hbar ▸ h.2.1 v hv)).mp h))
        (fun h => Or.inr ((horder _ (fun v hv => hbar ▸ h.2.1 v hv)).mp h))
  have hcap : U.Ω.IsClockwiseSeq (L ++ K.reverse) := by
    apply (horder _ (fun v hv => (show v ∈ D from hcapBar ▸ hv))).mpr
    have hmap : L.map g' = L := by
      calc
        L.map g' = L.map id := List.map_congr_left fun v hv => by
          have hvT := hX ((inL v).mp hv)
          have hq := hQ' v ⟨R.roots_left i ((inL v).mp hv), Or.inr hvT⟩
          exact (mem_singleton_iff.mp (hq.2.2.2 ▸ ⟨hq.2.1.left_mem, hvT⟩)).symm
        _ = L := List.map_id L
    have hgg : K.reverse.map g' = K.reverse.map g :=
      List.map_congr_left fun v hv => hg' v (inter_comm V(A) V(B) ▸ ((inK v).mp (List.mem_reverse.mp hv)))
    rw [List.map_append, hmap, hgg]
    refine hΩ.isClockwiseSeq_iff.mpr ⟨?_, ht.sublist ((List.Sublist.refl L).append hg)⟩
    rintro v hv
    rcases List.mem_append.mp hv with h | h
    · exact hX ((inL v).mp h)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
      exact hY (hQ x ((inK x).mp (List.mem_reverse.mp hx))).1
  have hpS (v : V) (hv : v ∈ I) : f v ∈ S.Ω.bar ∧ IsGraphPathWithEnds S.G (P v) v (f v) ∧
      V(P v) ∩ V(C) = {v} ∧ V(P v) ∩ S.Ω.bar = {f v} := by
    have h := hP v hv
    have hmeet : V(P v) ∩ V(C) = {v} := by
      refine subset_antisymm (fun w hw => ?_)
        (singleton_subset_iff.mpr ⟨h.2.1.left_mem, inter_subset_right (hAC.symm ▸ hv)⟩)
      have hwB : w ∈ V(B) := by
        rcases (hs.2.2.1.symm ▸ h.2.1.le.vertexSet_mono hw.1 : w ∈ V(A) ∪ V(B)) with hA | hB
        · by_contra hn
          exact (hCB ▸ hw.2 : w ∈ V(S.G) \ (V(A) \ V(B))).2 ⟨hA, hn⟩
        · exact hB
      exact h.2.2.1 ▸ ⟨hw.1, hwB⟩
    have hb := hΩ.bar_subset (hX h.1)
    refine ⟨hb, h.2.1.mono hTC, hmeet, subset_antisymm ?_ (singleton_subset_iff.mpr ⟨h.2.1.right_mem, hb⟩)⟩
    rintro w ⟨hwP, hwΩ⟩
    exact h.2.2.2 ▸ ⟨hwP, hΩ.1.symm ▸ ⟨hwΩ,
      (show w ∈ V(deleteVertices S.G Z) from hTG ▸ h.2.1.le.vertexSet_mono hwP).2⟩⟩
  obtain ⟨f', P', hf', hP', hdP'⟩ := extend_clean_interface_linkage
    (A := A) (B := C) (hAC.symm ▸ hk) (fun v hv => hpS v (hAC ▸ hv)) (hAC.symm ▸ hdP)
  have hmap : (K.map f').Sublist L := by
    rwa [List.map_congr_left fun v hv => hf' v (hAC.symm ▸ ((inK v).mp hv))]
  obtain ⟨P₀, a, _, hP₀, hP₀A, hP₀B⟩ := R.interior_bump i
  have haC : a ∉ V(C) := fun h =>
    h.2 ⟨hP₀A.vertexSet_mono hP₀.1.1.left_mem, Set.disjoint_left.mp hP₀B hP₀.1.1.left_mem⟩
  exact exists_strictly_smaller_ordered_truncation_of_split_rural_cap hsc hr
    ⟨a, hP₀A.vertexSet_mono hP₀.1.1.left_mem, haC⟩ ht hLM.2.2.1 hcap
    (hcapBar.trans hbar.symm) (hK.trans hAC.symm) hM hdisM hP' hdP' hmap

/-- A sole interface vertex off the original boundary can replace the
interval of outer roots of an unattached rural cap. -/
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
  obtain ⟨Q, a, _, hQ, hQA, hQB⟩ := R.interior_bump i
  have haA : a ∈ V(A.G) := hA.symm ▸ hQA.vertexSet_mono hQ.1.1.left_mem
  have haB : a ∉ V(B) := fun h =>
    h.2 ⟨haA, fun hR => Set.disjoint_left.mp hQB hQ.1.1.left_mem hR⟩
  have hdisM : Disjoint V(A.G) {v | v ∈ M} := by
    refine Set.disjoint_left.mpr fun v hvA hvM => ?_
    have hvAB : v ∈ V(A.G) ∩ V(B) := ⟨hvA, ((inM v).mp hvM).2⟩
    exact hw ((mem_singleton_iff.mp (hAB ▸ hvAB)) ▸ ((inM v).mp hvM).1)
  exact exists_strictly_smaller_ordered_truncation_of_split_rural_cap (B := B) hs hr ⟨a, haA, haB⟩
    (clockwise_of_orbit hLM) hLM.2.2.1 (K := [w]) (by simpa using hcap)
    (by simpa using hcapBar) (by simpa using hAB.symm) (Set.ext inM) hdisM
    (fun v hv => ⟨(hP' v hv).1, (hP' v hv).2.1, (hP' v hv).2.2.1, (hP' v hv).2.2.2.1⟩)
    hdis (List.singleton_sublist.mpr hfw)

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

/-- An unattached minimum cap with a proper boundary interval and exactly its
two ends shared with the exterior gives strict ordered-linked descent. -/
theorem strict_truncation_of_unattached_closed_cap
    {S T : Society V E} {A B : Graph V E} {Z : Set V} {u v : V} {L M : List V}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hsep : IsGraphSeparation T.G A B)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (hu : u ∈ T.Ω.bar) (hv : v ∈ T.Ω.bar) (hneq : u ≠ v)
    (hXA : closedSocietyInterval T.Ω u v ⊆ V(A))
    (hYB : closedSocietyInterval T.Ω v u ⊆ V(B))
    (hmin : ∀ G H, IsGraphSeparation T.G G H → closedSocietyInterval T.Ω u v ⊆ V(G) →
      closedSocietyInterval T.Ω v u ⊆ V(H) → (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard)
    (hK : (V(A) ∩ V(B)) ∩ T.Ω.bar = {u, v})
    (hproper : (V(A) \ V(B)).Nonempty)
    (ha : regionInteriorAttachments S A B Z = ∅)
    (ho : S.Ω.IsClockwiseSeq ([u] ++ (L ++ ([v] ++ M))))
    (hoBar : {x | x ∈ [u] ++ (L ++ ([v] ++ M))} = S.Ω.bar)
    (hL : {x | x ∈ L} = T.Ω.interval u v) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      V(W.G).ncard < V(S.G).ncard := by
  classical
  let X := closedSocietyInterval T.Ω u v
  let Y := closedSocietyInterval T.Ω v u
  let C := V(A) ∩ V(B)
  let J := C \ T.Ω.bar
  let B' := (deleteVertices S.G (V(A) \ V(B))).deleteEdges E(A)
  have hsep' : IsGraphSeparation S.G A B' := unattached_cap_separation hTG hsep ha
  have hBv : V(B') = V(S.G) \ (V(A) \ V(B)) := rfl
  have hCT : C ⊆ V(T.G) := inter_subset_left.trans hsep.1.vertexSet_mono
  have hTS : T.G ≤ S.G := hTG ▸ deleteVertices_le _ _
  have hCY : C = {u, v} ∪ J := by
    change C ∩ T.Ω.bar = _ at hK
    rw [← hK]
    exact (inter_union_sdiff C T.Ω.bar).symm
  have hAX : V(A) ∩ T.Ω.bar = X := by
    refine subset_antisymm ?_ fun x hx => ⟨hXA hx, closed_interval_subset_bar hu hv hx⟩
    rintro x ⟨hx, hxb⟩
    rcases (closed_intervals_cover_bar hu hv hneq).symm ▸ hxb with h | h
    · exact h
    · exact Or.inl (hK ▸ ⟨⟨hx, hYB h⟩, hxb⟩)
  have hAX' : V(A) ∩ S.Ω.bar = X := by
    rw [← hAX]
    refine subset_antisymm ?_ (inter_subset_inter_right _ hΩ.bar_subset)
    rintro x ⟨hx, hxΩ⟩
    exact ⟨hx, hΩ.1.symm ▸ ⟨hxΩ, (show x ∈ V(deleteVertices S.G Z) from
      hTG ▸ hsep.1.vertexSet_mono hx).2⟩⟩
  have hAc : V(A) ∩ V(B') = C := by
    rw [hBv]
    ext x
    constructor
    · rintro ⟨hx, _, hn⟩
      exact ⟨hx, by by_contra h; exact hn ⟨hx, h⟩⟩
    · rintro ⟨hx, hb⟩
      exact ⟨hx, hsep'.1.vertexSet_mono hx, fun h => h.2 hb⟩
  have hdisJB : Disjoint J S.Ω.bar := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hxb
    exact hx.2 (hΩ.1.symm ▸ ⟨hxb, (show x ∈ V(deleteVertices S.G Z) from
      hTG ▸ hCT hx.1).2⟩)
  have hpL : ∀ x ∈ L, x ∈ V(A) \ V(B) := by
    intro x hx
    have hi : x ∈ T.Ω.interval u v := hL ▸ hx
    refine ⟨hXA (Or.inr hi), fun hb => hi.1.2 ?_⟩
    exact hK ▸ ⟨⟨hXA (Or.inr hi), hb⟩, hi.1.1⟩
  have hmA : Disjoint V(A) {x | x ∈ M} := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hm
    have hoX : x ∈ S.Ω.bar := hoBar ▸ (show x ∈ {z | z ∈ [u] ++ (L ++ ([v] ++ M))} from
      List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hm)))
    have hxX := (show x ∈ X from hAX' ▸ ⟨hx, hoX⟩)
    have hnot : x ∉ [u] ++ (L ++ [v]) := by
      intro hl
      have hd : (([u] ++ (L ++ [v])) ++ M).Nodup := by
        simpa only [List.append_assoc] using ho.1
      exact (List.nodup_append.mp hd).2.2 x hl x hm rfl
    rcases hxX with (he | he) | he
    · exact hnot (List.mem_append_left _ (by simpa using he))
    · exact hnot (List.mem_append_right _ (List.mem_append_right _ (by simpa using he)))
    · exact hnot (List.mem_append_right _ (List.mem_append_left _ (show x ∈ {z | z ∈ L} from hL.symm ▸ he)))
  obtain ⟨f, g, P, Q, hP, hQ, hd⟩ :=
    minimum_separation_longitude_halves hsep hXA (closed_interval_subset_bar hu hv)
      hYB (closed_interval_subset_bar hv hu) hmin
  let D := V(A) ∩ (V(B) ∪ T.Ω.bar)
  have hD : D = X ∪ J := by
    change V(A) ∩ (V(B) ∪ T.Ω.bar) = X ∪ J
    rw [inter_union_distrib_left, hAX]
    change C ∪ X = X ∪ J
    rw [hCY, union_assoc, union_comm J, ← union_assoc, union_eq_right.mpr (show ({u, v} : Set V) ⊆ X from subset_union_left)]
  have hDJ : Disjoint X J := by
    exact Set.disjoint_left.mpr fun x hx hJ => hJ.2 (closed_interval_subset_bar hu hv hx)
  have hA' : ∀ x ∈ J, V(Q x) ∩ V(A) = {x} := fun x hx => (hQ x hx.1).2.2
  have hgb : ∀ x ∈ J, g x ∈ T.Ω.bar := fun x hx =>
    closed_interval_subset_bar hv hu (hQ x hx.1).1
  have hgM : ∀ x ∈ J, g x ∈ M := by
    intro x hx
    have hxg : g x ∉ V(A) := by
      intro h
      have hmem : g x ∈ V(Q x) ∩ V(A) := ⟨(hQ x hx.1).2.1.right_mem, h⟩
      exact hx.2 (mem_singleton_iff.mp (hA' x hx ▸ hmem) ▸ hgb x hx)
    have hm := hoBar.symm ▸ hΩ.bar_subset (hgb x hx)
    rcases (List.mem_append.mp hm) with h | h
    · exact (hxg ((List.mem_singleton.mp h).symm ▸ hXA (Or.inl (Or.inl rfl)))).elim
    rcases List.mem_append.mp h with h | h
    · exact (hxg (hpL _ h).1).elim
    rcases List.mem_append.mp h with h | h
    · exact (hxg ((List.mem_singleton.mp h).symm ▸ hXA (Or.inl (Or.inr rfl)))).elim
    · exact h
  have hinj : InjOn g J := by
    intro x hx y hy he
    by_contra hne
    exact Set.disjoint_left.mp (hd hx.1 hy.1 hne)
      (Or.inr (hQ x hx.1).2.1.right_mem) (Or.inr (he.symm ▸ (hQ y hy.1).2.1.right_mem))
  let e (x : V) := if x ∈ T.Ω.bar then x else g x
  let R (x : V) := if hx : x ∈ T.Ω.bar then walkSubgraph (GraphWalk.nil (T.bar_subset hx)) else Q x
  have hinfo (x : V) (hx : x ∈ D) :
      e x ∈ T.Ω.bar ∧ IsGraphPathWithEnds T.G (R x) x (e x) ∧ V(R x) ∩ V(A) = {x} := by
    by_cases hxΩ : x ∈ T.Ω.bar
    · have hr : V(R x) = {x} := by simp [R, hxΩ, vertexSet_walkSubgraph, GraphWalk.support]
      refine ⟨by simpa only [e, ite_eq_left hxΩ] using hxΩ, ?_,
        by rw [hr]; exact inter_eq_left.mpr (singleton_subset_iff.mpr hx.1)⟩
      simp only [R, e, dite_eq_left hxΩ, ite_eq_left hxΩ]
      exact isGraphPathWithEnds_walkSubgraph (List.nodup_singleton _)
    · have hxJ : x ∈ J := ⟨⟨hx.1, hx.2.resolve_right hxΩ⟩, hxΩ⟩
      simpa only [R, e, dite_eq_right hxΩ, ite_eq_right hxΩ] using
        ⟨hgb x hxJ, (hQ x hxJ.1).2.1.mono hsep.2.1, hA' x hxJ⟩
  have hRd : D.Pairwise (fun x y => Disjoint V(R x) V(R y)) := by
    have single {x y : V} (hxΩ : x ∈ T.Ω.bar) (hx : x ∈ D) (hy : y ∈ D) (hne : x ≠ y) :
        Disjoint V(R x) V(R y) := by
      have hRx : V(R x) = {x} := by simp [R, hxΩ, vertexSet_walkSubgraph, GraphWalk.support]
      rw [hRx, disjoint_singleton_left]
      exact fun h => hne (mem_singleton_iff.mp ((hinfo y hy).2.2 ▸ ⟨h, hx.1⟩))
    intro x hx y hy hne
    by_cases hxΩ : x ∈ T.Ω.bar
    · exact single hxΩ hx hy hne
    by_cases hyΩ : y ∈ T.Ω.bar
    · exact (single hyΩ hy hx (Ne.symm hne)).symm
    have hxJ : x ∈ J := ⟨⟨hx.1, hx.2.resolve_right hxΩ⟩, hxΩ⟩
    have hyJ : y ∈ J := ⟨⟨hy.1, hy.2.resolve_right hyΩ⟩, hyΩ⟩
    simpa only [R, dite_eq_right hxΩ, dite_eq_right hyΩ] using
      (hd hxJ.1 hyJ.1 hne).mono subset_union_right subset_union_right
  have heinj : InjOn e D := by
    intro x hx y hy he
    by_contra hn
    exact Set.disjoint_left.mp (hRd hx hy hn) (hinfo x hx).2.1.right_mem (he.symm ▸ (hinfo y hy).2.1.right_mem)
  obtain ⟨Ω', hΩ', hord⟩ :=
    exists_boundary_pullback T.Ω (T.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono))
      e heinj (fun x hx => (hinfo x hx).1)
  let C' : Society V E := ⟨A, Ω', T.finite_V.subset hsep.1.vertexSet_mono,
    T.finite_E.subset hsep.1.edgeSet_mono, hΩ'.symm ▸ inter_subset_left⟩
  have hCBar : C'.Ω.bar = D := hΩ'
  have hCr : C'.IsRuralSociety := by
    apply rural_region_of_two_attachments_and_boundary_linkage (S := S) (U := T) hc hZ hTG
      hsep ?_ (by rw [ha, ncard_empty]; decide) hnc e R
      (fun v hv => (hinfo v (hCBar ▸ hv)).1) ?_
      (fun v hv => (hinfo v (hCBar ▸ hv)).2.1)
      (fun v hv => (hinfo v (hCBar ▸ hv)).2.2.subset) (hCBar.symm ▸ hRd)
    · rw [hCBar]
      rintro x ⟨hx, hxB | hxΩ⟩
      · exact ⟨hx, Or.inl hxB⟩
      · exact ⟨hx, Or.inr (hΩ.1.symm ▸ ⟨hxΩ,
          (show x ∈ V(deleteVertices S.G Z) from hTG ▸ hsep.1.vertexSet_mono hx).2⟩)⟩
    · intro x y z w h
      have hh : ∀ x ∈ C'.Ω.bar, x ∈ V(A) ∩ (V(B) ∪ T.Ω.bar) := by
        intro z hz
        change z ∈ D
        exact hCBar ▸ hz
      exact h.elim (fun h => Or.inl ((hord _ (fun v hv => hh v (h.2.1 v hv))).mp h))
        (fun h => Or.inr ((hord _ (fun v hv => hh v (h.2.1 v hv))).mp h))
  let _ : Nonempty V := ⟨u⟩
  let N := M.filter fun v => decide (v ∈ g '' J)
  let K := (N.map (Function.invFunOn g J)).reverse
  have hN (x : V) : x ∈ N ↔ x ∈ g '' J := by
    simp only [N, List.mem_filter, decide_eq_true_eq]
    refine ⟨And.right, fun h => ⟨?_, h⟩⟩
    obtain ⟨y, hy, rfl⟩ := h
    exact hgM y hy
  have hKm (x : V) : x ∈ K ↔ x ∈ J := by
    simp only [K, List.mem_reverse, List.mem_map, hN]
    constructor
    · rintro ⟨p, ⟨y, hy, rfl⟩, rfl⟩
      exact Function.invFunOn_apply_mem hy
    · intro hx
      exact ⟨g x, mem_image_of_mem g hx, hinj.leftInvOn_invFunOn hx⟩
  have hKmap : K.reverse.map e = N := by
    simp only [K, List.reverse_reverse, List.map_map]
    trans N.map id
    · apply List.map_congr_left
      intro x hxN
      obtain ⟨y, hy, rfl⟩ := (hN _).mp hxN
      have hyinv := hinj.leftInvOn_invFunOn hy
      change e (Function.invFunOn g J (g y)) = g y
      rw [hyinv]
      exact ite_eq_right hy.2
    · exact List.map_id _
  have htCap (x : V) : x ∈ [u] ++ (L ++ ([v] ++ K.reverse)) ↔ x ∈ D := by
    rw [hD]
    simp only [List.mem_append, List.mem_singleton, List.mem_reverse, hKm]
    have hLt : x ∈ L ↔ x ∈ T.Ω.interval u v := by
      change x ∈ {z | z ∈ L} ↔ _
      rw [hL]
    change x = u ∨ x ∈ L ∨ x = v ∨ x ∈ J ↔ (x ∈ ({u, v} : Set V) ∨ x ∈ T.Ω.interval u v) ∨ x ∈ J
    simp only [mem_insert_iff, mem_singleton_iff, hLt]
    tauto
  have hoCap : C'.Ω.IsClockwiseSeq ([u] ++ (L ++ ([v] ++ K.reverse))) := by
    apply (hord _ (fun x hx => (htCap x).mp hx)).mpr
    have heFix (x : V) (hx : x ∈ T.Ω.bar) : e x = x := ite_eq_left hx
    have hLe : L.map e = L := by
      trans L.map id
      · apply List.map_congr_left
        exact fun x hx => heFix x (show x ∈ T.Ω.interval u v from hL ▸ hx).1.1
      · exact List.map_id _
    rw [List.map_append, List.map_append, List.map_append, hLe, hKmap]
    simp only [List.map_singleton, heFix u hu, heFix v hv]
    refine (hΩ.isClockwiseSeq_iff).mpr ⟨?_, ho.sublist ((List.Sublist.refl [u]).append
      ((List.Sublist.refl L).append ((List.Sublist.refl [v]).append List.filter_sublist)))⟩
    intro x hx
    rcases List.mem_append.mp hx with he | hx
    · exact (List.mem_singleton.mp he).symm ▸ hu
    rcases List.mem_append.mp hx with he | hx
    · exact (show x ∈ T.Ω.interval u v from hL ▸ he).1.1
    rcases List.mem_append.mp hx with he | hx
    · exact (List.mem_singleton.mp he).symm ▸ hv
    obtain ⟨y, hy, rfl⟩ := (hN _).mp hx
    exact hgb y hy
  have incoming (x : J) : ∃ p ∈ L, ∃ F ≤ P x.val,
      IsGraphPathWithEnds A F x.val p ∧ V(F) ∩ V(B') = {x.val} ∧ V(F) ∩ S.Ω.bar = {p} := by
    obtain ⟨hf, hp, hmeet⟩ := hP x.val x.property.1
    have haf : f x.val ∈ S.Ω.bar := hΩ.bar_subset (closed_interval_subset_bar hu hv hf)
    obtain ⟨p, ⟨hpV, hpΩ⟩, F, hFP, hF, hFΩ, _⟩ :=
      hp.symm.exists_first_hit ⟨f x.val, hp.left_mem, haf⟩
    have hpX : p ∈ X := hAX' ▸ ⟨hp.le.vertexSet_mono hpV, hpΩ⟩
    have hpN : p ≠ x.val := fun he => Set.disjoint_left.mp hdisJB x.property (he ▸ hpΩ)
    have hpB : p ∉ V(B) := fun h => hpN (mem_singleton_iff.mp (hmeet ▸ ⟨hpV, h⟩))
    have hpL : p ∈ L := by
      change p ∈ {z | z ∈ L}
      rw [hL]
      rcases hpX with (he | he) | h
      · exact (hpB (he.symm ▸ hYB (Or.inl (Or.inr rfl)))).elim
      · exact (hpB (he.symm ▸ hYB (Or.inl (Or.inl rfl)))).elim
      · exact h
    refine ⟨p, hpL, F, hFP, hF.mono hp.le, ?_, hFΩ⟩
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hF.left_mem,
      (show x.val ∈ V(A) ∩ V(B') from hAc.symm ▸ x.property.1).2⟩)
    rintro z ⟨hzF, hzB'⟩
    have hzP := hFP.vertexSet_mono hzF
    have hzB : z ∈ V(B) := (show z ∈ C from hAc ▸ ⟨hp.le.vertexSet_mono hzP, hzB'⟩).2
    exact hmeet ▸ ⟨hzP, hzB⟩
  choose p hp F hFP hF hFB hFΩ using incoming
  let I := V(B') ∩ (V(A) ∪ S.Ω.bar)
  have hIJ (x : V) (hx : x ∈ I) (hn : x ∉ S.Ω.bar) : x ∈ J := by
    have hxc : x ∈ C := hAc ▸ ⟨hx.2.resolve_right hn, hx.1⟩
    exact ⟨hxc, fun h => hn (hΩ.bar_subset h)⟩
  let q (x : V) := if hx : x ∈ J then p ⟨x, hx⟩ else x
  let G (x : V) := if hx : x ∈ J then F ⟨x, hx⟩ else
    if h : x ∈ S.Ω.bar then walkSubgraph (GraphWalk.nil (S.bar_subset h)) else S.G
  have hJq (x : J) : q x.val = p x := dite_eq_left x.property
  have hJG (x : J) : G x.val = F x := dite_eq_left x.property
  have sing (x : V) (hx : x ∈ S.Ω.bar) : V(G x) = {x} := by
    have hnJ : x ∉ J := fun h => Set.disjoint_left.mp hdisJB h hx
    simp [G, hnJ, hx, vertexSet_walkSubgraph, GraphWalk.support]
  have feet (x : V) (hx : x ∈ I) : q x ∈ S.Ω.bar ∧
      IsGraphPathWithEnds S.G (G x) x (q x) ∧ V(G x) ∩ V(B') = {x} ∧
      V(G x) ∩ S.Ω.bar = {q x} := by
    by_cases h : x ∈ S.Ω.bar
    · have hnJ : x ∉ J := fun hx => Set.disjoint_left.mp hdisJB hx h
      have hq : q x = x := dite_eq_right hnJ
      rw [hq]
      refine ⟨h, ?_, ?_, ?_⟩
      · simpa only [G, dite_eq_right hnJ, dite_eq_left h] using
          (isGraphPathWithEnds_walkSubgraph (W := GraphWalk.nil (S.bar_subset h)) (List.nodup_singleton x))
      · rw [sing x h]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr hx.1)
      · rw [sing x h]
        exact inter_eq_left.mpr (singleton_subset_iff.mpr h)
    · let j : J := ⟨x, hIJ x hx h⟩
      rw [show q x = p j from hJq j, show G x = F j from hJG j]
      exact ⟨hΩ.bar_subset (show p j ∈ T.Ω.interval u v from hL ▸ hp j).1.1,
        (hF j).mono hsep'.1, hFB j, hFΩ j⟩
  have hGd : I.Pairwise (fun x y => Disjoint V(G x) V(G y)) := by
    have single {x y : V} (hxΩ : x ∈ S.Ω.bar) (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) :
        Disjoint V(G x) V(G y) := by
      rw [sing _ hxΩ, disjoint_singleton_left]
      exact fun h => hne (mem_singleton_iff.mp ((feet y hy).2.2.1 ▸ ⟨h, hx.1⟩))
    intro x hx y hy hne
    by_cases hxΩ : x ∈ S.Ω.bar
    · exact single hxΩ hx hy hne
    by_cases hyΩ : y ∈ S.Ω.bar
    · exact (single hyΩ hy hx (Ne.symm hne)).symm
    let i : J := ⟨x, hIJ x hx hxΩ⟩
    let j : J := ⟨y, hIJ y hy hyΩ⟩
    rw [show G x = F i from hJG i, show G y = F j from hJG j]
    exact (hd i.property.1 j.property.1 hne).mono
      ((hFP i).vertexSet_mono.trans subset_union_left)
      ((hFP j).vertexSet_mono.trans subset_union_left)
  have hKlist : {x | x ∈ [u] ∨ x ∈ K ∨ x ∈ [v]} = V(C'.G) ∩ V(B') := by
    change _ = V(A) ∩ V(B')
    rw [hAc, hCY]
    ext x
    simp only [mem_ofPred_eq, List.mem_singleton, hKm, mem_union, mem_insert_iff]
    tauto
  have hMlist : {x | x ∈ [u] ∨ x ∈ [v] ∨ x ∈ M} = S.Ω.bar ∩ V(B') := by
    have huB : u ∈ V(B') := (show u ∈ V(A) ∩ V(B') from hAc.symm ▸
      ⟨hXA (Or.inl (Or.inl rfl)), hYB (Or.inl (Or.inr rfl))⟩).2
    have hvB : v ∈ V(B') := (show v ∈ V(A) ∩ V(B') from hAc.symm ▸
      ⟨hXA (Or.inl (Or.inr rfl)), hYB (Or.inl (Or.inl rfl))⟩).2
    ext x
    simp only [mem_ofPred_eq, List.mem_singleton]
    constructor
    · rintro (rfl | rfl | hx)
      · exact ⟨hΩ.bar_subset hu, huB⟩
      · exact ⟨hΩ.bar_subset hv, hvB⟩
      · have hoX := hoBar ▸ (show x ∈ {z | z ∈ [u] ++ (L ++ ([v] ++ M))} from
          List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hx)))
        exact ⟨hoX, (hsep'.2.2.1.symm ▸ S.bar_subset hoX : x ∈ V(A) ∪ V(B')).resolve_left
          (fun h => Set.disjoint_left.mp hmA h hx)⟩
    · rintro ⟨hx, hc⟩
      have hxall := hoBar.symm ▸ hx
      rcases (List.mem_append.mp hxall) with h | h
      · exact Or.inl (List.mem_singleton.mp h)
      rcases List.mem_append.mp h with h | h
      · exact ((show x ∈ V(S.G) \ (V(A) \ V(B)) from hBv ▸ hc).2 (hpL x h)).elim
      rcases List.mem_append.mp h with h | h
      · exact Or.inr (Or.inl (List.mem_singleton.mp h))
      · exact Or.inr (Or.inr h)
  have hmap : (K.map q).Sublist L := by
    apply interface_linkage_sublist_of_rural_cap hCr (C₀ := [u]) (C₁ := [v])
      (P := G) hoCap
    · intro x hx
      let j : J := ⟨x, (hKm x).mp hx⟩
      rw [show q x = p j from hJq j, show G x = F j from hJG j]
      exact ⟨hp j, hF j⟩
    · intro x hx y hy hne
      let i : J := ⟨x, (hKm x).mp hx⟩
      let j : J := ⟨y, (hKm y).mp hy⟩
      rw [show G x = F i from hJG i, show G y = F j from hJG j]
      exact (hd i.property.1 j.property.1 hne).mono
        ((hFP i).vertexSet_mono.trans subset_union_left)
        ((hFP j).vertexSet_mono.trans subset_union_left)
  have hp' : (V(C'.G) \ V(B')).Nonempty := by
    obtain ⟨x, hx⟩ := hproper
    exact ⟨x, hx.1, fun hxB' => hx.2 (show x ∈ C from hAc ▸ ⟨hx.1, hxB'⟩).2⟩
  obtain ⟨W, N, htW, hlW, _, hlt⟩ :=
    exists_strictly_smaller_ordered_truncation_of_split_rural_cap_with_corners
      hsep' hCr hp' (by simp : [u].length ≤ 1) (by simp : [v].length ≤ 1)
      ho hoBar hoCap ((Set.ext htCap).trans hCBar.symm) hKlist hMlist hmA feet hGd hmap
  exact ⟨W, N, htW, hlW, hlt⟩

private theorem exists_clockwise_interval_parts {Ω : CyclicPerm V} {u v : V}
    (hu : u ∈ Ω.bar) (hv : v ∈ Ω.bar) (hne : u ≠ v) :
    ∃ L M, Ω.IsClockwiseSeq ([u] ++ (L ++ ([v] ++ M))) ∧
      {x | x ∈ [u] ++ (L ++ ([v] ++ M))} = Ω.bar ∧ {x | x ∈ L} = Ω.interval u v := by
  obtain ⟨C, _, hC, hfirst, hcw⟩ := Ω.exists_isClockwiseSeq_of_subset_bar Subset.rfl hu
  cases C with
  | nil => exact False.elim (by simpa using (show u ∈ {x | x ∈ ([] : List V)} from hC.symm ▸ hu))
  | cons a C =>
    have hfirst : a = u := hfirst (by simp)
    subst a
    have hvC : v ∈ C :=
      (List.mem_cons.mp (show v ∈ {x | x ∈ u :: C} from hC.symm ▸ hv)).resolve_left hne.symm
    obtain ⟨L, M, rfl⟩ := List.append_of_mem hvC
    refine ⟨L, M, hcw, hC, ?_⟩
    have hLm {x : V} (hx : x ∈ L) : x ∈ Ω.interval u v := by
      have hsub : [u, x, v].Sublist ([u] ++ (L ++ ([v] ++ M))) :=
        (List.Sublist.refl [u]).append ((List.singleton_sublist.mpr hx).append (List.sublist_append_left _ _))
      exact Ω.mem_interval_of_lt (hcw.sublist hsub) (i₁ := 0) (i₂ := 1) (i₃ := 2)
        (by decide) (by decide) (by simp)
    have hMm {x : V} (hx : x ∈ M) : x ∈ Ω.interval v u := by
      have hsub : [u, v, x].Sublist ([u] ++ (L ++ ([v] ++ M))) :=
        (List.Sublist.refl [u]).append
          (((List.Sublist.refl [v]).append (List.singleton_sublist.mpr hx)).trans
            (List.sublist_append_right _ _))
      exact Ω.mem_interval_rotate_left (Ω.mem_interval_of_lt (hcw.sublist hsub)
        (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
    refine subset_antisymm (fun x hx => hLm hx) ?_
    intro x hx
    rcases List.mem_cons.mp (show x ∈ {z | z ∈ u :: (L ++ v :: M)} from hC.symm ▸ hx.1.1)
      with rfl | h
    · exact (hx.1.2 (Or.inl rfl)).elim
    rcases List.mem_append.mp h with h | h
    · exact h
    rcases List.mem_cons.mp h with rfl | h
    · exact (hx.1.2 (Or.inr rfl)).elim
    · exact (Set.disjoint_left.mp (Ω.disjoint_interval_swap u v) hx (hMm h)).elim

/-- An unattached minimum cap yields strict ordered-linked descent when its
shared boundary consists of the two ends of a boundary interval retained from
the original society. -/
theorem strict_truncation_of_unattached_retained_closed_cap
    {S T : Society V E} {A B : Graph V E} {Z : Set V} {u v : V}
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hsep : IsGraphSeparation T.G A B)
    (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (hu : u ∈ T.Ω.bar) (hv : v ∈ T.Ω.bar) (hneq : u ≠ v)
    (hXA : closedSocietyInterval T.Ω u v ⊆ V(A))
    (hYB : closedSocietyInterval T.Ω v u ⊆ V(B))
    (hmin : ∀ G H, IsGraphSeparation T.G G H → closedSocietyInterval T.Ω u v ⊆ V(G) →
      closedSocietyInterval T.Ω v u ⊆ V(H) → (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard)
    (hK : (V(A) ∩ V(B)) ∩ T.Ω.bar = {u, v})
    (hproper : (V(A) \ V(B)).Nonempty)
    (ha : regionInteriorAttachments S A B Z = ∅)
    (hretain : S.Ω.interval u v ⊆ Zᶜ) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      V(W.G).ncard < V(S.G).ncard := by
  obtain ⟨L, M, hcS, hLS, hL⟩ :=
    exists_clockwise_interval_parts (hΩ.bar_subset hu) (hΩ.bar_subset hv) hneq
  have hI : T.Ω.interval u v = S.Ω.interval u v := by
    rw [hΩ.interval_eq hu hv, inter_eq_left]
    intro x hx
    exact hΩ.1.symm ▸ ⟨hx.1.1, hretain hx⟩
  exact strict_truncation_of_unattached_closed_cap hc hZ hTG hΩ hsep hnc
    hu hv hneq hXA hYB hmin hK hproper ha hcS hLS (hL.trans hI.symm)

/-- An unattached normalized cap gives strict ordered-linked descent. -/
theorem NormalizedClosedIntervalCaps.strict_truncation_of_unattached_cap
    {S T : Society V E} {Z : Set V} {n k r : ℕ} {t : Fin n → V}
    (R : NormalizedClosedIntervalCaps S T Z t k r) (i : Fin r)
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ha : regionInteriorAttachments S (R.left i) (R.right i) Z = ∅) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      V(W.G).ncard < V(S.G).ncard := by
  obtain ⟨hP, hPA, hPB⟩ := R.strict_bump i
  exact strict_truncation_of_unattached_retained_closed_cap hc hZ hTG hΩ (R.separation i) hnc
    (R.lower_mem i) (R.upper_mem i) (R.corners_distinct i)
    ((R.left_trace i).symm.subset.trans inter_subset_left)
    ((R.right_trace i).symm.subset.trans inter_subset_left) (R.minimum i) (R.boundary_gates i)
    ⟨R.bump_start i, hPA.vertexSet_mono hP.1.1.left_mem,
      Set.disjoint_left.mp hPB hP.1.1.left_mem⟩ ha (R.complete_interval i)

/-- An unattached minimum subcap with the same closed base gives ordered
descent after removing its extra boundary gates. -/
theorem NormalizedClosedIntervalCaps.strict_truncation_of_unattached_minimum_subcap
    {S T : Society V E} {Z : Set V} {n k r : ℕ} {t : Fin n → V}
    (R : NormalizedClosedIntervalCaps S T Z t k r) (i : Fin r)
    (hc : S.IsKConnected 6) (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) (hnc : ¬ ∃ P Q, T.IsCross P Q)
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hb : range t = S.Ω.bar)
    {A B P : Graph V E} {a b : V} (hsep : IsGraphSeparation T.G A B)
    (hA : A ≤ R.left i)
    (hL : closedSocietyInterval T.Ω (t (R.lower i)) (t (R.upper i)) ⊆ V(A))
    (hR : closedSocietyInterval T.Ω (t (R.upper i)) (t (R.lower i)) ⊆ V(B))
    (hmin : ∀ G H, IsGraphSeparation T.G G H →
      closedSocietyInterval T.Ω (t (R.lower i)) (t (R.upper i)) ⊆ V(G) →
      closedSocietyInterval T.Ω (t (R.upper i)) (t (R.lower i)) ⊆ V(H) →
      (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard)
    (ha : regionInteriorAttachments S A B Z = ∅)
    (hP : IsBump T P a b) (hPA : P ≤ A) (hPB : Disjoint V(P) V(B)) :
    ∃ W N, IsPlanarTruncation S W N ∧ HasOrderedTruncationLinkage S W ∧
      V(W.G).ncard < V(S.G).ncard := by
  obtain ⟨F, e, hF, hFbar, he⟩ := exists_boundary_subenumeration ht hb hΩ
  obtain ⟨l, hl⟩ := (show t (R.lower i) ∈ range F.get from hFbar.symm ▸ R.lower_mem i)
  obtain ⟨u, hu⟩ := (show t (R.upper i) ∈ range F.get from hFbar.symm ▸ R.upper_mem i)
  have hinj := List.nodup_ofFn.mp ht.1
  have el : e l = R.lower i := hinj ((he l).trans hl)
  have eu : e u = R.upper i := hinj ((he u).trans hu)
  have hlu : l < u := e.lt_iff_lt.mp (el.symm ▸ eu.symm ▸ R.corners_ordered i)
  have htrace : V(A) ∩ T.Ω.bar = closedSocietyInterval T.Ω (t (R.lower i)) (t (R.upper i)) :=
    ((inter_subset_inter_left _ hA.vertexSet_mono).trans (R.left_trace i).subset).antisymm
      (subset_inter hL (closed_interval_subset_bar (R.lower_mem i) (R.upper_mem i)))
  have hL' : V(A) ∩ T.Ω.bar = closedSocietyInterval T.Ω (F.get l) (F.get u) := by
    simpa only [hl, hu] using htrace
  have hR' : closedSocietyInterval T.Ω (F.get u) (F.get l) ⊆ V(B) := by
    simpa only [hl, hu] using hR
  have hmin' (G H : Graph V E) (h : IsGraphSeparation T.G G H)
      (hG : closedSocietyInterval T.Ω (F.get l) (F.get u) ⊆ V(G))
      (hH : closedSocietyInterval T.Ω (F.get u) (F.get l) ⊆ V(H)) :
      (V(A) ∩ V(B)).ncard ≤ (V(G) ∩ V(H)).ncard :=
    hmin G H h (by simpa only [hl, hu] using hG) (by simpa only [hl, hu] using hH)
  obtain ⟨p, q, C, D, hp, hpq, hq, hsep', hCA, hBD, hC, hD, hgate, hPC, hPD, hminD⟩ :=
    exists_shrinking_minimum_closed_interval_with_two_boundary_gates hF hFbar hnc
      hlu hsep hL' hR' hmin' hP hPA hPB
  have hretain : S.Ω.interval (F.get p) (F.get q) ⊆ Zᶜ := by
    intro v hv
    obtain ⟨j, rfl⟩ := (hb.symm ▸ hv.1.1 : v ∈ range t)
    have heu : R.lower i ≤ e p := el ▸ e.monotone hp
    have hev : e q ≤ R.upper i := eu ▸ e.monotone hq
    have h := (mem_interval_iff_indices ht (e.strictMono hpq)).mp
      (by simpa only [he] using hv)
    exact R.complete_interval i ((mem_interval_iff_indices ht (R.corners_ordered i)).mpr
      ⟨heu.trans_lt h.1, h.2.trans_le hev⟩)
  have hno : regionInteriorAttachments S C D Z = ∅ := by
    refine eq_empty_iff_forall_notMem.mpr ?_
    rintro v ⟨hv, w, hw, e, he⟩
    have h : v ∈ regionInteriorAttachments S A B Z :=
      ⟨hv, w, ⟨hCA.vertexSet_mono hw.1, fun hb => hw.2 (hBD.vertexSet_mono hb)⟩, e, he⟩
    exact notMem_empty _ (ha ▸ h)
  exact strict_truncation_of_unattached_retained_closed_cap hc hZ hTG hΩ hsep' hnc
    (hFbar ▸ mem_range_self p) (hFbar ▸ mem_range_self q) ((List.nodup_ofFn.mp hF.1).ne hpq.ne)
    (hC.symm.subset.trans inter_subset_left) hD hminD hgate
    ⟨a, hPC.vertexSet_mono hP.1.1.left_mem, Set.disjoint_left.mp hPD hP.1.1.left_mem⟩ hno hretain

/-- The strict interiors of normalized caps can be reduced so that every
strict vertex reaches the old boundary there. The prescribed bump packing survives. -/
theorem NormalizedClosedIntervalCaps.exists_rooted_strict_interiors_with_bumps
    {S T : Society V E} {Z : Set V} {n k r p : ℕ} {t : Fin n → V}
    (R : NormalizedClosedIntervalCaps S T Z t k r) (hp : 0 < p)
    (hpack : ∀ i, HasStrictBumpPacking T (R.left i) (R.right i) p) :
    ∃ R' : NormalizedClosedIntervalCaps S T Z t k r,
      (∀ i, V(R'.left i) ⊆ V(R.left i)) ∧
      (∀ i, V(R'.left i) ∩ V(R'.right i) = V(R.left i) ∩ V(R.right i)) ∧
      (∀ i, HasStrictBumpPacking T (R'.left i) (R'.right i) p) ∧
      ∀ i v, v ∈ V(R'.left i) \ V(R'.right i) → ∃ x ∈ T.Ω.bar,
        Nonempty (GraphWalk ((R'.left i).induce (V(R'.left i) \ V(R'.right i))) v x) := by
  classical
  let : Finite V(T.G) := T.finite_V.to_subtype
  have trim (i : Fin r) : ∃ A B : Graph V E,
      IsGraphSeparation T.G A B ∧ V(A) ⊆ V(R.left i) ∧
      V(A) ∩ V(B) = V(R.left i) ∩ V(R.right i) ∧
      V(A) ∩ T.Ω.bar = closedSocietyInterval T.Ω (t (R.lower i)) (t (R.upper i)) ∧
      V(B) ∩ T.Ω.bar = closedSocietyInterval T.Ω (t (R.upper i)) (t (R.lower i)) ∧
      HasStrictBumpPacking T A B p ∧
      ∀ v, v ∈ V(A) \ V(B) → ∃ x ∈ T.Ω.bar,
        Nonempty (GraphWalk (A.induce (V(A) \ V(B))) v x) := by
    let L := closedSocietyInterval T.Ω (t (R.lower i)) (t (R.upper i))
    let M := closedSocietyInterval T.Ω (t (R.upper i)) (t (R.lower i))
    let K := V(R.left i) ∩ V(R.right i)
    obtain ⟨P, a, b, hPd, hP⟩ := hpack i
    let X := (L ∪ ⋃ j, V(P j)) ∪ K
    let Y := V(R.right i)
    have hX : X ⊆ V(R.left i) := union_subset
      (union_subset ((R.left_trace i).symm.subset.trans inter_subset_left)
        (iUnion_subset fun j => (hP j).2.1.vertexSet_mono)) inter_subset_left
    have hpmax (m : ℕ) (Q : Fin m → Graph V E) (hd : Pairwise fun i j => Disjoint V(Q i) V(Q j))
        (hQ : ∀ i, IsFromToPath T.G (Q i) X Y) : m ≤ K.ncard := by
      choose a b hab using hQ
      exact ncard_inter_ge_of_disjoint_paths (R.separation i) hX Subset.rfl hd
        (fun j => ⟨(hab j).1, (hab j).left_mem_X, (hab j).right_mem_Y⟩)
    obtain ⟨q, A, B, hq, hsep, hA, hB, hcard, _, hmin⟩ :=
      T.exists_minimal_menger_separation (hX.trans (R.separation i).1.vertexSet_mono)
        (R.separation i).2.1.vertexSet_mono hpmax
    have hLA : L ⊆ V(A) := fun _ h => hA (Or.inl (Or.inl h))
    have hMB : M ⊆ V(B) := ((R.right_trace i).symm.subset.trans inter_subset_left).trans hB
    have hK : V(A) ∩ V(B) = K := by
      have hsub : K ⊆ V(A) ∩ V(B) := fun _ hv => ⟨hA (Or.inr hv), hB hv.2⟩
      refine (eq_of_subset_of_ncard_le hsub ?_
        (T.finite_V.subset (inter_subset_left.trans hsep.1.vertexSet_mono))).symm
      simpa only [hcard] using hq
    have hAsub : V(A) ⊆ V(R.left i) := by
      intro v hv
      rcases (show v ∈ V(R.left i) ∪ V(R.right i) from (R.separation i).2.2.1.symm ▸
        hsep.1.vertexSet_mono hv) with h | h
      · exact h
      · exact (show v ∈ K from hK ▸ ⟨hv, hB h⟩).1
    have hAtrace : V(A) ∩ T.Ω.bar = L :=
      ((inter_subset_inter_left _ hAsub).trans (R.left_trace i).subset).antisymm
        (subset_inter hLA (closed_interval_subset_bar (R.lower_mem i) (R.upper_mem i)))
    have hBtrace : V(B) ∩ T.Ω.bar = M := by
      refine subset_antisymm ?_ (subset_inter hMB (closed_interval_subset_bar (R.upper_mem i) (R.lower_mem i)))
      rintro v ⟨hv, hvΩ⟩
      rcases (closed_intervals_cover_bar (R.lower_mem i) (R.upper_mem i)
        (R.corners_distinct i)).symm ▸ hvΩ with h | h
      · exact (R.right_trace i).subset ⟨(show v ∈ K from hK ▸ ⟨hLA h, hv⟩).2, hvΩ⟩
      · exact h
    have hbA (j : Fin p) : V(P j) ⊆ V(A) :=
      fun _ h => hA (Or.inl (Or.inr (mem_iUnion.mpr ⟨j, h⟩)))
    have hPB' (j : Fin p) : Disjoint V(P j) V(B) := by
      refine Set.disjoint_left.mpr fun v hv hvB => ?_
      exact Set.disjoint_left.mp (hP j).2.2 hv (show v ∈ K from hK ▸ ⟨hbA j hv, hvB⟩).2
    have hPA' (j : Fin p) : P j ≤ A := by
      have hPT := (hP j).1.1.1.le
      rw [(Compatible.of_le_le hPT hsep.1).le_iff]
      refine ⟨hbA j, fun e he => ?_⟩
      obtain ⟨a, b, hab⟩ := (P j).exists_isLink_of_mem_edgeSet he
      exact (show e ∈ E(A) ∪ E(B) from hsep.2.2.2.1.symm ▸ hPT.edgeSet_mono he).resolve_right
        (fun heB => Set.disjoint_left.mp (hPB' j) hab.left_mem ((hsep.2.1.isLink_iff heB).mpr
          (hab.mono hPT)).left_mem)
    refine ⟨A, B, hsep, hAsub, hK, hAtrace, hBtrace,
      ⟨P, a, b, hPd, fun j => ⟨(hP j).1, hPA' j, hPB' j⟩⟩, fun v hv => ?_⟩
    obtain ⟨w, hw, ⟨W⟩⟩ := interior_reaches_roots_of_minimal_region hsep hA hB
      (fun G H hGH hG hH he => hmin G H hGH hG hH (he.trans hcard)) hv
    rcases hw with (hw | hw) | hw
    · exact ⟨w, closed_interval_subset_bar (R.lower_mem i) (R.upper_mem i) hw, ⟨W⟩⟩
    · obtain ⟨j, hw⟩ := mem_iUnion.mp hw
      have hj := (hP j).1
      have hPsub : V(P j) ⊆ V(A) \ V(B) := subset_sdiff.mpr ⟨hbA j, hPB' j⟩
      have hPind : P j ≤ A.induce (V(A) \ V(B)) :=
        ⟨hPsub, fun _ _ _ he => ⟨he.mono (hPA' j), hPsub he.left_mem, hPsub he.right_mem⟩⟩
      obtain ⟨W', _⟩ := exists_walk_up_of_le hPind
        (hj.1.1.isGraphConnected.2 w hw (a j) hj.1.1.left_mem).some
      exact ⟨a j, hj.1.2.2.1, ⟨W.append W'⟩⟩
    · exact ((W.mem_vertexSet_of_mem_support W.end_mem_support).2 (hB hw.2)).elim
  choose A B hsep hA hK hL hM hpack' hreach using trim
  choose P a b hPd hP using hpack'
  let j : Fin p := ⟨0, hp⟩
  refine ⟨{ R with
    left := A
    right := B
    bump := fun i => P i j
    bump_start := fun i => a i j
    bump_finish := fun i => b i j
    separation := hsep
    left_trace := hL
    right_trace := hM
    order_le := fun i => (hK i).symm ▸ R.order_le i
    minimum := fun i G H hGH hG hH => (hK i).symm ▸ R.minimum i G H hGH hG hH
    disjoint_caps := fun i j hij => (R.disjoint_caps hij).mono (hA i) (hA j)
    strict_bump := fun i => hP i j }, hA, hK, fun i => ⟨P i, a i, b i, hPd i, hP i⟩, hreach⟩

private theorem NormalizedClosedIntervalCaps.one_strict_bump_packing
    {S T : Society V E} {Z : Set V} {n k r : ℕ} {t : Fin n → V}
    (R : NormalizedClosedIntervalCaps S T Z t k r) (i : Fin r) :
    HasStrictBumpPacking T (R.left i) (R.right i) 1 :=
  ⟨fun _ => R.bump i, fun _ => R.bump_start i, fun _ => R.bump_finish i,
    fun j l h => (h (Subsingleton.elim j l)).elim, fun _ => R.strict_bump i⟩

/-- The strict interiors of normalized caps can be reduced so that every
strict vertex still reaches the old boundary within its strict interior. -/
theorem NormalizedClosedIntervalCaps.exists_rooted_strict_interiors
    {S T : Society V E} {Z : Set V} {n k r : ℕ} {t : Fin n → V}
    (R : NormalizedClosedIntervalCaps S T Z t k r) :
    ∃ R' : NormalizedClosedIntervalCaps S T Z t k r,
      (∀ i, V(R'.left i) ⊆ V(R.left i)) ∧
      (∀ i, V(R'.left i) ∩ V(R'.right i) = V(R.left i) ∩ V(R.right i)) ∧
      ∀ i v, v ∈ V(R'.left i) \ V(R'.right i) → ∃ x ∈ T.Ω.bar,
        Nonempty (GraphWalk ((R'.left i).induce (V(R'.left i) \ V(R'.right i))) v x) := by
  obtain ⟨R', hA, hK, _, hreach⟩ :=
    R.exists_rooted_strict_interiors_with_bumps (p := 1) (by decide) R.one_strict_bump_packing
  exact ⟨R', hA, hK, hreach⟩

/-- Restrict normalized caps to an ordered subfamily. -/
def NormalizedClosedIntervalCaps.select {S T : Society V E} {Z : Set V} {n k r p : ℕ}
    {t : Fin n → V} (R : NormalizedClosedIntervalCaps S T Z t k r) (e : Fin p ↪o Fin r) :
    NormalizedClosedIntervalCaps S T Z t k p where
  lower := R.lower ∘ e
  upper := R.upper ∘ e
  corners_ordered i := R.corners_ordered (e i)
  corners_distinct i := R.corners_distinct (e i)
  caps_ordered _ _ hij := R.caps_ordered _ _ (e.strictMono hij)
  lower_mem i := R.lower_mem (e i)
  upper_mem i := R.upper_mem (e i)
  complete_interval i := R.complete_interval (e i)
  left := R.left ∘ e
  right := R.right ∘ e
  bump := R.bump ∘ e
  bump_start := R.bump_start ∘ e
  bump_finish := R.bump_finish ∘ e
  separation i := R.separation (e i)
  left_trace i := R.left_trace (e i)
  right_trace i := R.right_trace (e i)
  order_le i := R.order_le (e i)
  minimum i := R.minimum (e i)
  disjoint_caps _ _ hij := R.disjoint_caps (e.injective.ne hij)
  strict_bump i := R.strict_bump (e i)

private theorem NormalizedClosedIntervalCaps.fan_of_two_attachments
    {S T : Society V E} {Z : Set V} {n k r m : ℕ} {t : Fin n → V}
    (R : NormalizedClosedIntervalCaps S T Z t k r)
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    (hm : 1 ≤ m) (hr : (m - 1) * (Z.ncard * Z.ncard) < r)
    (ha : ∀ i, 2 ≤ (regionInteriorAttachments S (R.left i) (R.right i) Z).ncard)
    (hreach : ∀ i v, v ∈ V(R.left i) \ V(R.right i) → ∃ x ∈ T.Ω.bar,
      Nonempty (GraphWalk ((R.left i).induce (V(R.left i) \ V(R.right i))) v x)) :
    HasFan S m := by
  let A (i : Fin r) := (R.left i).induce (V(R.left i) \ V(R.right i))
  have hAU (i : Fin r) : A i ≤ T.G := (induce_le sdiff_subset).trans (R.separation i).1
  have hA (i : Fin r) : A i ≤ S.G := (hAU i).trans (hTG ▸ deleteVertices_le _ _)
  have hav (i : Fin r) : Disjoint V(A i) Z := Set.disjoint_left.mpr fun v hv =>
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ (hAU i).vertexSet_mono hv).2
  have hdis : Pairwise fun i j => Disjoint V(A i) V(A j) :=
    fun i j hij => (R.disjoint_caps hij).mono sdiff_subset sdiff_subset
  have hb (i : Fin r) : (S.Ω.bar ∩ V(A i)).Nonempty := by
    obtain ⟨hP, hPA, hPD⟩ := R.strict_bump i
    exact ⟨R.bump_start i, hΩ.bar_subset hP.1.2.2.1, hPA.vertexSet_mono hP.1.1.left_mem,
      Set.disjoint_left.mp hPD hP.1.1.left_mem⟩
  have horder (f : Fin r → V) (hf : ∀ i, f i ∈ S.Ω.bar ∩ V(A i)) :
      S.Ω.IsClockwiseSeq (List.ofFn f) := by
    choose j hj using fun i => show f i ∈ range t from hbar.symm ▸ (hf i).1
    have hspan (i : Fin r) : j i ∈ Icc (R.lower i) (R.upper i) := by
      have hTi : f i ∈ T.Ω.bar := hΩ.1.symm ▸ ⟨(hf i).1, Set.disjoint_left.mp (hav i) (hf i).2⟩
      have htrace := (R.left_trace i).subset ⟨(hf i).2.1, hTi⟩
      have hinj := List.nodup_ofFn.mp ht.1
      rcases htrace with (h | h) | h
      · exact (hinj ((hj i).trans h)).symm ▸ ⟨le_rfl, (R.corners_ordered i).le⟩
      · exact (hinj ((hj i).trans h)).symm ▸ ⟨(R.corners_ordered i).le, le_rfl⟩
      · have hI := hj i ▸ (hΩ.interval_eq (R.lower_mem i) (R.upper_mem i) ▸ h).1
        obtain ⟨hl, hu⟩ := (mem_interval_iff_indices ht (R.corners_ordered i)).mp hI
        exact ⟨hl.le, hu.le⟩
    have hjmono : StrictMono j := fun i l hil =>
      (hspan i).2.trans_lt ((R.caps_ordered i l hil).trans_le (hspan l).1)
    exact (show t ∘ j = f from funext hj) ▸ clockwise_sublist_of_strictMono ht hjmono
  have hpick (i : Fin r) : ∃ x ∈ Z, ∃ y ∈ Z, x ≠ y ∧
      (∃ a ∈ V(A i), S.G.Adj a x) ∧ ∃ b ∈ V(A i), S.G.Adj b y := by
    let C := regionInteriorAttachments S (R.left i) (R.right i) Z
    have hC : 2 ≤ C.ncard := ha i
    obtain ⟨x, hx⟩ := nonempty_of_ncard_ne_zero (show C.ncard ≠ 0 by omega)
    obtain ⟨y, hy, hne⟩ := exists_ne_of_one_lt_ncard hC x
    exact ⟨x, hx.1, y, hy.1, hne.symm, hx.2, hy.2⟩
  obtain ⟨_, x, y, u, v, P, Q, _, _, hfan, _⟩ :=
    fan_in_many_disjoint_rooted_regions hm A (S.finite_V.subset hZ) hr hA
      (fun i v hv => by
        obtain ⟨x, hx, hW⟩ := hreach i v hv
        exact ⟨x, hΩ.bar_subset hx, hW⟩) hav hdis hb horder hpick
  exact ⟨x, y, u, v, P, Q, hfan⟩

/-- A long family of normalized caps has a large fan or a subfamily whose
strict interiors each have at most one attachment and retain their bump packing. -/
theorem NormalizedClosedIntervalCaps.fan_or_poor_caps_with_bumps
    {S T : Society V E} {Z : Set V} {n k r m p b : ℕ} {t : Fin n → V}
    (R : NormalizedClosedIntervalCaps S T Z t k r)
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    (hm : 1 ≤ m) (hr : (m - 1) * (Z.ncard * Z.ncard) + p ≤ r)
    (hb : 0 < b) (hpack : ∀ i, HasStrictBumpPacking T (R.left i) (R.right i) b) :
    HasFan S m ∨ ∃ R' : NormalizedClosedIntervalCaps S T Z t k p,
      (∀ i, (regionInteriorAttachments S (R'.left i) (R'.right i) Z).ncard ≤ 1) ∧
      (∀ i, HasStrictBumpPacking T (R'.left i) (R'.right i) b) ∧
      ∀ i v, v ∈ V(R'.left i) \ V(R'.right i) → ∃ x ∈ T.Ω.bar,
        Nonempty (GraphWalk ((R'.left i).induce (V(R'.left i) \ V(R'.right i))) v x) := by
  classical
  obtain ⟨R', _, _, hpack', hreach⟩ := R.exists_rooted_strict_interiors_with_bumps hb hpack
  let rich := Finset.univ.filter fun i : Fin r =>
    2 ≤ (regionInteriorAttachments S (R'.left i) (R'.right i) Z).ncard
  by_cases hrich : (m - 1) * (Z.ncard * Z.ncard) < rich.card
  · let e := rich.orderEmbOfCardLe (le_rfl : rich.card ≤ rich.card)
    exact Or.inl ((R'.select e).fan_of_two_attachments hZ hTG hΩ ht hbar hm hrich
      (fun i => (Finset.mem_filter.mp (rich.orderEmbOfCardLe_mem le_rfl i)).2)
      (fun i => hreach (e i)))
  · let poor := Finset.univ \ rich
    have hpoor : p ≤ poor.card := by
      simp only [poor, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    let e := poor.orderEmbOfCardLe hpoor
    refine Or.inr ⟨R'.select e, (fun i => ?_), (fun i => hpack' (e i)), fun i => hreach (e i)⟩
    have hni := (Finset.mem_sdiff.mp (poor.orderEmbOfCardLe_mem hpoor i)).2
    by_contra! h
    exact hni (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)

/-- A long family of normalized caps has a large fan or a subfamily whose
strict interiors each have at most one attachment. -/
theorem NormalizedClosedIntervalCaps.fan_or_poor_caps
    {S T : Society V E} {Z : Set V} {n k r m p : ℕ} {t : Fin n → V}
    (R : NormalizedClosedIntervalCaps S T Z t k r)
    (hZ : Z ⊆ V(S.G)) (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (ht : S.Ω.IsClockwiseSeq (List.ofFn t)) (hbar : range t = S.Ω.bar)
    (hm : 1 ≤ m) (hr : (m - 1) * (Z.ncard * Z.ncard) + p ≤ r) :
    HasFan S m ∨ ∃ R' : NormalizedClosedIntervalCaps S T Z t k p,
      ∀ i, (regionInteriorAttachments S (R'.left i) (R'.right i) Z).ncard ≤ 1 := by
  exact (R.fan_or_poor_caps_with_bumps hZ hTG hΩ ht hbar hm hr (b := 1) (by decide)
    R.one_strict_bump_packing).imp_right (fun ⟨R', hpoor, _, _⟩ => ⟨R', hpoor⟩)

end Paper2.ExtKNTW18
