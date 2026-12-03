module

public import GraphMinor.Surface.CircleMove
import GraphMinor.Surface.DiscTwist
import Mathlib.Data.Finset.Sort

/-! Move an unordered finite set of marks on a disc boundary while
preserving its circular orientation. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface Set Filter Topology Function

/-- Increasing data on a finite subset of the real line admit a continuous
strictly increasing extension. A sufficiently small linear term keeps the
final extension strictly increasing. -/
private theorem exists_increasing_interpolant (X : Finset ℝ) (hX : X.Nonempty)
    (f : ℝ → ℝ) (hf : StrictMonoOn f X) :
    ∃ T : ℝ → ℝ, Continuous T ∧ StrictMono T ∧ ∀ x ∈ X, T x = f x := by
  classical
  let P := {x // x ∈ X}
  obtain ⟨ε,hε0,hε1,hε⟩ : ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      ∀ x ∈ X, ∀ y ∈ X, x < y → f x - ε * x < f y - ε * y := by
    have h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ x y : P, x.val < y.val →
        f x.val - ε * x.val < f y.val - ε * y.val := by
      refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
      by_cases hxy : x.val < y.val
      · have hc : Continuous fun ε : ℝ => (f y.val - ε * y.val) - (f x.val - ε * x.val) :=
          by fun_prop
        have hp : 0 < (fun ε : ℝ => (f y.val - ε * y.val) - (f x.val - ε * x.val)) 0 := by
          have := hf x.property y.property hxy
          simp only
          linarith
        have hpos := (hc.tendsto 0).eventually (lt_mem_nhds hp)
        exact (hpos.filter_mono nhdsWithin_le_nhds).mono fun ε hε _ => by linarith
      · exact Eventually.of_forall fun _ h => (hxy h).elim
    obtain ⟨ε,hε,h01⟩ := (h.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))).exists
    exact ⟨ε,h01.1,h01.2,fun x hx y hy hxy => hε ⟨x,hx⟩ ⟨y,hy⟩ hxy⟩
  let g (x : ℝ) := (f x - ε * x) / (1 - ε)
  have hε' : 0 < 1 - ε := by linarith
  have hg : StrictMonoOn g X :=
    fun _ hx _ hy hxy => div_lt_div_of_pos_right (hε _ hx _ hy hxy) hε'
  obtain ⟨L,hL0,hL⟩ : ∃ L : ℝ, 0 ≤ L ∧
      ∀ x ∈ X, ∀ y ∈ X, y < x → g x + L * (y - x) ≤ g y := by
    have h : ∀ᶠ L : ℝ in atTop, ∀ x y : P, y.val < x.val →
        g x.val + L * (y.val - x.val) ≤ g y.val := by
      refine eventually_all.mpr fun x => eventually_all.mpr fun y => ?_
      by_cases hxy : y.val < x.val
      · filter_upwards [eventually_ge_atTop ((g x.val - g y.val) / (x.val - y.val))] with L hL _
        rw [div_le_iff₀ (sub_pos.mpr hxy)] at hL
        nlinarith
      · exact Eventually.of_forall fun _ h => (hxy h).elim
    obtain ⟨L,hL,hL0⟩ := (h.and (eventually_ge_atTop 0)).exists
    exact ⟨L,hL0,fun x hx y hy hxy => hL ⟨x,hx⟩ ⟨y,hy⟩ hxy⟩
  let G (t : ℝ) := X.sup' hX fun x => min (g x) (g x + L * (t - x))
  have hGc : Continuous G := Continuous.finset_sup'_apply hX fun x _ => by fun_prop
  have hGm : Monotone G := fun s t hst =>
    Finset.sup'_mono_fun fun x _ => min_le_min le_rfl
      (by nlinarith [mul_le_mul_of_nonneg_left hst hL0])
  have hGg (y : ℝ) (hy : y ∈ X) : G y = g y := by
    refine le_antisymm (Finset.sup'_le _ _ fun x hx => ?_) ?_
    · rcases lt_trichotomy x y with h | rfl | h
      · exact (min_le_left _ _).trans (hg hx hy h).le
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hL x hx y hy h)
    · refine le_trans (le_of_eq ?_)
        (Finset.le_sup' (fun x => min (g x) (g x + L * (y - x))) hy)
      simp
  refine ⟨fun t => (1 - ε) * G t + ε * t,by fun_prop,?_ ,?_⟩
  · intro s t hst
    have h1 := mul_le_mul_of_nonneg_left (hGm hst.le) hε'.le
    have h2 := mul_lt_mul_of_pos_left hst hε0
    linarith
  · intro x hx
    show (1 - ε) * G x + ε * x = f x
    rw [hGg x hx]
    simp only [g]
    field_simp
    ring

private theorem fractional_angle (z : Circle) : ∃ a ∈ Ico (0 : ℝ) 1, ee a = z := by
  obtain ⟨x,hx⟩ := ee_surjective z
  refine ⟨Int.fract x,⟨Int.fract_nonneg x,Int.fract_lt_one x⟩,?_⟩
  have h : x = Int.fract x + (⌊x⌋ : ℝ) := by linarith [Int.floor_add_fract x]
  simpa only [ee_add_int] using (show ee (Int.fract x + (⌊x⌋ : ℝ)) = z from h ▸ hx)

/-- Equal-sized finite sets missing the angular cut are matched by
an orientation-preserving circle homeomorphism. -/
private theorem exists_circle_matching_off_cut {A B : Set Circle}
    (hA : A.Finite) (hB : B.Finite) (hAn : 1 ∉ A) (hBn : 1 ∉ B)
    (hCard : A.ncard = B.ncard) :
    ∃ f : Circle ≃ₜ Circle, PreservesCircleOrientation f ∧ f '' A = B := by
  classical
  choose angle hAngle hEval using fractional_angle
  have hi : Injective angle := fun x y h => (hEval x).symm.trans ((congrArg ee h).trans (hEval y))
  let P := (hA.image angle).toFinset
  let Q := (hB.image angle).toFinset
  have hPQ : Q.card = P.card := by
    change (hB.image angle).toFinset.card = (hA.image angle).toFinset.card
    rw [← ncard_eq_toFinset_card _ (hB.image angle), ← ncard_eq_toFinset_card _ (hA.image angle),
      ncard_image_of_injective _ hi,ncard_image_of_injective _ hi,hCard]
  let a := P.orderEmbOfFin rfl
  let b := Q.orderEmbOfFin hPQ
  have hRangeA : range a = angle '' A := by
    rw [Finset.range_orderEmbOfFin]
    exact Set.Finite.coe_toFinset _
  have hRangeB : range b = angle '' B := by
    rw [Finset.range_orderEmbOfFin]
    exact Set.Finite.coe_toFinset _
  have hOpen {C : Set Circle} (hn : 1 ∉ C) {x : ℝ} (hx : x ∈ angle '' C) : x ∈ Ioo 0 1 := by
    obtain ⟨y,hy,rfl⟩ := hx
    refine ⟨lt_of_le_of_ne (hAngle y).1 ?_,(hAngle y).2⟩
    intro he
    exact hn ((show y = 1 from by rw [← hEval y,← he]; simp [ee]) ▸ hy)
  have ha (i : Fin P.card) : a i ∈ Ioo (0 : ℝ) 1 := hOpen hAn (hRangeA ▸ mem_range_self i)
  have hb (i : Fin P.card) : b i ∈ Ioo (0 : ℝ) 1 := hOpen hBn (hRangeB ▸ mem_range_self i)
  let f (x : ℝ) := if h : ∃ i, a i = x then b h.choose else x
  have hfA (i : Fin P.card) : f (a i) = b i := by
    have h : ∃ j, a j = a i := ⟨i,rfl⟩
    change (if h : ∃ j, a j = a i then b h.choose else a i) = b i
    rw [dite_eq_left h,a.injective h.choose_spec]
  have hf0 : f 0 = 0 := by
    have h : ¬ ∃ i, a i = 0 := fun ⟨i,he⟩ => (ha i).1.ne' he
    exact dite_eq_right h
  have hf1 : f 1 = 1 := by
    have h : ¬ ∃ i, a i = 1 := fun ⟨i,he⟩ => (ha i).2.ne he
    exact dite_eq_right h
  let X : Finset ℝ := insert 0 (insert 1 P)
  have hType {x : ℝ} (hx : x ∈ X) : x = 0 ∨ x = 1 ∨ ∃ i, a i = x := by
    simp only [X,Finset.mem_insert] at hx
    exact hx.imp id (fun h => h.imp id (fun h => (show x ∈ range a from
      hRangeA.symm ▸ (hA.image angle).mem_toFinset.mp h)))
  have hMono : StrictMonoOn f X := by
    intro x hx y hy hxy
    rcases hType hx with rfl | rfl | ⟨i,rfl⟩ <;>
      rcases hType hy with rfl | rfl | ⟨j,rfl⟩ <;>
      simp only [hf0,hf1,hfA] at *
    · exact (lt_irrefl _ hxy).elim
    · exact zero_lt_one
    · exact (hb j).1
    · linarith
    · exact (lt_irrefl _ hxy).elim
    · exact ((ha j).2.not_gt hxy).elim
    · exact ((ha i).1.not_gt hxy).elim
    · exact (hb i).2
    · exact b.strictMono (a.lt_iff_lt.mp hxy)
  obtain ⟨T,hT,hTm,hTf⟩ := exists_increasing_interpolant X (Finset.insert_nonempty _ _) f hMono
  have h0 : T 0 = 0 := (hTf _ (Finset.mem_insert_self _ _)).trans hf0
  have h1 : T 1 = 1 :=
    (hTf _ (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))).trans hf1
  obtain ⟨g,hg,hEvalG⟩ := exists_circle_homeo hT.continuousOn (hTm.strictMonoOn _)
    (by rw [h0,h1,zero_add])
  have hG (i : Fin P.card) : g (ee (a i)) = ee (b i) := by
    rw [hEvalG _ ⟨(ha i).1.le,(ha i).2.le⟩,
      hTf _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (P.orderEmbOfFin_mem rfl i))),hfA]
  have hA' : range (fun i => ee (a i)) = A := by
    rw [show (fun i => ee (a i)) = ee ∘ a from rfl,range_comp,hRangeA,← image_comp]
    simp only [Function.comp_def,hEval,image_id']
  have hB' : range (fun i => ee (b i)) = B := by
    rw [show (fun i => ee (b i)) = ee ∘ b from rfl,range_comp,hRangeB,← image_comp]
    simp only [Function.comp_def,hEval,image_id']
  exact ⟨g,hg,by rw [← hA',← range_comp' g (fun i => ee (a i)),funext hG,hB']⟩

/-- Equal-sized finite subsets of the circle can be matched by an
orientation-preserving homeomorphism. -/
theorem exists_orientation_preserving_circle_match {A B : Set Circle}
    (hA : A.Finite) (hB : B.Finite) (hCard : A.ncard = B.ncard) :
    ∃ f : Circle ≃ₜ Circle, PreservesCircleOrientation f ∧ f '' A = B := by
  have hI : InjOn ee (Ioo (0 : ℝ) 1) := by
    intro x hx y hy hxy
    obtain ⟨k,hk⟩ := ee_eq_iff.mp hxy
    have hk₀ : (-1 : ℝ) < (k : ℝ) := by linarith [hx.1,hx.2,hy.1,hy.2]
    have hk₁ : (k : ℝ) < (1 : ℝ) := by linarith [hx.1,hx.2,hy.1,hy.2]
    have hk₀' : (-1 : ℤ) < k := by exact_mod_cast hk₀
    have hk₁' : k < (1 : ℤ) := by exact_mod_cast hk₁
    have : k = 0 := by omega
    simpa only [this,Int.cast_zero,add_zero] using hk
  have hInf : (ee '' Ioo (0 : ℝ) 1).Infinite :=
    (Set.Ioo_infinite (show (0 : ℝ) < 1 by norm_num)).image hI
  obtain ⟨a,_,ha⟩ := hInf.exists_notMem_finite hA
  obtain ⟨b,_,hb⟩ := hInf.exists_notMem_finite hB
  let u := Homeomorph.mulLeft a⁻¹
  let v := Homeomorph.mulLeft b⁻¹
  have hu : 1 ∉ u '' A := by
    rintro ⟨x,hx,he⟩
    exact ha ((inv_mul_eq_one.mp he).symm ▸ hx)
  have hv : 1 ∉ v '' B := by
    rintro ⟨x,hx,he⟩
    exact hb ((inv_mul_eq_one.mp he).symm ▸ hx)
  obtain ⟨k,hk,hImg⟩ := exists_circle_matching_off_cut (hA.image u) (hB.image v) hu hv
    (by rw [ncard_image_of_injective _ u.injective,ncard_image_of_injective _ v.injective,hCard])
  have hV : PreservesCircleOrientation v.symm := by
    change PreservesCircleOrientation (Homeomorph.mulLeft b⁻¹).symm
    rw [Homeomorph.mulLeft_symm,inv_inv]
    exact preservesCircleOrientation_mul b
  refine ⟨(u.trans k).trans v.symm,hV.comp (hk.comp (preservesCircleOrientation_mul _)),?_⟩
  change (v.symm ∘ (k ∘ u)) '' A = B
  rw [image_comp,image_comp,hImg,← image_comp]
  simp

end Paper2.Surfaces
