module

public import Paper2.Surfaces.KleinBoxCoordinates
import GraphMinor.Surface.DiscTwist
public import GraphMinor.Surface.Circle

/-! Match two cuts of the polar rim to the vertical directions of the
split chart, keeping the two angular blocks on the prescribed sides. -/

public section

namespace Paper2.Surfaces.KleinSplitChart

open GraphMinor Surface Set Metric Topology

@[expose] def cutTop : Box := (point.1,⟨1,by norm_num⟩)

@[expose] def cutBottom : Box := (point.1,⟨-1,by norm_num⟩)

private theorem continuous_boxRim (Q : closedBall (0 : ℂ) 1 ≃ₜ Box) :
    Continuous (boxRim Q) :=
  Q.continuous.comp (continuous_subtype_val.subtype_mk _)

theorem boxRim_max (Q : closedBall (0 : ℂ) 1 ≃ₜ Box)
    (hQ : ∀ z, max |(Q z).1.val| |(Q z).2.val| = ‖z.val‖) (a : Circle) :
    max |(boxRim Q a).1.val| |(boxRim Q a).2.val| = 1 :=
  (hQ _).trans (Circle.norm_coe a)

theorem boxRim_surj_boundary (Q : closedBall (0 : ℂ) 1 ≃ₜ Box)
    (hQ : ∀ z, max |(Q z).1.val| |(Q z).2.val| = ‖z.val‖)
    (p : Box) (hp : max |p.1.val| |p.2.val| = 1) :
    ∃ a : Circle, boxRim Q a = p := by
  have h := hQ (Q.symm p)
  rw [Q.apply_symm_apply,hp] at h
  let a : Circle := ⟨(Q.symm p).val,mem_sphere_zero_iff_norm.mpr h.symm⟩
  exact ⟨a,Q.apply_symm_apply p⟩

private theorem boxRim_inj (Q : closedBall (0 : ℂ) 1 ≃ₜ Box) :
    Function.Injective (boxRim Q) :=
  fun _ _ h => Subtype.ext (congrArg (fun z : closedBall (0 : ℂ) 1 => z.val) (Q.injective h))

private def reflectFirst : Box ≃ₜ Box :=
  ((Homeomorph.neg ℝ).sets (by
    ext x
    change (-1 ≤ x ∧ x ≤ 1) ↔ (-1 ≤ -x ∧ -x ≤ 1)
    constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith)).prodCongr
    (Homeomorph.refl _)

private theorem reflect_set_first (p : Box) :
    (reflectFirst p).1.val = -p.1.val := rfl

/-- An angular reparametrisation sends the two chosen cut directions
to the north and south points of the box and assigns the open arcs to
its right and left sides. -/
theorem exists_box_rim_matching_cuts {a b : Circle} (hab : a ≠ b) :
    ∃ (Q : closedBall (0 : ℂ) 1 ≃ₜ Box) (angle : Circle ≃ₜ Circle),
      (∀ z, max |(Q z).1.val| |(Q z).2.val| = ‖z.val‖) ∧
      (∀ (t : unitInterval) (z w : closedBall (0 : ℂ) 1), w.val = (t.val : ℂ) * z.val →
        (Q w).1.val = t.val * (Q z).1.val ∧ (Q w).2.val = t.val * (Q z).2.val) ∧
      boxRim Q (angle.symm a) = cutTop ∧ boxRim Q (angle.symm b) = cutBottom ∧
      (∀ w, angle w ∈ circleOpenArc a b ↔ 0 < (boxRim Q w).1.val) ∧
      (∀ w, angle w ∈ circleOpenArc b a ↔ (boxRim Q w).1.val < 0) := by
  obtain ⟨Q,hQ,hScale⟩ := exists_radial_box_homeomorph
  obtain ⟨α,hα⟩ := boxRim_surj_boundary Q hQ cutTop (by norm_num [cutTop,point])
  obtain ⟨β,hβ⟩ := boxRim_surj_boundary Q hQ cutBottom (by norm_num [cutBottom,point])
  have hαβ : α ≠ β := by
    intro he
    have h := congrArg (fun p : Box => p.2.val) (hα.symm.trans ((congrArg (boxRim Q) he).trans hβ))
    norm_num [cutTop,cutBottom] at h
  obtain ⟨g,_,hga,hgb⟩ := exists_circle_pair_move hab hαβ
  let x (w : Circle) := (boxRim Q (g w)).1.val
  have hx : Continuous x :=
    (continuous_subtype_val.comp continuous_fst).comp ((continuous_boxRim Q).comp g.continuous)
  have hZero (w : Circle) : x w = 0 ↔ w = a ∨ w = b := by
    constructor
    · intro h
      have h₁ := boxRim_max Q hQ (g w)
      change (boxRim Q (g w)).1.val = 0 at h
      rw [h,abs_zero,max_eq_right (abs_nonneg _)] at h₁
      have hSign : (boxRim Q (g w)).2.val = 1 ∨ (boxRim Q (g w)).2.val = -1 := by
        rcases le_total 0 (boxRim Q (g w)).2.val with hpos | hneg
        · exact Or.inl ((abs_of_nonneg hpos).symm.trans h₁)
        · right
          rw [abs_of_nonpos hneg] at h₁
          linarith
      rcases hSign with k | k
      · have he : boxRim Q (g w) = cutTop := Prod.ext (Subtype.ext h) (Subtype.ext k)
        exact Or.inl (g.injective ((boxRim_inj Q (he.trans hα.symm)).trans hga.symm))
      · have he : boxRim Q (g w) = cutBottom := Prod.ext (Subtype.ext h) (Subtype.ext k)
        exact Or.inr (g.injective ((boxRim_inj Q (he.trans hβ.symm)).trans hgb.symm))
    · rintro (he | he)
      · change (boxRim Q (g w)).1.val = 0
        rw [he,hga,hα]
        rfl
      · change (boxRim Q (g w)).1.val = 0
        rw [he,hgb,hβ]
        rfl
  let A := circleOpenArc a b
  let B := circleOpenArc b a
  let P : Set Circle := {w | 0 < x w}
  let N : Set Circle := {w | x w < 0}
  have hPart : ({a,b} : Set Circle)ᶜ = A ∪ B := compl_pair_eq_union_circleOpenArc hab
  have hSigns : ({a,b} : Set Circle)ᶜ = P ∪ N := by
    ext w
    change ¬ (w = a ∨ w = b) ↔ 0 < x w ∨ x w < 0
    rw [← hZero]
    exact ne_iff_lt_or_gt.trans or_comm
  have hPos : P.Nonempty := by
    obtain ⟨c,hc⟩ := boxRim_surj_boundary Q hQ (⟨1,by norm_num⟩,point.2) (by norm_num [point])
    refine ⟨g.symm c,?_⟩
    change 0 < (boxRim Q (g (g.symm c))).1.val
    rw [g.apply_symm_apply,hc]
    exact one_pos
  have hNeg : N.Nonempty := by
    obtain ⟨c,hc⟩ := boxRim_surj_boundary Q hQ (⟨-1,by norm_num⟩,point.2) (by norm_num [point])
    refine ⟨g.symm c,?_⟩
    change (boxRim Q (g (g.symm c))).1.val < 0
    rw [g.apply_symm_apply,hc]
    norm_num
  have hDisj : Disjoint P N := Set.disjoint_left.mpr fun w hp hn =>
    lt_asymm (show 0 < x w from hp) (show x w < 0 from hn)
  have hClassify {S : Set Circle} (hS : IsPreconnected S) (hsub : S ⊆ P ∪ N) :
      S ⊆ P ∨ S ⊆ N := by
    by_cases hMeet : (S ∩ P).Nonempty
    · exact Or.inl (hS.subset_left_of_subset_union (isOpen_lt continuous_const hx)
        (isOpen_lt hx continuous_const) hDisj hsub hMeet)
    · exact Or.inr fun w hw => (hsub hw).resolve_left fun h => hMeet ⟨w,hw,h⟩
  have hA := hClassify (isPathConnected_circleOpenArc a b).isConnected.isPreconnected
    (subset_union_left.trans (hPart.symm.trans hSigns).subset)
  have hB := hClassify (isPathConnected_circleOpenArc b a).isConnected.isPreconnected
    (subset_union_right.trans (hPart.symm.trans hSigns).subset)
  have hTotal : P ∪ N = A ∪ B := hSigns.symm.trans hPart
  have hPair : (A = P ∧ B = N) ∨ (A = N ∧ B = P) := by
    rcases hA with hA | hA <;> rcases hB with hB | hB
    · obtain ⟨z,hz⟩ := hNeg
      exact (Set.disjoint_left.mp hDisj (union_subset hA hB (hTotal.subset (Or.inr hz))) hz).elim
    · exact Or.inl ⟨subset_antisymm hA fun z hz => (hTotal.subset (Or.inl hz)).resolve_right
        fun h => Set.disjoint_left.mp hDisj hz (hB h),
        subset_antisymm hB fun z hz => (hTotal.subset (Or.inr hz)).resolve_left
        fun h => Set.disjoint_left.mp hDisj (hA h) hz⟩
    · exact Or.inr ⟨subset_antisymm hA fun z hz => (hTotal.subset (Or.inr hz)).resolve_right
        fun h => Set.disjoint_left.mp hDisj (hB h) hz,
        subset_antisymm hB fun z hz => (hTotal.subset (Or.inl hz)).resolve_left
        fun h => Set.disjoint_left.mp hDisj hz (hA h)⟩
    · obtain ⟨z,hz⟩ := hPos
      exact (Set.disjoint_left.mp hDisj hz (union_subset hA hB (hTotal.subset (Or.inl hz)))).elim
  rcases hPair with ⟨hA,hB⟩ | ⟨hA,hB⟩
  · refine ⟨Q,g.symm,hQ,hScale,?_,?_,?_,?_⟩
    · change boxRim Q (g a) = cutTop
      rw [hga,hα]
    · change boxRim Q (g b) = cutBottom
      rw [hgb,hβ]
    · intro w
      change g.symm w ∈ A ↔ 0 < (boxRim Q w).1.val
      rw [hA]
      simp only [P,mem_ofPred_eq,x,g.apply_symm_apply]
    · intro w
      change g.symm w ∈ B ↔ (boxRim Q w).1.val < 0
      rw [hB]
      simp only [N,mem_ofPred_eq,x,g.apply_symm_apply]
  · let R := Q.trans reflectFirst
    have hReflect₀ (p : Box) (hp : p.1.val = 0) : reflectFirst p = p :=
      Prod.ext (Subtype.ext (by rw [reflect_set_first,hp,neg_zero])) rfl
    refine ⟨R,g.symm,?_,?_,?_,?_,?_,?_⟩
    · intro z
      change max |-(Q z).1.val| |(Q z).2.val| = ‖z.val‖
      rw [abs_neg]
      exact hQ z
    · intro t z w hw
      obtain ⟨h₁,h₂⟩ := hScale t z w hw
      change -(Q w).1.val = t.val * -(Q z).1.val ∧ _
      exact ⟨by rw [h₁,mul_neg],h₂⟩
    · change reflectFirst (boxRim Q (g a)) = cutTop
      rw [hga,hα]
      exact hReflect₀ cutTop rfl
    · change reflectFirst (boxRim Q (g b)) = cutBottom
      rw [hgb,hβ]
      exact hReflect₀ cutBottom rfl
    · intro w
      change g.symm w ∈ A ↔ 0 < -(boxRim Q w).1.val
      rw [hA]
      simp only [N,mem_ofPred_eq,x,g.apply_symm_apply,neg_pos]
    · intro w
      change g.symm w ∈ B ↔ -(boxRim Q w).1.val < 0
      rw [hB]
      simp only [P,mem_ofPred_eq,x,g.apply_symm_apply,neg_lt_zero]

end Paper2.Surfaces.KleinSplitChart
