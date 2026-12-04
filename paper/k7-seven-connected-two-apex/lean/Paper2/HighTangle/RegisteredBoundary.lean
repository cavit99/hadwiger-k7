module

public import Paper2.HighTangle.BoundaryAlignment
public import Paper2.HighTangle.RimOrder
import GraphMinor.GM06.Section2Dual

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor Surface

/-- Put the first mark of a registered boundary at the base point of a
circle chart and orient its remaining marks increasingly. -/
theorem chart_of_registered_boundary {S : Type} [TopologicalSpace S] {A : Set S}
    (α : Circle ≃ₜ A) {k : ℕ} (u : Fin (k + 3) ↪ S) (hu : ∀ i, u i ∈ A)
    (horder : ∀ i j l, 0 < i → i < j → j < l → PairsCrossOn A (u 0) (u j) (u i) (u l)) :
    ∃ (β : Circle ≃ₜ A) (r : Fin (k + 2) → ℝ), (β 1).val = u 0 ∧
      StrictMono r ∧ (∀ i, r i ∈ Ioo 0 1) ∧ ∀ i, (β (ee (r i))).val = u i.succ := by
  let z (i : Fin (k + 3)) := α.symm ⟨u i, hu i⟩
  have hα (i : Fin (k + 3)) : (α (z i)).val = u i := by simp [z]
  have hz : Function.Injective z := fun i j h => u.injective ((hα i).symm.trans
    ((congrArg (fun w => (α w).val) h).trans (hα j)))
  let q (i : Fin (k + 3)) := (z 0).angleDiff (z i)
  have hq : Function.Injective q := (circleCoordFrom (z 0)).injective.comp hz
  have between i j l (hi : 0 < i) (hij : i < j) (hjl : j < l) :
      q i < q j ∧ q j < q l ∨ q l < q j ∧ q j < q i := by
    have hcircle := (GM06.crossesOn_oArcMap_iff α).1 (show
      GM06.CrossesOn A (GM06.oArcMap α (z 0)) (GM06.oArcMap α (z j))
        (GM06.oArcMap α (z i)) (GM06.oArcMap α (z l)) from by
      simpa only [GM06.oArcMap, Function.comp_apply, hα, GM06.CrossesOn, PairsCrossOn]
        using horder i j l hi hij hjl)
    have h := (GM06.crossesOn_univ_iff_angleDiff.1 hcircle).2.2.2.2.2.2
    by_cases hij' : q i < q j
    · exact Or.inl ⟨hij', lt_of_le_of_ne (not_lt.1 (h.1 hij')) (hq.ne hjl.ne)⟩
    · by_cases hlj : q l < q j
      · exact Or.inr ⟨hlj, lt_of_le_of_ne (not_lt.1 hij') (hq.ne hij.ne.symm)⟩
      · exact (hij' (h.2 hlj)).elim
  have hends : q 1 ≠ q (Fin.last (k + 2)) := hq.ne (by
    intro h
    have hv := congrArg Fin.val h
    simp at hv)
  let w (i : Fin (k + 2)) := q i.succ / (2 * Real.pi)
  have hπ : 0 < 2 * Real.pi := by positivity
  have hw (i : Fin (k + 2)) : w i ∈ Ioo 0 1 := by
    refine ⟨div_pos (Circle.angleDiff_pos (hz.ne (Fin.succ_ne_zero i).symm)) hπ, ?_⟩
    exact (div_lt_one hπ).2 (Circle.angleDiff_lt_two_pi (z 0) (z i.succ))
  have hee (i : Fin (k + 2)) : ee (w i) * z 0 = z i.succ := by
    change Circle.exp (2 * Real.pi * (q i.succ / (2 * Real.pi))) * z 0 = z i.succ
    rw [mul_div_cancel₀ _ hπ.ne']
    exact Circle.exp_angleDiff_mul
  rcases chain_of_between q between hends with hincr | hdecr
  · let β : Circle ≃ₜ A := (Homeomorph.mulLeft (z 0)).trans α
    refine ⟨β, w, ?_, ?_, hw, fun i => ?_⟩
    · change (α (z 0 * 1)).val = u 0
      rw [mul_one, hα]
    · intro i j hij
      exact div_lt_div_of_pos_right (hincr (show i.succ ∈ Ioi 0 by simp)
        (show j.succ ∈ Ioi 0 by simp) (by simpa using hij)) hπ
    · change (α (z 0 * ee (w i))).val = u i.succ
      rw [mul_comm, hee, hα]
  · let β : Circle ≃ₜ A := ((Homeomorph.inv Circle).trans (Homeomorph.mulLeft (z 0))).trans α
    let r (i : Fin (k + 2)) := 1 - w i
    have hr (i : Fin (k + 2)) : r i ∈ Ioo 0 1 := ⟨by linarith [(hw i).2], by linarith [(hw i).1]⟩
    have hrev (i : Fin (k + 2)) : (ee (r i))⁻¹ = ee (w i) := by
      change (ee (1 - w i))⁻¹ = ee (w i)
      rw [show 1 - w i = -w i + 1 by ring, ee_add_one]
      simp only [ee, mul_neg, Circle.exp_neg, inv_inv]
    refine ⟨β, r, ?_, ?_, hr, fun i => ?_⟩
    · change (α (z 0 * (1 : Circle)⁻¹)).val = u 0
      rw [inv_one, mul_one, hα]
    · intro i j hij
      have h := div_lt_div_of_pos_right (hdecr (show i.succ ∈ Ioi 0 by simp)
        (show j.succ ∈ Ioi 0 by simp) (by simpa using hij)) hπ
      exact sub_lt_sub_left h 1
    · change (α (z 0 * (ee (r i))⁻¹)).val = u i.succ
      rw [hrev, mul_comm, hee, hα]

/-- Match the ordered attachment labels on two disc boundaries by a map
of their whole discs. Four-point alternation supplies the orders even
when their chart orientations initially differ. -/
theorem disc_match_registered_boundaries {A B : Set ℂ} (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    {k : ℕ} (u v : Fin (k + 3) ↪ ℂ) (hu : ∀ i, u i ∈ discBd A) (hv : ∀ i, v i ∈ discBd B)
    (hC : ∀ i j l, 0 < i → i < j → j < l →
      PairsCrossOn (discBd A) (u 0) (u j) (u i) (u l) ∧
      PairsCrossOn (discBd B) (v 0) (v j) (v i) (v l)) :
    ∃ f : ℂ → ℂ, ContinuousOn f A ∧ InjOn f A ∧ MapsTo f A B ∧ ∀ i, f (u i) = v i := by
  obtain ⟨α⟩ := hA.isOArc_discBd
  obtain ⟨β⟩ := hB.isOArc_discBd
  obtain ⟨α, s, hα₀, hs, hs₀, hα⟩ := chart_of_registered_boundary α u hu
    (fun i j l hi hj hl => (hC i j l hi hj hl).1)
  obtain ⟨β, t, hβ₀, ht, ht₀, hβ⟩ := chart_of_registered_boundary β v hv
    (fun i j l hi hj hl => (hC i j l hi hj hl).2)
  obtain ⟨σ, hσ₀, hσ⟩ := circle_match_ordered s t hs ht hs₀ ht₀
  let θ := α.symm.trans (σ.trans β)
  obtain ⟨f, hc, hi, hm, he⟩ := extend_disc_boundary_homeo hA hB θ
  refine ⟨f, hc, hi, hm, fun i => ?_⟩
  cases i using Fin.cases with
  | zero =>
    have h := he (α 1)
    change f (α 1).val = (β (σ (α.symm (α 1)))).val at h
    rwa [α.symm_apply_apply, hσ₀, hα₀, hβ₀] at h
  | succ i =>
    have h := he (α (ee (s i)))
    change f (α (ee (s i))).val = (β (σ (α.symm (α (ee (s i)))))).val at h
    rwa [α.symm_apply_apply, hσ, hα, hβ] at h

end Paper2.HighTangle
