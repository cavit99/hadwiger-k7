module

public import Paper2.HighTangle.AnnularCross
public import GraphMinor.Surface.CircleMove
import GraphMinor.GM07.Section46IntervalSlide
import Mathlib.Data.List.OfFn

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

/-- Match two increasing lists of fractional angles without moving the
base point of the circle. -/
theorem circle_match_ordered {k : ℕ} (s t : Fin k → ℝ)
    (hs : StrictMono s) (ht : StrictMono t)
    (hs₀ : ∀ i, s i ∈ Ioo 0 1) (ht₀ : ∀ i, t i ∈ Ioo 0 1) :
    ∃ σ : Circle ≃ₜ Circle, σ 1 = 1 ∧ ∀ i, σ (ee (s i)) = ee (t i) := by
  obtain ⟨σ, hσ, hfix, hlist⟩ := GraphMinor.GM07.exists_slide_lists k (List.ofFn s) (List.ofFn t)
    0 1 (by simp) (by simp) (List.pairwise_ofFn.2 (fun _ _ h => hs h))
    (List.pairwise_ofFn.2 (fun _ _ h => ht h)) (List.forall_mem_ofFn_iff.2 hs₀)
    (List.forall_mem_ofFn_iff.2 ht₀)
  have hσ₁ : σ 1 = σ 0 + 1 := by
    rw [hfix 1 (fun h => lt_irrefl _ h.2), hfix 0 (fun h => lt_irrefl _ h.1), zero_add]
  obtain ⟨ρ, _, hρ⟩ := exists_circle_homeo σ.continuous.continuousOn (hσ.strictMonoOn _) hσ₁
  have hf : (fun i => σ (s i)) = t := List.ofFn_injective ((List.ofFn_comp' s σ).trans hlist)
  refine ⟨ρ, ?_, fun i => ?_⟩
  · simpa only [hfix 0 (fun h => lt_irrefl _ h.1), ee, mul_zero, Circle.exp_zero]
      using hρ 0 ⟨le_rfl, zero_le_one⟩
  · rw [hρ _ ⟨(hs₀ i).1.le, (hs₀ i).2.le⟩, congrFun hf i]

/-- A boundary homeomorphism extends to a continuous injective map of
the whole closed disc. -/
theorem extend_disc_boundary_homeo {A B : Set ℂ} (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    (θ : discBd A ≃ₜ discBd B) :
    ∃ f : ℂ → ℂ, ContinuousOn f A ∧ InjOn f A ∧ MapsTo f A B ∧
      ∀ x : discBd A, f x.val = (θ x).val := by
  obtain ⟨g, h, hg, he⟩ := exists_bdMatch θ
  obtain ⟨ψ, χ, hχ, hψ⟩ := exists_bdMatch_closedInner hA.isOArc_discBd hB.isOArc_discBd hg
  have h₁ := eq_closedInner_of_discBd hA.isOArc_discBd hA rfl
  have h₂ := eq_closedInner_of_discBd hB.isOArc_discBd hB rfl
  rw [← h₁, ← h₂] at hχ
  exact ⟨ψ, hχ.2.2.2.2.1, hχ.2.2.1.injOn, hχ.1, fun x => (hψ x.2).trans (he x)⟩

/-- Put two boundary lists with the same cyclic order into correspondence
and extend the correspondence across their closed discs. The charts are
oriented so the marked positions increase from an unmarked seam. -/
theorem disc_match_ordered {A B : Set ℂ} (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    (α : Circle ≃ₜ discBd A) (β : Circle ≃ₜ discBd B) {k : ℕ} (s t : Fin k → ℝ)
    (hs : StrictMono s) (ht : StrictMono t)
    (hs₀ : ∀ i, s i ∈ Ioo 0 1) (ht₀ : ∀ i, t i ∈ Ioo 0 1) :
    ∃ f : ℂ → ℂ, ContinuousOn f A ∧ InjOn f A ∧ MapsTo f A B ∧
      ∀ i, f (α (ee (s i))).val = (β (ee (t i))).val := by
  obtain ⟨σ, _, hσ⟩ := circle_match_ordered s t hs ht hs₀ ht₀
  let θ := α.symm.trans (σ.trans β)
  obtain ⟨ψ, hc, hi, hm, hψ⟩ := extend_disc_boundary_homeo hA hB θ
  refine ⟨ψ, hc, hi, hm, fun i => ?_⟩
  rw [hψ]
  change (β (σ (α.symm (α (ee (s i)))))).val = (β (ee (t i))).val
  rw [α.symm_apply_apply, hσ]

/-- Replace a disc drawing by a homeomorphic copy in a disc whose interior
misses the retained drawing, using the ordered shared vertex labels. -/
theorem planar_of_ordered_disc_placement {V : Type} {G G₁ G₂ : SimpleGraph V} {R₁ R₂ : Set V}
    (d₁ : PlaneEmbedding G₁ R₁) (d₂ : PlaneEmbedding G₂ R₂)
    (hcover : ∀ v, v ∈ R₁ ∨ v ∈ R₂)
    (hedge : ∀ {u v}, G.Adj u v →
      (u ∈ R₁ ∧ v ∈ R₁ ∧ G₁.Adj u v) ∨ (u ∈ R₂ ∧ v ∈ R₂ ∧ G₂.Adj u v))
    {A B : Set ℂ} (hA : IsClosedDisc A) (hB : IsClosedDisc B)
    (hin : d₁.U ⊆ A) (hout : B ∩ d₂.U ⊆ d₂.pt '' (R₁ ∩ R₂))
    (α : Circle ≃ₜ discBd A) (β : Circle ≃ₜ discBd B) {k : ℕ} (marks : Fin k → V)
    (hmarks : range marks = R₁ ∩ R₂) (s t : Fin k → ℝ)
    (hs : StrictMono s) (ht : StrictMono t)
    (hs₀ : ∀ i, s i ∈ Ioo 0 1) (ht₀ : ∀ i, t i ∈ Ioo 0 1)
    (hfirst : ∀ i, d₁.pt (marks i) = (α (ee (s i))).val)
    (hsecond : ∀ i, d₂.pt (marks i) = (β (ee (t i))).val) : IsPlanar G := by
  obtain ⟨f, hfc, hfi, hfm, hff⟩ := disc_match_ordered hA hB α β s t hs ht hs₀ ht₀
  obtain ⟨d, hpt, hU⟩ := plane_drawing_image d₁ f (hfc.mono hin) (hfi.mono hin)
  have aligns : ∀ v ∈ R₁ ∩ R₂, d.pt v = d₂.pt v := by
    intro v hv
    obtain ⟨i, rfl⟩ := hmarks.symm ▸ hv
    rw [hpt, Function.comp_apply, hfirst, hsecond, hff]
  refine planar_of_aligned_drawings d d₂ hcover hedge aligns ?_
  rintro z ⟨hz₁, hz₂⟩
  rw [hU] at hz₁
  obtain ⟨w, hw, hwz⟩ := hout ⟨(image_subset_iff.2 (hfm.comp hin)) hz₁, hz₂⟩
  exact ⟨w, hw, (aligns w hw).trans hwz⟩

end Paper2.HighTangle
