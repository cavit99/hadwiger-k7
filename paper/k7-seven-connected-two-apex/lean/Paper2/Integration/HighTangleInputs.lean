module

public import Paper2.Integration.Arrangements
public import Paper2.Integration.TangleLinkages
public import Paper2.ExtBridges
public import Paper2.ExtGST
public import Paper2.ExtNT2016
import Mathlib.Analysis.Normed.Module.Normalize

@[expose] public section

namespace Paper2.Integration

open HighTangle SimpleGraph Set
open scoped BigOperators

theorem yu2003_2_4 : HighTangle.Yu2003_2_4 :=
  fun G x h => ExtBridges.yu2003_2_4 G x h

theorem ds2003_disc : HighTangle.DS2003_disc := by
  intro V _ G D Y hD hY hdeg
  classical
  -- Shrink rays by a positive factor that is one exactly on the marked rays.
  let P := (toFinite Y).toFinset
  let grow (z : ℂ) : ℝ := 1 + ∏ y ∈ P, ‖NormedSpace.normalize z - D.pt y‖
  let factor (z : ℂ) : ℝ := (grow z)⁻¹
  let f (z : ℂ) : ℂ := factor z • z
  have hg z : 1 ≤ grow z := le_add_of_nonneg_right (Finset.prod_nonneg fun _ _ => norm_nonneg _)
  have hpos z : 0 < factor z := inv_pos.mpr (zero_lt_one.trans_le (hg z))
  have hle z : factor z ≤ 1 := inv_le_one_of_one_le₀ (hg z)
  have hn z : ‖f z‖ ≤ ‖z‖ := by
    change ‖factor z • z‖ ≤ ‖z‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hpos z)]
    exact (mul_le_mul_of_nonneg_right (hle z) (norm_nonneg _)).trans_eq (one_mul _)
  have hfixed z : factor z = 1 ↔ ∃ y ∈ Y, NormedSpace.normalize z = D.pt y := by
    simp [factor, grow, P, Finset.prod_eq_zero_iff, sub_eq_zero]
  have hinj : Function.Injective f := by
    intro x y h
    have hdir := congrArg NormedSpace.normalize h
    simp only [f, NormedSpace.normalize_smul_of_pos (hpos _)] at hdir
    have hscale : factor x = factor y := by simp only [factor, grow, hdir]
    change factor x • x = factor y • y at h
    rw [← hscale] at h
    simpa only [smul_smul, inv_mul_cancel₀ (hpos x).ne', one_smul] using
      congrArg (fun z : ℂ => (factor x)⁻¹ • z) h
  have hcont : Continuous f := by
    apply continuous_iff_continuousAt.mpr
    intro z
    by_cases hz : z = 0
    · subst z
      rw [Metric.continuousAt_iff]
      intro ε hε
      refine ⟨ε, hε, fun x hx => ?_⟩
      rw [show f 0 = 0 by simp [f], dist_zero_right]
      exact (hn x).trans_lt (by rwa [dist_zero_right] at hx)
    · have hdir : ContinuousAt (fun x : ℂ => NormedSpace.normalize x) z :=
        ((continuousAt_id (x := z)).norm.inv₀ (norm_ne_zero_iff.mpr hz)).smul continuousAt_id
      have hprod (Q : Finset V) :
          ContinuousAt (fun x : ℂ => ∏ y ∈ Q, ‖NormedSpace.normalize x - D.pt y‖) z := by
        induction Q using Finset.induction_on with
        | empty =>
          simpa only [Finset.prod_empty] using (continuousAt_const :
            ContinuousAt (fun _ : ℂ => (1 : ℝ)) z)
        | insert y Q hy ih =>
          have hycont : ContinuousAt (fun x : ℂ => ‖NormedSpace.normalize x - D.pt y‖) z :=
            (hdir.sub continuousAt_const).norm
          have he : (fun x : ℂ => ∏ v ∈ insert y Q, ‖NormedSpace.normalize x - D.pt v‖) =
              (fun x : ℂ => ‖NormedSpace.normalize x - D.pt y‖) *
                (fun x : ℂ => ∏ v ∈ Q, ‖NormedSpace.normalize x - D.pt v‖) := by
            funext x
            simp only [Pi.mul_apply, Finset.prod_insert hy]
          rw [he]
          exact hycont.mul ih
      have hgcont : ContinuousAt grow z := continuousAt_const.add (hprod P)
      exact (hgcont.inv₀ (zero_lt_one.trans_le (hg z)).ne').smul continuousAt_id
  let E := ExtBridges.mapPlaneEmbedding D (subset_univ _) f hcont.continuousOn hinj.injOn
  have hE : E.U ⊆ Metric.closedBall (0 : ℂ) 1 := by
    change (ExtBridges.mapPlaneEmbedding D (subset_univ _) f hcont.continuousOn hinj.injOn).U ⊆ _
    rw [ExtBridges.mapPlaneEmbedding_U]
    rintro _ ⟨z, hz, rfl⟩
    have hz' := hD hz
    rw [Metric.mem_closedBall, dist_zero_right] at hz' ⊢
    exact (hn z).trans hz'
  have hboundary : diskBoundaryVertices E = Y := by
    ext v
    change ‖f (D.pt v)‖ = 1 ↔ v ∈ Y
    constructor
    · intro hv
      have hnorm : ‖D.pt v‖ = 1 := by
        apply le_antisymm
        · have hb := hD (D.pt_mem_U (mem_univ v))
          simpa only [Metric.mem_closedBall, dist_zero_right] using hb
        · exact hv ▸ hn (D.pt v)
      have hfac : factor (D.pt v) = 1 := by
        simpa only [f, norm_smul, Real.norm_eq_abs, abs_of_pos (hpos _), hnorm, mul_one] using hv
      obtain ⟨y, hy, he⟩ := (hfixed _).mp hfac
      rw [NormedSpace.normalize_eq_self_of_norm_eq_one hnorm] at he
      exact (D.injOn (mem_univ v) (mem_univ y) he).symm ▸ hy
    · intro hv
      have hnorm : ‖D.pt v‖ = 1 := by simpa only [Metric.mem_sphere, dist_zero_right] using hY v hv
      have hfac := (hfixed (D.pt v)).mpr ⟨v, hv, NormedSpace.normalize_eq_self_of_norm_eq_one hnorm⟩
      simp only [f, hfac, one_smul, hnorm]
  have h := ExtBridges.ds2003_unitDisc E hE (fun v hv => hdeg v (fun hy => hv (hboundary.symm ▸ hy)))
  simpa only [hboundary] using h

theorem fmw2013_9 : HighTangle.FMW2013_9 :=
  fun D x h => ExtBridges.FMW2013_9 h D x

theorem kntwlarge_11_1_11_2 : HighTangle.KNTWlarge_11_1_11_2 := by
  obtain ⟨L, hL, hminor⟩ := ExtLinkages.kntwlarge_11_1_11_2_oriented
  refine ⟨L, hL, ?_⟩
  intro V E S hn ho
  refine hminor S hn ?_
  rcases ho with h | h | h | ⟨u, v, P, Q, a, b, Ω, h⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr (Or.inl h))
  · exact Or.inr (Or.inr (Or.inr ⟨Ω, u, v, P, Q, a, b, h⟩))

/-- The high-tangle literature bundle assembled from the checked bridges
and the remaining large-treewidth input. -/
theorem highTangleExternalInputs {D : ArrangementProjection} (dt : DT2014_28_projection D)
    (hKNTW18 : KNTWlarge_1_8) : HighTangleExternalInputs D where
  DT2014 := dt
  DT2014_rooted := dt2014_27
  DT2014_far := dt2014_26
  DT2014_zones := dt2014_33
  DT2014_clearing := dt2014_34
  KNTWlarge := hKNTW18
  KNTWlarge_minor := kntwlarge_11_1_11_2
  GST2022 := ExtGST.gst2022_middleFive
  LT2019 := lt2019_3_5
  NT2016 := ExtNT2016.nt2016_10_2
  DKW2012 := dkw2012_5_1
  KW2010 := kw2010_unique_linkage
  Yu2003 := yu2003_2_4
  DS2003 := ds2003_disc
  FMW2013 := fmw2013_9
  Euler := ExtBridges.euler
  Wagner1937 := ExtBridges.wagner1937

theorem cappedHighTangleExternalInputs (hKNTW18 : KNTWlarge_1_8) :
    HighTangleExternalInputs cappedArrangementProjection :=
  highTangleExternalInputs dt2014_28_projection hKNTW18

end Paper2.Integration
