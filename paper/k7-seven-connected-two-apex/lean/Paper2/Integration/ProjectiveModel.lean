module

public import Paper2.Integration.SurfaceModels
import Paper2.Surfaces.SquareQuotients
import GraphMinor.Surface.Mobius
import GraphMinor.Surface.WordCases
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

@[expose] public section

namespace Paper2.Integration

open GraphMinor Surface Surfaces Set

private theorem mobP_continuous : Continuous mobP := by
  have hU : Continuous mobU := by
    unfold mobU cylS
    have := continuous_nu
    fun_prop
  have hV : Continuous mobV := by
    unfold mobV
    have := continuous_nu
    fun_prop
  have c : Continuous (projIcc (0 : ℝ) 1 zero_le_one) := continuous_projIcc
  exact (c.comp hU).prodMk (c.comp hV)

private theorem mobP_injOn :
    InjOn mobP {z : ℂ | ‖z‖ ≤ 1} := by
  intro z hz w hw h
  have h₁ := congrArg (fun p : Square => p.1.val) h
  have h₂ := congrArg (fun p : Square => p.2.val) h
  rw [show (mobP z).1.val = mobU z from mobP_fst hz,
    show (mobP w).1.val = mobU w from mobP_fst hw] at h₁
  rw [show (mobP z).2.val = mobV z from mobP_snd hz,
    show (mobP w).2.val = mobV w from mobP_snd hw] at h₂
  apply nu_injective
  apply Complex.ext <;> simp only [mobU, cylS, mobV] at h₁ h₂ <;> linarith

private theorem mobP_surjOn : SurjOn mobP {z : ℂ | ‖z‖ ≤ 1} (univ : Set Square) := by
  rintro ⟨u, v⟩ _
  let s : ℝ := 1 - 2 * u.val
  let d : ℝ := 2 * v.val - 1
  let w : ℂ := ⟨(s + d) / 2, (s - d) / 2⟩
  have hs : s ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [s]; linarith [u.2.2],
    by dsimp [s]; linarith [u.2.1]⟩
  have hd : d ∈ Icc (-1 : ℝ) 1 := ⟨by dsimp [d]; linarith [v.2.1],
    by dsimp [d]; linarith [v.2.2]⟩
  have hw : nn w ≤ 1 := by
    simp only [nn, w]
    rcases abs_cases ((s + d) / 2) with h₁ | h₁ <;> rcases abs_cases ((s - d) / 2) with h₂ | h₂ <;>
      linarith [hs.1, hs.2, hd.1, hd.2]
  have hz : ‖mu w‖ ≤ 1 := (norm_mu w).symm ▸ hw
  refine ⟨mu w, hz, Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · rw [mobP_fst hz, mobU, cylS, nu_mu]
    simp only [w, s]
    ring
  · rw [mobP_snd hz, mobV, nu_mu]
    simp only [w, d]
    ring

private theorem mobP_antipodal {z : ℂ} (hz : ‖z‖ ≤ 1) :
    mobP (-z) = squareAntipode (mobP z) := by
  have hz' : ‖-z‖ ≤ 1 := by simpa only [norm_neg] using hz
  apply Prod.ext <;> apply Subtype.ext
  · change (mobP (-z)).1.val = (unitInterval.symm (mobP z).1).val
    rw [unitInterval.coe_symm_eq, mobP_fst hz', mobP_fst hz, mobU, mobU, cylS, cylS, nu_neg]
    simp only [Complex.neg_re, Complex.neg_im]
    ring
  · change (mobP (-z)).2.val = (unitInterval.symm (mobP z).2).val
    rw [unitInterval.coe_symm_eq, mobP_snd hz', mobP_snd hz, mobV, mobV, nu_neg]
    simp only [Complex.neg_re, Complex.neg_im]
    ring

private theorem mobP_boundary {z : ℂ} (hz : ‖z‖ ≤ 1) :
    SquareBoundary (mobP z) ↔ ‖z‖ = 1 := by
  have hsum : |(nu z).re| + |(nu z).im| ≤ 1 := by
    change nn (nu z) ≤ 1
    rwa [nn_nu]
  rw [← nn_nu z]
  simp only [SquareBoundary, OnSide, Subtype.ext_iff, mobP_fst hz, mobP_snd hz,
    Icc.coe_zero, Icc.coe_one, mobU, cylS, mobV, nn, or_assoc]
  rcases abs_cases (nu z).re with ⟨ha, ha'⟩ | ⟨ha, ha'⟩ <;>
    rcases abs_cases (nu z).im with ⟨hb, hb'⟩ | ⟨hb, hb'⟩ <;>
    rw [ha, hb] at hsum ⊢ <;> constructor
  all_goals
    first
    | rintro (h | h | h | h) <;> linarith
    | intro h
      first | exact Or.inl (by linarith) | exact Or.inr (Or.inl (by linarith)) |
        exact Or.inr (Or.inr (Or.inl (by linarith))) | exact Or.inr (Or.inr (Or.inr (by linarith)))

private def projectiveWord : List Letter := [(0, true), (0, true)]

private theorem per_half (t : ℝ) : per 2 (1 + t) = -per 2 t := by
  have he₁ : per 2 t = per 4 (2 * t) := by unfold per; push_cast; ring_nf
  have he₂ : per 2 (1 + t) = per 4 (2 + 2 * t) := by unfold per; push_cast; ring_nf
  rw [he₁, he₂, per_two]

private theorem per_upper {z : ℂ} (hz : ‖z‖ = 1) (hi : 0 ≤ z.im) :
    ∃ t ∈ Icc (0 : ℝ) 1, per 2 t = z := by
  let t := z.arg / Real.pi
  refine ⟨t, ⟨div_nonneg (Complex.arg_nonneg_iff.mpr hi) Real.pi_pos.le,
    (div_le_one Real.pi_pos).mpr (Complex.arg_le_pi z)⟩, ?_⟩
  unfold per cis'
  rw [show 2 * Real.pi * t / (2 : ℕ) = z.arg by dsimp [t]; field_simp]
  simpa only [hz, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I z

private theorem antipodal_step {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    PRel (sW projectiveWord) (0, per 2 t) (0, -per 2 t) := by
  refine Relation.EqvGen.rel _ _
    ⟨0, 0, 0, 1, 0, true, true, t, rfl, rfl, by decide, ht, ?_, ?_⟩
  · simp [sW_zero, projectiveWord, sdPt]
  · simp [sW_zero, projectiveWord, sdPt, per_half]

private theorem antipodal_paste {z : ℂ} (hz : ‖z‖ = 1) :
    PRel (sW projectiveWord) (0, z) (0, -z) := by
  by_cases hu : 0 ≤ z.im
  · obtain ⟨t, ht, rfl⟩ := per_upper hz hu
    exact antipodal_step ht
  · obtain ⟨t, ht, he⟩ := per_upper (z := -z) (by simpa only [norm_neg] using hz)
      (by simp only [Complex.neg_im]; linarith)
    simpa only [he, neg_neg] using Relation.EqvGen.symm _ _ (antipodal_step ht)

private theorem projective_presents :
    Presents (sW projectiveWord) (fun a => projectivePoint (mobP a.2)) := by
  have polygon (a : ℕ × ℂ) : a ∈ Dsk (sW projectiveWord) ↔ a.1 = 0 ∧ ‖a.2‖ ≤ 1 := by
    by_cases h : a.1 = 0 <;> simp [Dsk, sW, h, projectiveWord, nW]
  refine ⟨(continuous_projectivePoint.comp (mobP_continuous.comp continuous_snd)).continuousOn,
    eq_univ_of_forall ?_, ?_⟩
  · intro x
    refine Quotient.inductionOn x ?_
    intro p
    obtain ⟨z, hz, hp⟩ := mobP_surjOn (mem_univ p)
    exact ⟨(0, z), (polygon _).mpr ⟨rfl, hz⟩, congrArg projectivePoint hp⟩
  · intro a ha b hb
    constructor
    · intro h
      have ⟨ha₀, haz⟩ := (polygon a).mp ha
      have ⟨hb₀, hbz⟩ := (polygon b).mp hb
      rw [show a = (0, a.2) from Prod.ext ha₀ rfl,
        show b = (0, b.2) from Prod.ext hb₀ rfl]
      rcases (projective_eqv_iff _ _).mp (Quotient.exact h) with he | ⟨hs, he⟩
      · rw [mobP_injOn haz hbz he]
        exact .refl _
      · have hn := (mobP_boundary haz).mp hs
        have hnz : ‖-a.2‖ ≤ 1 := by simpa only [norm_neg] using haz
        rw [mobP_injOn hbz hnz (he.trans (mobP_antipodal haz).symm)]
        exact antipodal_paste hn
    · intro h
      induction h with
      | rel a b h =>
        clear ha hb
        obtain ⟨i, j, p, q, k, ε, ε', t, hp, hq, hne, ht, rfl, rfl⟩ := h
        obtain ⟨rfl, hp'⟩ := sW_get hp
        obtain ⟨rfl, hq'⟩ := sW_get hq
        have hpl : p < 2 := (List.getElem?_eq_some_iff.mp hp').1
        have hql : q < 2 := (List.getElem?_eq_some_iff.mp hq').1
        have hPair : projectivePoint (mobP (per 2 t)) = projectivePoint (mobP (-per 2 t)) :=
          Quotient.sound ((projective_eqv_iff _ _).mpr (Or.inr
            ⟨(mobP_boundary (norm_per _ _).le).mpr (norm_per _ _), mobP_antipodal (norm_per _ _).le⟩))
        interval_cases p <;> interval_cases q <;>
          simp [projectiveWord] at hp' hq' hne <;>
          rcases hp' with ⟨rfl, rfl⟩ <;> rcases hq' with ⟨_, rfl⟩
        · simpa [sW_zero, projectiveWord, sdPt, per_half] using hPair
        · simpa [sW_zero, projectiveWord, sdPt, per_half] using hPair.symm
      | refl => rfl
      | symm _ _ h ih => exact (ih hb ha).symm
      | trans a b c h h' ih ih' =>
        have hmid := (prel_mem_iff h).mp ha
        exact (ih ha hmid).trans (ih' hmid hb)

theorem projectiveKind_model : Nonempty (SurfaceKind.projective.Space ≃ₜ SurfaceModel 0 1 0) := by
  let : Nonempty SurfaceKind.projective.Space := ⟨projectivePoint (0, 0)⟩
  have hI : Inv projectiveWord [] [] [] 0 0 0 := by
    refine ⟨.nil, .nil, .nil, by simp [DisjL], by simp [DisjL], by simp [DisjL], by simp [DisjL],
      by simp [DisjL], by simp [DisjL], ?_⟩
    intro k
    simp only [projectiveWord, cnt_cons, cnt_nil]
    split_ifs <;> omega
  have r := step_cap.{0} (P := []) (x := (0, true)) (Q := []) (S := []) hI rfl
  exact homeo_of_nf projective_presents r.1.isNF r.2

theorem surfaceKind_of_model {X : Type} [TopologicalSpace X]
    (h : ∃ b ≤ 2, Nonempty (X ≃ₜ SurfaceModel 0 b 0)) :
    ∃ s : SurfaceKind, Nonempty (X ≃ₜ s.Space) := by
  obtain ⟨b, hb, ⟨e⟩⟩ := h
  interval_cases b
  · exact ⟨.sphere, sphereKind_model.elim fun m => ⟨e.trans m.symm⟩⟩
  · exact ⟨.projective, projectiveKind_model.elim fun m => ⟨e.trans m.symm⟩⟩
  · exact ⟨.klein, kleinKind_model.elim fun m => ⟨e.trans m.symm⟩⟩

end Paper2.Integration
