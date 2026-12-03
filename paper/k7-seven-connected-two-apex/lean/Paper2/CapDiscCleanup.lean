module

public import Paper2.CylinderCaps
public import Paper2.AnnulusCleanup

/-! Make the boundary of a rural cap meet its drawing only at the rim. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set Topology
open AnnulusCleanup (direction direction_norm direction_scalar norm_mul_direction displacement
  displacement_bounds displacement_continuous displacement_zero_iff)

variable {V : Type} {G : SimpleGraph V} {t : ℕ}

namespace CapDiscCleanup

def disc : Set ℂ := {z | ‖z‖ ≤ 1}
def circle : Set ℂ := {z | ‖z‖ = 1}

private noncomputable def factor (points : Fin t → ℂ) (z : ℂ) : ℝ :=
  1 - displacement points (direction z)

private theorem factor_pos (points : Fin t → ℂ) (z : ℂ) : 0 < factor points z := by
  have h := (displacement_bounds points (direction z)).2
  unfold factor
  linarith

private theorem factor_le_one (points : Fin t → ℂ) (z : ℂ) : factor points z ≤ 1 :=
  sub_le_self _ (displacement_bounds points (direction z)).1

private noncomputable def shrink (points : Fin t → ℂ) (z : ℂ) : ℂ :=
  ((factor points z : ℝ) : ℂ) * z

private theorem norm_shrink (points : Fin t → ℂ) (z : ℂ) :
    ‖shrink points z‖ = factor points z * ‖z‖ := by
  rw [shrink, norm_mul, Complex.norm_real, Real.norm_of_nonneg (factor_pos points z).le]

private theorem norm_shrink_le (points : Fin t → ℂ) (z : ℂ) : ‖shrink points z‖ ≤ ‖z‖ := by
  rw [norm_shrink]
  exact mul_le_of_le_one_left (norm_nonneg _) (factor_le_one points z)

private theorem shrink_continuous (points : Fin t → ℂ) : Continuous (shrink points) := by
  rw [continuous_iff_continuousAt]
  intro z
  by_cases hz : z = 0
  · subst z
    rw [Metric.continuousAt_iff]
    intro ε hε
    refine ⟨ε, hε, fun x hx => ?_⟩
    have hz : shrink points 0 = 0 := by simp [shrink]
    rw [hz, dist_zero_right]
    exact (norm_shrink_le points x).trans_lt (by simpa only [dist_zero_right] using hx)
  · have hc : Continuous (fun z : ℂ => ((‖z‖ : ℝ) : ℂ)) := by fun_prop
    have hdir : ContinuousAt direction z := by
      unfold direction
      exact (hc.continuousAt.inv₀ (by exact_mod_cast norm_ne_zero_iff.mpr hz)).mul continuousAt_id
    have hf : ContinuousAt (factor points) z := by
      unfold factor
      exact continuousAt_const.sub ((displacement_continuous points).continuousAt.comp hdir)
    unfold shrink
    exact (Complex.continuous_ofReal.continuousAt.comp hf).mul continuousAt_id

private theorem direction_shrink (points : Fin t → ℂ) {z : ℂ} (hz : z ≠ 0) :
    direction (shrink points z) = direction z := by
  have e : shrink points z = ((factor points z * ‖z‖ : ℝ) : ℂ) * direction z := by
    rw [Complex.ofReal_mul, mul_assoc, norm_mul_direction hz]
    rfl
  rw [e, direction_scalar (mul_pos (factor_pos points z) (norm_pos_iff.mpr hz)) (direction_norm hz)]

private theorem shrink_injective (points : Fin t → ℂ) : Function.Injective (shrink points) := by
  intro u v h
  have hnorm := congrArg norm h
  rw [norm_shrink, norm_shrink] at hnorm
  by_cases hu : u = 0
  · have hv : v = 0 := by
      have hvn : ‖v‖ = 0 := (mul_eq_zero.mp (by simpa [hu] using hnorm.symm)).resolve_left
        (factor_pos points v).ne'
      exact norm_eq_zero.mp hvn
    exact hu.trans hv.symm
  · have hv : v ≠ 0 := by
      intro hv
      have hprod := mul_pos (factor_pos points u) (norm_pos_iff.mpr hu)
      rw [hnorm, hv, norm_zero, mul_zero] at hprod
      exact (lt_irrefl _ hprod)
    have hd : direction u = direction v := by
      rw [← direction_shrink points hu, ← direction_shrink points hv, h]
    have hfactor : factor points u = factor points v :=
      congrArg (fun w => 1 - displacement points w) hd
    unfold shrink at h
    rw [hfactor] at h
    apply mul_left_cancel₀ _ h
    exact_mod_cast (factor_pos points v).ne'

private theorem shrink_fixed (points : Fin t → ℂ) (hnorm : ∀ i, ‖points i‖ = 1) (i : Fin t) :
    shrink points (points i) = points i := by
  have hd : direction (points i) = points i := by simp [direction, hnorm i]
  have hzero := (displacement_zero_iff points _).2 (show points i ∈ range points from ⟨i, rfl⟩)
  simp [shrink, factor, hd, hzero]

private theorem shrink_circle (points : Fin t → ℂ) {z : ℂ} (hz : z ∈ disc)
    (hc : shrink points z ∈ circle) : shrink points z ∈ range points := by
  have hn : ‖z‖ = 1 := le_antisymm hz (show 1 ≤ ‖z‖ from hc ▸ norm_shrink_le points z)
  have hf : factor points z = 1 := by
    change ‖shrink points z‖ = 1 at hc
    rw [norm_shrink, hn, mul_one] at hc
    exact hc
  have hzero : displacement points (direction z) = 0 := by
    unfold factor at hf
    linarith
  have hmem := (displacement_zero_iff points _).1 hzero
  have he : direction z = z := by simp [direction, hn]
  rw [he] at hmem
  simpa [shrink, hf] using hmem

/-- A rural drawing may be chosen with its only boundary incidences at
the named rim. The radial compression fixes every prescribed point. -/
theorem rural_exact_boundary (C : DiscSociety G t) (hC : C.Rural) :
    ∃ E : HP25.PlaneEmbedding G univ, E.U ⊆ disc ∧
      ClockwiseCircleOrder 1 (E.pt ∘ C.boundary) ∧
        E.U ∩ circle = range (E.pt ∘ C.boundary) := by
  obtain ⟨E, hE, ho⟩ := hC
  let p := E.pt ∘ C.boundary
  have hp : ∀ i, ‖p i‖ = 1 := SectionRailBoundary.norm_of_clockwise ho zero_le_one
  let f := shrink p
  let F := AnnulusCleanup.mapEmbedding E (shrink_continuous p).continuousOn
    (shrink_injective p).injOn hE
  have hU : F.U = f '' E.U := AnnulusCleanup.mapEmbedding_U _ _ _ _
  have hpoints : F.pt ∘ C.boundary = p := funext (shrink_fixed p hp)
  refine ⟨F, ?_, hpoints.symm ▸ ho, ?_⟩
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩
    exact (norm_shrink_le p z).trans (hE hz)
  · rw [hU, hpoints]
    ext z
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hz⟩
      exact shrink_circle p (hE hx) hz
    · rintro ⟨i, rfl⟩
      exact ⟨⟨p i, Or.inl ⟨C.boundary i, mem_univ _, rfl⟩, shrink_fixed p hp i⟩, hp i⟩

end CapDiscCleanup

/-- The disc order bound for a rural society uses the size of its
prescribed rim, since the other vertices can be moved off the boundary. -/
theorem DiscSociety.order_of_rural [Fintype V] (C : DiscSociety G t)
    (input : KNTWbdtw_7_3) (hC : C.Rural) (ht : 3 ≤ t)
    (deficiency : (∑ v ∈ (Set.toFinite (range C.boundary)ᶜ).toFinset, (6 - degree G v)) ≤ 5) :
    2 * order V + 2 ≤ t ^ 2 + 3 * t := by
  classical
  obtain ⟨E, hE, horder, hrim⟩ := CapDiscCleanup.rural_exact_boundary C hC
  have he : diskBoundaryVertices E = range C.boundary := by
    ext x
    constructor
    · intro hx
      have h : E.pt x ∈ E.U ∩ CapDiscCleanup.circle :=
        ⟨Or.inl ⟨x, mem_univ _, rfl⟩, hx⟩
      rw [hrim] at h
      obtain ⟨i, hi⟩ := h
      exact ⟨i, E.injOn (mem_univ _) (mem_univ _) hi⟩
    · rintro ⟨i, rfl⟩
      exact SectionRailBoundary.norm_of_clockwise horder zero_le_one i
  have hcard : (diskBoundaryVertices E).ncard = t := by
    rw [he, Set.ncard_range_of_injective C.boundary.injective, Nat.card_fin]
  have hFin : (Set.toFinite (diskBoundaryVertices E)ᶜ).toFinset =
      (Set.toFinite (range C.boundary)ᶜ).toFinset := by
    ext x
    simp only [Set.Finite.mem_toFinset, he]
  have h := input G E hE (by omega) (by rw [hFin]; exact deficiency)
  rwa [hcard] at h

end Paper2
