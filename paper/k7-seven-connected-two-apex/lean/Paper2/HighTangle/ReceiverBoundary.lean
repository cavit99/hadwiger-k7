module

public import Paper2.HighTangle.BoundaryAlignment
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.HighTangle

open Set Function GraphMinor GraphMinor.GM09 GraphMinor.Surface

private theorem chart_from_clockwise_vertices {V S : Type} [TopologicalSpace S]
    {Ω : CyclicPerm V} {A : Set S} {ν : V → S} {φ : Circle ≃ₜ A}
    (agreement : AgreesWithOArcHomeo ν Ω A φ) (νinj : InjOn ν Ω.bar)
    {k : ℕ} (marks : Fin (k + 1) ↪ V) (hmarks : ∀ i, marks i ∈ Ω.bar)
    (order : ∀ i j : Fin k, i < j → Ω.IsClockwise3 (marks 0) (marks i.succ) (marks j.succ)) :
    ∃ (ψ : Circle ≃ₜ A) (s : Fin k → ℝ),
      (ψ 1).val = ν (marks 0) ∧ StrictMono s ∧ (∀ i, s i ∈ Ioo 0 1) ∧
      ∀ i, (ψ (ee (s i))).val = ν (marks i.succ) := by
  let z (i : Fin (k + 1)) := φ.symm ⟨ν (marks i), agreement.1 _ (hmarks i)⟩
  have hz (i : Fin (k + 1)) : (φ (z i)).val = ν (marks i) := by simp [z]
  have zin : Injective z := by
    intro i j e
    apply marks.injective
    exact νinj (hmarks i) (hmarks j) ((hz i).symm.trans ((congrArg (fun q => (φ q).val) e).trans (hz j)))
  let ψ : Circle ≃ₜ A := (Homeomorph.mulLeft (z 0)).trans φ
  let s (i : Fin k) := (z 0).angleDiff (z i.succ) / (2 * Real.pi)
  have hπ : 0 < 2 * Real.pi := Real.two_pi_pos
  refine ⟨ψ, s, ?_, ?_, ?_, ?_⟩
  · change (φ (z 0 * 1)).val = _
    rw [mul_one, hz]
  · intro i j hij
    obtain ⟨t, a, b, hta, hab, hbt, ht, ha, hb⟩ := agreement.2 _ _ _ (order i j hij)
    have exp_eq (i : Fin (k + 1)) {w : ℝ} (hw : (φ (Circle.exp w)).val = ν (marks i)) :
        z i = Circle.exp w := φ.injective (Subtype.ext ((hz i).trans hw.symm))
    apply div_lt_div_of_pos_right _ hπ
    rw [exp_eq 0 ht, exp_eq _ ha, exp_eq _ hb, angleDiff_exp_of_lt hta (hab.trans hbt),
      angleDiff_exp_of_lt (hta.trans hab) hbt]
    linarith
  · exact fun i => ⟨div_pos (Circle.angleDiff_pos (zin.ne (Fin.succ_ne_zero i).symm)) hπ,
      (div_lt_one hπ).2 (Circle.angleDiff_lt_two_pi _ _)⟩
  · intro i
    change (φ (z 0 * Circle.exp (2 * Real.pi * ((z 0).angleDiff (z i.succ) / (2 * Real.pi))))).val = _
    rw [mul_div_cancel₀ _ hπ.ne', mul_comm, Circle.exp_angleDiff_mul, hz]

/-- Match the registered vertices of two oriented society boundaries by
a homeomorphism of their boundary circles. -/
theorem receiver_match_society_boundaries {V S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {Ω : CyclicPerm V} {A : Set S} {B : Set T} {ν : V → S} {μ : V → T}
    {φ : Circle ≃ₜ A} {ψ : Circle ≃ₜ B}
    (hφ : AgreesWithOArcHomeo ν Ω A φ) (hψ : AgreesWithOArcHomeo μ Ω B ψ)
    (νinj : InjOn ν Ω.bar) (μinj : InjOn μ Ω.bar) :
    ∃ e : A ≃ₜ B, ∀ v (hv : v ∈ Ω.bar), (e ⟨ν v, hφ.1 v hv⟩).val = μ v := by
  classical
  rcases Ω.bar.eq_empty_or_nonempty with hempty | ⟨x, hx⟩
  · exact ⟨φ.symm.trans ψ, fun v hv => (hempty ▸ hv : v ∈ (∅ : Set V)).elim⟩
  obtain ⟨L, _, hL, _, order⟩ := Ω.exists_isClockwiseSeq_of_subset_bar Subset.rfl hx
  have hpos : 0 < L.length := List.length_pos_of_mem (hL.symm ▸ hx)
  let k := L.length - 1
  have hlen : L.length = k + 1 := by dsimp [k]; omega
  let marks : Fin (k + 1) ↪ V :=
    ⟨fun i => L[i.val]'(by rw [hlen]; exact i.2), fun i j e =>
      Fin.ext ((List.Nodup.getElem_inj_iff order.1).1 e)⟩
  have hmarks (i : Fin (k + 1)) : marks i ∈ Ω.bar := hL ▸ List.getElem_mem _
  have circ (i j : Fin k) (hij : i < j) : Ω.IsClockwise3 (marks 0) (marks i.succ) (marks j.succ) :=
    (Ω.mem_interval_of_lt order (Nat.succ_pos i.val) (Nat.succ_lt_succ hij)
      (by rw [hlen]; exact j.succ.2)).2
  obtain ⟨α, s, hα₀, hs, hs₀, hα⟩ := chart_from_clockwise_vertices hφ νinj marks hmarks circ
  obtain ⟨β, t, hβ₀, ht, ht₀, hβ⟩ := chart_from_clockwise_vertices hψ μinj marks hmarks circ
  obtain ⟨σ, hσ₀, hσ⟩ := circle_match_ordered s t hs ht hs₀ ht₀
  let e := α.symm.trans (σ.trans β)
  refine ⟨e, ?_⟩
  intro v hv
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (hL.symm ▸ hv)
  let j : Fin (k + 1) := ⟨i, hlen ▸ hi⟩
  change (e ⟨ν (marks j), _⟩).val = μ (marks j)
  have transport (j' : Fin (k + 1)) :
      (e ⟨ν (marks j'), hφ.1 _ (hmarks j')⟩).val = μ (marks j') := by
    cases j' using Fin.cases with
    | zero =>
      have hpt : ⟨ν (marks 0), hφ.1 _ (hmarks 0)⟩ = α 1 := Subtype.ext hα₀.symm
      rw [hpt]
      change (β (σ (α.symm (α 1)))).val = _
      rw [α.symm_apply_apply, hσ₀, hβ₀]
    | succ i =>
      have hpt : ⟨ν (marks i.succ), hφ.1 _ (hmarks i.succ)⟩ = α (ee (s i)) :=
        Subtype.ext (hα i).symm
      rw [hpt]
      change (β (σ (α.symm (α (ee (s i)))))).val = _
      rw [α.symm_apply_apply, hσ, hβ]
  exact transport j

end Paper2.HighTangle
