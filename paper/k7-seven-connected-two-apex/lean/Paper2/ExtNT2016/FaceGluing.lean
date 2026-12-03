module

public import Paper2.Basic
public import GraphMinor.GM14.Defs
import GraphMinor.GM09.DiscDrawing
import GraphMinor.Surface.PlaneDisc
import GraphMinor.Surface.DiscArcs
import GraphMinor.Surface.CircleMove
import GraphMinor.GM07.Section46IntervalSlide
import GraphMinor.GM09.Section2e
import GraphMinor.GM11.Section4c

/-! Clean rural drawings can be placed in the face discs of a common
sphere drawing. Keep the boundary edges in the frame piece so that a
face drawing meets the frame only at its boundary vertices. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set Function Graph GraphMinor GM09 Surface Topology

variable {V β S : Type} [TopologicalSpace S] [T2Space S] [Nonempty S]

/-- The vertex placement specified by a drawing, extended to all labels. -/
noncomputable def faceFramePoint {H : Graph V β} (Γ : GraphDrawing H S) (v : V) : S :=
  open Classical in
  if h : v ∈ V(H) then (Γ.iso.vertexEquiv ⟨v, h⟩).1 else Classical.choice (inferInstance : Nonempty S)

omit [T2Space S] in
theorem faceFramePoint_eq {H : Graph V β} (Γ : GraphDrawing H S) (v : V(H)) :
    faceFramePoint Γ v.1 = (Γ.iso.vertexEquiv v).1 := by
  simp [faceFramePoint, v.2]

omit [T2Space S] in
theorem faceFramePoint_injOn {H : Graph V β} (Γ : GraphDrawing H S) :
    InjOn (faceFramePoint Γ) V(H) := by
  intro u hu v hv he
  rw [faceFramePoint_eq Γ ⟨u, hu⟩, faceFramePoint_eq Γ ⟨v, hv⟩] at he
  exact congrArg Subtype.val (Γ.iso.vertexEquiv.injective (Subtype.ext he))

omit [T2Space S] in
private theorem faceFramePoint_mem_U {H : Graph V β} (Γ : GraphDrawing H S) {v : V} (hv : v ∈ V(H)) :
    faceFramePoint Γ v ∈ Γ.drawing.U := by
  rw [faceFramePoint_eq Γ ⟨v, hv⟩]
  exact Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v, hv⟩).2

omit [T2Space S] [Nonempty S] in
/-- Extend a boundary homeomorphism by moving to unit discs and
extending the boundary map across the unit circle. -/
private theorem extend_face_boundary {D₁ : Set EuclideanPlane} {D₂ : Set S}
    (h₁ : IsClosedDisc D₁) (h₂ : IsClosedDisc D₂) (e : discBd D₁ ≃ₜ discBd D₂) :
    ∃ f : EuclideanPlane → S, MapsTo f D₁ D₂ ∧ ContinuousOn f D₁ ∧
      InjOn f D₁ ∧ ∀ x : discBd D₁, f x.1 = (e x).1 := by
  obtain ⟨a₁, b₁, c₁⟩ := h₁.exists_isChart
  obtain ⟨a₂, b₂, c₂⟩ := h₂.exists_isChart
  have hs : Metric.sphere (0 : ℂ) 1 ⊆ Metric.closedBall (0 : ℂ) 1 := Metric.sphere_subset_closedBall
  obtain ⟨p₁, hp₁⟩ := exists_homeomorph_image (c₁.hc.mono (discBd_subset D₁))
    (by rw [c₁.bd]; exact c₁.gc.mono hs) (c₁.gh.mono (discBd_subset D₁))
  obtain ⟨p₂, hp₂⟩ := exists_homeomorph_image (c₂.hc.mono (discBd_subset D₂))
    (by rw [c₂.bd]; exact c₂.gc.mono hs) (c₂.gh.mono (discBd_subset D₂))
  let e₁ := p₁.trans (Homeomorph.setCongr c₁.bd)
  let e₂ := p₂.trans (Homeomorph.setCongr c₂.bd)
  let M := (e₁.symm.trans e).trans e₂
  obtain ⟨a, b, hm, ha⟩ := exists_bdMatch M
  obtain ⟨c, d, hn, hc⟩ := exists_bdMatch_closedInner oArc_sphere oArc_sphere hm
  rw [closedInner_sphere] at hn
  have hm₁ := hn.1
  have hcc := hn.2.2.2.2.1
  refine ⟨b₂ ∘ c ∘ a₁, c₂.gm.comp (hm₁.comp c₁.hm),
    c₂.gc.comp (hcc.comp c₁.hc c₁.hm) (hm₁.comp c₁.hm), ?_, ?_⟩
  · exact c₂.injOn.comp (hn.leftInvOn.injOn.comp c₁.gh.injOn c₁.hm) (hm₁.comp c₁.hm)
  · intro x
    have hx : a₁ x.1 ∈ Metric.sphere (0 : ℂ) 1 := c₁.bd ▸ mem_image_of_mem a₁ x.2
    have he₁ : (⟨a₁ x.1, hx⟩ : Metric.sphere (0 : ℂ) 1) = e₁ x := Subtype.ext (hp₁ x).symm
    change b₂ (c (a₁ x.1)) = (e x).1
    rw [hc hx, ha ⟨_, hx⟩, he₁]
    simp only [M, Homeomorph.trans_apply, Homeomorph.symm_apply_apply]
    have he₂ : (e₂ (e x)).1 = a₂ (e x).1 := hp₂ (e x)
    rw [he₂, c₂.gh (discBd_subset _ (e x).2)]

omit [T2Space S] [Nonempty S] in
/-- A registration relates matching boundary vertices of a clean
presentation and the target disc by a boundary homeomorphism. -/
def FaceBoundaryRegistration (A : GM09.Society V β) (D : Set S) (ν : V → S) : Prop :=
  ∀ (Γ : GraphDrawing A.G EuclideanPlane) (Δ : Set EuclideanPlane), IsClosedDisc Δ →
    ∀ φ : Circle ≃ₜ subBd Δ, DrawingAgreesWithOArcHomeo Γ A.Ω (subBd Δ) φ →
    ∃ e : discBd Δ ≃ₜ discBd D, ∀ v ∈ A.Ω.bar,
      ∃ hv : faceFramePoint Γ v ∈ discBd Δ, (e ⟨faceFramePoint Γ v, hv⟩).1 = ν v

private theorem ee_injOn_turn : InjOn ee (Ico (0 : ℝ) 1) := by
  intro a ha b hb he
  obtain ⟨m, hm⟩ := ee_eq_iff.mp he
  have hlo : (-1 : ℝ) < m := by linarith [ha.1, hb.2]
  have hhi : (m : ℝ) < 1 := by linarith [ha.2, hb.1]
  have hml : (-1 : ℤ) < m := by exact_mod_cast hlo
  have hmh : m < (1 : ℤ) := by exact_mod_cast hhi
  have hm0 : m = 0 := by omega
  simpa [hm0] using hm

private theorem ee_in_turn (z : Circle) : ∃ t ∈ Ico (0 : ℝ) 1, ee t = z := by
  obtain ⟨t, ht⟩ := ee_surjective z
  refine ⟨Int.fract t, ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩, ?_⟩
  have he : Int.fract t + (⌊t⌋ : ℤ) = t := by linarith [Int.floor_add_fract t]
  rw [← ee_add_int _ ⌊t⌋, he, ht]

omit [T2Space S] [Nonempty S] in
private theorem angles_in_orbit {Ω : CyclicPerm V} {ν : V → S}
    {C : Set S} {φ : Circle ≃ₜ C} (hφ : AgreesWithOArcHomeo ν Ω C φ)
    (hinj : InjOn ν Ω.bar) {Q : List V} (hQ : Ω.IsOrbitList Q) :
    ∃ (a : Fin Q.length → ℝ) (z : Circle), (∀ i, a i ∈ Ico (0 : ℝ) 1) ∧
      (∀ i, i.val = 0 → a i = 0) ∧ StrictMono a ∧
      ∀ i : Fin Q.length, (φ (z * ee (a i))).1 = ν (Q[i.val]'i.isLt) := by
  let zero : Fin Q.length := ⟨0, List.length_pos_of_ne_nil hQ.2.1⟩
  have hQv (i : Fin Q.length) : Q[i.val]'i.isLt ∈ Ω.bar := hQ.2.2.1 ▸ List.getElem_mem i.isLt
  let p (i : Fin Q.length) := φ.symm ⟨ν (Q[i.val]'i.isLt), hφ.1 _ (hQv i)⟩
  have hp (i : Fin Q.length) : (φ (p i)).1 = ν (Q[i.val]'i.isLt) := by
    simp [p]
  have hpinj : Injective p := by
    intro i j he
    apply Fin.ext
    apply (List.Nodup.getElem_inj_iff hQ.1).mp
    exact hinj (hQv i) (hQv j) ((hp i).symm.trans ((congrArg (fun x => (φ x).1) he).trans (hp j)))
  let z := p zero
  choose a ha hae using fun i => ee_in_turn (z⁻¹ * p i)
  have ha₀ : a zero = 0 := by
    apply ee_injOn_turn (ha zero) ⟨le_rfl, zero_lt_one⟩
    rw [hae zero]
    simp [z, ee]
  have hcoord (i : Fin Q.length) : (φ (z * ee (a i))).1 = ν (Q[i.val]'i.isLt) := by
    rw [hae, mul_inv_cancel_left, hp]
  refine ⟨a, z, ha, ?_, ?_, hcoord⟩
  · intro i hi
    exact (congrArg a (Fin.ext hi)).trans ha₀
  · intro i j hij
    by_cases hi : i = zero
    · rw [hi, ha₀]
      refine lt_of_le_of_ne (ha j).1 ?_
      intro e
      have hz : z⁻¹ * p j = 1 := by rw [← hae, ← e]; simp [ee]
      have he := hpinj (inv_mul_eq_one.mp hz)
      exact hij.ne (hi.trans he)
    · have hi0 : 0 < i.val := Nat.pos_of_ne_zero (fun e => hi (Fin.ext e))
      have hcw := (Ω.isOrbitList_mem_interval_of_lt hQ hi0 (show i.val < j.val from hij) j.isLt).2
      obtain ⟨t₀, t₁, t₂, ht₀₁, ht₁₂, ht₂₀, h₀, h₁, h₂⟩ := hφ.2 _ _ _ hcw
      have hz : Circle.exp t₀ = z := φ.injective (Subtype.ext (h₀.trans (hp zero).symm))
      have hpi : Circle.exp t₁ = p i := φ.injective (Subtype.ext (h₁.trans (hp i).symm))
      have hpj : Circle.exp t₂ = p j := φ.injective (Subtype.ext (h₂.trans (hp j).symm))
      have hT : 0 < 2 * Real.pi := Real.two_pi_pos
      have haeq (l : Fin Q.length) (t : ℝ) (h0 : t₀ < t) (h1 : t < t₀ + 2 * Real.pi)
          (hpt : Circle.exp t = p l) : a l = (t - t₀) / (2 * Real.pi) := by
        apply ee_injOn_turn (ha l)
          ⟨div_nonneg (by linarith) hT.le, (div_lt_one hT).mpr (by linarith)⟩
        rw [hae l, ee, mul_div_cancel₀ _ hT.ne', sub_eq_add_neg, Circle.exp_add, Circle.exp_neg,
          hz, hpt, mul_comm]
      rw [haeq i t₁ ht₀₁ (ht₁₂.trans ht₂₀) hpi, haeq j t₂ (ht₀₁.trans ht₁₂) ht₂₀ hpj]
      exact div_lt_div_of_pos_right (by linarith) hT

private theorem match_ordered_parameters {n : ℕ} {a b : Fin n → ℝ}
    (ha : StrictMono a) (hb : StrictMono b)
    (haI : ∀ i, a i ∈ Ico (0 : ℝ) 1) (hbI : ∀ i, b i ∈ Ico (0 : ℝ) 1)
    (ha₀ : ∀ i, i.val = 0 → a i = 0) (hb₀ : ∀ i, i.val = 0 → b i = 0) :
    ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧ f 0 = 0 ∧ f 1 = 1 ∧ ∀ i, f (a i) = b i := by
  have initial (k : ℕ) : k ≤ n → ∃ f : ℝ ≃ₜ ℝ, StrictMono f ∧
      f 0 = 0 ∧ f 1 = 1 ∧ ∀ i : Fin n, i.val < k → f (a i) = b i := by
    induction k with
    | zero =>
      intro _
      exact ⟨Homeomorph.refl ℝ, strictMono_id, rfl, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hk
      obtain ⟨f, hf, hf₀, hf₁, hfmatch⟩ := ih (Nat.le_of_succ_le hk)
      let j : Fin n := ⟨k, hk⟩
      by_cases hk₀ : k = 0
      · refine ⟨f, hf, hf₀, hf₁, fun i hi => ?_⟩
        have hi₀ : i.val = 0 := by omega
        rw [ha₀ i hi₀, hb₀ i hi₀, hf₀]
      · let q : Fin n := ⟨k - 1, by omega⟩
        have hqj : q < j := by change k - 1 < k; omega
        have heq : f (a q) = b q := hfmatch q hqj
        have hleft : b q < f (a j) := heq ▸ hf (ha hqj)
        have hright : f (a j) < 1 := hf₁ ▸ hf (haI j).2
        obtain ⟨g, hg, hfix, hgo⟩ := GM07.exists_twoPiece_homeo hleft hright (hb hqj) (hbI j).2
        refine ⟨f.trans g, hg.comp hf, ?_, ?_, fun i hi => ?_⟩
        · change g (f 0) = 0
          rw [hf₀]
          exact hfix _ (fun h => (not_lt_of_ge (hbI q).1) h.1)
        · change g (f 1) = 1
          rw [hf₁]
          exact hfix _ (fun h => (lt_irrefl (1 : ℝ)) h.2)
        · change g (f (a i)) = b i
          by_cases he : i = j
          · subst i
            exact hgo
          · have hne : i.val ≠ k := fun h => he (Fin.ext h)
            have hil : i.val < k := by omega
            have hiq : i ≤ q := by change i.val ≤ k - 1; omega
            rw [hfmatch i hil]
            exact hfix _ (fun h => (not_lt_of_ge (hb.monotone hiq)) h.1)
  obtain ⟨f, hf, hf₀, hf₁, hmatch⟩ := initial n le_rfl
  exact ⟨f, hf, hf₀, hf₁, fun i => hmatch i i.isLt⟩

omit [T2Space S] [Nonempty S] in
/-- Two labelled boundary point sets in the same cyclic order can be
matched by a boundary homeomorphism. -/
theorem face_boundary_match {C₁ : Set EuclideanPlane} {C₂ : Set S}
    {ν₁ : V → EuclideanPlane} {ν₂ : V → S} {Ω : CyclicPerm V}
    {φ₁ : Circle ≃ₜ C₁} {φ₂ : Circle ≃ₜ C₂}
    (h₁ : AgreesWithOArcHomeo ν₁ Ω C₁ φ₁) (h₂ : AgreesWithOArcHomeo ν₂ Ω C₂ φ₂)
    (hi₁ : InjOn ν₁ Ω.bar) (hi₂ : InjOn ν₂ Ω.bar) :
    ∃ e : C₁ ≃ₜ C₂, ∀ v (hv : v ∈ Ω.bar), (e ⟨ν₁ v, h₁.1 v hv⟩).1 = ν₂ v := by
  rcases Ω.bar.eq_empty_or_nonempty with hemp | ⟨x, hx⟩
  · refine ⟨φ₁.symm.trans φ₂, fun _ hv => ?_⟩
    rw [hemp] at hv
    exact hv.elim
  · obtain ⟨Q, hQ, _⟩ := Ω.exists_isOrbitList_starting_at hx
    obtain ⟨a, z, haI, ha₀, ha, haq⟩ := angles_in_orbit h₁ hi₁ hQ
    obtain ⟨b, w, hbI, hb₀, hb, hbq⟩ := angles_in_orbit h₂ hi₂ hQ
    obtain ⟨f, hf, hf₀, hf₁, hfm⟩ := match_ordered_parameters ha hb haI hbI ha₀ hb₀
    obtain ⟨g, _, hg⟩ := exists_circle_homeo f.continuous.continuousOn (hf.strictMonoOn _)
      (show f 1 = f 0 + 1 by rw [hf₀, hf₁, zero_add])
    let e := φ₁.symm.trans ((Homeomorph.mulLeft z⁻¹).trans (g.trans ((Homeomorph.mulLeft w).trans φ₂)))
    refine ⟨e, ?_⟩
    intro v hv
    have hvQ : v ∈ Q := by
      change v ∈ {v | v ∈ Q}
      rwa [hQ.2.2.1]
    obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp hvQ
    let i : Fin Q.length := ⟨k, hk⟩
    have heq : (⟨ν₁ (Q[k]'hk), h₁.1 _ hv⟩ : C₁) = φ₁ (z * ee (a i)) :=
      Subtype.ext (haq i).symm
    change (φ₂ (w * g (z⁻¹ * φ₁.symm ⟨ν₁ (Q[k]'hk), h₁.1 _ hv⟩))).1 = ν₂ (Q[k]'hk)
    rw [heq, φ₁.symm_apply_apply, inv_mul_cancel_left, hg _ ⟨(haI i).1, (haI i).2.le⟩, hfm]
    exact hbq i

omit [T2Space S] [Nonempty S] in
theorem FaceBoundaryRegistration.of_cyclic_order {A : GM09.Society V β} {D : Set S}
    {ν : V → S} (hinj : InjOn ν A.Ω.bar) {φ : Circle ≃ₜ discBd D}
    (horder : AgreesWithOArcHomeo ν A.Ω (discBd D) φ) :
    FaceBoundaryRegistration A D ν := by
  intro Γ Δ hΔ ψ hψ
  have hsrc : AgreesWithOArcHomeo (faceFramePoint Γ) A.Ω (subBd Δ) ψ :=
    agreesWithOArcHomeo_of_drawingAgreesWithOArcHomeo Γ A.bar_subset
      (fun _ hv => faceFramePoint_eq Γ ⟨_, hv⟩) hψ
  obtain ⟨e, he⟩ := face_boundary_match hsrc horder ((faceFramePoint_injOn Γ).mono A.bar_subset) hinj
  have hbd := subBd_eq_discBd_plane hΔ
  refine ⟨(Homeomorph.setCongr hbd.symm).trans e, fun v hv => ?_⟩
  exact ⟨hbd ▸ hsrc.1 v hv, he v hv⟩

private theorem clean_rural_face {A : GM09.Society V β} (hA : A.IsRuralSociety) :
    ∃ (Γ : GraphDrawing A.G EuclideanPlane) (Δ : Set EuclideanPlane),
      IsClosedDisc Δ ∧ Γ.drawing.U ⊆ Δ ∧ Γ.drawing.U ∩ subBd Δ = faceFramePoint Γ '' A.Ω.bar ∧
        ∃ φ : Circle ≃ₜ subBd Δ, DrawingAgreesWithOArcHomeo Γ A.Ω (subBd Δ) φ := by
  obtain ⟨Ω₀, _, _, Γ, Δ, Δ₀, hΔ, hsub, hU, hbd, hbd₀, ⟨φ, _, hφ⟩, hinner⟩ := hA
  obtain ⟨_, _, Γ', _, _, _, _, _, _, _, _, _, hU', _, _, _, hmeet, _, _, _, hφ', _⟩ :=
    exists_clean_presentation_of_restrict_outer A.bar_subset Subset.rfl
      (fun _ _ _ h => h) Γ Δ Δ₀ hΔ hsub hU hbd hbd₀ φ hφ hinner
  refine ⟨Γ', Δ, hΔ, hU'.trans sdiff_subset, ?_, φ, hφ'⟩
  rw [hmeet]
  have singleton {v : V} (hv : v ∈ V(A.G)) :
      graphDrawingVertexSet Γ' v = {(Γ'.iso.vertexEquiv ⟨v, hv⟩).1} := by
    ext z
    simp [graphDrawingVertexSet, hv, eq_comm]
  ext x
  constructor
  · intro h
    obtain ⟨v, hv, hx⟩ := mem_iUnion₂.mp h
    rw [singleton (A.bar_subset hv), mem_singleton_iff] at hx
    exact ⟨v, hv, (faceFramePoint_eq Γ' ⟨v, A.bar_subset hv⟩).trans hx.symm⟩
  · rintro ⟨v, hv, rfl⟩
    refine mem_iUnion₂.mpr ⟨v, hv, ?_⟩
    rw [singleton (A.bar_subset hv), mem_singleton_iff]
    exact faceFramePoint_eq Γ' ⟨v, A.bar_subset hv⟩

omit [Nonempty S] in
/-- A rural society can be drawn in a specified closed disc at given
boundary points in its cyclic order, meeting the boundary only at those points. -/
theorem place_rural_society {A : GM09.Society V β} (hA : A.IsRuralSociety)
    {D : Set S} (hD : IsClosedDisc D) {ν : V → S} (reg : FaceBoundaryRegistration A D ν) :
    ∃ Γ : GraphDrawing A.G S, Γ.drawing.U ⊆ D ∧
      Γ.drawing.U ∩ discBd D = ν '' A.Ω.bar ∧
      ∀ v : V(A.G), v.1 ∈ A.Ω.bar → (Γ.iso.vertexEquiv v).1 = ν v.1 := by
  obtain ⟨Φ, Δ, hΔ, hU, hClean, ψ, hψ⟩ := clean_rural_face hA
  obtain ⟨e, he⟩ := reg Φ Δ hΔ ψ hψ
  have hbd := subBd_eq_discBd_plane hΔ
  obtain ⟨f, hf, hfc, hfi, hfe⟩ := extend_face_boundary hΔ hD e
  have hpt (v : V) (hv : v ∈ A.Ω.bar) : f (faceFramePoint Φ v) = ν v := by
    obtain ⟨hm, hₓ⟩ := he v hv
    exact (hfe ⟨_, hm⟩).trans hₓ
  have hboundary (z : EuclideanPlane) (hz : z ∈ Δ) :
      f z ∈ discBd D ↔ z ∈ discBd Δ := by
    constructor
    · intro h
      let x : discBd Δ := e.symm ⟨f z, h⟩
      have hfx : f x.1 = f z := (hfe x).trans (congrArg Subtype.val (e.apply_symm_apply _))
      exact hfi (discBd_subset _ x.2) hz hfx ▸ x.2
    · intro hz'
      rw [hfe ⟨z, hz'⟩]
      exact (e ⟨z, hz'⟩).2
  have hcompact := hΔ.isCompact.of_isClosed_subset Φ.drawing.isClosed_U hU
  obtain ⟨Γ, hΓ, _, hΓv, _, _, _⟩ := GM09.GraphDrawing.transportOn Φ hcompact
    (hfc.mono hU) (hfi.mono hU)
  refine ⟨Γ, ?_, ?_, ?_⟩
  · rw [hΓ]
    exact image_subset_iff.mpr (fun _ hz => hf (hU hz))
  · rw [hΓ]
    apply Subset.antisymm
    · rintro _ ⟨⟨z, hz, rfl⟩, hb⟩
      have hzbd := (hboundary z (hU hz)).1 hb
      have hz' : z ∈ faceFramePoint Φ '' A.Ω.bar := by
        rw [← hClean, hbd]
        exact ⟨hz, hzbd⟩
      obtain ⟨v, hv, rfl⟩ := hz'
      exact ⟨v, hv, (hpt v hv).symm⟩
    · rintro _ ⟨v, hv, rfl⟩
      obtain ⟨hm, hν⟩ := he v hv
      exact ⟨⟨faceFramePoint Φ v, faceFramePoint_mem_U Φ (A.bar_subset hv), hpt v hv⟩,
        hν ▸ (e ⟨_, hm⟩).2⟩
  · intro v hv
    rw [hΓv v, ← faceFramePoint_eq Φ v]
    exact hpt v.1 hv

omit [T2Space S] [Nonempty S] in
private theorem glue_face_drawings {H : Graph V β} {pieces : Set (GM09.Society V β)}
    (hseg : GM14.IsGraphSegregation H pieces) {ν : V → S} (hinj : InjOn ν V(H))
    (Γ : ∀ A ∈ pieces, GraphDrawing A.G S)
    (hν : ∀ A (h : A ∈ pieces), ∀ v : V(A.G), ((Γ A h).iso.vertexEquiv v).1 = ν v.1)
    (hmeet : ∀ A (hA : A ∈ pieces) B (hB : B ∈ pieces), A ≠ B →
      (Γ A hA).drawing.U ∩ (Γ B hB).drawing.U ⊆ ν '' (V(A.G) ∩ V(B.G)))
    [T1Space S] :
    Nonempty (GraphDrawing H S) := by
  classical
  let U (A : GM09.Society V β) : Set S := if h : A ∈ pieces then (Γ A h).drawing.U else ∅
  have hU (A : GM09.Society V β) (hA : A ∈ pieces) : U A = (Γ A hA).drawing.U := by
    simp [U, hA]
  let part (T : Set (GM09.Society V β)) := subgraphSUnion H ((fun A : GM09.Society V β => A.G) '' T)
  have hle (T) (hT : T ⊆ pieces) : part T ≤ H := by
    apply subgraphSUnion_le
    rintro _ ⟨A, hA, rfl⟩
    exact hseg.le A (hT hA)
  have hV (T) : V(part T) = ⋃ A ∈ T, V(A.G) := by simp [part, vertexSet_subgraphSUnion]
  have hE (T) (hT : T ⊆ pieces) : E(part T) = ⋃ A ∈ T, E(A.G) := by
    change E(subgraphSUnion H ((fun A : GM09.Society V β => A.G) '' T)) = _
    rw [edgeSet_subgraphSUnion (by rintro _ ⟨A, hA, rfl⟩; exact hseg.le A (hT hA))]
    simp
  have family : ∀ T : Set (GM09.Society V β), T.Finite → T ⊆ pieces →
      ∃ Φ : GraphDrawing (part T) S, Φ.drawing.U = ⋃ A ∈ T, U A ∧
        ∀ v : V(part T), (Φ.iso.vertexEquiv v).1 = ν v.1 := by
    intro T hT
    induction T, hT using Set.Finite.induction_on with
    | empty =>
      intro hsub
      have hVe : V(part ∅) = ∅ := by simpa only [biUnion_empty] using hV ∅
      have hEe : E(part ∅) = ∅ := by simpa only [biUnion_empty] using hE ∅ hsub
      obtain ⟨Φ, hΦ, hΦv⟩ := GraphDrawing.of_edgeless (hVe ▸ finite_empty) hEe
        (ν := ν) (hVe ▸ injOn_empty ν)
      refine ⟨Φ, ?_, hΦv⟩
      rw [hΦ, hVe, image_empty, biUnion_empty]
    | @insert A T hAT _ ih =>
      intro hsub
      have hA := hsub (mem_insert A T)
      have hT := (subset_insert A T).trans hsub
      obtain ⟨Φ, hΦ, hΦv⟩ := ih hT
      have hVeq : V(part T) ∪ V(A.G) = V(part (insert A T)) := by
        rw [hV T, hV (insert A T), biUnion_insert, union_comm]
      have hEeq : E(part T) ∪ E(A.G) = E(part (insert A T)) := by
        rw [hE T hT, hE (insert A T) hsub, biUnion_insert, union_comm]
      have hleft : part T ≤ part (insert A T) :=
        (Compatible.of_le_le (hle T hT) (hle (insert A T) hsub)).le_iff.mpr
          ⟨hVeq ▸ subset_union_left, hEeq ▸ subset_union_left⟩
      have hright : A.G ≤ part (insert A T) :=
        (Compatible.of_le_le (hseg.le A hA) (hle (insert A T) hsub)).le_iff.mpr
          ⟨hVeq ▸ subset_union_right, hEeq ▸ subset_union_right⟩
      have hdisj : Disjoint E(part T) E(A.G) := by
        rw [hE T hT]
        exact disjoint_iUnion₂_left.mpr fun B hB => hseg.edge_disjoint B (hT hB) A hA
          (fun he => hAT (he ▸ hB))
      have hbetween : Φ.drawing.U ∩ (Γ A hA).drawing.U ⊆ ν '' (V(part T) ∩ V(A.G)) := by
        rintro z ⟨hzT, hzA⟩
        rw [hΦ] at hzT
        obtain ⟨B, hB, hzB⟩ := mem_iUnion₂.mp hzT
        rw [hU B (hT hB)] at hzB
        obtain ⟨v, ⟨hvB, hvA⟩, rfl⟩ :=
          hmeet B (hT hB) A hA (fun he => hAT (he ▸ hB)) ⟨hzB, hzA⟩
        refine ⟨v, ⟨?_, hvA⟩, rfl⟩
        rw [hV T]
        exact mem_iUnion₂.mpr ⟨B, hB, hvB⟩
      obtain ⟨Φ', hΦ', hΦ'v⟩ := GraphDrawing.glue hleft hright hVeq hEeq hdisj
        (hinj.mono (hle (insert A T) hsub).vertexSet_mono) Φ (Γ A hA) hΦv (hν A hA) hbetween
      refine ⟨Φ', ?_, hΦ'v⟩
      rw [hΦ', hΦ, biUnion_insert, hU A hA, union_comm]
  obtain ⟨Φ, _, _⟩ := family pieces hseg.finite Subset.rfl
  exact ⟨hseg.union_eq ▸ Φ⟩

/-- Glue a frame drawing and rural patches registered in its face
discs. The graph pieces own disjoint edges. A patch disc may share a
boundary arc with another disc, since the registered patch itself
meets its boundary only at its specified vertices. -/
theorem exists_drawing_of_rural_patches {H : Graph V β} {pieces : Set (GM09.Society V β)}
    (hseg : GM14.IsGraphSegregation H pieces)
    (frame : GM09.Society V β) (frame_mem : frame ∈ pieces) (Γ₀ : GraphDrawing frame.G S)
    (disc : GM09.Society V β → Set S)
    (based : ∀ A ∈ pieces, A ≠ frame → A.Ω.bar ⊆ V(frame.G))
    (rural : ∀ A ∈ pieces, A ≠ frame → A.IsRuralSociety)
    (disc_closed : ∀ A ∈ pieces, A ≠ frame → IsClosedDisc (disc A))
    (order : ∀ A ∈ pieces, A ≠ frame → ∃ φ : Circle ≃ₜ discBd (disc A),
      AgreesWithOArcHomeo (faceFramePoint Γ₀) A.Ω (discBd (disc A)) φ)
    (frame_meet : ∀ A ∈ pieces, A ≠ frame → Γ₀.drawing.U ∩ disc A ⊆ discBd (disc A))
    (discs_meet : ∀ A ∈ pieces, ∀ B ∈ pieces, A ≠ frame → B ≠ frame → A ≠ B →
      disc A ∩ disc B ⊆ discBd (disc A) ∩ discBd (disc B)) :
    Nonempty (GraphDrawing H S) := by
  classical
  let ν₀ := faceFramePoint Γ₀
  have hp (A : GM09.Society V β) (hA : A ∈ pieces) (hne : A ≠ frame) :
      ∃ Γ : GraphDrawing A.G S, Γ.drawing.U ⊆ disc A ∧
        Γ.drawing.U ∩ discBd (disc A) = ν₀ '' A.Ω.bar ∧
        ∀ v : V(A.G), v.1 ∈ A.Ω.bar → (Γ.iso.vertexEquiv v).1 = ν₀ v.1 := by
    obtain ⟨φ, hφ⟩ := order A hA hne
    exact place_rural_society (rural A hA hne) (disc_closed A hA hne)
      (FaceBoundaryRegistration.of_cyclic_order ((faceFramePoint_injOn Γ₀).mono (based A hA hne)) hφ)
  let Γ (A : GM09.Society V β) (hA : A ∈ pieces) : GraphDrawing A.G S :=
    if h : A = frame then h.symm ▸ Γ₀ else (hp A hA h).choose
  have hframe : Γ frame frame_mem = Γ₀ := by simp [Γ]
  have hpatch (A : GM09.Society V β) (hA : A ∈ pieces) (hne : A ≠ frame) :
      (Γ A hA).drawing.U ⊆ disc A ∧ (Γ A hA).drawing.U ∩ discBd (disc A) = ν₀ '' A.Ω.bar ∧
        ∀ v : V(A.G), v.1 ∈ A.Ω.bar → ((Γ A hA).iso.vertexEquiv v).1 = ν₀ v.1 := by
    have h : Γ A hA = (hp A hA hne).choose := by simp [Γ, hne]
    rw [h]
    exact (hp A hA hne).choose_spec
  have hposition (A : GM09.Society V β) (hA : A ∈ pieces) {v : V} (hv : v ∈ V(A.G))
      (hb : v ∈ A.Ω.bar) : faceFramePoint (Γ A hA) v = ν₀ v := by
    by_cases he : A = frame
    · subst A
      rw [hframe]
    · exact (faceFramePoint_eq (Γ A hA) ⟨v, hv⟩).trans ((hpatch A hA he).2.2 ⟨v, hv⟩ hb)
  have hmeet₀ (A : GM09.Society V β) (hA : A ∈ pieces) (hne : A ≠ frame) :
      Γ₀.drawing.U ∩ (Γ A hA).drawing.U ⊆ ν₀ '' (V(frame.G) ∩ V(A.G)) := by
    rintro z ⟨hz₀, hzA⟩
    have h := hpatch A hA hne
    have hzbd := frame_meet A hA hne ⟨hz₀, h.1 hzA⟩
    obtain ⟨v, hv, rfl⟩ : z ∈ ν₀ '' A.Ω.bar := h.2.1 ▸ ⟨hzA, hzbd⟩
    exact ⟨v, ⟨based A hA hne hv, A.bar_subset hv⟩, rfl⟩
  have hmeet (A : GM09.Society V β) (hA : A ∈ pieces)
      (B : GM09.Society V β) (hB : B ∈ pieces) (hne : A ≠ B) :
      (Γ A hA).drawing.U ∩ (Γ B hB).drawing.U ⊆ ν₀ '' (V(A.G) ∩ V(B.G)) := by
    by_cases heA : A = frame
    · subst A
      rw [hframe]
      exact hmeet₀ B hB hne.symm
    · by_cases heB : B = frame
      · subst B
        rw [hframe, inter_comm (V(A.G)) (V(frame.G)), inter_comm _ Γ₀.drawing.U]
        exact hmeet₀ A hA hne
      · rintro z ⟨hzA, hzB⟩
        have h₁ := hpatch A hA heA
        have h₂ := hpatch B hB heB
        have hz := discs_meet A hA B hB heA heB hne ⟨h₁.1 hzA, h₂.1 hzB⟩
        obtain ⟨v, hv, hvz⟩ : z ∈ ν₀ '' A.Ω.bar := h₁.2.1 ▸ ⟨hzA, hz.1⟩
        obtain ⟨w, hw, hwz⟩ : z ∈ ν₀ '' B.Ω.bar := h₂.2.1 ▸ ⟨hzB, hz.2⟩
        have hvw := faceFramePoint_injOn Γ₀ (based A hA heA hv) (based B hB heB hw) (hvz.trans hwz.symm)
        exact ⟨v, ⟨A.bar_subset hv, B.bar_subset (hvw.symm ▸ hw)⟩, hvz⟩
  have cover {v : V} (hv : v ∈ V(H)) : ∃ A ∈ pieces, v ∈ V(A.G) := by
    rw [← hseg.union_eq, vertexSet_subgraphSUnion] at hv
    obtain ⟨A, ⟨B, hB, rfl⟩, hv⟩ := mem_iUnion₂.mp hv
    exact ⟨B, hB, hv⟩
  let ν (v : V) : S :=
    if hv : v ∈ V(H) then faceFramePoint (Γ (cover hv).choose (cover hv).choose_spec.1) v else ν₀ v
  have hν (A : GM09.Society V β) (hA : A ∈ pieces) {v : V} (hv : v ∈ V(A.G)) :
      faceFramePoint (Γ A hA) v = ν v := by
    have hvH := (hseg.le A hA).vertexSet_mono hv
    dsimp only [ν]
    rw [dite_eq_left hvH]
    let B := (cover hvH).choose
    have hB : B ∈ pieces := (cover hvH).choose_spec.1
    have hvB : v ∈ V(B.G) := (cover hvH).choose_spec.2
    by_cases hne : A = B
    · subst A
      rfl
    · have hx := hseg.vertex_inter_subset A hA B hB hne ⟨hv, hvB⟩
      exact (hposition A hA hv hx.1).trans ((hposition B hB hvB hx.2).symm)
  have hνinj : InjOn ν V(H) := by
    intro u hu v hv he
    obtain ⟨A, hA, huA⟩ := cover hu
    obtain ⟨B, hB, hvB⟩ := cover hv
    rw [← hν A hA huA, ← hν B hB hvB] at he
    by_cases heAB : A = B
    · subst B
      exact faceFramePoint_injOn (Γ A hA) huA hvB he
    · have h := hmeet A hA B hB heAB
      obtain ⟨w, ⟨hwA, hwB⟩, hw⟩ :=
        h ⟨faceFramePoint_mem_U (Γ A hA) huA, he.symm ▸ faceFramePoint_mem_U (Γ B hB) hvB⟩
      have hbar := hseg.vertex_inter_subset A hA B hB heAB ⟨hwA, hwB⟩
      have hw₁ := faceFramePoint_injOn (Γ A hA) hwA huA ((hposition A hA hwA hbar.1).trans hw)
      have hw₂ := faceFramePoint_injOn (Γ B hB) hwB hvB ((hposition B hB hwB hbar.2).trans (hw.trans he))
      exact hw₁.symm.trans hw₂
  have hmeet' (A : GM09.Society V β) (hA : A ∈ pieces)
      (B : GM09.Society V β) (hB : B ∈ pieces) (hne : A ≠ B) :
      (Γ A hA).drawing.U ∩ (Γ B hB).drawing.U ⊆ ν '' (V(A.G) ∩ V(B.G)) := by
    intro z hz
    obtain ⟨v, hv, rfl⟩ := hmeet A hA B hB hne hz
    have hbar := hseg.vertex_inter_subset A hA B hB hne hv
    exact ⟨v, hv, (hν A hA hv.1).symm.trans (hposition A hA hv.1 hbar.1)⟩
  exact glue_face_drawings hseg hνinj Γ
    (fun A hA v => (faceFramePoint_eq (Γ A hA) v).symm.trans (hν A hA v.2)) hmeet'

private theorem plane_drawing_isPlanar {K : SimpleGraph V} (Γ : GraphDrawing (Graph.ofSimpleGraph K) ℂ) :
    Paper2.IsPlanar K := by
  classical
  let H := Graph.ofSimpleGraph K
  let p : V → ℂ := faceFramePoint Γ
  let L (u v : V) := closure (graphDrawingEdgeSet Γ s(u, v))
  let edge (u v : V) (h : K.Adj u v) : Γ.drawing.E :=
    Γ.iso.edgeEquiv ⟨s(u, v), K.mem_edgeSet.mpr h⟩
  have hdraw {u v : V} (h : K.Adj u v) : L u v = closure (edge u v h).1 := by
    change closure (graphDrawingEdgeSet Γ s(u, v)) = _
    congr 1
    ext z
    rw [graphDrawingEdgeSet, mem_iUnion]
    exact ⟨fun ⟨_, hz⟩ => hz, fun hz => ⟨K.mem_edgeSet.mpr h, hz⟩⟩
  have hvertex (v : V) : p v ∈ Γ.drawing.V := by
    change faceFramePoint Γ v ∈ Γ.drawing.V
    rw [faceFramePoint_eq Γ ⟨v, mem_univ v⟩]
    exact (Γ.iso.vertexEquiv ⟨v, mem_univ v⟩).2
  have hend {u v : V} (h : K.Adj u v) : L u v ∩ Γ.drawing.V = {p u, p v} := by
    have hlink : H.IsLink s(u, v) u v := ⟨rfl, K.mem_edgeSet.mpr h⟩
    have hraw := (Γ.iso.isLink_iff ⟨s(u, v), hlink.edge_mem⟩ ⟨u, mem_univ u⟩ ⟨v, mem_univ v⟩).mp hlink
    rw [hdraw h, show p u = _ from faceFramePoint_eq Γ ⟨u, mem_univ u⟩,
      show p v = _ from faceFramePoint_eq Γ ⟨v, mem_univ v⟩]
    exact hraw.2.2.2
  have hinj := faceFramePoint_injOn Γ
  have hfinite : (univ : Set V).Finite := by
    let : Finite ↥Γ.drawing.V := Γ.drawing.finite_V.to_subtype
    exact Set.finite_coe_iff.mp (Finite.of_equiv ↥Γ.drawing.V Γ.iso.vertexEquiv.symm)
  have havoid {u v x : V} (h : K.Adj u v) (hx : p x ∈ L u v) : x = u ∨ x = v := by
    have he : p x ∈ ({p u, p v} : Set ℂ) := hend h ▸ ⟨hx, hvertex x⟩
    rcases he with he | he
    · exact Or.inl (hinj (mem_univ _) (mem_univ _) he)
    · exact Or.inr (hinj (mem_univ _) (mem_univ _) he)
  change Nonempty (HP25.PlaneEmbedding K univ)
  refine ⟨{
    pt := p
    line := L
    finite := hfinite
    injOn := hinj
    line_comm := fun u v => by
      change closure (graphDrawingEdgeSet Γ s(u, v)) = closure (graphDrawingEdgeSet Γ s(v, u))
      rw [Sym2.eq_swap]
    isLine := ?_
    inter := ?_
    avoid := fun _ _ _ _ h _ _ hx => havoid h hx
  }⟩
  · intro u _ v _ h
    have hne : p u ≠ p v := fun he => h.ne (hinj (mem_univ u) (mem_univ v) he)
    have ha := hend h
    rw [hdraw h] at ha ⊢
    rcases Γ.drawing.edge_cond _ (edge u v h).2 with ⟨x, y, _, hc, hl⟩ | ⟨x, hc, _⟩
    · rcases pair_eq_pair_iff.mp (hc.symm.trans ha) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hl
      · obtain ⟨f, h0, h1⟩ := hl
        exact ⟨unitInterval.symmHomeomorph.trans f, by simpa using h1, by simpa using h0⟩
    · have h₁ : p u = x := mem_singleton_iff.mp ((ha.symm.trans hc) ▸ mem_insert _ _)
      have h₂ : p v = x := mem_singleton_iff.mp ((ha.symm.trans hc) ▸ mem_insert_of_mem _ rfl)
      exact (hne (h₁.trans h₂.symm)).elim
  · intro u _ v _ a _ b _ h₁ h₂ hne z hz
    have hzV : z ∈ Γ.drawing.V := by
      by_contra hzV
      have hz₁ : z ∈ (edge u v h₁).1 := by
        rw [← Γ.drawing.closure_diff_V (edge u v h₁).2, ← hdraw h₁]
        exact ⟨hz.1, hzV⟩
      have hz₂ : z ∈ (edge a b h₂).1 := by
        rw [← Γ.drawing.closure_diff_V (edge a b h₂).2, ← hdraw h₂]
        exact ⟨hz.2, hzV⟩
      have h := Γ.drawing.edge_eq_of_mem (edge u v h₁).2 (edge a b h₂).2 hz₁ hz₂
      exact hne (congrArg Subtype.val (Γ.iso.edgeEquiv.injective (Subtype.ext h)))
    obtain ⟨w, hw⟩ := Γ.iso.vertexEquiv.surjective ⟨z, hzV⟩
    have hp : p w.1 = z := (faceFramePoint_eq Γ w).trans (congrArg Subtype.val hw)
    exact ⟨w.1, ⟨havoid h₁ (hp ▸ hz.1), havoid h₂ (hp ▸ hz.2)⟩, hp⟩

omit [T2Space S] [Nonempty S] in
/-- A sphere drawing gives the plane embedding used by Paper 2. -/
theorem planar_of_sphere_drawing {K : SimpleGraph V} (hS : IsClosedSurface S) (hSphere : IsSphere S)
    (Γ : GraphDrawing (Graph.ofSimpleGraph K) S) : Paper2.IsPlanar K := by
  classical
  let : T2Space S := hS.2.1
  obtain ⟨E⟩ := hSphere
  let : Nonempty S := ⟨E.symm OnePoint.infty⟩
  obtain ⟨y, _, hy⟩ := GM11.exists_notMem_U (Γ := Γ.drawing) hS isOpen_univ univ_nonempty
  obtain ⟨r, hr⟩ := exists_homeomorph_onePoint (E y)
  let e := E.trans r
  have hey : e y = OnePoint.infty := hr
  let j (z : ℂ) := e.symm ((complexPlane z : EuclideanPlane) : OnePoint EuclideanPlane)
  have hj : IsEmbedding j := e.symm.isEmbedding.comp
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp complexPlane.toHomeomorph.isEmbedding)
  have hU : Γ.drawing.U ⊆ range j := by
    intro x hx
    have hne : e x ≠ OnePoint.infty := fun h => hy (e.injective (h.trans hey.symm) ▸ hx)
    rcases he : e x with _ | q
    · exact (hne he).elim
    · refine ⟨complexPlane.symm q, ?_⟩
      change e.symm ((complexPlane (complexPlane.symm q) : EuclideanPlane) : OnePoint EuclideanPlane) = x
      rw [complexPlane.apply_symm_apply]
      exact (congrArg e.symm he.symm).trans (e.symm_apply_apply x)
  let k : ℂ ≃ₜ range j := hj.toHomeomorph
  let f (x : S) := if hx : x ∈ range j then k.symm ⟨x, hx⟩ else 0
  have hf : ContinuousOn f Γ.drawing.U := by
    rw [continuousOn_iff_continuous_domRestrict]
    have heq : Γ.drawing.U.domRestrict f = fun x => k.symm ⟨x.1, hU x.2⟩ := by
      funext x
      rw [Set.domRestrict_apply]
      dsimp only [f]
      rw [dite_eq_left (hU x.2)]
    rw [heq]
    exact k.symm.continuous.comp (continuous_subtype_val.subtype_mk _)
  have hfi : InjOn f Γ.drawing.U := by
    intro x hx y hy' he
    simp only [f, dite_eq_left (hU hx), dite_eq_left (hU hy')] at he
    exact congrArg Subtype.val (k.symm.injective he)
  let : CompactSpace S := E.symm.compactSpace
  have hcompact := Γ.drawing.isClosed_U.isCompact
  obtain ⟨Γ', _⟩ := GM09.GraphDrawing.transportOn Γ hcompact hf hfi
  exact plane_drawing_isPlanar Γ'

end Paper2.ExtNT2016
