module

public import Paper2.ExtBridges.PanelDrawings
import Paper2.ExtBridges.DiscSocieties
import GraphMinor.GM07.CuffOrder
import GraphMinor.GM09.ArcSides
import GraphMinor.HP25.Embedding

public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.Surface GraphMinor.HP25 Set Metric SimpleGraph

/-- The clockwise parametrisation used in `ClockwiseCircleOrder`. -/
@[expose] noncomputable def clockwisePoint (t : ℝ) : ℂ := Complex.exp (-(t : ℂ) * Complex.I)

/-- The clockwise closed arc swept between two lifted angles. -/
@[expose] def clockwiseArc (a b : ℝ) : Set ℂ := clockwisePoint '' Icc a b

private theorem clockwisePoint_injOn {D : Set ℝ}
    (h : ∀ x ∈ D, ∀ y ∈ D, x - y < 2 * Real.pi) : InjOn clockwisePoint D := by
  have hneg : InjOn Circle.exp (Neg.neg '' D) := by
    apply Circle.exp_injOn_of_forall_sub_mem_Ioo
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact ⟨by linarith [h x hx y hy], by linarith [h y hy x hx]⟩
  intro x hx y hy he
  apply neg_injective
  exact hneg ⟨x, hx, rfl⟩ ⟨y, hy, rfl⟩
    (Subtype.ext (by simpa only [Circle.coe_exp, Complex.ofReal_neg, clockwisePoint] using he))

private theorem clockwisePoint_mem_sphere (t : ℝ) : clockwisePoint t ∈ sphere (0 : ℂ) 1 := by
  rw [mem_sphere_zero_iff_norm, clockwisePoint, Complex.norm_exp]
  simp

variable {V : Type} {G : SimpleGraph V} {m : ℕ}

/-- In a unit-disc drawing with exact boundary contacts, every edge between
consecutive marked vertices can be drawn on its prescribed clockwise arc.
Other edges meet the circle only at boundary endpoints. -/
theorem place_consecutive_edges (S : DiscSociety G m) (E : PlaneEmbedding G univ)
    (hU : E.U ⊆ closedBall (0 : ℂ) 1)
    (hcontact : E.U ∩ sphere (0 : ℂ) 1 = E.pt '' range S.boundary)
    (θ : Fin m → ℝ) (hmono : StrictMono θ) (hturn : ∀ i j, θ i < θ j + 2 * Real.pi)
    (hpt : ∀ i, E.pt (S.boundary i) = clockwisePoint (θ i)) :
    ∃ F : PlaneEmbedding G univ,
      F.pt = E.pt ∧ F.U ⊆ closedBall (0 : ℂ) 1 ∧
      (∀ i j : Fin m, i.val + 1 = j.val →
        F.line (S.boundary i) (S.boundary j) = clockwiseArc (θ i) (θ j)) ∧
      ∀ u v, G.Adj u v →
        (¬ ∃ i j : Fin m, i.val + 1 = j.val ∧ s(u, v) = s(S.boundary i, S.boundary j)) →
        F.line u v ∩ sphere (0 : ℂ) 1 ⊆ {F.pt u, F.pt v} := by
  classical
  let D : Set ℝ := ⋃ i : Fin m, ⋃ j : Fin m, Icc (θ i) (θ j)
  have inD (i : Fin m) : θ i ∈ D := mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨i, le_rfl, le_rfl⟩⟩
  have hD : InjOn clockwisePoint D := by
    apply clockwisePoint_injOn
    intro x hx y hy
    obtain ⟨_, j, _, hx⟩ := mem_iUnion₂.mp hx
    obtain ⟨i, _, hy, _⟩ := mem_iUnion₂.mp hy
    linarith [hturn j i]
  have between {i j l : Fin m} (hn : i.val + 1 = j.val) (ht : θ l ∈ Icc (θ i) (θ j)) :
      l = i ∨ l = j := by
    have h₁ := (hmono.le_iff_le).mp ht.1
    have h₂ := (hmono.le_iff_le).mp ht.2
    change i.val ≤ l.val at h₁
    change l.val ≤ j.val at h₂
    by_cases hh : l.val = i.val
    · exact Or.inl (Fin.ext hh)
    · exact Or.inr (Fin.ext (by omega))
  have onSphere (i j : Fin m) : clockwiseArc (θ i) (θ j) ⊆ sphere (0 : ℂ) 1 := by
    rintro _ ⟨t, _, rfl⟩
    exact clockwisePoint_mem_sphere t
  have boundary_hit {i j : Fin m} (hn : i.val + 1 = j.val) {z : ℂ}
      (hz : z ∈ clockwiseArc (θ i) (θ j)) (h : z ∈ E.U) :
      z = E.pt (S.boundary i) ∨ z = E.pt (S.boundary j) := by
    obtain ⟨_, ⟨l, rfl⟩, he⟩ := hcontact ▸ (show z ∈ E.U ∩ sphere (0 : ℂ) 1 from ⟨h, onSphere i j hz⟩)
    rw [hpt l] at he
    obtain ⟨t, ht, rfl⟩ := hz
    have ht' := hD (inD l) (mem_iUnion₂.mpr ⟨i, j, ht⟩) he
    rw [← ht'] at ht
    rcases between hn ht with rfl | rfl
    · exact Or.inl (he.symm.trans (hpt _).symm)
    · exact Or.inr (he.symm.trans (hpt _).symm)
  let arcExists (e : Sym2 V) : Prop :=
    ∃ i j : Fin m, i.val + 1 = j.val ∧ e = s(S.boundary i, S.boundary j)
  let L (u v : V) : Set ℂ := if h : arcExists s(u, v) then
    clockwiseArc (θ h.choose) (θ h.choose_spec.choose) else E.line u v
  have arcLine {i j : Fin m} (hn : i.val + 1 = j.val) :
      IsLineWithEnds (clockwiseArc (θ i) (θ j)) (E.pt (S.boundary i)) (E.pt (S.boundary j)) := by
    rw [hpt, hpt]
    have hlt : i < j := by change i.val < j.val; omega
    exact GM09.IsLineWithEnds.image_of_injOn (GM07.isLine_Icc (hmono hlt))
      (show Continuous clockwisePoint by unfold clockwisePoint; fun_prop).continuousOn
      (hD.mono (fun _ ht => mem_iUnion₂.mpr ⟨i, j, ht⟩))
  have arc_unique {i j a b : Fin m} (hij : i.val + 1 = j.val) (hab : a.val + 1 = b.val)
      (he : s(S.boundary i, S.boundary j) = s(S.boundary a, S.boundary b)) : i = a ∧ j = b := by
    rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨S.boundary.injective h₁, S.boundary.injective h₂⟩
    · have h₁ := congrArg Fin.val (S.boundary.injective h₁)
      have h₂ := congrArg Fin.val (S.boundary.injective h₂)
      omega
  have line_arc {u v : V} {i j : Fin m} (hn : i.val + 1 = j.val)
      (he : s(u, v) = s(S.boundary i, S.boundary j)) :
      L u v = clockwiseArc (θ i) (θ j) := by
    have h : arcExists s(u, v) := ⟨i, j, hn, he⟩
    simp only [L, dite_eq_left h]
    obtain ⟨hi, hj⟩ := arc_unique h.choose_spec.choose_spec.1 hn
      (h.choose_spec.choose_spec.2.symm.trans he)
    exact congrArg₂ clockwiseArc (congrArg θ hi) (congrArg θ hj)
  have line_cases (u v : V) :
      L u v = E.line u v ∨ ∃ i j : Fin m, i.val + 1 = j.val ∧
        s(u, v) = s(S.boundary i, S.boundary j) ∧ L u v = clockwiseArc (θ i) (θ j) := by
    by_cases h : arcExists s(u, v)
    · obtain ⟨i, j, hn, he⟩ := h
      exact Or.inr ⟨i, j, hn, he, line_arc hn he⟩
    · exact Or.inl (by simp only [L, dite_eq_right h])
  have common_endpoint {u v : V} {i j : Fin m} (h : s(u, v) = s(S.boundary i, S.boundary j)) :
      ({u, v} : Set V) = {S.boundary i, S.boundary j} := by
    rcases Sym2.eq_iff.mp h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact pair_comm _ _
  have old_endpoint {u v w : V} (e : G.Adj u v) (h : E.pt w ∈ E.line u v) :
      w ∈ ({u, v} : Set V) :=
    E.avoid u trivial v trivial e w trivial h
  have arc_endpoint {i j : Fin m} (hn : i.val + 1 = j.val) {w : V}
      (hw : E.pt w ∈ clockwiseArc (θ i) (θ j)) :
      w ∈ ({S.boundary i, S.boundary j} : Set V) := by
    rcases boundary_hit hn hw (E.pt_mem_U (mem_univ _)) with he | he
    · exact Or.inl (E.injOn trivial trivial he)
    · exact Or.inr (E.injOn trivial trivial he)
  have arcMeet {i j a b : Fin m} (hij : i.val + 1 = j.val) (hab : a.val + 1 = b.val)
      (hne : i ≠ a) {z : ℂ} (hi : z ∈ clockwiseArc (θ i) (θ j))
      (ha : z ∈ clockwiseArc (θ a) (θ b)) : z ∈ E.U := by
    obtain ⟨t, ht, rfl⟩ := hi
    obtain ⟨q, hq, he⟩ := ha
    have heq := hD (mem_iUnion₂.mpr ⟨a, b, hq⟩) (mem_iUnion₂.mpr ⟨i, j, ht⟩) he
    subst q
    rcases lt_or_gt_of_ne hne with h | h
    · have hj : j ≤ a := by change j.val ≤ a.val; change i.val < a.val at h; omega
      have htj : t = θ j := le_antisymm ht.2 ((hmono.monotone hj).trans hq.1)
      rw [htj, ← hpt]
      exact E.pt_mem_U trivial
    · have hb : b ≤ i := by change b.val ≤ i.val; change a.val < i.val at h; omega
      have htb : t = θ b := le_antisymm hq.2 ((hmono.monotone hb).trans ht.1)
      rw [htb, ← hpt]
      exact E.pt_mem_U trivial
  let F : PlaneEmbedding G univ := {
    pt := E.pt
    line := L
    finite := E.finite
    injOn := E.injOn
    line_comm := by
      intro u v
      by_cases h : arcExists s(u, v)
      · obtain ⟨i, j, hn, he⟩ := h
        rw [line_arc hn he, line_arc hn (Sym2.eq_swap.trans he)]
      · have h' : ¬ arcExists s(v, u) := by rwa [Sym2.eq_swap (a := v) (b := u)]
        simp only [L, dite_eq_right h, dite_eq_right h', E.line_comm u v]
    isLine := by
      intro u _ v _ e
      rcases line_cases u v with h | ⟨i, j, hn, he, h⟩
      · rw [h]
        exact E.isLine u trivial v trivial e
      · rw [h]
        rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact arcLine hn
        · exact (arcLine hn).symm
    inter := by
      rintro u _ v _ a _ b _ e e' hne z ⟨hu, hv⟩
      rcases line_cases u v with h₁ | ⟨i, j, hn, he, h₁⟩ <;>
        rcases line_cases a b with h₂ | ⟨a', b', hn', he', h₂⟩
      · exact E.inter u trivial v trivial a trivial b trivial e e' hne ⟨h₁ ▸ hu, h₂ ▸ hv⟩
      · have hum := h₂ ▸ hv
        rcases boundary_hit hn' hum (E.line_subset_U trivial trivial e (h₁ ▸ hu)) with hz | hz
        · refine ⟨S.boundary a', ⟨old_endpoint e (hz ▸ (h₁ ▸ hu)), ?_⟩, hz.symm⟩
          rw [common_endpoint he']
          exact Or.inl rfl
        · refine ⟨S.boundary b', ⟨old_endpoint e (hz ▸ (h₁ ▸ hu)), ?_⟩, hz.symm⟩
          rw [common_endpoint he']
          exact Or.inr rfl
      · have hum := h₁ ▸ hu
        rcases boundary_hit hn hum (E.line_subset_U trivial trivial e' (h₂ ▸ hv)) with hz | hz
        · refine ⟨S.boundary i, ⟨?_, old_endpoint e' (hz ▸ (h₂ ▸ hv))⟩, hz.symm⟩
          rw [common_endpoint he]
          exact Or.inl rfl
        · refine ⟨S.boundary j, ⟨?_, old_endpoint e' (hz ▸ (h₂ ▸ hv))⟩, hz.symm⟩
          rw [common_endpoint he]
          exact Or.inr rfl
      · have hia : i ≠ a' := by
          intro h
          have hjb : j = b' := Fin.ext (by rw [← h] at hn'; omega)
          exact hne (he.trans (by rw [h, hjb, ← he']))
        have hu' := h₁ ▸ hu
        have hv' := h₂ ▸ hv
        rcases boundary_hit hn hu' (arcMeet hn hn' hia hu' hv') with hz | hz
        · refine ⟨S.boundary i, ⟨?_, ?_⟩, hz.symm⟩
          · rw [common_endpoint he]
            exact Or.inl rfl
          · rw [common_endpoint he']
            exact arc_endpoint hn' (hz ▸ hv')
        · refine ⟨S.boundary j, ⟨?_, ?_⟩, hz.symm⟩
          · rw [common_endpoint he]
            exact Or.inr rfl
          · rw [common_endpoint he']
            exact arc_endpoint hn' (hz ▸ hv')
    avoid := by
      intro u _ v _ e w _ h
      rcases line_cases u v with he | ⟨i, j, hn, he, hL⟩
      · exact old_endpoint e (he ▸ h)
      · change w ∈ ({u, v} : Set V)
        rw [common_endpoint he]
        exact arc_endpoint hn (hL ▸ h)
  }
  refine ⟨F, rfl, ?_, fun i j h => line_arc h rfl, ?_⟩
  · rintro z (⟨v, _, rfl⟩ | hz)
    · exact hU (E.pt_mem_U (mem_univ _))
    · simp only [mem_iUnion] at hz
      obtain ⟨u, _, v, _, e, hz⟩ := hz
      change z ∈ L u v at hz
      rcases line_cases u v with he | ⟨i, j, _, _, hL⟩
      · exact hU (E.line_subset_U trivial trivial e (he ▸ hz))
      · exact sphere_subset_closedBall (onSphere i j (hL ▸ hz))
  · rintro u v e he z ⟨hz, hzs⟩
    change z ∈ L u v at hz
    have h : L u v = E.line u v := by
      have hn : ¬ arcExists s(u, v) := he
      simp only [L, dite_eq_right hn]
    obtain ⟨w, _, hw⟩ := hcontact ▸
      (show z ∈ E.U ∩ sphere (0 : ℂ) 1 from ⟨E.line_subset_U trivial trivial e (h ▸ hz), hzs⟩)
    subst z
    rcases old_endpoint e (h ▸ hz) with he | he
    · exact Or.inl (congrArg E.pt he)
    · exact Or.inr (congrArg E.pt he)

/-- Draw a cross-free, relatively four-connected society with prescribed
boundary positions and arcs for consecutive edges. -/
theorem rural_embedding_prescribed_arcs [Finite V] (S : DiscSociety G m)
    (hm : 0 < m) (hS : S.FourConnected) (hcross : ¬ S.HasCross)
    (θ : Fin m → ℝ) (hmono : StrictMono θ) (hturn : ∀ i j, θ i < θ j + 2 * Real.pi) :
    ∃ E : PlaneEmbedding G univ,
      (∀ i, E.pt (S.boundary i) = clockwisePoint (θ i)) ∧
      E.U ⊆ closedBall (0 : ℂ) 1 ∧
      (∀ u, E.pt u ∈ sphere (0 : ℂ) 1 ↔ u ∈ range S.boundary) ∧
      (∀ i j : Fin m, i.val + 1 = j.val →
        E.line (S.boundary i) (S.boundary j) = clockwiseArc (θ i) (θ j)) ∧
      ∀ u v, G.Adj u v →
        (¬ ∃ i j : Fin m, i.val + 1 = j.val ∧ s(u, v) = s(S.boundary i, S.boundary j)) →
        E.line u v ∩ sphere (0 : ℂ) 1 ⊆ {E.pt u, E.pt v} := by
  obtain ⟨E₀, hE₀, hpt₀⟩ := rural_embedding_prescribed_angles S hm hS hcross θ hmono hturn
  obtain ⟨E, hE, hp, hc⟩ := shrink_to_marked_contacts S E₀
    (fun _ h => mem_closedBall_zero_iff.mpr (hE₀ h)) θ hpt₀
  obtain ⟨F, hFpt, hF, harcs, hFedges⟩ := place_consecutive_edges S E hE hc θ hmono hturn hp
  refine ⟨F, fun i => hFpt ▸ hp i, hF, ?_, harcs, hFedges⟩
  intro u
  rw [hFpt]
  constructor
  · intro hu
    obtain ⟨w, hw, he⟩ := hc ▸
      (show E.pt u ∈ E.U ∩ sphere (0 : ℂ) 1 from ⟨E.pt_mem_U trivial, hu⟩)
    exact (E.injOn trivial trivial he) ▸ hw
  · rintro ⟨i, rfl⟩
    rw [hp i]
    exact clockwisePoint_mem_sphere (θ i)

end Paper2.ExtBridges
