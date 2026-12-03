module

public import Paper2.CylinderRegistration
public import Paper2.CyclicSectionModels
public import Paper2.GroupedIntervalDrawing

/-! Register the seam-owned drawings and glue the cyclic portion. -/

@[expose] public section

namespace Paper2

open Set SimpleGraph GraphMinor AnnulusCleanup CylinderAngle Topology

variable {V : Type} {G : SimpleGraph V} {X : Set V} {S : Set V} {m t : ℕ}

/-- Keep the same vertex points and the edges belonging to a specified
spanning subgraph. -/
def restrictDrawing {H : SimpleGraph V} (hHG : H ≤ G) (E : HP25.PlaneEmbedding G X) :
    HP25.PlaneEmbedding H X where
  pt := E.pt
  line := E.line
  finite := E.finite
  injOn := E.injOn
  line_comm := E.line_comm
  isLine u hu v hv he := E.isLine u hu v hv (hHG he)
  inter u hu v hv x hx y hy h₁ h₂ hn := E.inter u hu v hv x hx y hy (hHG h₁) (hHG h₂) hn
  avoid u hu v hv he := E.avoid u hu v hv (hHG he)

theorem restrictDrawing_U {H : SimpleGraph V} (hHG : H ≤ G) (E : HP25.PlaneEmbedding G X) :
    (restrictDrawing hHG E).U ⊆ E.U := by
  rintro z (h | h)
  · exact Or.inl h
  · obtain ⟨u, hu⟩ := mem_iUnion.mp h
    obtain ⟨hu', hu⟩ := mem_iUnion.mp hu
    obtain ⟨v, hv⟩ := mem_iUnion.mp hu
    obtain ⟨hv', hv⟩ := mem_iUnion.mp hv
    obtain ⟨he, hz⟩ := mem_iUnion.mp hv
    exact Or.inr (mem_iUnion.mpr ⟨u, mem_iUnion.mpr ⟨hu', mem_iUnion.mpr ⟨v,
      mem_iUnion.mpr ⟨hv', mem_iUnion.mpr ⟨hHG he, hz⟩⟩⟩⟩⟩)

/-- Standard placement for an ordered portal on a circle of radius `r`. -/
noncomputable def portalPoint (t : ℕ) (r : ℝ) (i : Fin t) : ℂ :=
  polar r (turn * i.val / t)

theorem portalPoint_clockwise (ht : 0 < t) (r : ℝ) :
    ClockwiseCircleOrder r (portalPoint t r) := by
  have hpos : 0 < (t : ℝ) := by exact_mod_cast ht
  refine ⟨fun i => turn * i.val / t, ?_, ?_, fun _ => rfl⟩
  · intro i j h
    have hlt : (i.val : ℝ) < j.val := by exact_mod_cast h
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hlt turn_pos) hpos
  · intro i j
    have hlt : (i.val : ℝ) < t := by exact_mod_cast i.isLt
    have hi : turn * i.val / t < turn := (div_lt_iff₀ hpos).mpr (mul_lt_mul_of_pos_left hlt turn_pos)
    have hj : 0 ≤ turn * j.val / t := div_nonneg (mul_nonneg turn_pos.le (Nat.cast_nonneg _)) hpos.le
    change turn * i.val / t < turn * j.val / t + turn
    simpa only [turn] using hi.trans_le (le_add_of_nonneg_left hj)

/-- Reparameterise the two ordered cuffs to common portal points while
moving the section radially by a prescribed distance. -/
theorem register_annulus (ht : 0 < t) {c : ℝ} (hc : 0 ≤ c) (E : HP25.PlaneEmbedding G X)
    (l r : Fin t → V) (hE : E.U ⊆ band)
    (hl : ClockwiseCircleOrder 1 (E.pt ∘ l)) (hr : ClockwiseCircleOrder 2 (E.pt ∘ r))
    (hlv : ∀ i, l i ∈ X) (hrv : ∀ i, r i ∈ X)
    (hlonly : ∀ z ∈ E.U, ‖z‖ = 1 → z ∈ range (E.pt ∘ l))
    (hronly : ∀ z ∈ E.U, ‖z‖ = 2 → z ∈ range (E.pt ∘ r)) :
    ∃ F : HP25.PlaneEmbedding G X,
      (F.U ⊆ {z | 1 + c ≤ ‖z‖ ∧ ‖z‖ ≤ 2 + c}) ∧
      (∀ i, F.pt (l i) = portalPoint t (1 + c) i) ∧
      (∀ i, F.pt (r i) = portalPoint t (2 + c) i) ∧
      (∀ z ∈ F.U, ‖z‖ = 1 + c → z ∈ range (portalPoint t (1 + c))) ∧
      (∀ z ∈ F.U, ‖z‖ = 2 + c → z ∈ range (portalPoint t (2 + c))) := by
  classical
  obtain ⟨H, hnorm, hleft, hright⟩ := Chart.homeomorph_prescribes_portals ht hl hr
  simp only [Function.comp_apply] at hleft hright
  let f (z : ℂ) : ℂ := if h : z ∈ band then shift c (H ⟨z, h⟩).val else 0
  have hvalue {z : ℂ} (hz : z ∈ band) : f z = shift c (H ⟨z, hz⟩).val := by
    simp [f, hz]
  have hcont : ContinuousOn f band := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hi : Continuous fun z : band => (H z).val := continuous_subtype_val.comp H.continuous
    have hm : MapsTo (fun z : band => (H z).val) univ band := fun z _ => (H z).property
    have hs := continuousOn_univ.mp ((shift_continuousOn c).comp hi.continuousOn hm)
    exact hs.congr (fun z => (hvalue z.property).symm)
  have hinj : InjOn f band := by
    intro x hx y hy he
    rw [hvalue hx, hvalue hy] at he
    exact congrArg Subtype.val (H.injective (Subtype.ext
      (shift_injOn hc (H ⟨x, hx⟩).property (H ⟨y, hy⟩).property he)))
  have hf_norm (z : ℂ) (hz : z ∈ band) : ‖f z‖ = ‖z‖ + c := by
    rw [hvalue hz, shift_norm hc (H ⟨z, hz⟩).property, hnorm]
  let F := mapEmbedding E hcont hinj hE
  have hU : F.U = f '' E.U := mapEmbedding_U E hcont hinj hE
  have hL (i : Fin t) : F.pt (l i) = portalPoint t (1 + c) i := by
    have hp : E.pt (l i) ∈ band := hE (Or.inl ⟨l i, hlv i, rfl⟩)
    change f (E.pt (l i)) = _
    rw [hvalue hp, hleft i hp]
    exact shift_polar (by norm_num) _
  have hR (i : Fin t) : F.pt (r i) = portalPoint t (2 + c) i := by
    have hp : E.pt (r i) ∈ band := hE (Or.inl ⟨r i, hrv i, rfl⟩)
    change f (E.pt (r i)) = _
    rw [hvalue hp, hright i hp]
    exact shift_polar (by norm_num) _
  refine ⟨F, ?_, hL, hR, ?_, ?_⟩
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ofPred_eq, hf_norm z (hE hz)]
    exact ⟨add_le_add_left (hE hz).1 c, add_le_add_left (hE hz).2 c⟩
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩ h
    rw [hf_norm z (hE hz), add_left_inj] at h
    obtain ⟨i, hi⟩ := hlonly z hz h
    exact ⟨i, (hL i).symm.trans (congrArg f hi)⟩
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩ h
    rw [hf_norm z (hE hz), add_left_inj] at h
    obtain ⟨i, hi⟩ := hronly z hz h
    exact ⟨i, (hR i).symm.trans (congrArg f hi)⟩

/-- The cylindrical layers are drawn in disjoint annuli with the same
parametrisation on each common cuff. -/
theorem register_cylindrical_portion (P : CylindricalPortion G S m t)
    (owner : ∀ i j u v, (P.layer i).Adj u v → (P.layer j).Adj u v → i = j)
    (localDrawings : ∀ i, ∃ E : HP25.PlaneEmbedding G (P.layer i).verts,
      E.U ⊆ band ∧ ClockwiseCircleOrder 1 (E.pt ∘ P.portal i.castSucc) ∧
      ClockwiseCircleOrder 2 (E.pt ∘ P.portal i.succ) ∧
      (∀ z ∈ E.U, ‖z‖ = 1 → z ∈ range (E.pt ∘ P.portal i.castSucc)) ∧
      (∀ z ∈ E.U, ‖z‖ = 2 → z ∈ range (E.pt ∘ P.portal i.succ))) :
    Nonempty (RegisteredAnnularLayers P) := by
  classical
  have localRegistered (i : Fin m) :
      ∃ E : HP25.PlaneEmbedding (P.layer i).spanningCoe (P.layer i).verts,
      (E.U ⊆ {z | 1 + (i.val : ℝ) ≤ ‖z‖ ∧ ‖z‖ ≤ 2 + (i.val : ℝ)}) ∧
      (∀ j, E.pt (P.portal i.castSucc j) = portalPoint t (1 + (i.val : ℝ)) j) ∧
      (∀ j, E.pt (P.portal i.succ j) = portalPoint t (2 + (i.val : ℝ)) j) ∧
      (∀ z ∈ E.U, ‖z‖ = 1 + (i.val : ℝ) → z ∈ range (portalPoint t (1 + (i.val : ℝ)))) ∧
      (∀ z ∈ E.U, ‖z‖ = 2 + (i.val : ℝ) → z ∈ range (portalPoint t (2 + (i.val : ℝ)))) := by
    obtain ⟨E, hE, hl, hr, hL, hR⟩ := localDrawings i
    have ht := (show 0 < t from by have := P.circumference; omega)
    have hle : (P.layer i).spanningCoe ≤ G := fun _ _ h => (P.layer i).adj_sub h
    let F := restrictDrawing hle E
    have hF := restrictDrawing_U hle E
    exact register_annulus ht (Nat.cast_nonneg _) F (P.portal i.castSucc) (P.portal i.succ)
      (hF.trans hE) hl hr (fun j => P.left_portal i ⟨j, rfl⟩) (fun j => P.right_portal i ⟨j, rfl⟩)
      (fun z hz => hL z (hF hz)) (fun z hz => hR z (hF hz))
  let r (i : Fin (m + 1)) : ℝ := 1 + i.val
  have hsucc (i : Fin m) : r i.succ = 2 + i.val := by
    change 1 + ((i.val + 1 : ℕ) : ℝ) = _
    push_cast
    ring
  refine ⟨{
    radius := r
    radius_pos := fun _ => by unfold r; positivity
    radius_order := fun i j h => by
      unfold r
      exact add_lt_add_right (show (i.val : ℝ) < j.val by exact_mod_cast h) 1
    point := fun i => portalPoint t (r i)
    order := fun i => portalPoint_clockwise (by have := P.circumference; omega) (r i)
    drawing := fun i => (localRegistered i).choose
    within := fun i => by rw [hsucc]; exact (localRegistered i).choose_spec.1
    left_matches := fun i => (localRegistered i).choose_spec.2.1
    right_matches := fun i => by rw [hsucc]; exact (localRegistered i).choose_spec.2.2.1
    left_only := fun i => (localRegistered i).choose_spec.2.2.2.1
    right_only := fun i => by rw [hsucc]; exact (localRegistered i).choose_spec.2.2.2.2
    edge_owner := owner }⟩

end Paper2
