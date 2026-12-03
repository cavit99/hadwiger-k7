module

public import Paper2.ExtBridges.PanelPlacement
public import Paper2.ExtBridges.TwoRailDisc

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 GraphMinor.Surface Set Metric SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private noncomputable def linearRail (i : Fin k) (y : ℝ) : ℂ :=
  ⟨i.val / ((k - 1 : ℕ) : ℝ), y⟩

private noncomputable def linearCell (p : PanelIndex (@railLinearNext k)) (z : ℂ) : ℂ :=
  ⟨(p.first.val + 1 - z.re) / ((k - 1 : ℕ) : ℝ), z.im⟩

private theorem linearRail_mem (i : Fin k) (y : ℝ) (hy : y ∈ Icc (0 : ℝ) 1) (hk : 2 ≤ k) :
    linearRail i y ∈ unitSq := by
  have hd : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
  refine ⟨⟨by dsimp [linearRail]; positivity, ?_⟩, hy⟩
  exact (div_le_one hd).mpr (by exact_mod_cast (show i.val ≤ k - 1 by have := i.isLt; omega))

private theorem linearCell_mem (p : PanelIndex (@railLinearNext k)) {z : ℂ} (hz : z ∈ unitSq)
    (hk : 2 ≤ k) : linearCell p z ∈ unitSq := by
  have hd : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
  have hp : p.first.val + 1 = p.last.val := p.property
  have hq : p.first.val + 1 ≤ k - 1 := by have := p.last.isLt; omega
  have hq' : (p.first.val : ℝ) + 1 ≤ (k - 1 : ℕ) := by exact_mod_cast hq
  have h₀ : 0 ≤ (p.first.val : ℝ) := by positivity
  refine ⟨⟨div_nonneg (by linarith [hz.1.2]) hd.le, (div_le_one hd).mpr ?_⟩, hz.2⟩
  exact sub_le_iff_le_add.mpr (le_trans hq' (le_add_of_nonneg_right hz.1.1))

private noncomputable def linearPlacement (hk : 2 ≤ k) : PanelPlacement (@railLinearNext k) where
  cell := linearCell
  rail := linearRail
  continuousOn_cell := by
    intro p
    apply Continuous.continuousOn
    let b (z : ℂ) := ((p.first.val + 1 - z.re) / ((k - 1 : ℕ) : ℝ), z.im)
    change Continuous (Complex.equivRealProdCLM.toHomeomorph.symm ∘ b)
    exact Complex.equivRealProdCLM.toHomeomorph.symm.continuous.comp (by unfold b; fun_prop)
  injOn_cell := by
    intro p z _ w _ he
    have hd : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hre := congrArg Complex.re he
    have him := congrArg Complex.im he
    change (_ / ((k - 1 : ℕ) : ℝ)) = (_ / ((k - 1 : ℕ) : ℝ)) at hre
    rw [div_left_inj' hd.ne'] at hre
    exact Complex.ext (by linarith) him
  first_side := by
    intro p y
    apply Complex.ext
    · change (_ + 1 - 1) / ((k - 1 : ℕ) : ℝ) = _
      rw [add_sub_cancel_right]
      rfl
    · rfl
  last_side := by
    intro p y
    have h : p.first.val + 1 = p.last.val := p.property
    apply Complex.ext
    · have he : (p.first.val : ℝ) + 1 = p.last.val := by exact_mod_cast h
      change ((p.first.val : ℝ) + 1 - 0) / ((k - 1 : ℕ) : ℝ) = _
      rw [sub_zero, he]
      rfl
    · rfl
  overlap := by
    intro p q hpq z hz w hw he
    have hp : p.first.val + 1 = p.last.val := p.property
    have hq : q.first.val + 1 = q.last.val := q.property
    have hn : p.first.val ≠ q.first.val := by
      intro h
      exact hpq (Subtype.ext (Prod.ext (Fin.ext h) (Fin.ext (show p.last.val = q.last.val by omega))))
    have hd : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
    have hre := congrArg Complex.re he
    change (_ / ((k - 1 : ℕ) : ℝ)) = (_ / ((k - 1 : ℕ) : ℝ)) at hre
    rw [div_left_inj' hd.ne'] at hre
    rcases lt_or_gt_of_ne hn with h | h
    · have h₁ : (p.first.val : ℝ) + 1 ≤ q.first.val := by exact_mod_cast h
      have h₂ : z.re = 0 := by linarith [hz.1.1, hw.1.2]
      have h₃ : (p.first.val : ℝ) + 1 = q.first.val := by linarith [hw.1.2]
      exact ⟨p.last, Or.inl (Fin.ext (hp.symm.trans (by exact_mod_cast h₃))), Or.inr ⟨rfl, h₂⟩⟩
    · have h₁ : (q.first.val : ℝ) + 1 ≤ p.first.val := by exact_mod_cast h
      have h₂ : z.re = 1 := by linarith [hz.1.2, hw.1.1]
      have h₃ : (q.first.val : ℝ) + 1 = p.first.val := by linarith [hw.1.1]
      exact ⟨p.first, Or.inr (Fin.ext ((show q.first.val + 1 = p.first.val by exact_mod_cast h₃).symm.trans hq)),
        Or.inl ⟨rfl, h₂⟩⟩

private theorem linearNeighbour (hk : 2 ≤ k) (i : Fin k) :
    ∃ j, railLinearNext i j ∨ railLinearNext j i := by
  by_cases hi : i.val + 1 < k
  · exact ⟨⟨i.val + 1, hi⟩, Or.inl rfl⟩
  · have hi' := i.isLt
    exact ⟨⟨i.val - 1, by omega⟩, Or.inr (show i.val - 1 + 1 = i.val by omega)⟩

theorem clockwisePoint_turn (t : ℝ) :
    clockwisePoint (t + 2 * Real.pi) = clockwisePoint t := by
  have h := congrArg Subtype.val (Circle.exp_add_two_pi (-(t + 2 * Real.pi)))
  have he : -(t + 2 * Real.pi) + 2 * Real.pi = -t := by ring
  rw [he] at h
  simpa only [Circle.coe_exp, Complex.ofReal_neg, clockwisePoint] using h.symm

/-- Cross-free panels along a linear order assemble to the required disc
drawing, with both extreme rails on the boundary. -/
theorem discDrawing_of_crossFree_panels [Finite V] (R : SectionRailBoundary G k) (hk : 2 ≤ k)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (noJump : ¬ R.HasJump railLinearNext)
    (crossFree : ∀ p : PanelIndex (@railLinearNext k),
      ¬ (railPanelSociety R (show p.first ≠ p.last from by
        intro h
        have hp : p.first.val + 1 = p.last.val := p.property
        rw [h] at hp
        omega)).HasCross) :
    Nonempty R.DiscDrawing := by
  have hir (i : Fin k) : ¬ railLinearNext i i := by unfold railLinearNext; omega
  have has (i j : Fin k) : railLinearNext i j → ¬ railLinearNext j i := by
    unfold railLinearNext
    omega
  obtain ⟨F, hF, hp, hs⟩ := draw_placed_panels railLinearNext R stable hconn (linearPlacement hk)
    hir has (linearNeighbour hk) noJump (offRail_linear_pair R hconn stable noJump) crossFree
  have hFU : F.U ⊆ unitSq := by
    intro z hz
    obtain ⟨p, w, hw, rfl⟩ := mem_iUnion.mp (hF hz)
    exact linearCell_mem p hw hk
  obtain ⟨C⟩ := exists_clockwise_square_chart
  let E := mapPlaneEmbedding F hFU C.toDisc C.continuousOn_toDisc C.right_inv.injOn
  have hUE : E.U ⊆ closedBall (0 : ℂ) 1 := by
    rw [mapPlaneEmbedding_U]
    exact (image_mono hFU).trans C.discs.image_subset
  have hd : (0 : ℝ) < (k - 1 : ℕ) := by exact_mod_cast (show 0 < k - 1 by omega)
  let x (i : Fin k) : ℝ := i.val / ((k - 1 : ℕ) : ℝ)
  have hx (i : Fin k) : x i ∈ Icc (0 : ℝ) 1 := (linearRail_mem i 0 (by norm_num) hk).1
  have hxRev (i : Fin k) : x (Fin.rev i) = 1 - x i := by
    dsimp [x]
    rw [show k - (i.val + 1) = k - 1 - i.val by omega]
    have hn : i.val ≤ k - 1 := by have := i.isLt; omega
    rw [Nat.cast_sub hn, sub_div, div_self hd.ne']
  have norm (t : ℝ) : ‖clockwisePoint t‖ = 1 := by simp [clockwisePoint, Complex.norm_exp]
  have inv (t : ℝ) (z : ℂ) (he : C.toSquare (clockwisePoint t) = z) :
      C.toDisc z = clockwisePoint t :=
    he ▸ C.left_inv (mem_closedBall_zero_iff.mpr (norm t).le)
  have hleft (i : Fin k) :
      E.pt (R.left i) = clockwisePoint (Real.pi / 2 * (3 + x i)) := by
    change C.toDisc (F.pt (R.left i)) = _
    have h := hp i 0 (Nat.zero_le _)
    simp only [Walk.getVert_zero, railHeight, Nat.cast_zero, zero_div, sub_zero] at h
    rw [h]
    apply inv
    change _ = (⟨x i, 1⟩ : ℂ)
    simpa only [add_comm (x i) (3 : ℝ)] using C.top_side (x i) (hx i)
  have hright (i : Fin k) :
      E.pt (R.right i) = clockwisePoint (Real.pi / 2 * (2 - x i)) := by
    change C.toDisc (F.pt (R.right i)) = _
    have h := hp i (R.walk i).length le_rfl
    have hd' : ((R.walk i).length : ℝ) ≠ 0 := by
      have hn : (R.walk i).length ≠ 0 := by
        intro he
        have he' : (R.walk i).getVert ((R.walk i).length) = (R.walk i).getVert 0 := by rw [he]
        exact R.advances i (by simpa using he'.symm)
      exact_mod_cast hn
    simp only [Walk.getVert_length, railHeight, div_self hd', sub_self] at h
    rw [h]
    exact inv _ _ (C.bottom_side (x i) (hx i))
  let t (a : Fin (k + k)) : ℝ := if a.val < k then 3 + a.val / ((k - 1 : ℕ) : ℝ)
    else 5 + (a.val - k : ℕ) / ((k - 1 : ℕ) : ℝ)
  have ht_first (a : Fin (k + k)) (ha : a.val < k) : t a ∈ Icc (3 : ℝ) 4 := by
    have h := hx ⟨a.val, ha⟩
    change t a ∈ Icc (3 : ℝ) 4
    rw [show t a = 3 + x ⟨a.val, ha⟩ from ite_eq_left ha]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have ht_last (a : Fin (k + k)) (ha : ¬ a.val < k) : t a ∈ Icc (5 : ℝ) 6 := by
    have hlt : a.val - k < k := by have := a.isLt; omega
    have h := hx ⟨a.val - k, hlt⟩
    rw [show t a = 5 + x ⟨a.val - k, hlt⟩ from ite_eq_right ha]
    exact ⟨by linarith [h.1], by linarith [h.2]⟩
  have ht : StrictMono t := by
    intro a b hab
    change a.val < b.val at hab
    by_cases ha : a.val < k
    · by_cases hb : b.val < k
      · simp only [t, ite_eq_left ha, ite_eq_left hb, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hd]
        exact_mod_cast hab
      · exact ((ht_first a ha).2.trans_lt (by norm_num : (4 : ℝ) < 5)).trans_le
          (ht_last b hb).1
    · have hb : ¬ b.val < k := by omega
      simp only [t, ite_eq_right ha, ite_eq_right hb, add_lt_add_iff_left, div_lt_div_iff_of_pos_right hd]
      exact_mod_cast (show a.val - k < b.val - k by omega)
  have hbounds (a : Fin (k + k)) : 3 ≤ t a ∧ t a ≤ 6 := by
    by_cases h : a.val < k
    · exact ⟨(ht_first a h).1, (ht_first a h).2.trans (by norm_num)⟩
    · exact ⟨(by norm_num : (3 : ℝ) ≤ 5).trans (ht_last a h).1, (ht_last a h).2⟩
  refine ⟨⟨E, fun _ hz => mem_closedBall_zero_iff.mp (hUE hz), ?_, ?_⟩⟩
  · refine ⟨fun a => Real.pi / 2 * t a, fun _ _ h => mul_lt_mul_of_pos_left (ht h) (by positivity), ?_, ?_⟩
    · intro a b
      have hpi : 0 < Real.pi / 2 := by positivity
      linarith [mul_le_mul_of_nonneg_left (hbounds a).2 hpi.le,
        mul_le_mul_of_nonneg_left (hbounds b).1 hpi.le]
    · intro a
      obtain ⟨a, rfl⟩ := finSumFinEquiv.surjective a
      rcases a with i | i
      · have ha : (finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin k)).val < k := i.isLt
        simp only [Function.comp_apply, discBoundary, Equiv.symm_apply_apply, Sum.elim_inl, Complex.ofReal_one, one_mul]
        rw [hleft]
        change clockwisePoint _ = clockwisePoint _
        rw [show t (finSumFinEquiv (Sum.inl i : Fin k ⊕ Fin k)) = 3 + x i from ite_eq_left ha]
      · have hv : (finSumFinEquiv (Sum.inr i : Fin k ⊕ Fin k)).val = k + i.val := rfl
        have ha : ¬ (finSumFinEquiv (Sum.inr i : Fin k ⊕ Fin k)).val < k := by omega
        simp only [Function.comp_apply, discBoundary, Equiv.symm_apply_apply, Sum.elim_inr, Complex.ofReal_one, one_mul]
        rw [hright, hxRev]
        change clockwisePoint _ = clockwisePoint _
        have he : Real.pi / 2 * t (finSumFinEquiv (Sum.inr i : Fin k ⊕ Fin k)) =
            Real.pi / 2 * (2 - (1 - x i)) + 2 * Real.pi := by
          simp only [t, ite_eq_right ha, hv, Nat.add_sub_cancel_left, x]
          ring
        rw [he, clockwisePoint_turn]
  · intro i hi z hz
    have hE : R.railImage E i = C.toDisc '' R.railImage F i := by
      simp only [railImage, E, mapPlaneEmbedding, image_union, image_iUnion, image_image, Function.comp_apply]
    rw [hE] at hz
    obtain ⟨_, ⟨y, hy, rfl⟩, rfl⟩ := image_mono (hs i) hz
    rcases hi with hi | hi
    · have hx0 : x i = 0 := by simp [x, hi]
      have he : C.toDisc (linearRail i y) = clockwisePoint (Real.pi / 2 * (y + 2)) := by
        apply inv
        simpa only [linearRail, show (i.val : ℝ) / ((k - 1 : ℕ) : ℝ) = 0 from hx0] using C.left_side y hy
      exact he ▸ norm _
    · have hxi : i.val = k - 1 := by omega
      have hx1 : x i = 1 := by simp [x, hxi, hd.ne']
      have he : C.toDisc (linearRail i y) = clockwisePoint (Real.pi / 2 * (1 - y)) := by
        apply inv
        have hy' : 1 - y ∈ Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hy.2, sub_le_self _ hy.1⟩
        have he := C.right_side (1 - y) hy'
        have he' : 1 - (1 - y) = y := by ring
        simpa only [he', linearRail, show (i.val : ℝ) / ((k - 1 : ℕ) : ℝ) = 1 from hx1] using he
      exact he ▸ norm _

/-- KNTW Lemma 2.3 at arbitrary width when the rails span the section. -/
theorem kntwbdtw_2_3_of_spanning_rails [Finite V] (R : SectionRailBoundary G k)
    (hk : 1 ≤ k) (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (spanning : R.vertices ⊆ R.rails) :
    Nonempty R.DiscDrawing ∨ R.HasJump railLinearNext ∨ R.HasTwist railLinearNext ∨
      R.HasTunnel railLinearNext := by
  by_cases h : k = 1
  · subst k
    exact Or.inl (discDrawing_width_one R stable hconn)
  by_cases hj : R.HasJump railLinearNext
  · exact Or.inr (Or.inl hj)
  by_cases ht : R.HasTwist railLinearNext
  · exact Or.inr (Or.inr (Or.inl ht))
  refine Or.inl (discDrawing_of_crossFree_panels R (by omega) stable hconn hj fun p => ?_)
  exact railPanel_no_cross_of_spanning_rails R stable spanning _ p.property ht

theorem attachments_of_panel_assignment (R : SectionRailBoundary G k)
    (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent)
    (h : ∃ i j : Fin k, ∀ l, R.OffRailAttaches C l → l = i ∨ l = j)
    {a b : Fin k} (hne : a ≠ b) (ha : R.OffRailAttaches C a) (hb : R.OffRailAttaches C b)
    {l : Fin k} (hl : R.OffRailAttaches C l) : l = a ∨ l = b := by
  obtain ⟨i, j, hs⟩ := h
  rcases hs a ha with h | h <;> rcases hs b hb with h' | h' <;> subst a b
  · exact (hne rfl).elim
  · exact hs l hl
  · exact (hs l hl).symm
  · exact (hne rfl).elim

/-- The disc drawing and obstruction alternatives of KNTW Lemma 2.3. -/
theorem kntwbdtw_2_3 : KNTWbdtw_2_3 := by
  intro V _ G k R hk stable hconn
  by_cases h : k = 1
  · subst k
    exact Or.inl (discDrawing_width_one R stable hconn)
  by_cases hj : R.HasJump railLinearNext
  · exact Or.inr (Or.inl hj)
  by_cases ht : R.HasTwist railLinearNext
  · exact Or.inr (Or.inr (Or.inl ht))
  by_cases hn : R.HasTunnel railLinearNext
  · exact Or.inr (Or.inr (Or.inr hn))
  refine Or.inl (discDrawing_of_crossFree_panels R (by omega) stable hconn hj fun p => ?_)
  refine railPanel_no_cross_of_no_obstructions R _ p.property ?_ ?_ stable hconn ht hj hn
  · intro a b l hab hbl h₁ h₂
    have he : b.val ≠ l.val := fun h => hbl (Fin.ext h)
    unfold railLinearNext at *
    omega
  · intro C a b hab ha hb l hl
    apply attachments_of_panel_assignment R C _ hab ha hb hl
    obtain ⟨i, j, _, _, _, h⟩ := offRail_linear_pair R hconn stable hj C
    exact ⟨i, j, h⟩

end Paper2.ExtBridges
