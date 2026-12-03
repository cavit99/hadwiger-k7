module

public import Paper2.ExtGST.Drawing
public import Paper2.ExtGST.Sectors
public import GraphMinor.Surface.ArcTools
public import GraphMinor.Surface.PlaneDisc

@[expose] public section

namespace Paper2.ExtGST

open Set SimpleGraph GraphMinor Surface HighTangle

private theorem arc_between {L : Set ℂ} {a b x y : ℂ} (hL : IsLineWithEnds L a b)
    (hx : x ∈ L) (hy : y ∈ L) (hxy : x ≠ y) :
    ∃ e : unitInterval → ℂ, IsArcMap e ∧ range e ⊆ L ∧ e 0 = x ∧ e 1 = y := by
  obtain ⟨f, hf, hfr, _, _⟩ := hL.exists_arc
  obtain ⟨u, hu⟩ := hfr.symm ▸ hx
  obtain ⟨v, hv⟩ := hfr.symm ▸ hy
  have huv : (u : ℝ) ≠ v := fun h => hxy (hu.symm.trans ((congrArg f (Subtype.ext h)).trans hv))
  let g := fun t : unitInterval => (u : ℝ) + t.val * (v.val - u.val)
  have hg (t : unitInterval) : g t ∈ Icc (0 : ℝ) 1 := by
    rcases t.property with ⟨ht₀, ht₁⟩
    have h₁ := mul_nonneg (sub_nonneg.2 ht₁) u.property.1
    have h₂ := mul_nonneg ht₀ v.property.1
    have h₃ := mul_nonneg (sub_nonneg.2 ht₁) (sub_nonneg.2 u.property.2)
    have h₄ := mul_nonneg ht₀ (sub_nonneg.2 v.property.2)
    exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
  let e := extI f ∘ g
  have hc : Continuous e := (continuous_extI hf.1).comp (by dsimp [g]; fun_prop)
  have hi : Function.Injective e := by
    intro s t h
    have hg' := extI_injOn hf.2 (hg s) (hg t) h
    apply Subtype.ext
    dsimp [g] at hg'
    exact mul_right_cancel₀ (sub_ne_zero.2 huv.symm) (add_left_cancel hg')
  refine ⟨e, ⟨hc, hi⟩, ?_, ?_, ?_⟩
  · rintro z ⟨t, rfl⟩
    rw [hfr.symm]
    exact ⟨⟨g t, hg t⟩, (extI_of_mem f (hg t)).symm⟩
  · simpa [e, g, extI_coe] using hu
  · simpa [e, g, extI_coe] using hv

private theorem reaches_curve {F : Set ℂ} (J : IsJordanParts F) {r t : ℝ} (hrt : r ≤ t)
    {c : ℝ → ℂ} (hc : Continuous c) (hr : c r ∈ inner F) (ht : c t ∉ closedInner F) :
    (Icc r t ∩ c ⁻¹' F).Nonempty := by
  by_contra h
  have hd : Disjoint (c '' Icc r t) F := by
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨u, hu, rfl⟩ huF
    exact h ⟨u, hu, huF⟩
  have hi := J.subset_inner (isPreconnected_Icc.image c hc.continuousOn) hd
    ⟨c r, mem_image_of_mem c ⟨le_rfl, hrt⟩, hr⟩
  exact ht (Or.inl (hi (mem_image_of_mem c ⟨hrt, le_rfl⟩)))

/-- Trim an arc crossing two nested rims to one proper arc between them. -/
theorem trim_rung {F I L : Set ℂ} {a b x y : ℂ} (hF : IsOArc F) (hI : IsOArc I)
    (hnest : closedInner I ⊆ inner F) (hL : IsLineWithEnds L a b)
    (hx : x ∈ L) (hxi : x ∈ inner I) (hy : y ∈ L) (hyo : y ∉ closedInner F) :
    ∃ P ⊆ L, ∃ u ∈ F, ∃ v ∈ I, IsLineWithEnds P u v ∧
      P ∩ F = {u} ∧ P ∩ I = {v} ∧
      P \ {u, v} ⊆ inner F \ closedInner I := by
  obtain ⟨φ⟩ := hF
  obtain ⟨ψ⟩ := hI
  have JF := isJordanParts φ
  have JI := isJordanParts ψ
  have hxy : x ≠ y := fun he => hyo (Or.inl (he ▸ hnest (Or.inl hxi)))
  obtain ⟨e, he, hL', he₀, he₁⟩ := arc_between hL hx hy hxy
  let c := extI e
  have hc : Continuous c := continuous_extI he.1
  have hc₀ : c 0 = x := (extI_coe e (0 : unitInterval)).trans he₀
  have hc₁ : c 1 = y := (extI_coe e (1 : unitInterval)).trans he₁
  let R := Icc (0 : ℝ) 1 ∩ c ⁻¹' F
  have hRc : IsCompact R := isCompact_Icc.inter_right (JF.isCompact.isClosed.preimage hc)
  have hR : R.Nonempty := reaches_curve JF zero_le_one hc
    (hc₀.symm ▸ hnest (Or.inl hxi)) (hc₁.symm ▸ hyo)
  obtain ⟨r, hr, hrMin⟩ := hRc.exists_isLeast hR
  have hr₀ : 0 < r := lt_of_le_of_ne hr.1.1 (fun h =>
    (hnest (Or.inl hxi)).1 (hc₀ ▸ h.symm ▸ hr.2))
  have hrOut : c r ∉ closedInner I := fun hi => (hnest hi).1 hr.2
  let S := Icc (0 : ℝ) r ∩ c ⁻¹' I
  have hSc : IsCompact S := isCompact_Icc.inter_right (JI.isCompact.isClosed.preimage hc)
  have hS : S.Nonempty := reaches_curve JI hr₀.le hc (hc₀.symm ▸ hxi) hrOut
  obtain ⟨s, hs, hsMax⟩ := hSc.exists_isGreatest hS
  have hsr : s < r := lt_of_le_of_ne hs.1.2 (fun h => hrOut (Or.inr (h ▸ hs.2)))
  have hFside : c '' Ico 0 r ⊆ inner F := by
    refine JF.subset_inner (isPreconnected_Ico.image c hc.continuousOn) ?_
      ⟨c 0, mem_image_of_mem c ⟨le_rfl, hr₀⟩, hc₀.symm ▸ hnest (Or.inl hxi)⟩
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzF
    exact (not_le_of_gt hz.2) (hrMin ⟨⟨hz.1, hz.2.le.trans hr.1.2⟩, hzF⟩)
  have hIside : c '' Ioc s r ⊆ outer I := by
    have hz : c r ∈ outer I := by
      have hz' : c r ∈ inner I ∪ outer I := by
        rw [JI.union_eq]
        exact fun h => hrOut (Or.inr h)
      exact hz'.resolve_left (fun h => hrOut (Or.inl h))
    refine JI.subset_outer (isPreconnected_Ioc.image c hc.continuousOn) ?_
      ⟨c r, mem_image_of_mem c ⟨hsr, le_rfl⟩, hz⟩
    refine Set.disjoint_left.2 ?_
    rintro _ ⟨z, hz, rfl⟩ hzI
    exact (not_le_of_gt hz.1) (hsMax ⟨⟨hs.1.1.trans hz.1.le, hz.2⟩, hzI⟩)
  let P := c '' Icc s r
  have hP : IsLineWithEnds P (c r) (c s) := by
    have hp := (isArcMap_pieceA he hs.1.1 hsr hr.1.2).isLineWithEnds
    rw [range_pieceA e hs.1.1 hsr.le hr.1.2, pieceA_zero, pieceA_one] at hp
    exact hp.symm
  have hPL : P ⊆ L := by
    rintro _ ⟨z, hz, rfl⟩
    have hz' : z ∈ Icc (0 : ℝ) 1 := ⟨hs.1.1.trans hz.1, hz.2.trans hr.1.2⟩
    exact hL' ⟨⟨z, hz'⟩, (extI_of_mem e hz').symm⟩
  refine ⟨P, hPL, c r, hr.2, c s, hs.2, hP, ?_, ?_, ?_⟩
  · refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨hP.left_mem, hr.2⟩)
    rintro _ ⟨⟨z, hz, rfl⟩, hzF⟩
    have heq : z = r := eq_of_le_of_not_lt hz.2 (fun h =>
      (hFside (mem_image_of_mem c ⟨hs.1.1.trans hz.1, h⟩)).1 hzF)
    exact heq ▸ rfl
  · refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨hP.right_mem, hs.2⟩)
    rintro _ ⟨⟨z, hz, rfl⟩, hzI⟩
    have heq : s = z := eq_of_le_of_not_lt hz.1 (fun h =>
      (hIside (mem_image_of_mem c ⟨h, hz.2⟩)).1 hzI)
    exact heq ▸ rfl
  · rintro _ ⟨⟨z, hz, rfl⟩, hn⟩
    have hsz := lt_of_le_of_ne hz.1 (fun h => hn (Or.inr (congrArg c h.symm)))
    have hzr := lt_of_le_of_ne hz.2 (fun h => hn (Or.inl (congrArg c h)))
    have hout := hIside (mem_image_of_mem c ⟨hsz, hz.2⟩)
    exact ⟨hFside (mem_image_of_mem c ⟨hs.1.1.trans hz.1, hzr⟩),
      fun h => h.elim (fun hi => Set.disjoint_left.1 JI.disjoint hi hout) hout.1⟩

private theorem rail_images_disjoint {V : Type} {G : SimpleGraph V} {p q : ℕ}
    (A : RailedAnnulus G p q) :
    Pairwise fun i j => Disjoint (A.image (A.rail i).toSubgraph) (A.image (A.rail j).toSubgraph) := by
  intro i j hij
  apply Set.disjoint_iff_inter_eq_empty.2
  rw [← image_inf]
  have he : (A.rail i).toSubgraph ⊓ (A.rail j).toSubgraph = ⊥ := by
    apply (Subgraph.eq_bot_iff_verts_eq_empty _).2
    exact Set.disjoint_iff_inter_eq_empty.1 (A.rail_disjoint hij)
  rw [he]
  simp [RailedAnnulus.image]

/-- Between two internal rims, the rails have pairwise disjoint proper subarcs. -/
theorem exists_proper_rungs {V : Type} {G : SimpleGraph V} {p q : ℕ}
    (A : RailedAnnulus G p q) (i j : Fin p)
    (hi : 0 < i.val) (hij : i < j) (hj : j.val + 1 < p) :
    let F := A.drawing.cycleImage (A.ring i).support.dropLast
    let I := A.drawing.cycleImage (A.ring j).support.dropLast
    ∃ (P : Fin q → Set ℂ) (a b : Fin q → ℂ),
      (∀ r, P r ⊆ A.image (A.rail r).toSubgraph ∧ a r ∈ F ∧ b r ∈ I ∧
        IsLineWithEnds (P r) (a r) (b r) ∧ P r ∩ F = {a r} ∧ P r ∩ I = {b r} ∧
        P r \ {a r, b r} ⊆ inner F \ closedInner I) ∧
      Pairwise fun r s => Disjoint (P r) (P s) := by
  let outerIndex : Fin p := ⟨0, by have := A.rings_ge; omega⟩
  let innerIndex : Fin p := ⟨p - 1, by have := A.rings_ge; omega⟩
  have hOuter : outerIndex < i := hi
  have hInner : j < innerIndex := by change j.val < p - 1; omega
  intro F I
  have hF : IsOArc F := ring_image_jordan A i
  have hI : IsOArc I := ring_image_jordan A j
  have hnest : closedInner I ⊆ Surface.inner F := A.nested i j hij
  have hex (r : Fin q) : ∃ P ⊆ A.image (A.rail r).toSubgraph,
      ∃ a ∈ F, ∃ b ∈ I, IsLineWithEnds P a b ∧
        P ∩ F = {a} ∧ P ∩ I = {b} ∧ P \ {a, b} ⊆ Surface.inner F \ closedInner I := by
    obtain ⟨x, hx, hxInner⟩ := rail_meets_ring A innerIndex r
    obtain ⟨y, hy, hyOuter⟩ := rail_meets_ring A outerIndex r
    exact trim_rung hF hI hnest (rail_image_line A r) hx
      (A.nested j innerIndex hInner (Or.inr hxInner)) hy
      (fun hn => (A.nested outerIndex i hOuter hn).1 hyOuter)
  choose P hP a ha b hb hline hFint hIint hProper using hex
  refine ⟨P, a, b, fun r => ⟨hP r, ha r, hb r, hline r, hFint r, hIint r, hProper r⟩, ?_⟩
  exact fun r s hne => (rail_images_disjoint A hne).mono (hP r) (hP s)

/-- A point in the middle belt off the rails has a surrounding Jordan
curve using two rails and two rings outside the belt. Its closed domain
avoids the two attachment rims. -/
theorem exists_middleFive_separator {V : Type} {G : SimpleGraph V} {p q : ℕ}
    (A : RailedAnnulus G p q) (hp : 9 ≤ p) {x : ℂ}
    (hx : x ∈ A.middleFive (by omega))
    (hOff : x ∉ ⋃ r, A.image (A.rail r).toSubgraph) :
    ∃ C : Set ℂ, IsOArc C ∧ x ∈ inner C ∧
      C ⊆ A.drawing.cycleImage (A.ring ⟨p / 2 - 3, by omega⟩).support.dropLast ∪
        A.drawing.cycleImage (A.ring ⟨p / 2 + 3, by omega⟩).support.dropLast ∪
        ⋃ r, A.image (A.rail r).toSubgraph ∧
      Disjoint (closedInner C)
        (A.drawing.cycleImage (A.ring ⟨0, by omega⟩).support.dropLast ∪
          A.drawing.cycleImage (A.ring ⟨p - 1, by omega⟩).support.dropLast) := by
  let i : Fin p := ⟨p / 2 - 3, by omega⟩
  let j : Fin p := ⟨p / 2 + 3, by omega⟩
  let outerIndex : Fin p := ⟨0, by omega⟩
  let innerIndex : Fin p := ⟨p - 1, by omega⟩
  let R (k : Fin p) := A.drawing.cycleImage (A.ring k).support.dropLast
  let F := R i
  let I := R j
  have hi : 0 < i.val := by dsimp [i]; omega
  have hj : j.val + 1 < p := by dsimp [j]; omega
  have hij : i < j := by change p / 2 - 3 < p / 2 + 3; omega
  have hOuter : outerIndex < i := hi
  have hInner : j < innerIndex := by change p / 2 + 3 < p - 1; omega
  have hIin : closedInner I ⊆ Surface.inner F := A.nested i j hij
  have hxF : x ∈ Surface.inner F :=
    A.nested i ⟨p / 2 - 2, by omega⟩ (by change p / 2 - 3 < p / 2 - 2; omega) hx.1
  have hxI : x ∉ closedInner I :=
    fun h => hx.2 (A.nested ⟨p / 2 + 2, by omega⟩ j (by change p / 2 + 2 < p / 2 + 3; omega) h)
  obtain ⟨P, a, b, hP, hDis⟩ := exists_proper_rungs A i j hi hij hj
  have hq := A.rails_ge
  let r : Fin q := ⟨0, by omega⟩
  let s : Fin q := ⟨1, by omega⟩
  have hrs : r ≠ s := fun h => Nat.zero_ne_one (congrArg Fin.val h)
  have hPF (t : Fin q) : P t \ {a t} ⊆ Surface.inner F := by
    obtain ⟨_, _, hb, _, _, _, hProper⟩ := hP t
    intro y hy
    by_cases he : y = b t
    · exact he.symm ▸ hIin (Or.inr hb)
    · exact (hProper
        ⟨hy.1, fun hm => hm.elim hy.2 (fun h => he (mem_singleton_iff.1 h))⟩).1
  obtain ⟨hPr, har, hbr, hLr, _, hIr, _⟩ := hP r
  obtain ⟨hPs, has, hbs, hLs, _, hIs, _⟩ := hP s
  obtain ⟨J₁, J₂, hJ₁, hJ₂, hJ₁U, hJ₂U, _, hU⟩ := annular_sectors
    (ring_image_jordan A i) (ring_image_jordan A j) har has hLr hLs hbr hbs
    hIin hIr hIs (hDis hrs) (hPF r) (hPF s)
  have hxSide : x ∈ Surface.inner J₁ ∪ Surface.inner J₂ := by
    rw [← hU]
    refine ⟨hxF, ?_⟩
    intro hxForbidden
    change x ∈ (closedInner I ∪ P r) ∪ P s at hxForbidden
    rcases hxForbidden with h | h
    · rcases h with h | h
      · exact hxI h
      · exact hOff (mem_iUnion.2 ⟨r, hPr h⟩)
    · exact hOff (mem_iUnion.2 ⟨s, hPs h⟩)
  have result (J : Set ℂ) (hJ : IsOArc J) (hJx : x ∈ Surface.inner J)
      (hJU : J ⊆ F ∪ I ∪ P r ∪ P s)
      (hIn : Surface.inner J ⊆ Surface.inner J₁ ∪ Surface.inner J₂) :
      ∃ C : Set ℂ, IsOArc C ∧ x ∈ Surface.inner C ∧
        C ⊆ F ∪ I ∪ ⋃ k, A.image (A.rail k).toSubgraph ∧
        Disjoint (closedInner C) (R outerIndex ∪ R innerIndex) := by
    refine ⟨J, hJ, hJx, hJU.trans ?_, ?_⟩
    · rintro z ((hz | hz) | hz)
      · exact Or.inl hz
      · exact Or.inr (mem_iUnion.2 ⟨r, hPr hz⟩)
      · exact Or.inr (mem_iUnion.2 ⟨s, hPs hz⟩)
    · obtain ⟨φ⟩ := hJ
      obtain ⟨φF⟩ := ring_image_jordan A i
      obtain ⟨φI⟩ := ring_image_jordan A j
      have hclosed : closedInner J ⊆ closedInner F \ Surface.inner I := by
        rw [closedInner, ← (isJordanParts φ).closure_inner]
        refine closure_minimal ?_ ((isJordanParts φF).isCompact_closure_inner.isClosed.sdiff
          (isJordanParts φI).isOpen_inner)
        intro z hz
        have h := hIn hz
        rw [← hU] at h
        exact ⟨Or.inl h.1, fun hi => h.2 (Or.inl (Or.inl (Or.inl hi)))⟩
      refine Set.disjoint_left.2 ?_
      rintro z hz (hzO | hzI)
      · exact (A.nested outerIndex i hOuter (hclosed hz).1).1 hzO
      · exact (hclosed hz).2 (A.nested j innerIndex hInner (Or.inr hzI))
  exact hxSide.elim
    (fun h => result J₁ hJ₁ h hJ₁U subset_union_left)
    (fun h => result J₂ hJ₂ h hJ₂U subset_union_right)

end Paper2.ExtGST
