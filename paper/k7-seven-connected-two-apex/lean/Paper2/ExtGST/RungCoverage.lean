module

public import Paper2.ExtGST.Rungs

@[expose] public section

namespace Paper2.ExtGST

open Set Topology GraphMinor Surface

private theorem contact_between {f : unitInterval → ℂ} (hf : Continuous f)
    {X Y F : Set ℂ} (hX : IsOpen X) (hY : IsOpen Y) (hXY : Disjoint X Y)
    (hF : X ∪ Y = Fᶜ) {s t : unitInterval} (hst : s ≤ t)
    (hEnds : (f s ∈ X ∧ f t ∈ Y) ∨ (f s ∈ Y ∧ f t ∈ X)) :
    (Icc s t ∩ f ⁻¹' F).Nonempty := by
  by_contra h
  have hsub : f '' Icc s t ⊆ X ∪ Y := by
    rw [hF]
    rintro _ ⟨r, hr, rfl⟩ hFr
    exact h ⟨r, hr, hFr⟩
  have hs := mem_image_of_mem f (show s ∈ Icc s t from ⟨le_rfl, hst⟩)
  have ht := mem_image_of_mem f (show t ∈ Icc s t from ⟨hst, le_rfl⟩)
  rcases (isPreconnected_Icc.image f hf.continuousOn).subset_or_subset hX hY hXY hsub
    with hleft | hright
  · exact hEnds.elim (fun hs' => disjoint_left.1 hXY (hleft ht) hs'.2)
      (fun hs' => disjoint_left.1 hXY (hleft hs) hs'.1)
  · exact hEnds.elim (fun hs' => disjoint_left.1 hXY hs'.1 (hright hs))
      (fun hs' => disjoint_left.1 hXY hs'.2 (hright ht))

/-- A line that meets both sides of a curve and has connected contact
with the curve visits either side in a single interval. -/
private theorem ordConnected_preimage_side {f : unitInterval → ℂ} (hf : Continuous f)
    {X Y F : Set ℂ} (hX : IsOpen X) (hY : IsOpen Y) (hXY : Disjoint X Y)
    (hF : X ∪ Y = Fᶜ) (hContact : OrdConnected (f ⁻¹' F)) (hOther : (f ⁻¹' Y).Nonempty) :
    OrdConnected (f ⁻¹' X) := by
  have hOff {z : ℂ} (hz : z ∈ X ∪ Y) : z ∉ F := by
    rwa [hF] at hz
  refine ⟨fun s hs t ht z hz => ?_⟩
  have hNotY {m : unitInterval} (hm : m ∈ Icc s t) (hmY : f m ∈ Y) : False := by
    obtain ⟨p, hp, hfP⟩ := contact_between hf hX hY hXY hF hm.1 (Or.inl ⟨hs, hmY⟩)
    obtain ⟨q, hq, hfQ⟩ := contact_between hf hX hY hXY hF hm.2 (Or.inr ⟨hmY, ht⟩)
    exact hOff (Or.inr hmY) (hContact.out hfP hfQ ⟨hp.2, hq.1⟩)
  by_contra hzx
  have hzF : f z ∈ F := by
    by_contra hNz
    have hu : f z ∈ X ∪ Y := hF.symm ▸ (show f z ∈ Fᶜ from hNz)
    exact hNotY hz (hu.resolve_left hzx)
  obtain ⟨m, hm⟩ := hOther
  by_cases hms : m ≤ s
  · obtain ⟨p, hp, hfP⟩ := contact_between hf hX hY hXY hF hms (Or.inr ⟨hm, hs⟩)
    exact hOff (Or.inl hs) (hContact.out hfP hzF ⟨hp.2, hz.1⟩)
  · have htm : t ≤ m := by
      by_contra! hmt
      exact hNotY ⟨(lt_of_not_ge hms).le, hmt.le⟩ hm
    obtain ⟨p, hp, hfP⟩ := contact_between hf hX hY hXY hF htm (Or.inl ⟨ht, hm⟩)
    exact hOff (Or.inl ht) (hContact.out hzF hfP ⟨hz.2, hp.1⟩)

private theorem preimage_ordConnected_of_arc {f : unitInterval → ℂ} (hf : IsArcMap f)
    {L Z : Set ℂ} (hL : range f = L) (hZ : IsPreconnected (L ∩ Z)) :
    OrdConnected (f ⁻¹' Z) := by
  have he := (hf.1.isClosedEmbedding hf.2).isEmbedding.isInducing
  apply IsPreconnected.ordConnected
  apply he.isPreconnected_image.1
  rwa [image_preimage_eq_inter_range, hL, inter_comm]

private theorem outer_eq_compl_closedInner {F : Set ℂ}
    (hF : IsJordanParts F) : outer F = (closedInner F)ᶜ := by
  ext x
  simp only [closedInner, mem_compl_iff, mem_union, not_or]
  exact ⟨fun hx => ⟨fun hi => disjoint_left.1 hF.disjoint hi hx, hx.1⟩, fun hx =>
    (show x ∈ Surface.inner F ∪ outer F from hF.union_eq.symm ▸ (show x ∈ Fᶜ from hx.2)).resolve_left hx.1⟩

/-- If a crossing line meets each rim in a connected set, any proper
rung it contains exhausts its portion in the open annulus. -/
theorem proper_rung_covers_open_annulus {F I L P : Set ℂ} {a b u v x y : ℂ}
    (hF : IsOArc F) (hI : IsOArc I) (hNest : closedInner I ⊆ Surface.inner F)
    (hL : IsLineWithEnds L a b)
    (hCF : IsPreconnected (L ∩ F)) (hCI : IsPreconnected (L ∩ I))
    (hx : x ∈ L) (hxi : x ∈ Surface.inner I) (hy : y ∈ L) (hyo : y ∉ closedInner F)
    (hPL : P ⊆ L) (hP : IsLineWithEnds P u v) (hu : u ∈ F) (hv : v ∈ I)
    (hProper : P \ {u, v} ⊆ Surface.inner F \ closedInner I) :
    L ∩ (Surface.inner F \ closedInner I) ⊆ P := by
  obtain ⟨φ⟩ := hF
  obtain ⟨ψ⟩ := hI
  have JF := isJordanParts φ
  have JI := isJordanParts ψ
  obtain ⟨f, hf, hL', _, _⟩ := hL.exists_arc
  have hY : (f ⁻¹' outer F).Nonempty := by
    obtain ⟨r, hr⟩ := hL'.symm ▸ hy
    refine ⟨r, ?_⟩
    change f r ∈ outer F
    rw [outer_eq_compl_closedInner JF, hr]
    exact hyo
  have hX : (f ⁻¹' Surface.inner I).Nonempty := by
    obtain ⟨r, hr⟩ := hL'.symm ▸ hx
    exact ⟨r, show f r ∈ Surface.inner I from hr.symm ▸ hxi⟩
  have hOF := ordConnected_preimage_side hf.1 JF.isOpen_inner JF.isOpen_outer JF.disjoint
    JF.union_eq (preimage_ordConnected_of_arc hf hL' hCF) hY
  have hOI := ordConnected_preimage_side hf.1 JI.isOpen_outer JI.isOpen_inner JI.disjoint.symm
    ((union_comm _ _).trans JI.union_eq) (preimage_ordConnected_of_arc hf hL' hCI) hX
  have hOrd : OrdConnected (f ⁻¹' (Surface.inner F \ closedInner I)) := by
    have heq : Surface.inner F \ closedInner I = Surface.inner F ∩ outer I := by
      rw [outer_eq_compl_closedInner JI]
      rfl
    rw [heq, preimage_inter]
    exact hOF.inter hOI
  have hOP : OrdConnected (f ⁻¹' P) := by
    apply preimage_ordConnected_of_arc hf hL'
    rw [inter_eq_right.2 hPL]
    obtain ⟨e, he, hr, _, _⟩ := hP.exists_arc
    exact hr ▸ isPreconnected_range he.1
  obtain ⟨p, hp⟩ := hL'.symm ▸ hPL hP.left_mem
  obtain ⟨q, hq⟩ := hL'.symm ▸ hPL hP.right_mem
  have huOff : u ∉ Surface.inner F \ closedInner I := fun h => h.1.1 hu
  have hvOff : v ∉ Surface.inner F \ closedInner I := fun h => h.2 (Or.inr hv)
  have hpP : p ∈ f ⁻¹' P := show f p ∈ P from hp.symm ▸ hP.left_mem
  have hqP : q ∈ f ⁻¹' P := show f q ∈ P from hq.symm ▸ hP.right_mem
  have hpq : p ≠ q := by
    intro h
    have huv : u = v := hp.symm.trans ((congrArg f h).trans hq)
    exact (hNest (Or.inr hv)).1 (huv ▸ hu)
  rintro z ⟨hzL, hzA⟩
  obtain ⟨w, rfl⟩ := hL'.symm ▸ hzL
  obtain ⟨r, hr⟩ : ∃ r : unitInterval, r ∈ Ioo (min p q) (max p q) := by
    have hlt := min_lt_max.mpr hpq
    exact exists_between hlt
  have hrP : r ∈ f ⁻¹' P := by
    rcases le_total p q with h | h
    · exact hOP.out hpP hqP ⟨by simpa only [min_eq_left h] using hr.1.le,
        by simpa only [max_eq_right h] using hr.2.le⟩
    · exact hOP.out hqP hpP ⟨by simpa only [min_eq_right h] using hr.1.le,
        by simpa only [max_eq_left h] using hr.2.le⟩
  have hrA : r ∈ f ⁻¹' (Surface.inner F \ closedInner I) := by
    refine hProper ⟨hrP, ?_⟩
    rintro (hrU | hrV)
    · have eq : r = p := hf.2 ((show f r = u from hrU).trans hp.symm)
      rcases le_total p q with h | h
      · exact (min_eq_left h).not_lt (hr.1.trans_le eq.le)
      · exact (max_eq_left h).symm.not_lt (eq.symm.le.trans_lt hr.2)
    · have eq : r = q := hf.2 ((mem_singleton_iff.1 hrV).trans hq.symm)
      rcases le_total p q with h | h
      · exact (max_eq_right h).symm.not_lt (eq.symm.le.trans_lt hr.2)
      · exact (min_eq_right h).not_lt (hr.1.trans_le eq.le)
  have hzMin : min p q ≤ w := by
    by_contra! hw
    have hmin := hOrd.out hzA hrA ⟨hw.le, hr.1.le⟩
    rcases min_choice p q with h | h
    · exact huOff (hp ▸ h ▸ hmin)
    · exact hvOff (hq ▸ h ▸ hmin)
  have hzMax : w ≤ max p q := by
    by_contra! hw
    have hmax := hOrd.out hrA hzA ⟨hr.2.le, hw.le⟩
    rcases max_choice p q with h | h
    · exact huOff (hp ▸ h ▸ hmax)
    · exact hvOff (hq ▸ h ▸ hmax)
  rcases le_total p q with h | h
  · exact hOP.out hpP hqP ⟨by simpa only [min_eq_left h] using hzMin,
      by simpa only [max_eq_right h] using hzMax⟩
  · exact hOP.out hqP hpP ⟨by simpa only [min_eq_right h] using hzMin,
      by simpa only [max_eq_left h] using hzMax⟩

end Paper2.ExtGST
