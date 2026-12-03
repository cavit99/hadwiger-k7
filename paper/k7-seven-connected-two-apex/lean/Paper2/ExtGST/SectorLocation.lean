module

public import Paper2.ExtGST.RungCoverage

@[expose] public section

namespace Paper2.ExtGST

open Set GraphMinor Surface

/-- The interior of an arc is connected and dense in that arc. -/
theorem IsLineWithEnds.preconnected_openArc {P : Set ℂ} {u v : ℂ}
    (hP : IsLineWithEnds P u v) : IsPreconnected (P \ {u, v}) := by
  obtain ⟨f, hf, hr, h0, h1⟩ := hP.exists_arc
  rw [← hr, ← h0, ← h1, hf.range_sdiff]
  exact isPreconnected_Ioo.image f hf.1.continuousOn

theorem IsLineWithEnds.subset_closure_openArc {P : Set ℂ} {u v : ℂ}
    (hP : IsLineWithEnds P u v) : P ⊆ closure (P \ {u, v}) := by
  obtain ⟨f, hf, hr, h0, h1⟩ := hP.exists_arc
  rw [← hr, ← h0, ← h1, hf.range_sdiff, ← image_univ]
  have h01 : (0 : unitInterval) ≠ 1 := zero_ne_one
  have hcl : closure (Ioo (0 : unitInterval) 1) = univ := by
    rw [closure_Ioo h01]
    exact eq_univ_of_forall fun x => ⟨unitInterval.nonneg', unitInterval.le_one'⟩
  rw [← hcl]
  exact image_closure_subset_closure_image hf.1

theorem IsLineWithEnds.openArc_nonempty {P : Set ℂ} {u v : ℂ}
    (hP : IsLineWithEnds P u v) : (P \ {u, v}).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty] at h
  have hu := IsLineWithEnds.subset_closure_openArc hP hP.left_mem
  simp only [h, closure_empty, mem_empty_iff_false] at hu

private theorem line_isClosed {P : Set ℂ} {u v : ℂ} (hP : IsLineWithEnds P u v) :
    IsClosed P := by
  obtain ⟨f, hf, hr, _, _⟩ := hP.exists_arc
  exact hr ▸ (isCompact_range hf.1).isClosed

/-- A connected subset of a split rim avoiding the cutting points
lies entirely on one side. -/
theorem preconnected_split_rim {A B T : Set ℂ} {u v w z : ℂ}
    (hA : IsLineWithEnds A u v) (hB : IsLineWithEnds B w z)
    (hAB : A ∩ B ⊆ {u, v}) (hT : IsPreconnected T) (hSub : T ⊆ A ∪ B)
    (hCut : Disjoint T {u, v}) : T ⊆ A ∨ T ⊆ B := by
  have hSub' : T ⊆ (A \ B) ∪ (B \ A) := by
    intro x hx
    rcases hSub hx with ha | hb
    · exact Or.inl ⟨ha, fun hb => disjoint_left.1 hCut hx (hAB ⟨ha, hb⟩)⟩
    · exact Or.inr ⟨hb, fun ha => disjoint_left.1 hCut hx (hAB ⟨ha, hb⟩)⟩
  have hsep (h : IsClosed A) : Disjoint (closure (A \ B)) (B \ A) :=
    (disjoint_sdiff_right (s := A) (t := B)).mono_left (closure_minimal sdiff_subset h)
  have hsep' : Disjoint (A \ B) (closure (B \ A)) :=
    (disjoint_sdiff_right (s := B) (t := A)).symm.mono_right
      (closure_minimal sdiff_subset (line_isClosed hB))
  exact (hT.subset_or_of_separated hSub' (hsep (line_isClosed hA)) hsep').imp
    (fun h => h.trans sdiff_subset) (fun h => h.trans sdiff_subset)

/-- Any subarc joining the two splitting points of a rim is one of its
two arcs. -/
theorem line_eq_of_split_rim {A B T : Set ℂ} {u v : ℂ}
    (hA : IsLineWithEnds A u v) (hB : IsLineWithEnds B u v)
    (hAB : A ∩ B ⊆ {u, v}) (hT : IsLineWithEnds T u v) (hSub : T ⊆ A ∪ B) :
    T = A ∨ T = B := by
  have hEq {U : Set ℂ} (hU : IsLineWithEnds U u v) (hTU : T \ {u, v} ⊆ U) : T = U := by
    have hTU' : T ⊆ U :=
      (IsLineWithEnds.subset_closure_openArc hT).trans (closure_minimal hTU (line_isClosed hU))
    obtain ⟨f, hf, hr, h0, h1⟩ := hU.exists_arc
    obtain ⟨g, hg, hs, g0, g1⟩ := hT.exists_arc
    rw [← hs, ← hr]
    exact range_eq_of_subset hf hg (hs.symm ▸ hr.symm ▸ hTU') (g0.trans h0.symm)
      (g1.trans h1.symm)
  rcases preconnected_split_rim hA hB hAB (IsLineWithEnds.preconnected_openArc hT)
    (sdiff_subset.trans hSub) disjoint_sdiff_left with h | h
  · exact Or.inl (hEq hA h)
  · exact Or.inr (hEq hB h)

/-- Two subarcs of a circle are disjoint if each avoids the two ends
of the other. -/
theorem disjoint_lines_of_avoid_ends {F A B : Set ℂ} {u v w z : ℂ}
    (hF : IsOArc F) (hA : IsLineWithEnds A u v) (hB : IsLineWithEnds B w z)
    (hAF : A ⊆ F) (hBF : B ⊆ F) (hEndsA : Disjoint A {w, z})
    (hEndsB : Disjoint B {u, v}) : Disjoint A B := by
  obtain ⟨φ⟩ := hF
  obtain ⟨f, hf, hr, h0, h1⟩ := hA.exists_arc
  obtain ⟨g, hg, g0, g1, hcover, hmeet⟩ := exists_other_arc φ hf (hr.symm ▸ hAF)
  have hC : IsLineWithEnds (range g) u v := by
    simpa only [g0, g1, h0, h1] using hg.isLineWithEnds
  have hi : A ∩ range g ⊆ {u, v} := by
    rintro x ⟨hx, y, hxy⟩
    obtain ⟨t, ht⟩ := hr.symm ▸ hx
    rcases hmeet t y (ht.trans hxy.symm) with ⟨ht0, _⟩ | ⟨ht1, _⟩
    · exact Or.inl (ht.symm.trans ((congrArg f ht0).trans h0))
    · exact Or.inr (ht.symm.trans ((congrArg f ht1).trans h1))
  obtain ⟨e, he, hb, _, _⟩ := hB.exists_arc
  have hconn : IsPreconnected B := hb ▸ isPreconnected_range he.1
  rcases preconnected_split_rim hA hC hi hconn (hr ▸ hcover.symm ▸ hBF) hEndsB with h | h
  · exact (disjoint_left.1 hEndsA (h hB.left_mem) (Or.inl rfl)).elim
  · exact disjoint_left.2 fun x hxa hxb => disjoint_left.1 hEndsB hxb (hi ⟨hxa, h hxb⟩)

private theorem preconnected_choice {U W T : Set ℂ} (hT : IsPreconnected T)
    (hU : IsOpen U) (hW : IsOpen W) (hUW : Disjoint U W) (h : T ⊆ U ∪ W) :
    ∃ k : Bool, T ⊆ cond k W U := by
  rcases hT.subset_or_subset hU hW hUW h with h' | h'
  · exact ⟨false, h'⟩
  · exact ⟨true, h'⟩

namespace AnnularSectorPartition

variable {F I P Q : Set ℂ} {a b s t : ℂ}

theorem disjoint_inside (K : AnnularSectorPartition F I P Q a b s t)
    {k l : Bool} (h : k ≠ l) : Disjoint (Surface.inner (K.boundary k)) (Surface.inner (K.boundary l)) := by
  cases k <;> cases l
  · exact (h rfl).elim
  · exact K.inside_disjoint
  · exact K.inside_disjoint.symm
  · exact (h rfl).elim

theorem preconnected_lies_in_sector (K : AnnularSectorPartition F I P Q a b s t)
    {T : Set ℂ} (hc : IsPreconnected T) (hT : T ⊆ Surface.inner F \ (closedInner I ∪ P ∪ Q)) :
    ∃ k, T ⊆ Surface.inner (K.boundary k) := by
  have h₀ := (K.boundary_jordan false).elim fun f => (isJordanParts f).isOpen_inner
  have h₁ := (K.boundary_jordan true).elim fun f => (isJordanParts f).isOpen_inner
  obtain ⟨k, hk⟩ := preconnected_choice hc h₀ h₁ K.inside_disjoint (K.inside_cover ▸ hT)
  exact ⟨k, by cases k <;> exact hk⟩

theorem inter_outer (K : AnnularSectorPartition F I P Q a b s t) (k : Bool)
    (hIF : I ⊆ Surface.inner F)
    (hPF : P ∩ F = {a}) (hQF : Q ∩ F = {b}) :
    closedInner (K.boundary k) ∩ F = K.outerArc k := by
  refine subset_antisymm ?_ (fun z hz => ⟨Or.inr (Or.inl hz), K.outerArc_subset k hz⟩)
  rintro z ⟨hz | (hz | (hz | hz) | hz), hzF⟩
  · exact ((K.inside_subset k hz).1.1 hzF).elim
  · exact hz
  · have he := mem_singleton_iff.1 (hPF ▸ (show z ∈ P ∩ F from ⟨hz, hzF⟩))
    exact he.symm ▸ (K.outer_line k).left_mem
  · exact ((hIF (K.innerArc_subset k hz)).1 hzF).elim
  · have he := mem_singleton_iff.1 (hQF ▸ (show z ∈ Q ∩ F from ⟨hz, hzF⟩))
    exact he.symm ▸ (K.outer_line k).right_mem

theorem inter_inner (K : AnnularSectorPartition F I P Q a b s t) (k : Bool)
    (hIF : I ⊆ Surface.inner F) (hPI : P ∩ I = {s}) (hQI : Q ∩ I = {t}) :
    closedInner (K.boundary k) ∩ I = K.innerArc k := by
  refine subset_antisymm ?_ (fun z hz => ⟨Or.inr (Or.inr (Or.inl (Or.inr hz))),
    K.innerArc_subset k hz⟩)
  rintro z ⟨hz | (hz | (hz | hz) | hz), hzI⟩
  · exact ((K.inside_subset k hz).2 (Or.inl (Or.inl (Or.inr hzI)))).elim
  · exact ((hIF hzI).1 (K.outerArc_subset k hz)).elim
  · have he := mem_singleton_iff.1 (hPI ▸ (show z ∈ P ∩ I from ⟨hz, hzI⟩))
    exact he.symm ▸ (K.inner_line k).left_mem
  · exact hz
  · have he := mem_singleton_iff.1 (hQI ▸ (show z ∈ Q ∩ I from ⟨hz, hzI⟩))
    exact he.symm ▸ (K.inner_line k).right_mem

/-- The ends of a third proper rung are on the arcs of the sector
containing its open part. -/
theorem rung_lies_in_sector (K : AnnularSectorPartition F I P Q a b s t)
    {R : Set ℂ} {u v : ℂ} (hR : IsLineWithEnds R u v)
    (hProper : R \ {u, v} ⊆ Surface.inner F \ closedInner I)
    (hRP : Disjoint R P) (hRQ : Disjoint R Q) :
    ∃ k, R \ {u, v} ⊆ Surface.inner (K.boundary k) ∧ R ⊆ closedInner (K.boundary k) := by
  obtain ⟨k, hk⟩ := K.preconnected_lies_in_sector (IsLineWithEnds.preconnected_openArc hR)
    (fun z hz => ⟨(hProper hz).1, fun h => h.elim
      (fun h' => h'.elim (hProper hz).2 (disjoint_left.1 hRP hz.1))
      (disjoint_left.1 hRQ hz.1)⟩)
  obtain ⟨φ⟩ := K.boundary_jordan k
  refine ⟨k, hk, (IsLineWithEnds.subset_closure_openArc hR).trans ?_⟩
  change closure (R \ {u, v}) ⊆ Surface.inner (sectorBoundary _ _ P Q) ∪ sectorBoundary _ _ P Q
  rw [← (isJordanParts φ).closure_inner]
  exact closure_mono hk

end AnnularSectorPartition

end Paper2.ExtGST
