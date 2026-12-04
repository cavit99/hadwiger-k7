module

public import GraphMinor.GM12.Section2DiscChordSplit
public import GraphMinor.GM14.DiscSlope
public import GraphMinor.GM07.CylinderGrid
public import Paper2.ExtTW2022.GroundedBlockPaths
import GraphMinor.GM07.CuffOrder
import GraphMinor.GM07.CuffGrid
import GraphMinor.GM09.ArcSides
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM11.Section88
import GraphMinor.GM14.Section7b
import GraphMinor.Surface.ArcTools
import GraphMinor.Surface.ChartCells
import GraphMinor.Surface.DiscUnion
import GraphMinor.Surface.Fan
import Paper2.Surfaces.TWCrop
import Paper2.ExtTW2022.BoundaryAlternation

public section

namespace Paper2.ExtTW2022

open GraphMinor Surface Set

private theorem eq_of_discBd_eq_in_disc {S : Type} [TopologicalSpace S]
    {E D D' : Set S} (hE : IsClosedDisc E) (hD : IsClosedDisc D)
    (hD' : IsClosedDisc D') (hDE : D ⊆ E) (hD'E : D' ⊆ E)
    (hBd : discBd D' = discBd D) : D' = D := by
  obtain ⟨_, _, hUnique⟩ := disc_oArc E (discBd D) hE
    ((discBd_subset D).trans hDE) hD.isOArc_discBd
  exact (hUnique D' hD'E hD' hBd).trans (hUnique D hDE hD rfl).symm

private theorem split_into_prescribed_discs {S : Type} [TopologicalSpace S] [T2Space S]
    {E D D₁ D₂ A L M : Set S} {a b : S} (hE : IsClosedDisc E) (hDE : D ⊆ E)
    (hD₁E : D₁ ⊆ E) (hD₂E : D₂ ⊆ E) (hD : IsClosedDisc D)
    (hD₁ : IsClosedDisc D₁) (hD₂ : IsClosedDisc D₂) (hab : a ≠ b)
    (hA : IsLineWithEnds A a b) (hL : IsLineWithEnds L a b) (hM : IsLineWithEnds M a b)
    (hAL : A ∩ L = {a, b}) (hAM : A ∩ M = {a, b}) (hLM : L ∩ M = {a, b})
    (hBd : discBd D = L ∪ M) (hBd₁ : discBd D₁ = L ∪ A) (hBd₂ : discBd D₂ = M ∪ A)
    (hAD : A ⊆ D) : D = D₁ ∪ D₂ := by
  obtain ⟨F₁, F₂, hF₁, hF₂, hUnion, hb₁, hb₂⟩ :=
    GM12.disc_split_with_boundary_arcs hD hA hL hM hLM hAL hAM hBd hAD hab
  have hFE : F₁ ∪ F₂ ⊆ E := hUnion.symm ▸ hDE
  have he₁ := eq_of_discBd_eq_in_disc hE hD₁ hF₁ hD₁E
    (subset_union_left.trans hFE) (hb₁.trans hBd₁.symm)
  have he₂ := eq_of_discBd_eq_in_disc hE hD₂ hF₂ hD₂E
    (subset_union_right.trans hFE) (hb₂.trans hBd₂.symm)
  exact hUnion.symm.trans (by rw [he₁, he₂])

/-- Replacing one side of a circle by an arc with the same ends preserves
the bounded disc away from the disc between the old and new arcs. All
three discs use their insides in the same ambient disc. -/
theorem exists_closed_disc_of_arc_splice {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {E D F A L M : Set S} {a b : S} (hab : a ≠ b)
    (hE : IsClosedDisc E) (hD : IsClosedDisc D) (hF : IsClosedDisc F)
    (hDE : D ⊆ E) (hFE : F ⊆ E)
    (hA : IsLineWithEnds A a b) (hL : IsLineWithEnds L a b) (hM : IsLineWithEnds M a b)
    (hAL : A ∩ L = {a, b}) (hAM : A ∩ M = {a, b}) (hLM : L ∩ M = {a, b})
    (hBdD : discBd D = A ∪ L) (hBdF : discBd F = L ∪ M) :
    ∃ D' : Set S, IsClosedDisc D' ∧ D' ⊆ E ∧ discBd D' = A ∪ M ∧
      ∀ z ∉ F, z ∈ D' ↔ z ∈ D := by
  have hE' : A ∪ M ⊆ E := union_subset
    (subset_union_left.trans ((hBdD ▸ discBd_subset D).trans hDE))
    (subset_union_right.trans ((hBdF ▸ discBd_subset F).trans hFE))
  obtain ⟨D', ⟨hD'E, hD', hBdD', _⟩, _⟩ := disc_oArc E (A ∪ M) hE hE'
    (GM14.isOArc_union hA hM hAM.subset)
  have hLA : L ∩ A = {a, b} := (inter_comm _ _).trans hAL
  have hMA : M ∩ A = {a, b} := (inter_comm _ _).trans hAM
  have hML : M ∩ L = {a, b} := (inter_comm _ _).trans hLM
  have hu : D = D' ∪ F ∨ D' = F ∪ D ∨ F = D ∪ D' := by
    by_cases hMD : M ⊆ D
    · exact Or.inl (split_into_prescribed_discs hE hDE hD'E hFE hD hD' hF hab
        hM hA hL hMA hML hAL hBdD hBdD' hBdF hMD)
    by_cases hLD' : L ⊆ D'
    · exact Or.inr (Or.inl (split_into_prescribed_discs hE hD'E hFE hDE hD' hF hD hab
        hL hM hA hLM hLA hMA (hBdD'.trans (union_comm _ _))
        (hBdF.trans (union_comm _ _)) hBdD hLD'))
    by_cases hAF : A ⊆ F
    · exact Or.inr (Or.inr (split_into_prescribed_discs hE hFE hDE hD'E hF hD hD' hab
        hA hL hM hAL hAM hLM hBdF (hBdD.trans (union_comm _ _))
        (hBdD'.trans (union_comm _ _)) hAF))
    obtain ⟨hUnion, hBdUnion, hNe⟩ := GM14.theta_disc_union hS hM hL hA hML hLA hAM
      hD hD' hF
      ((GM14.IsClosedDisc.frontier_eq_discBd hS hD).trans (hBdD.trans (union_comm _ _)))
      ((GM14.IsClosedDisc.frontier_eq_discBd hS hD').trans hBdD')
      ((GM14.IsClosedDisc.frontier_eq_discBd hS hF).trans (hBdF.trans (union_comm _ _))) hMD hLD' hAF
    exact (hNe (eq_of_discBd_eq_in_disc hE hF hUnion hFE (union_subset hDE hD'E) hBdUnion)).elim
  refine ⟨D', hD', hD'E, hBdD', fun z hz => ?_⟩
  rcases hu with he | he | he
  · rw [he, mem_union, or_iff_left hz]
  · rw [he, mem_union, or_iff_right hz]
  · rw [he, mem_union, not_or] at hz
    exact iff_of_false hz.2 hz.1

/-- Two closed arcs covering a circle have the same ends when the first
arc meets the second only at those ends. -/
theorem isLineWithEnds_of_circle_complement {S : Type} [TopologicalSpace S] [T2Space S]
    {B L : Set S} {a b : S} (hB : IsClosed B) (hL : IsLineWithEnds L a b)
    (hab : a ≠ b) (hCircle : IsOArc (B ∪ L)) (hMeet : L ∩ B ⊆ {a, b}) :
    IsLineWithEnds B a b := by
  obtain ⟨A, hLine, hUnion, hEnds⟩ := GM07.exists_other_arc hCircle hL subset_union_right hab
  have hSub : A \ {a, b} ⊆ B := by
    intro x hx
    have hx' : x ∈ B ∪ L := hUnion ▸ Or.inr hx.1
    exact hx'.resolve_right fun hxL => hx.2 (hEnds ▸ ⟨hxL, hx.1⟩)
  have he : A = B := by
    refine Subset.antisymm (hLine.subset_closure_diff.trans (closure_minimal hSub hB)) ?_
    intro x hx
    have hx' : x ∈ L ∪ A := hUnion.symm ▸ Or.inl hx
    by_cases hxL : x ∈ L
    · exact (hEnds.symm ▸ hMeet ⟨hxL, hx⟩ : x ∈ L ∩ A).2
    · exact hx'.resolve_left hxL
  exact he ▸ hLine

/-- Perform finitely many arc replacements on a circle. The arcs for
different replacements can meet only at common ends, in either choice.
An unchanged arc requires no replacement disc. Membership in the bounded disc is preserved outside the replacement discs. -/
theorem exists_closed_disc_of_selective_arc_replacements {S ι : Type} [TopologicalSpace S] [T2Space S]
    [Fintype ι] (hS : IsClosedSurface S) {E D : Set S} (hE : IsClosedDisc E)
    (hD : IsClosedDisc D) (hDE : D ⊆ E) (L M F : ι → Set S) (a b : ι → S)
    (hne : ∀ i, a i ≠ b i)
    (hL : ∀ i, IsLineWithEnds (L i) (a i) (b i)) (hM : ∀ i, IsLineWithEnds (M i) (a i) (b i))
    (hMeet : ∀ ⦃i j⦄, i ≠ j → (L i ∪ M i) ∩ (L j ∪ M j) ⊆ {a i, b i})
    (hPatch : ∀ i, L i = M i ∨
      L i ∩ M i = {a i, b i} ∧ IsClosedDisc (F i) ∧ F i ⊆ E ∧ discBd (F i) = L i ∪ M i)
    (hBdD : discBd D = ⋃ i, L i) :
    ∃ D' : Set S, IsClosedDisc D' ∧ D' ⊆ E ∧ discBd D' = ⋃ i, M i ∧
      ∀ z ∉ ⋃ i, F i, z ∈ D' ↔ z ∈ D := by
  classical
  let pick (T : Finset ι) (i : ι) := if i ∈ T then M i else L i
  have hPick (T : Finset ι) (i : ι) : IsLineWithEnds (pick T i) (a i) (b i) := by
    by_cases hi : i ∈ T
    · simpa [pick, hi] using hM i
    · simpa [pick, hi] using hL i
  have hPickSub (T : Finset ι) (i : ι) : pick T i ⊆ L i ∪ M i := by
    by_cases hi : i ∈ T
    · rw [show pick T i = M i from ite_eq_left hi]
      exact subset_union_right
    · rw [show pick T i = L i from ite_eq_right hi]
      exact subset_union_left
  have hAux (T : Finset ι) : ∃ D' : Set S, IsClosedDisc D' ∧ D' ⊆ E ∧
      discBd D' = ⋃ i, pick T i ∧ ∀ z ∉ ⋃ i, F i, z ∈ D' ↔ z ∈ D := by
    induction T using Finset.induction_on with
    | empty => exact ⟨D, hD, hDE, by simpa [pick] using hBdD,
        fun _ _ => Iff.rfl⟩
    | @insert i T hi ih =>
      obtain ⟨D₀, hD₀, hD₀E, hBd₀, hAgree₀⟩ := ih
      rcases hPatch i with he | ⟨hSelf, hF, hFE, hBdF⟩
      · refine ⟨D₀, hD₀, hD₀E, hBd₀.trans ?_, hAgree₀⟩
        congr 1
        funext j
        by_cases hj : j = i
        · subst j
          simp [pick, hi, he]
        · simp [pick, hj]
      let B : Set S := ⋃ j : {j // j ≠ i}, pick T j.val
      have hB : IsClosed B := isClosed_iUnion_of_finite fun j => (hPick T j.val).isCompact.isClosed
      have hOld : discBd D₀ = B ∪ L i := by
        rw [hBd₀]
        ext z
        constructor
        · rintro hz
          obtain ⟨j, hzj⟩ := mem_iUnion.mp hz
          rcases eq_or_ne j i with rfl | hj
          · exact Or.inr (by simpa [pick, hi] using hzj)
          · exact Or.inl (mem_iUnion.mpr ⟨⟨j, hj⟩, hzj⟩)
        · rintro (hz | hz)
          · obtain ⟨j, hzj⟩ := mem_iUnion.mp hz
            exact mem_iUnion.mpr ⟨j.val, hzj⟩
          · exact mem_iUnion.mpr ⟨i, by simpa [pick, hi] using hz⟩
      have hSide : (L i ∪ M i) ∩ B ⊆ {a i, b i} := by
        rintro z ⟨hz, hzB⟩
        obtain ⟨j, hzj⟩ := mem_iUnion.mp hzB
        exact hMeet j.property.symm ⟨hz, hPickSub T j.val hzj⟩
      have hBLine := isLineWithEnds_of_circle_complement hB (hL i) (hne i)
        (hOld ▸ hD₀.isOArc_discBd) (fun z hz => hSide ⟨Or.inl hz.1, hz.2⟩)
      have hCap {K : Set S} (hK : IsLineWithEnds K (a i) (b i)) (hSub : K ⊆ L i ∪ M i) :
          B ∩ K = {a i, b i} := by
        refine Subset.antisymm (fun z hz => hSide ⟨hSub hz.2, hz.1⟩) ?_
        rintro z (rfl | rfl)
        · exact ⟨hBLine.left_mem, hK.left_mem⟩
        · exact ⟨hBLine.right_mem, hK.right_mem⟩
      obtain ⟨D₁, hD₁, hD₁E, hBd₁, hAgree₁⟩ := exists_closed_disc_of_arc_splice hS (hne i)
        hE hD₀ hF hD₀E hFE hBLine (hL i) (hM i)
        (hCap (hL i) subset_union_left) (hCap (hM i) subset_union_right) hSelf hOld hBdF
      have hNew : discBd D₁ = ⋃ j, pick (insert i T) j := by
        rw [hBd₁]
        ext z
        constructor
        · rintro (hz | hz)
          · obtain ⟨j, hzj⟩ := mem_iUnion.mp hz
            refine mem_iUnion.mpr ⟨j.val, ?_⟩
            simpa only [pick, Finset.mem_insert, j.property, false_or] using hzj
          · exact mem_iUnion.mpr ⟨i, by simpa [pick] using hz⟩
        · rintro hz
          obtain ⟨j, hzj⟩ := mem_iUnion.mp hz
          rcases eq_or_ne j i with rfl | hj
          · exact Or.inr (by simpa [pick] using hzj)
          · refine Or.inl (mem_iUnion.mpr ⟨⟨j, hj⟩, ?_⟩)
            simpa only [pick, Finset.mem_insert, hj, false_or] using hzj
      exact ⟨D₁, hD₁, hD₁E, hNew, fun z hz =>
        (hAgree₁ z (fun hz' => hz (mem_iUnion.mpr ⟨i, hz'⟩))).trans (hAgree₀ z hz)⟩
  obtain ⟨D', hD', hD'E, hBdD', hAgree⟩ := hAux Finset.univ
  exact ⟨D', hD', hD'E, by simpa [pick] using hBdD', hAgree⟩

/-- Replace every boundary arc using a specified disc between the two arcs. -/
theorem exists_closed_disc_of_arc_replacements {S ι : Type} [TopologicalSpace S] [T2Space S]
    [Fintype ι] (hS : IsClosedSurface S) {E D : Set S} (hE : IsClosedDisc E)
    (hD : IsClosedDisc D) (hDE : D ⊆ E) (L M F : ι → Set S) (a b : ι → S)
    (hne : ∀ i, a i ≠ b i)
    (hL : ∀ i, IsLineWithEnds (L i) (a i) (b i)) (hM : ∀ i, IsLineWithEnds (M i) (a i) (b i))
    (hSelf : ∀ i, (L i ∩ M i) = {a i, b i})
    (hMeet : ∀ ⦃i j⦄, i ≠ j → (L i ∪ M i) ∩ (L j ∪ M j) ⊆ {a i, b i})
    (hF : ∀ i, IsClosedDisc (F i)) (hFE : ∀ i, F i ⊆ E)
    (hBdF : ∀ i, discBd (F i) = L i ∪ M i) (hBdD : discBd D = ⋃ i, L i) :
    ∃ D' : Set S, IsClosedDisc D' ∧ D' ⊆ E ∧ discBd D' = ⋃ i, M i ∧
      ∀ z ∉ ⋃ i, F i, z ∈ D' ↔ z ∈ D :=
  exists_closed_disc_of_selective_arc_replacements hS hE hD hDE L M F a b hne hL hM hMeet
    (fun i => Or.inr ⟨hSelf i, hF i, hFE i, hBdF i⟩) hBdD

open Paper2.Surfaces SimpleGraph

/-- The arcs of the embedded graph cycle bound a disc surrounding the
vortex if the trace surrounds it. Each trace arc is replaced across its
cell and shift strip. The intersection hypothesis expresses that the
mixed cycles use their original junctions. -/
theorem exists_disc_surrounding_vortex_of_grounded_arcs {S V : Type}
    [TopologicalSpace S] [T2Space S] {G : SimpleGraph V} {Ω : GM09.CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) {D : Set S} (hD : IsClosedDisc D) (hDE : D ⊆ R.rendition.disk)
    (hVD : R.vortex ⊆ D) (hBd : discBd D = C.trace) (M : Fin C.blocks → Set S)
    (hM : ∀ i, IsLineWithEnds (M i) (R.point (C.junction i)) (R.point (C.junction (C.next i))))
    (hIn : ∀ i, M i ⊆ C.cell i)
    (hMeet : ∀ ⦃i j⦄, i ≠ j → (C.arc i ∪ M i) ∩ (C.arc j ∪ M j) ⊆
      {R.point (C.junction i), R.point (C.junction (C.next i))}) :
    ∃ D' : Set S, IsClosedDisc D' ∧ D' ⊆ R.rendition.disk ∧
      discBd D' = (⋃ i, M i) ∧ R.vortex ⊆ D' ∧
      ((discInt D' ∩ R.support) \ D) ⊆ (⋃ i, discInt (C.cell i)) := by
  let a (i : Fin C.blocks) := R.point (C.junction i)
  let b (i : Fin C.blocks) := R.point (C.junction (C.next i))
  have hne (i : Fin C.blocks) : a i ≠ b i := by
    obtain ⟨f, hf₀, hf₁⟩ := C.arc_ends i
    intro he
    exact zero_ne_one (f.injective (Subtype.ext (hf₀.trans (he.trans hf₁.symm))))
  have hSelf (i : Fin C.blocks) : C.arc i ∩ M i = {a i, b i} := by
    refine Subset.antisymm ((inter_subset_inter_right _ (hIn i)).trans
      (C.arc_off_cells i (C.cell i) (C.cell_mem i))) ?_
    rintro z (rfl | rfl)
    · exact ⟨(C.arc_ends i).left_mem, (hM i).left_mem⟩
    · exact ⟨(C.arc_ends i).right_mem, (hM i).right_mem⟩
  have hLens (i : Fin C.blocks) : ∃ F : Set S, IsClosedDisc F ∧ F ⊆ R.rendition.disk ∧
      discBd F = C.arc i ∪ M i ∧ Disjoint (discInt R.vortex) F ∧
      discInt F ∩ R.support ⊆ discInt (C.cell i) := by
    let B := C.cell i
    let A := closure (C.side i)
    have hB := R.rendition.dec.closedDisc B (C.cell_mem i)
    have hABd : A ⊆ discBd B := by
      obtain ⟨x, _, hx⟩ := C.side_component i
      refine closure_minimal ?_ (hB.isOArc_discBd.isCompact.isClosed)
      rw [hx]
      exact (connectedComponentIn_subset _ _).trans sdiff_subset
    have hAB := hABd.trans (discBd_subset B)
    obtain ⟨T, hT, hTE, hBdT, hOther, hPoints⟩ := C.shift i
    have hAT : A ⊆ T := subset_union_left.trans (hBdT ▸ discBd_subset T)
    have hBT : B ∩ T = A := by
      refine Subset.antisymm ?_ (subset_inter hAB hAT)
      rw [inter_comm]
      exact hOther B (C.cell_mem i)
    have hALine : IsLineWithEnds A (a i) (b i) :=
      isLineWithEnds_of_circle_complement isClosed_closure (C.arc_ends i) (hne i)
        (hBdT ▸ hT.isOArc_discBd)
        ((inter_subset_inter_right _ hAB).trans (C.arc_off_cells i B (C.cell_mem i)))
    obtain ⟨hBTDisc, hBTBd⟩ := disc_union B T A (a i) (b i) hB hT hALine hBT hABd
      (hBdT.symm ▸ subset_union_left)
    have hArc : C.arc i ⊆ T := fun _ hz => discBd_subset T (hBdT.symm ▸ Or.inr hz)
    obtain ⟨F, ⟨hFin, hF, hBdF, _⟩, _⟩ := disc_oArc (B ∪ T) (C.arc i ∪ M i) hBTDisc
      (union_subset (hArc.trans subset_union_right) ((hIn i).trans subset_union_left))
      (GM14.isOArc_union (C.arc_ends i) (hM i) (hSelf i).subset)
    have hOff : Disjoint (discInt R.vortex) B := by
      have hVB : R.vortex ≠ B := by
        intro he
        apply C.cell_small i
        rw [show C.cell i = R.vortex from he.symm]
        exact R.isVortex
      refine disjoint_left.mpr ?_
      intro z hzV hzB
      obtain ⟨v, rfl⟩ := R.rendition.dec.meet_vertices R.vortex_mem (C.cell_mem i) hVB ⟨hzV.1, hzB⟩
      exact R.rendition.dec.shared_cell_vertices hS R.vortex_mem (C.cell_mem i) hVB
        ⟨hzV.1, hzB⟩ _ R.vortex_mem hzV
    have hOffT : Disjoint (discInt R.vortex) T := disjoint_left.mpr fun _ hzV hzT =>
      disjoint_left.mp hOff hzV (hAB (hOther R.vortex R.vortex_mem ⟨hzT, hzV.1⟩))
    refine ⟨F, hF, hFin.trans (union_subset (R.rendition.cells_le B (C.cell_mem i)) hTE),
      hBdF, (hOff.union_right hOffT).mono_right hFin, ?_⟩
    rintro z ⟨hzF, hzS⟩
    have hzU : z ∈ discInt (B ∪ T) :=
      discInt_mono (fun p => (hS.2.2 p).isManifoldPoint) hF hFin hzF
    have hzT : z ∉ T := by
      intro hz
      have hzPt : z ∈ range R.point := by
        by_contra hn
        obtain ⟨e, hzE⟩ := mem_iUnion.mp ((show z ∈ range R.point ∪ ⋃ e, R.rendition.dec.drawing.line e from hzS).resolve_left hn)
        obtain ⟨K, hK, he⟩ := R.rendition.dec.edges_in_cells e
        exact hn (R.rendition.dec.boundary_vertices _ (C.cell_mem i)
          ⟨hABd (hOther K hK ⟨hz, (he ⟨hzE, hn⟩).1⟩), hzS⟩)
      rcases hPoints ⟨hz, hzPt⟩ with h | h
      · exact hzF.2 (hBdF.symm ▸ Or.inl (h.symm ▸ (C.arc_ends i).left_mem))
      · exact hzF.2 (hBdF.symm ▸ Or.inl (h.symm ▸ (C.arc_ends i).right_mem))
    refine ⟨hzU.1.resolve_right hzT, ?_⟩
    intro hzBd
    apply hzU.2
    rw [hBTBd]
    exact ⟨Or.inl hzBd, fun h => hzT (hAT h.1)⟩
  choose F hF hFE hBF hOff hInterior using hLens
  obtain ⟨D', hD', hD'E, hBdD', hAgree⟩ := exists_closed_disc_of_arc_replacements hS
    R.rendition.isDisc hD hDE C.arc M F a b hne C.arc_ends hM hSelf hMeet hF hFE hBF hBd
  refine ⟨D', hD', hD'E, hBdD', ?_, ?_⟩
  · apply (R.rendition.dec.closedDisc _ R.vortex_mem).subset_closure_discInt.trans
    refine closure_minimal ?_ hD'.isCompact.isClosed
    intro z hz
    have hNo : z ∉ ⋃ i, F i := fun h =>
      (mem_iUnion.mp h).elim fun i hi => disjoint_left.mp (hOff i) hz hi
    exact (hAgree z hNo).mpr (hVD hz.1)
  · rintro z ⟨⟨hzD', hzS⟩, hzD⟩
    have hzF : z ∈ ⋃ i, F i := Classical.byContradiction fun hn => hzD ((hAgree z hn).mp hzD'.1)
    obtain ⟨i, hi⟩ := mem_iUnion.mp hzF
    have hInt : z ∈ discInt (F i) := ⟨hi, fun h => by
      rw [hBF i] at h
      rcases h with h | h
      · exact hzD (discBd_subset _ (hBd.symm ▸ mem_iUnion.mpr ⟨i, h⟩))
      · exact hzD'.2 (hBdD'.symm ▸ mem_iUnion.mpr ⟨i, h⟩)⟩
    exact mem_iUnion.mpr ⟨i, hInterior i ⟨hInt, hzS⟩⟩

private theorem edge_arc_subset_walkDrawing {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (D : TWCrossingDrawing S G) {a b : V} (p : G.Walk a b)
    (e : G.edgeSet) (he : e.val ∈ p.edges) : D.line e ⊆ walkDrawing D p := by
  induction p with
  | nil => simp at he
  | @cons x y z hadj p ih =>
    rcases List.mem_cons.mp he with he | he
    · exact (Subtype.ext he : e = ⟨s(x, y), G.mem_edgeSet.mpr hadj⟩) ▸ subset_union_left
    · exact (ih he).trans subset_union_right

/-- A nonempty walk's drawing is the union of its edge arcs. -/
theorem mem_walkDrawing_iff_mem_edge_arc {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (D : TWCrossingDrawing S G) {a b : V} (p : G.Walk a b)
    (hp : ¬ p.Nil) {z : S} : z ∈ walkDrawing D p ↔
      ∃ e : G.edgeSet, e.val ∈ p.edges ∧ z ∈ D.line e := by
  refine ⟨?_, fun ⟨e, he, hz⟩ => edge_arc_subset_walkDrawing D p e he hz⟩
  intro hz
  rcases mem_walkDrawing D p hz with ⟨v, hv, rfl⟩ | he
  · obtain ⟨e, he, hv⟩ := (p.mem_support_iff_exists_mem_edges_of_not_nil hp).mp hv
    let f : G.edgeSet := ⟨e, p.edges_subset_edgeSet he⟩
    exact ⟨f, he, (D.line_vertices f v).mpr hv⟩
  · exact he

private theorem support_of_point_mem_walkDrawing {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (D : TWCrossingDrawing S G) {a b v : V} (p : G.Walk a b)
    (hv : D.point v ∈ walkDrawing D p) : v ∈ p.support := by
  rcases mem_walkDrawing D p hv with ⟨u, hu, he⟩ | ⟨e, he, hv⟩
  · exact D.point.injective he ▸ hu
  · exact Walk.mem_support_of_mem_edges he ((D.line_vertices e v).mp hv)

/-- The drawing of a nonempty simple path using exterior edges is a line. -/
theorem isLineWithEnds_of_exterior_path {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (hClean : HasCleanCells R) {a b : V} (p : G.Walk a b) (hp : p.IsPath) (hNot : ¬ p.Nil)
    (hOff : ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ p.edges) :
    IsLineWithEnds (walkDrawing R.rendition.dec.drawing p) (R.point a) (R.point b) := by
  let D := R.rendition.dec.drawing
  induction p with
  | nil => exact (hNot Walk.Nil.nil).elim
  | @cons x y z adj p ih =>
    let e : G.edgeSet := ⟨s(x, y), G.mem_edgeSet.mpr adj⟩
    have hLine := D.ends e (x := x) (y := y) rfl
    by_cases hNil : p.Nil
    · cases hNil
      change IsLineWithEnds (D.line e ∪ {D.point y}) (D.point x) (D.point y)
      rwa [union_eq_left.mpr (singleton_subset_iff.mpr hLine.right_mem)]
    have hx : x ∉ p.support := (List.nodup_cons.mp hp.support_nodup).1
    have hTail := ih hp.of_cons hNil (fun f hf hf' => hOff f hf (List.mem_cons_of_mem _ hf'))
    have hCap : D.line e ∩ walkDrawing D p = {D.point y} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hLine.right_mem, (walkDrawing_properties D p).1⟩)
      rintro w ⟨hw, hwp⟩
      by_cases hv : w ∈ range D.point
      · obtain ⟨v, rfl⟩ := hv
        rcases Sym2.mem_iff.mp ((D.line_vertices e v).mp hw) with rfl | rfl
        · exact (hx (support_of_point_mem_walkDrawing D p hwp)).elim
        · exact mem_singleton _
      obtain ⟨f, hf, hwf⟩ := (mem_walkDrawing_iff_mem_edge_arc D p hNil).mp hwp
      have hef : e ≠ f := by
        rintro rfl
        exact hx (Walk.mem_support_of_mem_edges hf (Sym2.mem_iff.mpr (Or.inl rfl)))
      exact (hOff e (crossing_edges_mem_vortex hClean hef hw hwf hv).1 (List.mem_cons_self)).elim
    exact IsLineWithEnds.union hLine hTail hCap

/-- The graph drawing of a clean grounded cycle whose trace surrounds the
vortex also bounds a disc surrounding the vortex. -/
theorem exists_disc_of_drawn_grounded_cycle {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V} (hS : IsClosedSurface S)
    {R : TWCylindricalRendition (S := S) G Ω} (hClean : HasCleanCells R)
    (C : R.GroundedCycle) {Δ : Set S} (hΔ : IsClosedDisc Δ) (hΔE : Δ ⊆ R.rendition.disk)
    (hVΔ : R.vortex ⊆ Δ) (hBd : discBd Δ = C.trace) :
    ∃ Δ' : Set S, IsClosedDisc Δ' ∧ Δ' ⊆ R.rendition.disk ∧
      discBd Δ' = walkDrawing R.rendition.dec.drawing C.cycle ∧ R.vortex ⊆ Δ' ∧
      ((discInt Δ' ∩ R.support) \ Δ) ⊆ (⋃ i, discInt (C.cell i)) := by
  let D := R.rendition.dec.drawing
  let M (i : Fin C.blocks) := walkDrawing D (C.path i)
  have hNot (i : Fin C.blocks) : ¬ (C.path i).Nil := fun h => (C.path_nonempty i).ne' h.length_eq_zero
  obtain ⟨hPath, hJ, hVtx⟩ := grounded_block_path_properties C
  have hE : (C.cycle.darts.map Dart.edge).Nodup :=
    (C.cycle.edges_eq_map_darts) ▸ C.isCycle.isTrail.edges_nodup
  obtain ⟨_, hEdgeDis⟩ := grounded_block_lists C Dart.edge hE
  have hOff (i : Fin C.blocks) (e : G.edgeSet) (he : e.val ∈ (C.path i).edges) :
      e ∉ R.rendition.dec.cellEdges R.vortex := by
    intro hV
    have hNe : C.cell i ≠ R.vortex := fun heq => C.cell_small i (heq.symm ▸ R.isVortex)
    obtain ⟨⟨a, b⟩, hab⟩ := e
    let e : G.edgeSet := ⟨s(a, b), hab⟩
    obtain ⟨p, hp, hpOff⟩ := (D.ends e rfl).nonempty_sdiff
    obtain ⟨v, rfl⟩ := R.rendition.dec.meet_vertices (C.cell_mem i) R.vortex_mem hNe
      ⟨C.path_in_cell i e he hp, hV hp⟩
    exact hpOff ((Sym2.mem_iff.mp ((D.line_vertices e v).mp hp)).imp
      (congrArg D.point) (congrArg D.point))
  have hIn (i : Fin C.blocks) : M i ⊆ C.cell i := by
    intro p hp
    obtain ⟨e, he, hp⟩ := (mem_walkDrawing_iff_mem_edge_arc D (C.path i) (hNot i)).mp hp
    exact C.path_in_cell i e he hp
  have hMeet {i j : Fin C.blocks} (hij : i ≠ j) : (C.arc i ∪ M i) ∩ (C.arc j ∪ M j) ⊆
      {R.point (C.junction i), R.point (C.junction (C.next i))} := by
    rintro p ⟨hi | hi, hj | hj⟩
    · exact (C.arc_intersections hij ⟨hi, hj⟩).1
    · exact C.arc_off_cells i (C.cell j) (C.cell_mem j) ⟨hi, hIn j hj⟩
    · rcases C.arc_off_cells j (C.cell i) (C.cell_mem i) ⟨hj, hIn i hi⟩ with he | he
      · rw [he] at hi ⊢
        exact hJ i j (support_of_point_mem_walkDrawing D (C.path i) hi)
      · rw [he] at hi ⊢
        exact hJ i (C.next j) (support_of_point_mem_walkDrawing D (C.path i) hi)
    · by_cases hv : p ∈ range D.point
      · obtain ⟨v, rfl⟩ := hv
        exact hVtx hij (support_of_point_mem_walkDrawing D (C.path i) hi)
          (support_of_point_mem_walkDrawing D (C.path j) hj)
      · obtain ⟨e, he, hp⟩ := (mem_walkDrawing_iff_mem_edge_arc D (C.path i) (hNot i)).mp hi
        obtain ⟨f, hf, hq⟩ := (mem_walkDrawing_iff_mem_edge_arc D (C.path j) (hNot j)).mp hj
        have hef : e ≠ f := by
          rintro rfl
          exact List.disjoint_left.mp (hEdgeDis hij)
            ((C.path i).edges_eq_map_darts ▸ he) ((C.path j).edges_eq_map_darts ▸ hf)
        exact (hOff i e he (crossing_edges_mem_vortex hClean hef hp hq hv).1).elim
  obtain ⟨Δ', hΔ', hΔ'E, hBd', hVΔ', hInterior⟩ := exists_disc_surrounding_vortex_of_grounded_arcs hS C
    hΔ hΔE hVΔ hBd M (fun i => isLineWithEnds_of_exterior_path hClean (C.path i) (hPath i)
      (hNot i) (fun e hV he => hOff i e he hV)) hIn (fun {_ _} h => hMeet h)
  refine ⟨Δ', hΔ', hΔ'E, hBd'.trans ?_, hVΔ', hInterior⟩
  ext p
  constructor
  · intro hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    obtain ⟨e, he, hp⟩ := (mem_walkDrawing_iff_mem_edge_arc D (C.path i) (hNot i)).mp hi
    exact edge_arc_subset_walkDrawing D C.cycle e ((C.mem_edges_iff e.val).mpr ⟨i, he⟩) hp
  · intro hp
    obtain ⟨e, he, hp⟩ := (mem_walkDrawing_iff_mem_edge_arc D C.cycle C.isCycle.not_nil).mp hp
    obtain ⟨i, hi⟩ := (C.mem_edges_iff e.val).mp he
    exact mem_iUnion.mpr ⟨i, edge_arc_subset_walkDrawing D (C.path i) e hi hp⟩

private theorem meets_discBd_between_caps {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {D I O A : Set S} (hD : IsClosedDisc D) (hO : IsClosedDisc O)
    (hI : I ⊆ D) (hO' : Disjoint (discInt O) D) (hA : IsPreconnected A)
    (hAI : (A ∩ I).Nonempty) (hAO : (A ∩ O).Nonempty) : (A ∩ discBd D).Nonempty := by
  have hMan (x : S) := (hS.2.2 x).isManifoldPoint
  have hNo : O ⊆ (discInt D)ᶜ := hO.subset_closure_discInt.trans
    (closure_minimal (fun _ hO hD => disjoint_left.mp hO' hO hD.1)
      (hD.isOpen_discInt hMan).isClosed_compl)
  by_contra h
  have hh : Disjoint A (discBd D) := disjoint_iff_inter_eq_empty.mpr
    (not_nonempty_iff_eq_empty.mp h)
  rcases hD.side hMan hA hh with hin | hout
  · obtain ⟨z, hz, hzO⟩ := hAO
    exact hNo hzO (hin hz)
  · obtain ⟨z, hz, hzI⟩ := hAI
    exact disjoint_left.mp hout hz (hI hzI)

private theorem line_avoids_discInt_of_subsingleton_contacts {S : Type} [TopologicalSpace S]
    [T2Space S] (hman : ∀ x : S, IsManifoldPoint x) {D L : Set S} (hD : IsClosedDisc D)
    {a b : S} (hL : IsLineWithEnds L a b) (ha : a ∉ discInt D) (hb : b ∉ discInt D)
    (hContacts : (L ∩ discBd D).Subsingleton) : Disjoint L (discInt D) := by
  have hSide {X : Set S} {x : S} (hx : x ∈ X) (hxD : x ∉ discInt D) (hX : IsPreconnected X)
      (hOff : Disjoint X (discBd D)) : Disjoint X D :=
    (hD.side hman hX hOff).resolve_left (fun h => hxD (h hx))
  by_cases hMeet : (L ∩ discBd D).Nonempty
  · obtain ⟨q, hqL, hqBd⟩ := hMeet
    have hOff : Disjoint (L \ {q}) (discBd D) := disjoint_left.mpr fun x hx hxBd =>
      hx.2 (hContacts ⟨hx.1, hxBd⟩ ⟨hqL, hqBd⟩)
    have hne : a ≠ b := by
      obtain ⟨f, hf₀, hf₁⟩ := hL
      exact fun h => zero_ne_one (f.injective (Subtype.ext (hf₀.trans (h.trans hf₁.symm))))
    have hMain : Disjoint (L \ {q}) D := by
      rcases eq_or_ne q a with rfl | hqa
      · exact hSide ⟨hL.right_mem, hne.symm⟩ hb hL.isPreconnected_diff_left hOff
      rcases eq_or_ne q b with rfl | hqb
      · exact hSide ⟨hL.left_mem, hne⟩ ha hL.isPreconnected_diff_right hOff
      obtain ⟨L₁, L₂, h₁, h₂, hUnion, _⟩ := hL.split hqL hqa hqb
      have hOff₁ : L₁ \ {q} ⊆ L \ {q} := fun _ hx => ⟨hUnion ▸ Or.inl hx.1, hx.2⟩
      have hOff₂ : L₂ \ {q} ⊆ L \ {q} := fun _ hx => ⟨hUnion ▸ Or.inr hx.1, hx.2⟩
      have hd₁ := hSide (show a ∈ L₁ \ {q} from ⟨h₁.left_mem, hqa.symm⟩) ha
        h₁.isPreconnected_diff_right (hOff.mono_left hOff₁)
      have hd₂ := hSide (show b ∈ L₂ \ {q} from ⟨h₂.right_mem, hqb.symm⟩) hb
        h₂.isPreconnected_diff_left (hOff.mono_left hOff₂)
      rw [← hUnion, union_sdiff_distrib]
      exact hd₁.union_left hd₂
    refine disjoint_left.mpr fun z hz hzd => ?_
    rcases eq_or_ne z q with rfl | hzq
    · exact hzd.2 hqBd
    · exact disjoint_left.mp hMain ⟨hz, hzq⟩ hzd.1
  · have hOff := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp hMeet)
    exact (hSide hL.left_mem ha hL.isPreconnected_self hOff).mono_right (discInt_subset _)

/-- A proper exterior line in the drawing that misses the virtual
trace of a grounded cycle misses the interior of its realised disc.
Each small cell of the cycle has at most one other contact available
to the line after the two block junctions are excluded. -/
theorem disjoint_realized_disc_interior_of_avoids_grounded_trace {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : GM09.CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) {D E A : Set S} (hD : IsClosedDisc D) (hDE : D ⊆ R.rendition.disk)
    (hBd : discBd D = C.trace) (hExtra : ((discInt E ∩ R.support) \ D) ⊆ ⋃ i, discInt (C.cell i))
    {a b : S} (hA : IsLineWithEnds A a b) (hAS : A ⊆ R.support)
    (ha : a ∈ discBd R.rendition.disk) (hb : b ∈ discBd R.rendition.disk)
    (hOff : Disjoint A C.trace) : Disjoint A (discInt E) := by
  have hman (p : S) : IsManifoldPoint p := (hS.2.2 p).isManifoldPoint
  have hOut : Disjoint A D := (hD.side hman hA.isPreconnected_self (hBd.symm ▸ hOff)).resolve_left
    (fun h => (discInt_mono hman hD hDE (h hA.left_mem)).2 ha)
  have hCell (i : Fin C.blocks) : Disjoint A (discInt (C.cell i)) := by
    let B := C.cell i
    let u := C.junction i
    let v := C.junction (C.next i)
    have hB := R.rendition.dec.closedDisc B (C.cell_mem i)
    have hBSub := R.rendition.cells_le B (C.cell_mem i)
    have hu := (C.arc_ends i).left_mem
    have hv := (C.arc_ends i).right_mem
    have huT : R.point u ∈ C.trace := mem_iUnion.mpr ⟨i, hu⟩
    have hvT : R.point v ∈ C.trace := mem_iUnion.mpr ⟨i, hv⟩
    have huNot : R.point u ∉ A := fun h => disjoint_left.mp hOff h huT
    have hvNot : R.point v ∉ A := fun h => disjoint_left.mp hOff h hvT
    have huv : u ≠ v := by
      obtain ⟨f, hf₀, hf₁⟩ := C.arc_ends i
      exact fun h => zero_ne_one (f.injective (Subtype.ext (hf₀.trans ((congrArg R.point h).trans hf₁.symm))))
    have huB : u ∈ R.rendition.dec.boundary B := grounded_block_ends_in_cell_boundary C i (Or.inl rfl)
    have hvB : v ∈ R.rendition.dec.boundary B := grounded_block_ends_in_cell_boundary C i (Or.inr rfl)
    refine line_avoids_discInt_of_subsingleton_contacts hman hB hA
      (fun h => (discInt_mono hman hB hBSub h).2 ha)
      (fun h => (discInt_mono hman hB hBSub h).2 hb) ?_
    rintro x ⟨hx, hxb⟩ y ⟨hy, hyb⟩
    obtain ⟨p, rfl⟩ := R.rendition.dec.boundary_vertices _ (C.cell_mem i) ⟨hxb, hAS hx⟩
    obtain ⟨q, rfl⟩ := R.rendition.dec.boundary_vertices _ (C.cell_mem i) ⟨hyb, hAS hy⟩
    by_contra hpq
    have hpu : p ≠ u := fun h => huNot (h ▸ hx)
    have hpv : p ≠ v := fun h => hvNot (h ▸ hx)
    have hqu : q ≠ u := fun h => huNot (h ▸ hy)
    have hqv : q ≠ v := fun h => hvNot (h ▸ hy)
    have hneq : p ≠ q := fun h => hpq (congrArg R.point h)
    have hs : ({p, q, u, v} : Set V) ⊆ R.rendition.dec.boundary B := by
      rintro _ (rfl | rfl | rfl | rfl)
      · exact hxb
      · exact hyb
      · exact huB
      · exact hvB
    have hn : ({p, q, u, v} : Set V).ncard = 4 := by
      simp [Set.ncard_insert_of_notMem, hpu, hpv, hqu, hqv, hneq, huv]
    apply C.cell_small i
    change 4 ≤ (R.rendition.dec.boundary B).ncard
    rw [← hn]
    exact ncard_le_ncard hs (Set.toFinite _)
  refine disjoint_left.mpr fun z hzA hzE => ?_
  obtain ⟨i, hi⟩ := mem_iUnion.mp (hExtra ⟨⟨hzE, hAS hzA⟩, fun h => disjoint_left.mp hOut hzA h⟩)
  exact disjoint_left.mp (hCell i) hzA hi

private theorem ncard_ge_of_disjoint_geometric_hits {S : Type} {r : ℕ} {A : Set S}
    (hA : A.Finite) (P : Fin r → Set S) (hDis : Pairwise fun i j => Disjoint (P i) (P j))
    (hHit : ∀ i, (P i ∩ A).Nonempty) : r ≤ A.ncard := by
  choose f hf using hHit
  have hInj : Function.Injective f := by
    intro i j he
    by_contra hne
    exact disjoint_left.mp (hDis hne) (hf i).1 (he.symm ▸ (hf j).1)
  have hLe := ncard_le_ncard (range_subset_iff.mpr fun i => (hf i).2 : range f ⊆ A) hA
  rwa [ncard_range_of_injective hInj, Nat.card_fin] at hLe

private theorem meets_discBd_from_rim {S : Type} [TopologicalSpace S] [T2Space S]
    (hman : ∀ x : S, IsManifoldPoint x) {D E A : Set S} (hD : IsClosedDisc D) (hDE : D ⊆ E)
    (hA : IsPreconnected A) (hIn : (A ∩ D).Nonempty) (hOut : (A ∩ discBd E).Nonempty) :
    (A ∩ discBd D).Nonempty := by
  by_contra h
  have hDis : Disjoint A (discBd D) := disjoint_iff_inter_eq_empty.mpr (not_nonempty_iff_eq_empty.mp h)
  rcases hD.side hman hA hDis with hin | hout
  · obtain ⟨x, hx, hxE⟩ := hOut
    exact (discInt_mono hman hD hDE (hin hx)).2 hxE
  · obtain ⟨x, hx, hxD⟩ := hIn
    exact disjoint_left.mp hout hx hxD

/-- Uncross the arms and rings in an annular drawing in the plane. The
inner portals keep their indices throughout the uncrossing. -/
theorem exists_plane_annular_grid_at_prescribed_portals (Γ : Drawing EuclideanPlane)
    {I O : Set EuclideanPlane} (hI : IsClosedDisc I) (hO : IsClosedDisc O) (hIO : I ⊆ discInt O)
    (hIΓ : Γ.IsNormal (discBd I)) (hOΓ : Γ.IsNormal (discBd O))
    {r s : ℕ} (port : Fin r ↪ EuclideanPlane) (hPort : Γ.V ∩ discBd I = range port)
    (P : Fin r → Set EuclideanPlane) (hPΓ : ∀ i, P i ⊆ Γ.U) (hP : ∀ i, IsPreconnected (P i))
    (hPDis : Pairwise fun i j => Disjoint (P i) (P j))
    (hPI : ∀ i, (P i ∩ I).Nonempty) (hPO : ∀ i, (P i ∩ discBd O).Nonempty)
    (D : Fin s → Set EuclideanPlane) (hD : ∀ j, IsClosedDisc (D j)) (hDI : ∀ j, I ⊆ D j)
    (hDO : ∀ j, D j ⊆ O) (hDΓ : ∀ j, discBd (D j) ⊆ Γ.U)
    (hDDis : Pairwise fun i j => Disjoint (discBd (D i)) (discBd (D j))) :
    ∃ (Q : Fin r → Drawing EuclideanPlane) (v : Fin r → EuclideanPlane)
      (B : Fin s → Drawing EuclideanPlane) (E : Fin s → Set EuclideanPlane),
      (∀ i, (Q i).IsSubdrawing Γ ∧ v i ∈ discBd O ∧ (Q i).IsPathBetween (port i) (v i) ∧
        (Q i).U ⊆ O \ discInt I) ∧ (Pairwise fun i j => Disjoint (Q i).V (Q j).V) ∧
      (∀ j, (B j).IsSubdrawing Γ ∧ (B j).IsCircuit ∧ IsClosedDisc (E j) ∧
        discBd (E j) = (B j).U ∧ I ⊆ E j ∧ E j ⊆ O) ∧ Monotone E ∧
      (Pairwise fun i j => Disjoint (B i).V (B j).V) ∧
      ∀ i j, ∃ (K : Drawing EuclideanPlane) (x y : EuclideanPlane), K.IsSubdrawing Γ ∧
        K.U = (Q i).U ∩ (B j).U ∧ K.V = (Q i).V ∩ (B j).V ∧ K.IsPathBetween x y := by
  have hi (F : Set EuclideanPlane) (hF : IsClosedDisc F) (hFI : I ⊆ F) (hFO : F ⊆ O)
      (hFΓ : Γ.IsNormal (discBd F)) : r ≤ (Γ.V ∩ discBd F).ncard := by
    apply ncard_ge_of_disjoint_geometric_hits (Γ.finite_V.subset inter_subset_left) P hPDis
    intro i
    obtain ⟨z, hz, hzF⟩ := meets_discBd_from_rim GM09.isManifoldPoint_plane hF hFO (hP i)
      ((hPI i).mono (inter_subset_inter_right _ hFI)) (hPO i)
    exact ⟨z, hz, hFΓ ⟨hzF, hPΓ i hz⟩, hzF⟩
  have hii (L : Set EuclideanPlane) (u v : EuclideanPlane) (hL : IsLineWithEnds L u v)
      (hu : u ∈ discBd I) (hv : v ∈ discBd O) (hNormal : Γ.IsNormal L) : s ≤ (Γ.V ∩ L).ncard := by
    apply ncard_ge_of_disjoint_geometric_hits (Γ.finite_V.subset inter_subset_left) _ hDDis
    intro j
    obtain ⟨z, hzL, hzD⟩ := meets_discBd_from_rim GM09.isManifoldPoint_plane (hD j) (hDO j)
      hL.isPreconnected_self ⟨u, hL.left_mem, hDI j (discBd_subset _ hu)⟩ ⟨v, hL.right_mem, hv⟩
    exact ⟨z, hzD, hNormal ⟨hzL, hDΓ j hzD⟩, hzL⟩
  obtain ⟨Q, u, v, B, E, hQ, hQDis, hB, hE, hBDis, hMeet⟩ :=
    GM07.exists_disc_grid GM09.isManifoldPoint_plane (j := id) Topology.IsClosedEmbedding.id
      (G := Γ) hI hO hIO (by rw [range_id]; exact subset_univ _)
      hIΓ hOΓ (fun x _ => GM09.isInteriorPoint_plane x) hi
      (fun L u v hL hu hv _ _ hN => hii L u v hL hu hv hN)
  have hu (i : Fin r) : u i ∈ (Q i).V := by
    obtain ⟨W, _, hV, _⟩ := (hQ i).2.2.2.1
    exact hV.symm ▸ W.start_mem_support
  have huI (i : Fin r) : u i ∈ range port := hPort ▸ ⟨(hQ i).1.1 (hu i), (hQ i).2.1⟩
  choose f hf using huI
  have hfInj : Function.Injective f := by
    intro i j he
    by_contra hne
    have he' : u i = u j := (hf i).symm.trans (he ▸ hf j)
    exact disjoint_left.mp (hQDis i j hne) (hu i) (he'.symm ▸ hu j)
  let e := Equiv.ofBijective f ⟨hfInj, Finite.surjective_of_injective hfInj⟩
  have hStart (i : Fin r) : u (e.symm i) = port i :=
    (hf _).symm.trans (congrArg port (e.apply_symm_apply i))
  refine ⟨Q ∘ e.symm, v ∘ e.symm, B, E, fun i => ?_,
    fun i j hne => hQDis _ _ (e.symm.injective.ne hne), ?_, hE,
    fun i j hne => hBDis i j hne, fun i j => hMeet (e.symm i) j⟩
  · obtain ⟨hSub, _, hEnd, hPath, hU⟩ := hQ (e.symm i)
    exact ⟨hSub, hEnd, hStart i ▸ hPath, by simpa only [image_id, Function.comp_apply] using hU⟩
  · intro j
    obtain ⟨hSub, hCirc, hEd, hBd, hIn, hOut⟩ := hB j
    exact ⟨hSub, hCirc, hEd, by simpa only [image_id] using hBd, hIn, hOut⟩

/-- Uncross an annular grid to make every row meet every column in a path.
If the inner cap exposes precisely the given portals, the new columns can
be indexed by their original portals. -/
theorem exists_annular_grid_at_prescribed_portals {S : Type} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) (hSphere : IsSphere S) (Γ : Drawing S)
    {I O : Set S} (hI : IsClosedDisc I) (hO : IsClosedDisc O) (hIO : Disjoint I O)
    (hIΓ : Γ.U ∩ I ⊆ Γ.V) (hOΓ : Γ.U ∩ O ⊆ Γ.V)
    (hOffI : Disjoint Γ.U (discInt I)) (hOffO : Disjoint Γ.U (discInt O))
    {p a : S} (hp : p ∈ discInt I) (ha : a ∈ discInt O) {r s : ℕ} (port : Fin r ↪ S)
    (hPort : Γ.V ∩ I = range port)
    (P : Fin r → Set S) (hPΓ : ∀ i, P i ⊆ Γ.U) (hP : ∀ i, IsPreconnected (P i))
    (hPDis : Pairwise fun i j => Disjoint (P i) (P j))
    (hPI : ∀ i, (P i ∩ I).Nonempty) (hPO : ∀ i, (P i ∩ O).Nonempty)
    (D : Fin s → Set S) (hD : ∀ j, IsClosedDisc (D j)) (hDI : ∀ j, I ⊆ D j)
    (hDO : ∀ j, Disjoint (discInt O) (D j)) (hDΓ : ∀ j, discBd (D j) ⊆ Γ.U)
    (hDDis : Pairwise fun i j => Disjoint (discBd (D i)) (discBd (D j))) :
    ∃ (Q : Fin r → Drawing S) (v : Fin r → S) (B : Fin s → Drawing S) (E : Fin s → Set S),
      (∀ i, (Q i).IsSubdrawing Γ ∧ v i ∈ O ∧ (Q i).IsPathBetween (port i) (v i)) ∧
      (Pairwise fun i j => Disjoint (Q i).V (Q j).V) ∧
      (∀ j, (B j).IsSubdrawing Γ ∧ (B j).IsCircuit ∧ IsClosedDisc (E j) ∧
        discBd (E j) = (B j).U ∧ p ∈ E j ∧ a ∉ E j) ∧
      Monotone E ∧ (Pairwise fun i j => Disjoint (B i).V (B j).V) ∧
      ∀ i j, ∃ (K : Drawing S) (x y : S), K.IsSubdrawing Γ ∧
        K.U = (Q i).U ∩ (B j).U ∧ K.V = (Q i).V ∩ (B j).V ∧ K.IsPathBetween x y := by
  have hi (F : Set S) (hF : IsClosedDisc F) (hFI : I ⊆ F) (hFO : Disjoint (discInt O) F)
      (hFΓ : discBd F ∩ Γ.U ⊆ Γ.V) : r ≤ (discBd F ∩ Γ.U).ncard := by
    apply ncard_ge_of_disjoint_geometric_hits (Γ.finite_V.subset hFΓ) P hPDis
    intro i
    obtain ⟨z, hz, hzF⟩ := meets_discBd_between_caps hS hF hO hFI hFO (hP i) (hPI i) (hPO i)
    exact ⟨z, hz, hzF, hPΓ i hz⟩
  have hii (L : Set S) (u v : S) (hL : IsLineWithEnds L u v) (hu : u ∈ discBd I)
      (hv : v ∈ discBd O) (hNormal : L ∩ Γ.U ⊆ Γ.V) : s ≤ (L ∩ Γ.V).ncard := by
    apply ncard_ge_of_disjoint_geometric_hits (Γ.finite_V.subset inter_subset_right) _ hDDis
    intro j
    obtain ⟨z, hzL, hzD⟩ := meets_discBd_between_caps hS (hD j) hO (hDI j) (hDO j)
      hL.isPreconnected_self ⟨u, hL.left_mem, discBd_subset _ hu⟩
      ⟨v, hL.right_mem, discBd_subset _ hv⟩
    exact ⟨z, hzD, hzL, hNormal ⟨hzL, hDΓ j hzD⟩⟩
  obtain ⟨Q, u, v, B, E, hQ, hQDis, hB, hE, hBDis, hMeet⟩ := GM07.exists_cylinder_grid
    hS hSphere Γ hI hO hIO hIΓ hOffI hOΓ hOffO hp ha hi
    (fun L u v hL hu hv hN _ _ => hii L u v hL hu hv hN)
  have hu (i : Fin r) : u i ∈ (Q i).V := by
    obtain ⟨W, _, hV, _⟩ := (hQ i).2.2.2
    exact hV.symm ▸ W.start_mem_support
  have huI (i : Fin r) : u i ∈ range port := hPort ▸ ⟨(hQ i).1.1 (hu i), (hQ i).2.1⟩
  choose f hf using huI
  have hfInj : Function.Injective f := by
    intro i j he
    by_contra hne
    have he' : u i = u j := (hf i).symm.trans (he ▸ hf j)
    exact disjoint_left.mp (hQDis i j hne) (hu i) (he'.symm ▸ hu j)
  let e := Equiv.ofBijective f ⟨hfInj, Finite.surjective_of_injective hfInj⟩
  have hStart (i : Fin r) : u (e.symm i) = port i := (hf _).symm.trans
    (congrArg port (e.apply_symm_apply i))
  exact ⟨Q ∘ e.symm, v ∘ e.symm, B, E, fun i =>
      ⟨(hQ _).1, (hQ _).2.2.1, hStart i ▸ (hQ _).2.2.2⟩,
    fun i j hne => hQDis _ _ (e.symm.injective.ne hne), hB, hE,
    fun i j hne => hBDis i j hne, fun i j => hMeet (e.symm i) j⟩

private theorem component_of_two_arcs {S : Type} [TopologicalSpace S] [T2Space S]
    {A B : Set S} {a b x : S} (hA : IsLineWithEnds A a b) (hB : IsLineWithEnds B a b)
    (hAB : A ∩ B ⊆ {a, b}) (hx : x ∈ A \ {a, b}) :
    connectedComponentIn ((A ∪ B) \ {a, b}) x = A \ {a, b} := by
  have hx' : x ∈ (A ∪ B) \ {a, b} := ⟨Or.inl hx.1, hx.2⟩
  have hc : connectedComponentIn ((A ∪ B) \ {a, b}) x ∈
      componentsIn ((A ∪ B) \ {a, b}) := ⟨x, hx', rfl⟩
  rw [GM12.componentsIn_union_sdiff hA.isCompact.isClosed hB.isCompact.isClosed hAB
    hA.isPreconnected_diff hB.isPreconnected_diff hA.nonempty_sdiff hB.nonempty_sdiff] at hc
  rcases hc with hc | hc
  · exact hc
  · have hxB : x ∈ B \ {a, b} := (mem_singleton_iff.mp hc) ▸ mem_connectedComponentIn hx'
    exact (hx.2 (hAB ⟨hx.1, hxB.1⟩)).elim

/-- Two uncrossed marks on a drawn circuit have a circuit section with
no other mark. -/
theorem exists_circuit_section_between_adjacent_marks {S : Type} [TopologicalSpace S] [T2Space S]
    {C : Drawing S} (hC : C.IsCircuit) {r : ℕ} (m : Fin r ↪ S) (hm : range m ⊆ C.V)
    {i j : Fin r} (hij : i ≠ j) (hNo : ∀ u v, ¬ PairsCrossOn C.U (m i) (m j) (m u) (m v)) :
    ∃ A : Drawing S, A.IsSubdrawing C ∧ A.IsPathBetween (m i) (m j) ∧
      A.U ∩ range m ⊆ {m i, m j} := by
  have hne := m.injective.ne hij
  obtain ⟨A, B, hA, hB, hAC, hBC, _, _, hV, hE, hSup⟩ :=
    Drawing.IsCircuit.exists_two_paths hC (hm (mem_range_self i)) (hm (mem_range_self j)) hne
  by_cases hAM : A.U ∩ range m ⊆ {m i, m j}
  · exact ⟨A, hAC, hA, hAM⟩
  by_cases hBM : B.U ∩ range m ⊆ {m i, m j}
  · exact ⟨B, hBC, hB, hBM⟩
  obtain ⟨_, ⟨hAu, ⟨u, rfl⟩⟩, hAu'⟩ := not_subset.mp hAM
  obtain ⟨_, ⟨hBv, ⟨v, rfl⟩⟩, hBv'⟩ := not_subset.mp hBM
  have hAB : A.U ∩ B.U = {m i, m j} := (GM14.U_inter_of_disjoint hAC hBC hE).trans hV
  have hUnion : A.U ∪ B.U = C.U := (GM14.Whitney.sup_U hAC hBC).symm.trans (congrArg Drawing.U hSup)
  have hLA := GM14.isLine_of_isPathBetween hA hne
  have hLB := GM14.isLine_of_isPathBetween hB hne
  have hca := component_of_two_arcs hLA hLB hAB.subset ⟨hAu, hAu'⟩
  have hcb := component_of_two_arcs hLB hLA (by rw [inter_comm, hAB]) ⟨hBv, hBv'⟩
  have hMem (k : Fin r) : m k ∈ C.U := C.V_subset_U (hm (mem_range_self k))
  refine (hNo u v ⟨hMem i, hMem u, hMem j, hMem v, hne, ?_, ?_, ?_, ?_, ?_, ?_⟩).elim
  · intro he
    exact hAu' (hAB ▸ ⟨hAu, he.symm ▸ hBv⟩)
  · exact fun he => hAu' (Or.inl he.symm)
  · exact fun he => hBv' (Or.inl he.symm)
  · exact fun he => hAu' (Or.inr he.symm)
  · exact fun he => hBv' (Or.inr he.symm)
  · rw [← hUnion, hca, union_comm, hcb]
    intro he
    have hvA : m v ∈ A.U \ {m i, m j} := he.symm ▸ ⟨hBv, hBv'⟩
    exact hBv' (hAB ▸ ⟨hvA.1, hBv⟩)

/-- A row section between adjacent contact sets gives a connector whose
only vertices on any column are its two attachment vertices. -/
theorem exists_row_connector_between_adjacent_marks {S : Type} [TopologicalSpace S] [T2Space S]
    {C : Drawing S} (hC : C.IsCircuit) {r : ℕ} (m : Fin r ↪ S) (P : Fin r → Drawing S)
    (hm : ∀ k, m k ∈ C.V ∩ (P k).V)
    (hPDis : Pairwise fun i j => Disjoint (P i).U (P j).U)
    (hCon : ∀ k, IsPreconnected (C.U ∩ (P k).U))
    {i j : Fin r} (hij : i ≠ j) (hNo : ∀ u v, ¬ PairsCrossOn C.U (m i) (m j) (m u) (m v)) :
    ∃ (A Q : Drawing S) (x y : S), A.IsSubdrawing C ∧ A.IsPathBetween (m i) (m j) ∧
      A.U ∩ range m ⊆ {m i, m j} ∧ Q.IsSubdrawing A ∧ Q.IsPathBetween x y ∧
      x ∈ (P i).V ∧ y ∈ (P j).V ∧ ∀ k, Q.V ∩ (P k).V ⊆ {x, y} := by
  classical
  obtain ⟨A, hAC, hA, hGap⟩ := exists_circuit_section_between_adjacent_marks hC m
    (range_subset_iff.mpr fun k => (hm k).1) hij hNo
  have hne := m.injective.ne hij
  have hLA := GM14.isLine_of_isPathBetween hA hne
  obtain ⟨B, hLB, hUnion, hAB⟩ := GM07.exists_other_arc (GM14.isOArc_of_isCircuit hC)
    hLA hAC.U_subset hne
  have hAOff (k : Fin r) (hki : k ≠ i) (hkj : k ≠ j) : Disjoint A.U (P k).U := by
    refine disjoint_left.mpr ?_
    intro z hzA hzP
    have hCap : C.U ∩ (P k).U ⊆ C.U \ {m i, m j} := by
      rintro w ⟨hwC, hwP⟩
      refine ⟨hwC, ?_⟩
      rintro (rfl | rfl)
      · exact disjoint_left.mp (hPDis hki) hwP ((P i).V_subset_U (hm i).2)
      · exact disjoint_left.mp (hPDis hkj) hwP ((P j).V_subset_U (hm j).2)
    have hz : z ∈ C.U ∩ (P k).U := ⟨hAC.U_subset hzA, hzP⟩
    have hc : connectedComponentIn (C.U \ {m i, m j}) z = A.U \ {m i, m j} := by
      rw [← hUnion]
      exact component_of_two_arcs hLA hLB hAB.subset ⟨hzA, (hCap hz).2⟩
    have hmA : m k ∈ A.U \ {m i, m j} := hc ▸
      (hCon k).subset_connectedComponentIn hz hCap
        ⟨C.V_subset_U (hm k).1, (P k).V_subset_U (hm k).2⟩
    exact hmA.2 (hGap ⟨hmA.1, mem_range_self k⟩)
  have hA' := hA
  obtain ⟨W, _, _, _⟩ := hA'
  obtain ⟨x, hx, y, hy, w, hw, _, hxOnly, hyOnly⟩ := GM11.exists_shortest
    (G := A.toGraph) (A := (P i).V) (B := (P j).V) ⟨m i, (hm i).2, m j, (hm j).2, ⟨W⟩⟩
  let Q := GM11.walkDrawing A w
  have hQA := GM11.walkDrawing_isSubdrawing A w
  refine ⟨A, Q, x, y, hAC, hA, hGap, hQA, GM11.walkDrawing_isPathBetween A hw, hx, hy, ?_⟩
  intro k z hz
  have hzS : z ∈ w.support := by
    have hzV : z ∈ (GM11.walkDrawing A w).V := hz.1
    rw [GM11.walkDrawing_V] at hzV
    exact hzV
  by_cases hki : k = i
  · exact Or.inl (hxOnly z hzS (hki ▸ hz.2))
  by_cases hkj : k = j
  · exact Or.inr (hyOnly z hzS (hkj ▸ hz.2))
  exact (disjoint_left.mp (hAOff k hki hkj) (hQA.U_subset (Q.V_subset_U hz.1))
    ((P k).V_subset_U hz.2)).elim

/-- Sections of a circle between different pairs of adjacent marks have
disjoint interiors. -/
theorem disjoint_circuit_section_interiors {S : Type} [TopologicalSpace S] [T2Space S]
    {C A B X : Set S} {a b c d : S} (hC : IsOArc C) (hab : a ≠ b) (hcd : c ≠ d)
    (hA : IsLineWithEnds A a b) (hB : IsLineWithEnds B c d) (hAC : A ⊆ C) (hBC : B ⊆ C)
    (hAX : A ∩ X ⊆ {a, b}) (hBX : B ∩ X ⊆ {c, d})
    (hABX : ({a, b} : Set S) ⊆ X) (hCDX : ({c, d} : Set S) ⊆ X)
    (hNe : ({a, b} : Set S) ≠ {c, d}) : Disjoint (A \ {a, b}) (B \ {c, d}) := by
  obtain ⟨A', hA', hUnion, hAA'⟩ := GM07.exists_other_arc hC hA hAC hab
  have hBSub : B \ {c, d} ⊆ C \ {a, b} := by
    rintro z ⟨hzB, hz⟩
    exact ⟨hBC hzB, fun hzA => hz (hBX ⟨hzB, hABX hzA⟩)⟩
  refine disjoint_left.mpr ?_
  intro z hzA hzB
  have hc : connectedComponentIn (C \ {a, b}) z = A \ {a, b} := by
    rw [← hUnion]
    exact component_of_two_arcs hA hA' hAA'.subset hzA
  have hBA : B ⊆ A := hB.subset_closure_diff.trans (closure_minimal
    ((hB.isPreconnected_diff.subset_connectedComponentIn hzB hBSub).trans
      (hc ▸ sdiff_subset)) hA.isCompact.isClosed)
  have hIncl : ({c, d} : Set S) ⊆ {a, b} := by
    rintro w (rfl | rfl)
    · exact hAX ⟨hBA hB.left_mem, hCDX (Or.inl rfl)⟩
    · exact hAX ⟨hBA hB.right_mem, hCDX (Or.inr rfl)⟩
  have hc' : c = a ∨ c = b := hIncl (Or.inl rfl)
  have hd' : d = a ∨ d = b := hIncl (Or.inr rfl)
  rcases hc' with hc' | hc' <;> rcases hd' with hd' | hd'
  · exact hcd (hc'.trans hd'.symm)
  · exact hNe (by rw [hc', hd'])
  · exact hNe (by rw [hc', hd', pair_comm])
  · exact hcd (hc'.trans hd'.symm)

/-- Read the labelled path from a path subdrawing in its original
traversal order. -/
theorem exists_labelled_walk_of_path_subdrawing {S V : Type} [TopologicalSpace S] [T1Space S]
    {G : SimpleGraph V} (point : V ↪ S) {Γ Q : Drawing S}
    (hVertices : Γ.V ⊆ range point)
    (hAdj : ∀ e x y, Γ.toGraph.IsLink e (point x) (point y) → G.Adj x y)
    (hQΓ : Q.IsSubdrawing Γ) {a b : V} (hQ : Q.IsPathBetween (point a) (point b)) :
    ∃ (P : G.Walk a b) (W : GraphWalk Γ.toGraph (point a) (point b)), P.IsPath ∧ W.IsSimple ∧
      P.support.map point = W.support ∧ (GM11.walkDrawing Γ W).U = Q.U ∧ point '' twWalkVertices P = Q.V := by
  have hPull {u v : S} (w : GraphWalk Γ.toGraph u v) : ∀ {x y : V},
      point x = u → point y = v → ∃ p : G.Walk x y, p.support.map point = w.support := by
    induction w with
    | @nil u hu =>
      intro x y hx hy
      have hxy := point.injective (hx.trans hy.symm)
      subst y
      exact ⟨Walk.nil, by simp [hx, GraphWalk.support]⟩
    | @cons u z v e hLink tail ih =>
      intro x y hx hy
      obtain ⟨z', hz'⟩ := hVertices hLink.right_mem
      obtain ⟨p, hp⟩ := ih hz' hy
      have hLink' : Γ.toGraph.IsLink e (point x) (point z') := by rwa [hx, hz']
      exact ⟨p.cons (hAdj e x z' hLink'), by simp [hp, hx, GraphWalk.support]⟩
  obtain ⟨w, hw, hQV, hQE⟩ := hQ
  obtain ⟨w', hw'V, hw'E⟩ := hQΓ.exists_walk_up w
  obtain ⟨P, hP⟩ := hPull w' rfl rfl
  have hP' : P.support.map point = w.support := hP.trans hw'V
  have hN : (P.support.map point).Nodup := hP'.symm ▸ hw
  have hw' : w'.IsSimple := by
    change w'.support.Nodup
    rw [hw'V]
    exact hw
  refine ⟨P, w', Walk.IsPath.mk' (List.Nodup.of_map point hN), hw', hP, ?_, ?_⟩
  · rw [Drawing.U_eq (GM11.walkDrawing Γ w'), GM11.walkDrawing_V, GM11.walkDrawing_E, hw'V, hw'E, ← hQV,
      ← hQE, ← Drawing.U_eq]
  · rw [hQV]
    ext z
    change (∃ v, v ∈ P.support ∧ point v = z) ↔ z ∈ w.support
    rw [← hP', List.mem_map]

/-- Read a graph path from a path subdrawing while preserving its full
vertex set and its original vertex labels. -/
theorem exists_simple_path_of_path_subdrawing {S V : Type} [TopologicalSpace S] [T1Space S]
    {G : SimpleGraph V} (point : V ↪ S) {Γ Q : Drawing S}
    (hVertices : Γ.V ⊆ range point)
    (hAdj : ∀ e x y, Γ.toGraph.IsLink e (point x) (point y) → G.Adj x y)
    (hQΓ : Q.IsSubdrawing Γ) {a b : V} (hQ : Q.IsPathBetween (point a) (point b)) :
    ∃ P : G.Walk a b, P.IsPath ∧ point '' twWalkVertices P = Q.V := by
  obtain ⟨P, _, hP, _, _, _, hV⟩ := exists_labelled_walk_of_path_subdrawing point hVertices hAdj hQΓ hQ
  exact ⟨P, hP, hV⟩

private theorem exists_column_split_at_index {S : Type} [TopologicalSpace S]
    {Γ : Drawing S} {a b : S} (W : GraphWalk Γ.toGraph a b) (k : ℕ) (hk : k < W.support.length) :
    ∃ (z : S) (L : GraphWalk Γ.toGraph a z) (R : GraphWalk Γ.toGraph z b),
      W = L.append R ∧ z = W.support[k] ∧ L.support.length = k + 1 := by
  induction W generalizing k with
  | @nil a ha =>
    have hk' : k = 0 := by simpa [GraphWalk.support] using hk
    subst k
    exact ⟨a, .nil ha, .nil ha, rfl, rfl, rfl⟩
  | @cons a x b e hLink W ih =>
    cases k with
    | zero => exact ⟨a, .nil hLink.left_mem, .cons hLink W, rfl, rfl, rfl⟩
    | succ k =>
      have hk' : k < W.support.length := Nat.lt_of_succ_lt_succ hk
      obtain ⟨z, L, R, hW, hz, hlen⟩ := ih k hk'
      refine ⟨z, .cons hLink L, R, ?_, hz, ?_⟩
      · change GraphWalk.cons hLink W = GraphWalk.cons hLink (L.append R)
        rw [hW]
      · change L.support.length + 1 = k + 1 + 1
        rw [hlen]

/-- Connected row contacts on a radial column occur in the order of
the nested discs. The conclusion orders every contact vertex of the
inner row before every contact vertex of the outer row. -/
theorem column_contacts_ordered_by_nested_discs {S : Type} [TopologicalSpace S] [T2Space S]
    (hMan : ∀ x : S, IsManifoldPoint x) {Γ : Drawing S} {a b : S} (W : GraphWalk Γ.toGraph a b)
    (hW : W.IsSimple) {D E : Set S} (hD : IsClosedDisc D)
    (hDE : D ⊆ E) (hBdDis : Disjoint (discBd D) (discBd E)) (haD : a ∈ D)
    (hCon : IsPreconnected ((GM11.walkDrawing Γ W).U ∩ discBd D))
    {i j : Fin W.support.length} (hi : W.support[i.val] ∈ discBd D)
    (hj : W.support[j.val] ∈ discBd E) : i < j := by
  by_contra h
  have hji : j.val ≤ i.val := le_of_not_gt h
  obtain ⟨z, L, R, hSplit, hIdx, hLen⟩ := exists_column_split_at_index W j.val j.isLt
  have hzE : z ∈ discBd E := hIdx.symm ▸ hj
  have hzD : z ∉ D := fun hz => (discInt_mono hMan hD hDE
    ⟨hz, fun hBd => disjoint_left.mp hBdDis hBd hzE⟩).2 hzE
  have hzD' : z ∉ discBd D := fun hBd => hzD (discBd_subset _ hBd)
  let P := GM11.walkDrawing Γ L
  let Q := GM11.walkDrawing Γ R
  have hU : (GM11.walkDrawing Γ W).U = P.U ∪ Q.U := hSplit.symm ▸
    GM09.PlanarNests.walkDrawing_append_U Γ L R
  have hPQ : P.U ∩ Q.U = {z} := GM09.PlanarNests.walkDrawing_append_U_inter L R (hSplit ▸ hW)
  have hLP : L.IsSimple := by
    have hn := hSplit ▸ hW
    rw [GraphWalk.IsSimple, GraphWalk.support_append] at hn
    exact (List.nodup_append.mp hn).1
  have hMeet : (P.U ∩ discBd D).Nonempty := by
    by_contra hOff
    have hDis : Disjoint P.U (discBd D) := disjoint_iff_inter_eq_empty.mpr
      (not_nonempty_iff_eq_empty.mp hOff)
    have hpc := GM09.PlanarNests.Drawing.IsPathBetween.isPreconnected_U
      (GM11.walkDrawing_isPathBetween Γ hLP)
    rcases hD.side hMan hpc hDis with hin | hout
    · exact hzD (hin ((GM11.mem_walkDrawing_U Γ L).mpr (Or.inl L.end_mem_support))).1
    · exact disjoint_left.mp hout ((GM11.mem_walkDrawing_U Γ L).mpr (Or.inl L.start_mem_support)) haD
  have hTail : W.support[i.val] ∈ R.support := by
    rcases eq_or_lt_of_le hji with he | he
    · have hij : i = j := Fin.ext he.symm
      subst i
      rw [← hIdx]
      exact R.start_mem_support
    let k := i.val
    let x := W.support[i.val]
    have hSupport : W.support = L.support ++ R.support.tail :=
      (congrArg GraphWalk.support hSplit).trans (GraphWalk.support_append L R)
    have hh : (L.support ++ R.support.tail)[k]? = some x :=
      (congrArg (fun (l : List S) => l[k]?) hSupport.symm).trans (List.getElem?_eq_getElem i.isLt)
    have hLe : L.support.length ≤ k := by exact show L.support.length ≤ i.val by omega
    rw [List.getElem?_append_right hLe] at hh
    exact List.mem_of_mem_tail (List.mem_of_getElem? hh)
  obtain ⟨x, hxP, hxD⟩ := hMeet
  have hCon' : IsPreconnected ((P.U ∪ Q.U) ∩ discBd D) := hU ▸ hCon
  have hiQ : W.support[i.val] ∈ Q.U := (GM11.mem_walkDrawing_U Γ R).mpr (Or.inl hTail)
  obtain ⟨w, hw, hwP, hwQ⟩ := isPreconnected_closed_iff.mp hCon' P.U Q.U
    P.isClosed_U Q.isClosed_U inter_subset_left ⟨x, ⟨Or.inl hxP, hxD⟩, hxP⟩
    ⟨W.support[i.val], ⟨Or.inr hiQ, hi⟩, hiQ⟩
  have hw' : w = z := mem_singleton_iff.mp (hPQ ▸ ⟨hwP, hwQ⟩)
  exact hzD' (hw' ▸ hw.2)

private theorem first_hit_of_graph_walk {V E : Type} {G : Graph V E} {a b : V}
    (W : GraphWalk G a b) (X : Set V) (h : (({z | z ∈ W.support} : Set V) ∩ X).Nonempty) :
    ∃ (z : V) (L : GraphWalk G a z) (R : GraphWalk G z b), W = L.append R ∧ z ∈ X ∧
      ∀ x ∈ L.support, x ∈ X → x = z := by
  classical
  induction W with
  | @nil a ha =>
    obtain ⟨z, hz, hzX⟩ := h
    have he : z = a := List.mem_singleton.mp hz
    exact ⟨a, .nil ha, .nil ha, rfl, he ▸ hzX, fun _ h _ => List.mem_singleton.mp h⟩
  | @cons a c b e he K ih =>
    by_cases ha : a ∈ X
    · exact ⟨a, .nil he.left_mem, .cons he K, rfl, ha, fun _ h _ => List.mem_singleton.mp h⟩
    · obtain ⟨z, hz, hzX⟩ := h
      have hzK := (List.mem_cons.mp hz).resolve_left fun hza => ha (hza ▸ hzX)
      obtain ⟨x, L, R, hW, hx, hOnly⟩ := ih ⟨z, hzK, hzX⟩
      refine ⟨x, .cons he L, R, ?_, hx, ?_⟩
      · change GraphWalk.cons he K = GraphWalk.cons he (L.append R)
        rw [hW]
      · intro y hy hyX
        exact hOnly y ((List.mem_cons.mp hy).resolve_left fun hya => ha (hya ▸ hyX)) hyX

private theorem graph_walk_edge_distinct_ends {V E : Type} {G : Graph V E} {a b : V}
    (W : GraphWalk G a b) (hW : W.IsSimple) {e : E} (he : e ∈ W.edges) :
    ∃ x y, x ≠ y ∧ G.IsLink e x y ∧ x ∈ W.support ∧ y ∈ W.support := by
  induction W with
  | nil _ => simp [GraphWalk.edges] at he
  | @cons a c b f hf L ih =>
    have h := List.nodup_cons.mp hW
    rcases List.mem_cons.mp he with rfl | he
    · exact ⟨a, c, fun hac => h.1 (hac.symm ▸ L.start_mem_support), hf,
        List.mem_cons_self, List.mem_cons_of_mem _ L.start_mem_support⟩
    · obtain ⟨x, y, hxy, hLink, hx, hy⟩ := ih h.2 he
      exact ⟨x, y, hxy, hLink, List.mem_cons_of_mem _ hx, List.mem_cons_of_mem _ hy⟩

private theorem subdrawing_vertex_of_mem_carrier {S : Type} [TopologicalSpace S]
    {Γ D : Drawing S} (hD : D.IsSubdrawing Γ) {x : S} (hx : x ∈ D.U) (hxΓ : x ∈ Γ.V) :
    x ∈ D.V := by
  by_contra h
  obtain ⟨e, he, hxe⟩ := D.exists_edge_of_mem hx h
  exact ((hD.2 he).2.1 hxe).2 hxΓ

/-- The first hit of a circuit from inside its disc gives a proper
prefix of the drawn column, ending at one vertex of the circuit. -/
theorem exists_first_row_contact {S : Type} [TopologicalSpace S] [T2Space S]
    (hman : ∀ x : S, IsManifoldPoint x) {Γ Q T : Drawing S} (hQ : Q.IsSubdrawing Γ)
    (hT : T.IsSubdrawing Γ) {D : Set S} (hD : IsClosedDisc D) (hBd : discBd D = T.U)
    {a b : S} (hPath : Q.IsPathBetween a b) (ha : a ∈ discInt D)
    (hMeet : (Q.V ∩ T.V).Nonempty) :
    ∃ (z : S) (A : Drawing S), z ∈ Q.V ∩ T.V ∧ A.IsSubdrawing Q ∧
      A.IsPathBetween a z ∧ A.U ⊆ D ∧ A.U ∩ discBd D ⊆ {z} := by
  obtain ⟨W, hW, hQV, _⟩ := hPath
  obtain ⟨z, L, R, hWL, hz, hOnly⟩ := first_hit_of_graph_walk W T.V (hQV ▸ hMeet)
  let A := GM11.walkDrawing Q L
  have hAQ := GM11.walkDrawing_isSubdrawing Q L
  have hL : L.IsSimple := by
    rw [GraphWalk.IsSimple, hWL, GraphWalk.support_append] at hW
    exact (List.nodup_append.mp hW).1
  have hzA : z ∈ A.V := (GM11.walkDrawing_V Q L).symm ▸ L.end_mem_support
  have hzBd : z ∈ discBd D := hBd.symm ▸ T.V_subset_U hz
  have hE : Disjoint A.E T.E := by
    refine disjoint_left.mpr fun e he heT => ?_
    have heL : e ∈ L.edges := by
      change e ∈ {f | f ∈ L.edges}
      rw [← GM11.walkDrawing_E]
      exact he
    obtain ⟨x, y, hne, hxy, hx, hy⟩ := graph_walk_edge_distinct_ends L hL heL
    have hxy' := (hT.isLink_iff heT).mpr ((hQ.isLink_iff hxy.1).mp hxy)
    exact hne ((hOnly x hx hxy'.left_mem).trans (hOnly y hy hxy'.right_mem).symm)
  have hAT : A.U ∩ discBd D ⊆ {z} := by
    rw [hBd, GM14.U_inter_of_disjoint (hAQ.trans hQ) hT hE, GM11.walkDrawing_V]
    exact fun x hx => hOnly x hx.1 hx.2
  have hAP := GM11.walkDrawing_isPathBetween Q hL
  have haz : a ≠ z := fun e => ha.2 (e.symm ▸ hzBd)
  have hLine := GM14.isLine_of_isPathBetween hAP haz
  have hOff : Disjoint (A.U \ {z}) (discBd D) := disjoint_left.mpr fun _ hx hxd => hx.2 (hAT ⟨hx.1, hxd⟩)
  have hStart : a ∈ A.U \ {z} := ⟨hLine.left_mem, haz⟩
  have hAD : A.U \ {z} ⊆ discInt D := by
    rcases hD.side hman hLine.isPreconnected_diff_right hOff with h | h
    · exact h
    · exact (disjoint_left.mp h hStart ha.1).elim
  refine ⟨z, A, ⟨hAQ.1 hzA, hz⟩, hAQ, hAP, ?_, hAT⟩
  intro x hx
  by_cases he : x = z
  · exact he.symm ▸ discBd_subset _ hzBd
  · exact (hAD ⟨hx, he⟩).1

/-- Choose one mark on every column at its first contact with the row.
Alternation among the marks implies alternation among the prescribed
inner portals. -/
theorem exists_ordered_first_row_contacts {S : Type} [TopologicalSpace S] [T2Space S]
    (hman : ∀ x : S, IsManifoldPoint x) {Γ T : Drawing S} (hT : T.IsSubdrawing Γ)
    {I D : Set S} (hI : IsClosedDisc I) (hD : IsClosedDisc D) (hID : I ⊆ discInt D)
    (hBd : discBd D = T.U) (hNormal : Γ.IsNormal (discBd I)) {r : ℕ}
    (p : Fin r ↪ S) (hPortal : Γ.V ∩ discBd I = range p)
    (Q : Fin r → Drawing S) (w : Fin r → S)
    (hQ : ∀ i, (Q i).IsSubdrawing Γ ∧ (Q i).IsPathBetween (p i) (w i) ∧ Disjoint (Q i).U (discInt I))
    (hDis : Pairwise fun i j => Disjoint (Q i).V (Q j).V)
    (hMeet : ∀ i, ((Q i).V ∩ T.V).Nonempty) :
    ∃ m : Fin r ↪ S, (∀ i, m i ∈ T.V ∩ (Q i).V) ∧
      ∀ i j k l, PairsCrossOn T.U (m i) (m j) (m k) (m l) →
        PairsCrossOn (discBd I) (p i) (p j) (p k) (p l) := by
  have hpB (i : Fin r) : p i ∈ discBd I := (hPortal.symm ▸ mem_range_self i : p i ∈ Γ.V ∩ discBd I).2
  choose m A hM hAQ hAP hAD _ using fun i => exists_first_row_contact hman (hQ i).1 hT hD hBd
    (hQ i).2.1 (hID (discBd_subset _ (hpB i))) (hMeet i)
  have hm : Function.Injective m := by
    intro i j he
    by_contra hij
    exact disjoint_left.mp (hDis hij) (hM i).1 (he.symm ▸ (hM j).1)
  have hpQV (i : Fin r) : p i ∈ (Q i).V := by
    obtain ⟨W, _, hV, _⟩ := (hQ i).2.1
    exact hV.symm ▸ W.start_mem_support
  have hQcap (i : Fin r) : (Q i).U ∩ I ⊆ {p i} := by
    rintro z ⟨hzQ, hzI⟩
    have hzB : z ∈ discBd I := Classical.byContradiction fun hn =>
      disjoint_left.mp (hQ i).2.2 hzQ ⟨hzI, hn⟩
    have hzΓ := hNormal ⟨hzB, (hQ i).1.U_subset hzQ⟩
    have hz : z ∈ range p := by rw [← hPortal]; exact ⟨hzΓ, hzB⟩
    obtain ⟨j, hj⟩ := hz
    have hji : j = i := Classical.byContradiction fun hne =>
      disjoint_left.mp (hDis hne) (hpQV j) (hj.symm ▸ subdrawing_vertex_of_mem_carrier (hQ i).1 hzQ hzΓ)
    exact hj.symm.trans (congrArg p hji)
  have hAEnds (i : Fin r) : p i ∈ (A i).U ∧ m i ∈ (A i).U := by
    obtain ⟨W, _, hV, _⟩ := hAP i
    exact ⟨(A i).V_subset_U (hV.symm ▸ W.start_mem_support), (A i).V_subset_U (hV.symm ▸ W.end_mem_support)⟩
  have hArm (i : Fin r) : IsCompact (A i).U ∧ IsConnected (A i).U ∧ (A i).U ⊆ D ∧
      m i ∈ (A i).U ∧ p i ∈ (A i).U ∧ p i ∈ discBd I ∧ (A i).U ∩ I ⊆ {p i} :=
    ⟨hD.isCompact.of_isClosed_subset (A i).isClosed_U (hAD i),
      ⟨⟨p i, (hAEnds i).1⟩, GM09.PlanarNests.Drawing.IsPathBetween.isPreconnected_U (hAP i)⟩,
      hAD i, (hAEnds i).2, (hAEnds i).1, hpB i,
      (inter_subset_inter_left _ (hAQ i).U_subset).trans (hQcap i)⟩
  have hADis : Pairwise fun i j => Disjoint (A i).U (A j).U := by
    intro i j hij
    exact (GM14.disjoint_U_of_disjoint_V (hQ i).1 (hQ j).1 (hDis hij)).mono
      (hAQ i).U_subset (hAQ j).U_subset
  refine ⟨⟨m, hm⟩, fun i => ⟨(hM i).2, (hM i).1⟩, ?_⟩
  intro i j k l hX
  have hNe := hX
  obtain ⟨_, _, _, _, hij, hkl, hik, hil, hjk, hjl, _⟩ := hNe
  let e : Fin 4 → Fin r := ![i, k, j, l]
  have he : Function.Injective e := by
    intro x y heq
    by_contra hxy
    fin_cases x <;> fin_cases y
    all_goals first
      | exact hxy rfl
      | exact hij (congrArg m heq)
      | exact hkl (congrArg m heq)
      | exact hik (congrArg m heq)
      | exact hil (congrArg m heq)
      | exact hjk (congrArg m heq)
      | exact hjl (congrArg m heq)
      | exact hij (congrArg m heq.symm)
      | exact hkl (congrArg m heq.symm)
      | exact hik (congrArg m heq.symm)
      | exact hil (congrArg m heq.symm)
      | exact hjk (congrArg m heq.symm)
      | exact hjl (congrArg m heq.symm)
  exact outer_crosses_imp_inner_crosses hD hI (hID.trans (discInt_subset _))
    (fun i => (A (e i)).U) (m ∘ e) (p ∘ e) (p.injective.comp he)
    (fun i => hArm (e i)) (fun i j hij => hADis (he.ne hij)) (hBd.symm ▸ hX)

end Paper2.ExtTW2022
