module

public import Paper2.ExtTW2022.CollarObstruction
public import Paper2.ExtTW2022.RimCycleDrawing
import Paper2.ExtTW2022.AnnularGrid
import Paper2.ExtTW2022.GroundedHomotopy
import Paper2.ExtTW2022.GroundedRerouting
import Paper2.ExtTW2022.CircuitComponent
import Paper2.ExtTW2022.GroundedBlockPaths
import GraphMinor.GM11.OArcCircuit
import GraphMinor.GM07.CuffLayers
import GraphMinor.GM19.Section13i
import GraphMinor.Surface.DiscMerge
import GraphMinor.GM11.RadialChord
import GraphMinor.Surface.DiscFan
import GraphMinor.GM12.Section4FiniteLineDrawing

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph
open scoped unitInterval

theorem point_mem_walkDrawing_of_mem_support {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (D : TWCrossingDrawing S G) {a b w : V} (p : G.Walk a b)
    (hw : w ∈ p.support) : D.point w ∈ walkDrawing D p := by
  induction p with
  | nil => simpa [walkDrawing, eq_comm] using hw
  | @cons a b c h p ih =>
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inl (D.ends ⟨s(w,b), G.mem_edgeSet.mpr h⟩ rfl).left_mem
    · exact Or.inr (ih hw)

private theorem line_subset_walkDrawing_of_mem_edges {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (D : TWCrossingDrawing S G) {a b : V} (p : G.Walk a b)
    (e : G.edgeSet) (he : e.val ∈ p.edges) : D.line e ⊆ walkDrawing D p := by
  induction p with
  | nil => exact (List.not_mem_nil he).elim
  | @cons a b c h p ih =>
    rcases List.mem_cons.mp he with hEq | he
    · have heq : e = ⟨s(a,b), G.mem_edgeSet.mpr h⟩ := Subtype.ext hEq
      exact heq ▸ subset_union_left
    · exact (ih he).trans subset_union_right

private theorem exists_drawing_of_grounded_arcs_and_edges {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (hClean : HasCleanCells R)
    (C : R.GroundedCycle) (J : Set (Fin C.blocks)) (E : Set G.edgeSet) (X : Set V)
    (hJ : ∀ i ∈ J, C.junction i ∈ X ∧ C.junction (C.next i) ∈ X)
    (hE : ∀ e ∈ E, ∀ x ∈ e.val, x ∈ X)
    (hOff : Disjoint E (R.rendition.dec.cellEdges R.vortex)) :
    ∃ Γ : Drawing S, Γ.U = (R.point '' X ∪ ⋃ i ∈ J, C.arc i) ∪
        ⋃ e ∈ E, R.rendition.dec.drawing.line e ∧ Γ.V = R.point '' X ∧
      (∀ A ∈ Γ.E, (∃ i ∈ J, closure A = C.arc i) ∨
        ∃ e ∈ E, closure A = R.rendition.dec.drawing.line e) := by
  classical
  let D := R.rendition.dec.drawing
  let W := R.point '' X
  let Labels := J ⊕ E
  let L : Labels → Set S := Sum.elim (fun i => C.arc i.val) (fun e => D.line e.val)
  let u : Labels → S := Sum.elim (fun i => R.point (C.junction i.val))
    (fun e => R.point e.val.val.out.1)
  let v : Labels → S := Sum.elim (fun i => R.point (C.junction (C.next i.val)))
    (fun e => R.point e.val.val.out.2)
  have hLine (i : Labels) : IsLineWithEnds (L i) (u i) (v i) := by
    rcases i with i | e
    · exact C.arc_ends i.val
    · exact D.ends e.val e.val.val.out_eq.symm
  have hU (i : Labels) : u i ∈ W := by
    rcases i with i | e
    · exact mem_image_of_mem _ (hJ i.val i.property).1
    · exact mem_image_of_mem _ (hE e.val e.property _ (Sym2.out_fst_mem _))
  have hV (i : Labels) : v i ∈ W := by
    rcases i with i | e
    · exact mem_image_of_mem _ (hJ i.val i.property).2
    · exact mem_image_of_mem _ (hE e.val e.property _ (Sym2.out_snd_mem _))
  have hEnds (i : Labels) : L i ∩ W = {u i, v i} := by
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨hp, ⟨w, _, rfl⟩⟩
      rcases i with i | e
      · obtain ⟨T, _, _, hT, _, hPts⟩ := C.shift i.val
        exact hPts ⟨discBd_subset _ (hT.symm ▸ Or.inr hp), mem_range_self _⟩
      · have hw := (D.line_vertices e.val w).mp hp
        rw [← e.val.val.out_eq] at hw
        exact (Sym2.mem_iff.mp hw).imp (congrArg R.point) (congrArg R.point)
    · rintro p (rfl | rfl)
      · exact ⟨(hLine _).left_mem, hU _⟩
      · exact ⟨(hLine _).right_mem, hV _⟩
  have hMixed (i : J) (e : E) {p : S} (hi : p ∈ C.arc i.val)
      (he : p ∈ D.line e.val) : p ∈ W := by
    by_cases hp : p ∈ range R.point
    · obtain ⟨x, rfl⟩ := hp
      exact mem_image_of_mem _ (hE e.val e.property _ ((D.line_vertices e.val x).mp he))
    obtain ⟨B, hB, hEB⟩ := R.rendition.dec.edges_in_cells e.val
    rcases C.arc_off_cells i.val B hB ⟨hi, discInt_subset _ (hEB ⟨he, hp⟩)⟩ with h | h
    · exact h ▸ mem_image_of_mem R.point (hJ i.val i.property).1
    · exact h ▸ mem_image_of_mem R.point (hJ i.val i.property).2
  have hMeet ⦃i j : Labels⦄ (hne : i ≠ j) : L i ∩ L j ⊆ W := by
    rintro p ⟨hi, hj⟩
    rcases i with i | e <;> rcases j with j | f
    · rcases (C.arc_intersections (fun he => hne (congrArg Sum.inl (Subtype.ext he))) ⟨hi, hj⟩).1 with h | h
      · exact h.symm ▸ hU (Sum.inl i)
      · exact h.symm ▸ hV (Sum.inl i)
    · exact hMixed i f hi hj
    · exact hMixed j e hj hi
    · by_cases hp : p ∈ range R.point
      · obtain ⟨w, rfl⟩ := hp
        exact mem_image_of_mem _ (hE e.val e.property _ ((D.line_vertices e.val w).mp hi))
      · have hef : e.val ≠ f.val := fun h => hne (congrArg Sum.inr (Subtype.ext h))
        exact (Set.disjoint_left.mp hOff e.property
          (crossing_edges_mem_vortex hClean hef hi hj hp).1).elim
  obtain ⟨Γ, hΓU, hΓV, hΓE⟩ := GM12.exists_drawing_of_finite_lines
    (Set.toFinite W) (E := (univ : Set Labels)) finite_univ L u v
    (fun i _ => hLine i) (fun i _ => (hLine i).ne') (fun i _ => hEnds i)
    (fun _ _ _ _ h => hMeet h)
  refine ⟨Γ, ?_, hΓV, ?_⟩
  · rw [hΓU]
    refine Subset.antisymm ?_ ?_
    · rintro p (hp | hp)
      · exact Or.inl (Or.inl hp)
      · obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hp
        rcases i with i | e
        · exact Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i.val, i.property, hi⟩))
        · exact Or.inr (mem_iUnion₂.mpr ⟨e.val, e.property, hi⟩)
    · rintro p ((hp | hp) | hp)
      · exact Or.inl hp
      · obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hp
        exact Or.inr (mem_iUnion₂.mpr ⟨Sum.inl ⟨i, hi⟩, mem_univ _, hp⟩)
      · obtain ⟨e, he, hp⟩ := mem_iUnion₂.mp hp
        exact Or.inr (mem_iUnion₂.mpr ⟨Sum.inr ⟨e, he⟩, mem_univ _, hp⟩)
  · intro A hA
    obtain ⟨i, _, rfl⟩ := hΓE ▸ hA
    have hCl := GM11.closure_sdiff_pair (hLine i)
    rcases i with i | e
    · exact Or.inl ⟨i.val, i.property, hCl⟩
    · exact Or.inr ⟨e.val, e.property, hCl⟩

/-- The virtual arcs of a grounded cycle and the actual edges of an
exterior walk form one embedded drawing. The edge description keeps
the two kinds of arcs available for lifting a circuit back to the graph. -/
theorem exists_drawing_of_grounded_trace_and_exterior_walk {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (hClean : HasCleanCells R)
    (C : R.GroundedCycle) {a b : V} (P : G.Walk a b)
    (hOff : ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ P.edges) :
    ∃ Γ : Drawing S, Γ.U = C.trace ∪ walkDrawing R.rendition.dec.drawing P ∧
      Γ.V = R.point '' (range C.junction ∪ twWalkVertices P) ∧
      (∀ E ∈ Γ.E, (∃ i, closure E = C.arc i) ∨
        ∃ e : G.edgeSet, e.val ∈ P.edges ∧ closure E = R.rendition.dec.drawing.line e) := by
  let D := R.rendition.dec.drawing
  let E : Set G.edgeSet := {e | e.val ∈ P.edges}
  obtain ⟨Γ, hΓU, hΓV, hΓE⟩ := exists_drawing_of_grounded_arcs_and_edges hClean C univ E
    (range C.junction ∪ twWalkVertices P)
    (fun i _ => ⟨Or.inl (mem_range_self i), Or.inl (mem_range_self (C.next i))⟩)
    (fun _ he _ hx => Or.inr (Walk.mem_support_of_mem_edges he hx))
    (Set.disjoint_left.mpr fun e he h => hOff e h he)
  refine ⟨Γ, ?_, hΓV, fun A h => (hΓE A h).imp ?_ id⟩
  · rw [hΓU]
    simp only [mem_univ, iUnion_true]
    refine Subset.antisymm ?_ ?_
    · rintro p ((hp | hp) | hp)
      · obtain ⟨x, hx | hx, rfl⟩ := hp
        · exact Or.inl ((grounded_trace_vertex_mem_iff C x).mpr hx)
        · exact Or.inr (point_mem_walkDrawing_of_mem_support D P hx)
      · exact Or.inl hp
      · obtain ⟨e, he, hp⟩ := mem_iUnion₂.mp hp
        exact Or.inr (line_subset_walkDrawing_of_mem_edges D P e he hp)
    · rintro p (hp | hp)
      · exact Or.inl (Or.inr hp)
      · rcases mem_walkDrawing D P hp with ⟨x,hx,rfl⟩ | ⟨e,he,hp⟩
        · exact Or.inl (Or.inl (mem_image_of_mem _ (Or.inr hx)))
        · exact Or.inr (mem_iUnion₂.mpr ⟨e, he, hp⟩)
  · rintro ⟨i, _, hi⟩
    exact ⟨i, hi⟩

/-- The clipped boundary is a circuit in the drawing of the old trace
and the middle transaction path. -/
theorem exists_circuit_on_clipped_grounded_trace {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (hS : IsClosedSurface S) (hClean : HasCleanCells R) (C : R.GroundedCycle)
    {a b : V} (P : G.Walk a b)
    (hOff : ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ P.edges)
    {F : Set S} (hF : IsClosedDisc F)
    (hBd : discBd F ⊆ C.trace ∪ walkDrawing R.rendition.dec.drawing P) :
    ∃ B : Drawing S, B.IsCircuit ∧ B.U = discBd F ∧ B.V ⊆ range R.point ∧
      (∀ E ∈ B.E, (∃ i, closure E = C.arc i) ∨
        ∃ e : G.edgeSet, e.val ∈ P.edges ∧ closure E = R.rendition.dec.drawing.line e) := by
  obtain ⟨Γ, hU, hV, hE⟩ := exists_drawing_of_grounded_trace_and_exterior_walk hClean C P hOff
  have hDisk : Γ.U ⊆ R.rendition.disk := by
    rw [hU]
    refine union_subset ?_ ((walkDrawing_properties R.rendition.dec.drawing P).2.2.2.2.trans
      R.rendition.drawing_le)
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    obtain ⟨T, _, hTD, hTBd, _, _⟩ := C.shift i
    exact hTD (discBd_subset T (hTBd.symm ▸ Or.inr hi))
  obtain ⟨B, hB, hSub, hBU⟩ := exists_circuit_of_oArc_on_closed_surface hS
    R.rendition.isDisc hDisk hF.isOArc_discBd (hU.symm ▸ hBd)
  exact ⟨B, hB, hBU, hSub.1.trans (hV.symm ▸ image_subset_range _ _), fun E h => hE E (hSub.2 h)⟩

private theorem exists_path_in_walkDrawing {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (D : TWCrossingDrawing S G) {a b : V} (P : G.Walk a b) :
    ∃ p : Path (D.point a) (D.point b), range p ⊆ walkDrawing D P := by
  induction P with
  | nil =>
    exact ⟨Path.refl _, by rw [Path.refl_range]; rfl⟩
  | @cons a b c h P ih =>
    obtain ⟨q, hq⟩ := (D.ends ⟨s(a,b), G.mem_edgeSet.mpr h⟩ rfl).exists_path
    obtain ⟨r, hr⟩ := ih
    refine ⟨q.trans r, ?_⟩
    rw [Path.trans_range]
    exact union_subset_union (range_subset_iff.mpr hq) hr

/-- A virtual block arc whose cell lies in the old disc can be
deformed onto the actual block path, fixing its two junctions. The
whole deformation stays inside the old disc and avoids any marked
point in the interior of the distinguished vortex. -/
theorem exists_inside_block_homotopy {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) (i : Fin C.blocks)
    {D : Set S} (hD : IsClosedDisc D) (hDE : D ⊆ R.rendition.disk)
    (hC : discBd D = C.trace) (hCell : C.cell i ⊆ D)
    {p : S} (hp : p ∈ discInt R.vortex) :
    ∃ H : C((C.arc i) × unitInterval,S),
      (∀ z, H z ∈ D \ {p}) ∧
      (∀ x : C.arc i, H (x,0) = x.val) ∧
      (∀ x : C.arc i, H (x,1) ∈ walkDrawing R.rendition.dec.drawing (C.path i)) ∧
      ∀ (x : C.arc i), x.val ∈ range R.point → ∀ t, H (x,t) = x.val := by
  let a := R.point (C.junction i)
  let b := R.point (C.junction (C.next i))
  let A := closure (C.side i)
  let B := C.cell i
  have hB := R.rendition.dec.closedDisc _ (C.cell_mem i)
  have hABd : A ⊆ discBd B := by
    obtain ⟨x, _, hx⟩ := C.side_component i
    refine closure_minimal ?_ hB.isOArc_discBd.isCompact.isClosed
    rw [hx]
    exact (connectedComponentIn_subset _ _).trans sdiff_subset
  have hAB := hABd.trans (discBd_subset B)
  obtain ⟨T, hT, hTE, hBdT, hOther, hPts⟩ := C.shift i
  have hAT : A ⊆ T := subset_union_left.trans (hBdT ▸ discBd_subset T)
  have hBT : B ∩ T = A := by
    refine Subset.antisymm ?_ (subset_inter hAB hAT)
    rw [inter_comm]
    exact hOther B (C.cell_mem i)
  have hALine : IsLineWithEnds A a b :=
    isLineWithEnds_of_circle_complement isClosed_closure (C.arc_ends i) (C.arc_ends i).ne'
      (hBdT ▸ hT.isOArc_discBd)
      ((inter_subset_inter_right _ hAB).trans (C.arc_off_cells i B (C.cell_mem i)))
  obtain ⟨hBTDisc, _⟩ := disc_union B T A a b hB hT hALine hBT hABd
    (hBdT.symm ▸ subset_union_left)
  have hArcD : C.arc i ⊆ D := by
    intro x hx
    apply discBd_subset D
    rw [hC]
    exact mem_iUnion.mpr ⟨i,hx⟩
  have hAT' : C.arc i ⊆ T := subset_union_right.trans (hBdT ▸ discBd_subset T)
  have hTD : T ⊆ D := by
    obtain ⟨E, hE, hEIn, _⟩ := Surface.exists_disc_around (fun x => (hS.2.2 x).isManifoldPoint)
      R.rendition.isDisc (fun x _ => hS.2.2 x) isOpen_univ (subset_univ _)
    refine GM07.disc_subset_of_bd_in_disc hS hE hD hT (hDE.trans hEIn)
      (hTE.trans (hEIn.trans (discInt_subset E))) ?_
    rw [hBdT]
    exact union_subset (hAB.trans hCell) hArcD
  have hpB : p ∉ B := by
    intro hb
    have hNe : R.vortex ≠ B := by
      intro h
      apply C.cell_small i
      change R.rendition.dec.IsVortex B
      exact h ▸ R.isVortex
    obtain ⟨x, rfl⟩ := R.rendition.dec.meet_vertices R.vortex_mem (C.cell_mem i) hNe ⟨hp.1,hb⟩
    exact R.rendition.dec.shared_cell_vertices hS R.vortex_mem (C.cell_mem i) hNe
      ⟨hp.1,hb⟩ R.vortex R.vortex_mem hp
  have hBTX : B ∪ T ⊆ D \ {p} := by
    intro x hx
    refine ⟨(union_subset hCell hTD) hx, ?_⟩
    rintro rfl
    exact hpB (hx.elim id fun ht => hAB (hOther R.vortex R.vortex_mem ⟨ht,hp.1⟩))
  have hPathCell : walkDrawing R.rendition.dec.drawing (C.path i) ⊆ B := by
    have hn : ¬ (C.path i).Nil := fun h => (C.path_nonempty i).ne' h.length_eq_zero
    intro x hx
    rcases mem_walkDrawing _ (C.path i) hx with ⟨v, hv, rfl⟩ | ⟨e, he, hx⟩
    · obtain ⟨e, he, hv⟩ := ((C.path i).mem_support_iff_exists_mem_edges_of_not_nil hn).mp hv
      let f : G.edgeSet := ⟨e, (C.path i).edges_subset_edgeSet he⟩
      exact C.path_in_cell i f he ((R.rendition.dec.drawing.line_vertices f v).mpr hv)
    · exact C.path_in_cell i e he hx
  obtain ⟨f, hfa, hfb⟩ := C.arc_ends i
  let γ : C(unitInterval,S) := ⟨fun t => (f t).val, continuous_subtype_val.comp f.continuous⟩
  obtain ⟨q,hq⟩ := exists_path_in_walkDrawing R.rendition.dec.drawing (C.path i)
  obtain ⟨H,hHX,hH0,hH1,hHLeft,_,hHRight,_⟩ := hBTDisc.curvesHomotopicIn
    (φ₀ := γ) (φ₁ := q.toContinuousMap)
    (range_subset_iff.mpr fun t => Or.inr (hAT' (f t).property))
    (hq.trans (hPathCell.trans subset_union_left))
    (hfa.trans q.source.symm) (hfb.trans q.target.symm)
  let F : C((C.arc i) × unitInterval,S) :=
    ⟨fun z => H (f.symm z.1, z.2), H.continuous.comp
      ((f.symm.continuous.comp continuous_fst).prodMk continuous_snd)⟩
  refine ⟨F, fun z => hBTX (hHX _), ?_, fun x => ?_, ?_⟩
  · intro x
    change H (f.symm x, 0) = x.val
    rw [hH0]
    exact congrArg Subtype.val (f.apply_symm_apply x)
  · change H (f.symm x, 1) ∈ walkDrawing R.rendition.dec.drawing (C.path i)
    rw [hH1]
    exact hq (mem_range_self _)
  · intro x hx t
    have h := hPts ⟨hAT' x.property,hx⟩
    rcases h with hx | hx
    · have hEq : f.symm x = 0 := f.symm_apply_eq.mpr (Subtype.ext (hx.trans hfa.symm))
      change H (f.symm x,t) = x.val
      rw [hEq,hHLeft]
      exact hfa.trans hx.symm
    · have hEq : f.symm x = 1 := f.symm_apply_eq.mpr (Subtype.ext (hx.trans hfb.symm))
      change H (f.symm x,t) = x.val
      rw [hEq,hHRight]
      exact hfb.trans hx.symm

/-- Replace the inside virtual blocks on a clipped boundary by their
actual walks and extract a new enclosing circuit. The circuit keeps
only whole outside virtual blocks and actual edges, all within the old
disc except for the eventual expansions of those outside blocks. -/
theorem exists_essential_mixed_circuit_of_clipped_disc {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    {R : TWCylindricalRendition (S := S) G Ω} (hClean : HasCleanCells R)
    (C : R.GroundedCycle) {D F inner : Set S} (hD : IsClosedDisc D) (hDE : D ⊆ R.rendition.disk)
    (hC : discBd D = C.trace) (hF : IsClosedDisc F) (hFD : F ⊆ D)
    (hI : IsClosedDisc inner) (hIF : inner ⊆ F) (hVI : R.vortex ⊆ inner)
    (hOldAway : ∀ e : G.edgeSet, e.val ∈ C.cycle.edges →
      Disjoint (R.rendition.dec.drawing.line e) (discInt inner))
    {a b z : V} (P : G.Walk a b) (hOff : ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ P.edges)
    (hBd : discBd F ⊆ C.trace ∪ walkDrawing R.rendition.dec.drawing P)
    (hz : R.point z ∈ discBd D) (hzF : R.point z ∉ F) :
    ∃ (B : Drawing S) (L : Set S), B.IsCircuit ∧ IsClosedDisc L ∧
      L ⊆ D ∧ inner ⊆ L ∧ R.point z ∉ L ∧ discBd L = B.U ∧
      B.V ⊆ range R.point ∧
      ∀ E ∈ B.E, (∃ i, C.arc i ⊆ discBd F ∧ ¬ C.cell i ⊆ D ∧ closure E = C.arc i) ∨
        ∃ e : G.edgeSet, closure E = R.rendition.dec.drawing.line e ∧
          (e.val ∈ P.edges ∨ ∃ i, C.cell i ⊆ D ∧ e.val ∈ (C.path i).edges) := by
  classical
  let Gd := R.rendition.dec.drawing
  let hV := R.rendition.dec.closedDisc _ R.vortex_mem
  obtain ⟨p, hp⟩ := hV.nonempty_discInt
  have hMan (x : S) := (hS.2.2 x).isManifoldPoint
  have hpI := discInt_mono hMan hV hVI hp
  have hpF := discInt_mono hMan hI hIF hpI
  let U := D \ ({R.point z} ∪ discInt inner)
  let X : Set V := {x | R.point x ∈ U}
  let J : Set (Fin C.blocks) := {i | C.arc i ⊆ discBd F ∧ ¬ C.cell i ⊆ D}
  let T : Set G.edgeSet := {e | (Gd.line e ⊆ discBd F ∧ e.val ∈ P.edges) ∨
    ∃ i, C.arc i ⊆ discBd F ∧ C.cell i ⊆ D ∧ e.val ∈ (C.path i).edges}
  have hFX : discBd F ⊆ U := by
    refine fun x hx => ⟨hFD (discBd_subset F hx), ?_⟩
    rintro (rfl | hInt)
    · exact hzF (discBd_subset F hx)
    · exact (discInt_mono hMan hI hIF hInt).2 hx
  have hJ (i) (hi : i ∈ J) : C.junction i ∈ X ∧ C.junction (C.next i) ∈ X :=
    ⟨hFX (hi.1 (C.arc_ends i).left_mem), hFX (hi.1 (C.arc_ends i).right_mem)⟩
  have hOffBlock (i) (e : G.edgeSet) (he : e.val ∈ (C.path i).edges) :
      e ∉ R.rendition.dec.cellEdges R.vortex := by
    intro hev
    have hNe : C.cell i ≠ R.vortex := fun heq => C.cell_small i (heq.symm ▸ R.isVortex)
    obtain ⟨⟨u,v⟩,huv⟩ := e
    let e : G.edgeSet := ⟨s(u,v),huv⟩
    obtain ⟨x, hx, hxOff⟩ := GM14.IsLineWithEnds.nonempty_sdiff_pair (Gd.ends e rfl)
    obtain ⟨w, rfl⟩ := R.rendition.dec.meet_vertices (C.cell_mem i) R.vortex_mem hNe
      ⟨C.path_in_cell i e he hx, hev hx⟩
    exact hxOff ((Sym2.mem_iff.mp ((Gd.line_vertices e w).mp hx)).imp
      (congrArg R.point) (congrArg R.point))
  have hOffT : Disjoint T (R.rendition.dec.cellEdges R.vortex) := by
    refine Set.disjoint_left.mpr fun e he h => ?_
    rcases he with ⟨_, he⟩ | ⟨i, _, _, he⟩
    · exact hOff e h he
    · exact hOffBlock i e he h
  have hTX (e) (he : e ∈ T) : Gd.line e ⊆ U := by
    rcases he with ⟨he, _⟩ | ⟨i, hi, hc, he⟩
    · exact he.trans hFX
    · intro x hx
      refine ⟨hc (C.path_in_cell i e he hx), ?_⟩
      rintro (rfl | hInt)
      · obtain ⟨j, hj⟩ := (grounded_trace_vertex_mem_iff C z).mp (hC ▸ hz)
        have h := (grounded_block_path_properties C).2.1 i j
          (hj.symm ▸ Walk.mem_support_of_mem_edges he ((Gd.line_vertices e z).mp hx))
        have hzArc : R.point z ∈ C.arc i := by
          rcases h with h | h
          · exact (congrArg R.point hj).symm ▸ (h.symm ▸ (C.arc_ends i).left_mem)
          · exact (congrArg R.point hj).symm ▸ (h.symm ▸ (C.arc_ends i).right_mem)
        exact hzF (discBd_subset _ (hi hzArc))
      · exact Set.disjoint_left.mp (hOldAway e ((C.mem_edges_iff _).mpr ⟨i,he⟩)) hx hInt
  obtain ⟨Γ, hΓU, hΓV, hΓE⟩ := exists_drawing_of_grounded_arcs_and_edges hClean C J T X hJ
    (fun e he x hx => hTX e he ((Gd.line_vertices e x).mpr hx)) hOffT
  have hΓX : Γ.U ⊆ U := by
    rw [hΓU]
    refine union_subset (union_subset ?_ ?_) ?_
    · rintro _ ⟨x,hx,rfl⟩
      exact hx
    · exact iUnion₂_subset fun i hi => hi.1.trans hFX
    · exact iUnion₂_subset hTX
  have hΓp : Γ.U ⊆ D \ {p} := hΓX.trans <| sdiff_subset_sdiff_right
    (singleton_subset_iff.mpr (Or.inr hpI))
  have hLine (e) (he : e ∈ T) : Gd.line e ⊆ Γ.U := by
    rw [hΓU]
    exact fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨e,he,hx⟩)
  obtain ⟨B, hB, hBU, hBV, hBE⟩ := exists_circuit_on_clipped_grounded_trace hS hClean C P hOff hF hBd
  let Z := D \ {p}
  have hBVZ : B.V ⊆ Z ∩ Γ.U := by
    intro x hx
    have hw := hBU ▸ B.V_subset_U hx
    have hXd := hFX hw
    obtain ⟨v,rfl⟩ := hBV hx
    refine ⟨⟨hXd.1,fun h => hXd.2 (Or.inr ((mem_singleton_iff.mp h).symm ▸ hpI))⟩,?_⟩
    rw [hΓU]
    exact Or.inl (Or.inl (mem_image_of_mem _ hXd))
  have hSwitch (A) (hA : A ∈ B.E) :
      ∃ H : C((closure A) × unitInterval,S), (∀ x, H x ∈ Z) ∧
        (∀ x : closure A, H (x,0) = x.val) ∧
        (∀ x : closure A, H (x,1) ∈ Γ.U) ∧
        ∀ x : closure A, x.val ∈ B.V → ∀ t, H (x,t) = x.val := by
    have hAF : closure A ⊆ discBd F := hBU ▸ B.closure_subset_U hA
    have hTriv (hs : closure A ⊆ Γ.U) :
        ∃ H : C((closure A) × unitInterval,S), (∀ x, H x ∈ Z) ∧
          (∀ x : closure A, H (x,0) = x.val) ∧
          (∀ x : closure A, H (x,1) ∈ Γ.U) ∧
          ∀ x : closure A, x.val ∈ B.V → ∀ t, H (x,t) = x.val :=
      ⟨⟨fun x => x.1.val,continuous_subtype_val.comp continuous_fst⟩,
        fun x => hΓp (hs x.1.property), fun _ => rfl, fun x => hs x.property, fun _ _ _ => rfl⟩
    rcases hBE A hA with ⟨i, hr⟩ | ⟨e, he, hr⟩
    · have hi : C.arc i ⊆ discBd F := hr ▸ hAF
      by_cases hCell : C.cell i ⊆ D
      · rw [hr]
        obtain ⟨H, hH, hH₀, hH₁, hFix⟩ := exists_inside_block_homotopy hS C i hD hDE hC hCell hp
        refine ⟨H, hH, hH₀, ?_, fun x hx => hFix x (hBV hx)⟩
        intro x
        have hx := hH₁ x
        rcases mem_walkDrawing Gd (C.path i) hx with ⟨v, hv, hEq⟩ | ⟨e, he, he'⟩
        · have hn : ¬ (C.path i).Nil := fun h => (C.path_nonempty i).ne' h.length_eq_zero
          obtain ⟨f, hf, hv⟩ := ((C.path i).mem_support_iff_exists_mem_edges_of_not_nil hn).mp hv
          let f' : G.edgeSet := ⟨f, (C.path i).edges_subset_edgeSet hf⟩
          exact hEq ▸ hLine f' (Or.inr ⟨i,hi,hCell,hf⟩) ((Gd.line_vertices f' v).mpr hv)
        · exact hLine e (Or.inr ⟨i,hi,hCell,he⟩) he'
      · apply hTriv
        rw [hr,hΓU]
        exact fun _ hx => Or.inl (Or.inr (mem_iUnion₂.mpr ⟨i,⟨hi,hCell⟩,hx⟩))
    · exact hTriv (hr.symm ▸ hLine e (Or.inl ⟨hr ▸ hAF,he⟩))
  obtain ⟨f⟩ := hF.isOArc_discBd
  let f' : Circle ≃ₜ B.U := f.trans (Homeomorph.setCongr hBU.symm)
  obtain ⟨φ, hφ, hHom⟩ := exists_homotopic_curve_of_edge_homotopies B f' hBVZ hSwitch
  have heq : (⟨fun x => (f' x).val, continuous_subtype_val.comp f'.continuous⟩ : C(Circle,S)) =
      ⟨fun x => (f x).val, continuous_subtype_val.comp f.continuous⟩ := by
    ext x
    rfl
  obtain ⟨K, L, hK, hSub, hL, hLD, hLB, hpL⟩ := exists_inside_circuit_of_boundary_homotopy_on_closed_surface
    hS Γ hD hF hFD hpF hΓp f φ hφ (heq ▸ hHom)
  have hzL : R.point z ∉ L := by
    intro h
    have hInt : R.point z ∈ discInt L := ⟨h,fun hb =>
      (hΓX (hSub.U_subset (hLB ▸ hb))).2 (Or.inl rfl)⟩
    exact (discInt_mono (fun x => (hS.2.2 x).isManifoldPoint) hL hLD hInt).2 hz
  have hIL : inner ⊆ L := by
    have hOff : Disjoint (discInt inner) (discBd L) := Set.disjoint_left.mpr fun x hx hb =>
      (hΓX (hSub.U_subset (hLB ▸ hb))).2 (Or.inr hx)
    have hInside := (hL.side hMan hI.isPreconnected_discInt hOff).resolve_right
      (fun h => Set.disjoint_left.mp h hpI hpL.1)
    exact hI.subset_closure_discInt.trans
      (closure_minimal (hInside.trans (discInt_subset L)) hL.isClosed)
  refine ⟨K,L,hK,hL,hLD,hIL,hzL,hLB,
    hSub.1.trans (hΓV.symm ▸ image_subset_range _ _), ?_⟩
  intro e he
  rcases hΓE e (hSub.2 he) with ⟨i,hi,hr⟩ | ⟨f,hf,hr⟩
  · exact Or.inl ⟨i,hi.1,hi.2,hr⟩
  · refine Or.inr ⟨f,hr,?_⟩
    rcases hf with ⟨_,hf⟩ | ⟨i,_,hCi,hi⟩
    · exact Or.inl hf
    · exact Or.inr ⟨i,hCi,hi⟩

end Paper2.ExtTW2022
