module

public import Paper2.ExtTW2022.CollarObstruction
public import Paper2.ExtTW2022.RimCycleDrawing
import GraphMinor.GM11.OArcCircuit
import GraphMinor.GM11.RadialChord
import GraphMinor.Surface.DiscFan
import GraphMinor.GM12.Section4FiniteLineDrawing

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

private theorem point_mem_walkDrawing_of_mem_support {S V : Type} [TopologicalSpace S]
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
  classical
  let D := R.rendition.dec.drawing
  let W := R.point '' (range C.junction ∪ twWalkVertices P)
  let I := Fin C.blocks ⊕ {e : G.edgeSet // e.val ∈ P.edges}
  let L : I → Set S := Sum.elim C.arc (fun e => D.line e.val)
  let u : I → S := Sum.elim (fun i => R.point (C.junction i))
    (fun e => R.point e.val.val.out.1)
  let v : I → S := Sum.elim (fun i => R.point (C.junction (C.next i)))
    (fun e => R.point e.val.val.out.2)
  have hLine (i : I) : IsLineWithEnds (L i) (u i) (v i) := by
    rcases i with i | e
    · exact C.arc_ends i
    · exact D.ends e.val e.val.val.out_eq.symm
  have hNe (i : I) : u i ≠ v i := (hLine i).ne'
  have hU (i : I) : u i ∈ W := by
    rcases i with i | e
    · exact mem_image_of_mem _ (Or.inl (mem_range_self i))
    · exact mem_image_of_mem _ (Or.inr (Walk.mem_support_of_mem_edges e.property
        (Sym2.out_fst_mem _)))
  have hV (i : I) : v i ∈ W := by
    rcases i with i | e
    · exact mem_image_of_mem _ (Or.inl (mem_range_self (C.next i)))
    · exact mem_image_of_mem _ (Or.inr (Walk.mem_support_of_mem_edges e.property
        (Sym2.out_snd_mem _)))
  have hEnds (i : I) : L i ∩ W = {u i, v i} := by
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨hp, ⟨w, _, rfl⟩⟩
      rcases i with i | e
      · obtain ⟨T, _, _, hT, _, hPts⟩ := C.shift i
        exact hPts ⟨discBd_subset _ (hT.symm ▸ Or.inr hp), mem_range_self _⟩
      · have hw := (D.line_vertices e.val w).mp hp
        rw [← e.val.val.out_eq] at hw
        exact (Sym2.mem_iff.mp hw).imp (congrArg R.point) (congrArg R.point)
    · rintro p (rfl | rfl)
      · exact ⟨(hLine _).left_mem, hU _⟩
      · exact ⟨(hLine _).right_mem, hV _⟩
  have hOpen {i : Fin C.blocks} {p : S} (hi : p ∈ C.arc i) (hp : p ∈ range R.point) : p ∈ W := by
    obtain ⟨x, rfl⟩ := hp
    exact mem_image_of_mem _ (Or.inl ((grounded_trace_vertex_mem_iff C x).mp (mem_iUnion.mpr ⟨i, hi⟩)))
  have hMixed {i : Fin C.blocks} {e : G.edgeSet} {p : S} (hi : p ∈ C.arc i)
      (he : p ∈ D.line e) : p ∈ W := by
    apply hOpen hi
    by_contra hn
    obtain ⟨B, hB, hEB⟩ := R.rendition.dec.edges_in_cells e
    rcases C.arc_off_cells i B hB ⟨hi, discInt_subset _ (hEB ⟨he, hn⟩)⟩ with h | h
    · exact hn ⟨_, h.symm⟩
    · exact hn ⟨_, h.symm⟩
  have hMeet ⦃i j : I⦄ (hne : i ≠ j) : L i ∩ L j ⊆ W := by
    rintro p ⟨hi, hj⟩
    rcases i with i | e <;> rcases j with j | f
    · rcases (C.arc_intersections (fun he => hne (congrArg Sum.inl he)) ⟨hi, hj⟩).1 with h | h
      · exact h.symm ▸ hU (Sum.inl i)
      · exact h.symm ▸ hV (Sum.inl i)
    · exact hMixed hi hj
    · exact hMixed hj hi
    · by_cases hp : p ∈ range R.point
      · obtain ⟨w, rfl⟩ := hp
        exact mem_image_of_mem _ (Or.inr (Walk.mem_support_of_mem_edges e.property
          ((D.line_vertices e.val w).mp hi)))
      · have hef : e.val ≠ f.val := fun h => hne (congrArg Sum.inr (Subtype.ext h))
        exact (hOff e.val (crossing_edges_mem_vortex hClean hef hi hj hp).1 e.property).elim
  obtain ⟨Γ, hΓU, hΓV, hΓE⟩ := GM12.exists_drawing_of_finite_lines
    (Set.toFinite W) (E := (univ : Set I)) finite_univ L u v
    (fun i _ => hLine i) (fun i _ => hNe i) (fun i _ => hEnds i) (fun _ _ _ _ h => hMeet h)
  refine ⟨Γ, ?_, hΓV, ?_⟩
  · rw [hΓU]
    refine Subset.antisymm ?_ ?_
    · rintro p (hp | hp)
      · obtain ⟨x, hx | hx, rfl⟩ := hp
        · exact Or.inl ((grounded_trace_vertex_mem_iff C x).mpr hx)
        · exact Or.inr (point_mem_walkDrawing_of_mem_support D P hx)
      · obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hp
        rcases i with i | e
        · exact Or.inl (mem_iUnion.mpr ⟨i, hi⟩)
        · exact Or.inr (line_subset_walkDrawing_of_mem_edges D P e.val e.property hi)
    · rintro p (hp | hp)
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hp
        exact Or.inr (mem_iUnion₂.mpr ⟨Sum.inl i, mem_univ _, hi⟩)
      · rcases mem_walkDrawing D P hp with ⟨x,hx,rfl⟩ | ⟨e, he, hp⟩
        · exact Or.inl (mem_image_of_mem _ (Or.inr hx))
        · exact Or.inr (mem_iUnion₂.mpr ⟨Sum.inr ⟨e, he⟩, mem_univ _, hp⟩)
  · intro E hE
    obtain ⟨i, _, rfl⟩ := hΓE ▸ hE
    have hCl := GM11.closure_sdiff_pair (hLine i)
    rcases i with i | e
    · exact Or.inl ⟨i, hCl⟩
    · exact Or.inr ⟨e.val, e.property, hCl⟩

/-- The clipped boundary is a circuit in the drawing of the old trace
and the middle transaction path. -/
theorem exists_circuit_on_clipped_grounded_trace {S V : Type}
    [TopologicalSpace S] [T2Space S] [ConnectedSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (hClean : HasCleanCells R) (C : R.GroundedCycle) {a b : V} (P : G.Walk a b)
    (hOff : ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ P.edges)
    {F : Set S} (hF : IsClosedDisc F)
    (hBd : discBd F ⊆ C.trace ∪ walkDrawing R.rendition.dec.drawing P) :
    ∃ B : Drawing S, B.IsCircuit ∧ B.U = discBd F ∧
      (∀ E ∈ B.E, (∃ i, closure E = C.arc i) ∨
        ∃ e : G.edgeSet, e.val ∈ P.edges ∧ closure E = R.rendition.dec.drawing.line e) := by
  obtain ⟨Γ, hU, _, hE⟩ := exists_drawing_of_grounded_trace_and_exterior_walk hClean C P hOff
  obtain ⟨B, hB, hSub, hBU⟩ := GM11.exists_circuit_of_oArc hF.isOArc_discBd (hU.symm ▸ hBd)
  exact ⟨B, hB, hBU, fun E h => hE E (hSub.2 h)⟩

end Paper2.ExtTW2022
