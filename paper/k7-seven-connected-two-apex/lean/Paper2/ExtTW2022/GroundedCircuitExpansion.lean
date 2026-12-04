module

public import Paper2.ExtTW2022.GraphCircuitLift
public import Paper2.ExtTW2022.GroundedBlockPaths
public import Paper2.ExtTW2022.CollarObstruction
import Paper2.ExtTW2022.DiscTransport
import GraphMinor.GM11.RadialCorners
import GraphMinor.GM11.Ties
import GraphMinor.GM12.Section73LineEnds
import GraphMinor.GM14.Section6c

public section

namespace Paper2.ExtTW2022

open Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

/-- Lift a mixed circuit to an actual graph cycle. Its virtual edges
use the old exterior blocks verbatim. Their internal vertices are off
the old disc and cannot coincide with vertices of the mixed circuit. -/
theorem exists_graph_cycle_of_mixed_circuit {S V : Type}
    [TopologicalSpace S] [T2Space S] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) {D : Set S} (hD : IsClosedDisc D) (hC : discBd D = C.trace)
    (B : Drawing S) (hB : B.IsCircuit) (hBD : B.U ⊆ D) (hBV : B.V ⊆ range R.point)
    (hBE : ∀ A ∈ B.E, (∃ i, ¬ C.cell i ⊆ D ∧ closure A = C.arc i) ∨
      ∃ e : G.edgeSet, closure A = R.rendition.dec.drawing.line e) :
    ∃ (x : V) (w : G.Walk x x), w.IsCycle ∧
      (∀ e ∈ w.edges, (∃ A ∈ B.E, ∃ f : G.edgeSet, f.val = e ∧
          closure A = R.rendition.dec.drawing.line f) ∨
        ∃ A ∈ B.E, ∃ i, ¬ C.cell i ⊆ D ∧ closure A = C.arc i ∧ e ∈ (C.path i).edges) ∧
      ∀ A ∈ B.E, (∃ i, ¬ C.cell i ⊆ D ∧ closure A = C.arc i ∧
        (C.path i).edgeSet ⊆ w.edgeSet) ∨
        ∃ e : G.edgeSet, closure A = R.rendition.dec.drawing.line e ∧ e.val ∈ w.edgeSet := by
  classical
  let : Nonempty V := ⟨C.start⟩
  let g := Function.invFun R.point
  let Gd := R.rendition.dec.drawing
  have hg {x : S} (hx : x ∈ B.V) : R.point (g x) = x := Function.invFun_eq (hBV hx)
  have hOutside (i : Fin C.blocks) (hi : ¬ C.cell i ⊆ D) :
      Disjoint (C.cell i) (discInt D) := by
    have hOpt := R.rendition.dec.cell_in_crop_or_int_disjoint hS hD (C.cell_mem i)
      (hC ▸ C.trace_off_cell_interior (C.cell_mem i))
    have hOff := hOpt.resolve_left hi
    have hClosed := (hD.isOpen_discInt (fun x => (hS.2.2 x).isManifoldPoint)).isClosed_compl
    have hSub : discInt (C.cell i) ⊆ (discInt D)ᶜ :=
      fun _ hx hxD => Set.disjoint_left.mp hOff hx hxD.1
    exact Set.disjoint_left.mpr fun x hx hxD =>
      (closure_minimal hSub hClosed
        ((R.rendition.dec.closedDisc _ (C.cell_mem i)).subset_closure_discInt hx)) hxD
  let A := Fin C.blocks ⊕ G.edgeSet
  let left : A → V := Sum.elim C.junction (fun e => e.val.out.1)
  let right : A → V := Sum.elim (fun i => C.junction (C.next i)) (fun e => e.val.out.2)
  let U : A → Set S := Sum.elim C.arc Gd.line
  have hEdgeAdj (e : G.edgeSet) : G.Adj e.val.out.1 e.val.out.2 := by
    apply G.mem_edgeSet.mp
    rw [show s(e.val.out.1,e.val.out.2) = e.val from e.val.out_eq]
    exact e.property
  let path (i : A) : G.Walk (left i) (right i) := match i with
    | .inl i => C.path i
    | .inr e => (hEdgeAdj e).toWalk
  have hLine (i : A) : IsLineWithEnds (U i) (R.point (left i)) (R.point (right i)) := by
    rcases i with i | e
    · exact C.arc_ends i
    · exact Gd.ends e e.val.out_eq.symm
  obtain ⟨hPaths, hJunctions, hBlockDis⟩ := grounded_block_path_properties C
  have hPath (i : A) : (path i).IsPath ∧ 0 < (path i).length := by
    rcases i with i | e
    · exact ⟨hPaths i, C.path_nonempty i⟩
    · exact ⟨(hEdgeAdj e).isPath_toWalk, by change 0 < 1; exact Nat.zero_lt_one⟩
  have hActual (e : G.edgeSet) : (path (Sum.inr e)).edgeSet = {e.val} := by
    ext s
    change s ∈ ((hEdgeAdj e).toWalk).edges ↔ s ∈ {e.val}
    simp only [Adj.toWalk, Walk.edges_cons, Walk.edges_nil, List.mem_singleton, mem_singleton_iff]
    rw [show s(e.val.out.1,e.val.out.2) = e.val from e.val.out_eq]
  have hL (E : B.E) : ∃ i : A, closure E.val = U i ∧
      (∀ j, i = Sum.inl j → ¬ C.cell j ⊆ D) := by
    rcases hBE E.val E.property with ⟨i,hOut,hi⟩ | ⟨e,he⟩
    · exact ⟨Sum.inl i,hi,fun _ h => (Sum.inl.inj h) ▸ hOut⟩
    · exact ⟨Sum.inr e,he,fun _ h => (Sum.inr_ne_inl h).elim⟩
  choose ℓ hℓ hℓout using hL
  have hℓInj : Function.Injective ℓ := by
    intro e d he
    apply Subtype.ext
    rw [← B.closure_diff_V e.property, ← B.closure_diff_V d.property, hℓ, hℓ, he]
  let label (e : Set S) := if h : e ∈ B.E then ℓ ⟨e,h⟩ else Sum.inl ⟨0, by
    have := C.uses_multiple_cells
    omega⟩
  have hLabel (e : Set S) (he : e ∈ B.E) : label e = ℓ ⟨e,he⟩ := dite_eq_left he
  have hOrient {e : Set S} {u v : S} (h : B.toGraph.IsLink e u v) :
      (left (label e) = g u ∧ right (label e) = g v) ∨
        (right (label e) = g u ∧ left (label e) = g v) := by
    let i := label e
    have he : e ∈ B.E := h.1
    have hUe : closure e = U i := by
      change closure e = U (label e)
      rw [hLabel e he]
      exact hℓ ⟨e,he⟩
    have hLn : IsLineWithEnds (closure e) (R.point (left i)) (R.point (right i)) :=
      hUe.symm ▸ hLine i
    have hne : u ≠ v := by
      rintro rfl
      rcases B.edge_cond e he with ⟨x,y,hxy,heq,_⟩ | ⟨x,_,hO⟩
      · have hs : ({x,y} : Set S) = {u} := heq.symm.trans (by simpa using h.2.2.2)
        have hx : x = u := mem_singleton_iff.mp (hs ▸ (show x ∈ ({x,y} : Set S) from Or.inl rfl))
        have hy : y = u := mem_singleton_iff.mp (hs ▸ (show y ∈ ({x,y} : Set S) from Or.inr rfl))
        exact hxy (hx.trans hy.symm)
      · exact GM11.not_isOArc_of_subset_line ⟨hLn.choose⟩ hO Subset.rfl
    have hEnds := GM11.isLine_closure he hne h.2.2.2
    have hu := GM12.line_end_mem_pair_of_subset hEnds hLn Subset.rfl
      (Or.inl rfl) hEnds.left_mem
    have hv := GM12.line_end_mem_pair_of_subset hEnds hLn Subset.rfl
      (Or.inr rfl) hEnds.right_mem
    have hgu : R.point (g u) = u := hg h.left_mem
    have hgv : R.point (g v) = v := hg h.right_mem
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact (hne (hu.trans hv.symm)).elim
    · exact Or.inl ⟨R.point.injective (hu.symm.trans hgu.symm),
        R.point.injective (hv.symm.trans hgv.symm)⟩
    · exact Or.inr ⟨R.point.injective (hu.symm.trans hgu.symm),
        R.point.injective (hv.symm.trans hgv.symm)⟩
    · exact (hne (hu.trans hv.symm)).elim
  let piece ⦃e : Set S⦄ ⦃u v : S⦄ (h : B.toGraph.IsLink e u v) : G.Walk (g u) (g v) :=
    if hf : left (label e) = g u ∧ right (label e) = g v then
      (path (label e)).copy hf.1 hf.2
    else
      (path (label e)).reverse.copy ((hOrient h).resolve_left hf).1 ((hOrient h).resolve_left hf).2
  let Vint (i : A) := twWalkVertices (path i) \ {left i, right i}
  let Edges (i : A) := (path i).edgeSet
  have hInt (i : Fin C.blocks) (hi : ¬ C.cell i ⊆ D) (v : V) (hv : v ∈ Vint (Sum.inl i)) :
      R.point v ∉ D := by
    intro hvD
    have hPt := grounded_block_support_in_cell C i hv.1
    have hvBd : R.point v ∈ discBd D := Classical.byContradiction fun h =>
      Set.disjoint_left.mp (hOutside i hi) hPt ⟨hvD,h⟩
    obtain ⟨j,hj⟩ := (grounded_trace_vertex_mem_iff C v).mp (hC ▸ hvBd)
    have hEnds := hJunctions i j (hj.symm ▸ hv.1)
    exact hv.2 (hEnds.imp (fun h => R.point.injective ((congrArg R.point hj).symm.trans h))
      (fun h => R.point.injective ((congrArg R.point hj).symm.trans h)))
  have hRealInt (e : G.edgeSet) : Vint (Sum.inr e) = ∅ := by
    ext v
    change v ∈ twWalkVertices (hEdgeAdj e).toWalk \ {e.val.out.1,e.val.out.2} ↔ v ∈ (∅ : Set V)
    simp [twWalkVertices, Adj.toWalk]
    tauto
  have hBlockEdges := ((grounded_block_lists C Dart.edge)
    (C.cycle.edges_eq_map_darts ▸ C.isCycle.isTrail.edges_nodup)).2
  have hNoReal (i : Fin C.blocks) (hOut : ¬ C.cell i ⊆ D) (e : G.edgeSet)
      (heD : Gd.line e ⊆ D) : e.val ∉ (C.path i).edges := by
    intro h
    obtain ⟨p,hp,hOff⟩ := GM14.IsLineWithEnds.nonempty_sdiff_pair
      (Gd.ends e e.val.out_eq.symm)
    have hpCell := C.path_in_cell i e h hp
    have hpBd : p ∈ discBd D := Classical.byContradiction fun hn =>
      Set.disjoint_left.mp (hOutside i hOut) hpCell ⟨heD hp, hn⟩
    have hpRange := C.trace_drawn_nodes ⟨hC ▸ hpBd, Or.inr (mem_iUnion.mpr ⟨e,hp⟩)⟩
    obtain ⟨v,_,rfl⟩ := hpRange
    have hv : v ∈ s(e.val.out.1,e.val.out.2) := by
      rw [show s(e.val.out.1,e.val.out.2) = e.val from e.val.out_eq]
      exact (Gd.line_vertices e v).mp hp
    exact hOff ((Sym2.mem_iff.mp hv).imp (congrArg R.point) (congrArg R.point))
  obtain ⟨u,W,hW,hWLen,hWV,hWE⟩ := hB
  have hWv (u : S) (hu : u ∈ W.support) : u ∈ B.V := hWV.symm ▸ hu
  have hWe (e : Set S) (he : e ∈ W.edges) : e ∈ B.E := hWE.symm ▸ he
  have hInjective : InjOn g {x | x ∈ W.support} := fun a ha b hb he =>
    (hg (hWv a ha)).symm.trans ((congrArg R.point he).trans (hg (hWv b hb)))
  have hPiece ⦃e u v⦄ (h : B.toGraph.IsLink e u v) (_ : e ∈ W.edges) :
      (piece h).IsPath ∧ 0 < (piece h).length ∧
      twWalkVertices (piece h) \ {g u,g v} = Vint (label e) ∧ (piece h).edgeSet = Edges (label e) := by
    by_cases hf : left (label e) = g u ∧ right (label e) = g v
    · have hd : piece h = (path (label e)).copy hf.1 hf.2 := dite_eq_left hf
      rw [hd]
      have hs : twWalkVertices ((path (label e)).copy hf.1 hf.2) = twWalkVertices (path (label e)) := by
        ext x
        exact Iff.of_eq (congrArg (fun l : List V => x ∈ l) (Walk.support_copy _ _ _))
      refine ⟨(Walk.isPath_copy _ _ _).mpr (hPath _).1, ?_, ?_, ?_⟩
      · simpa only [Walk.length_copy] using (hPath (label e)).2
      · rw [hs]
        simp only [Vint, hf.1, hf.2]
      · ext x
        change x ∈ ((path (label e)).copy hf.1 hf.2).edges ↔ x ∈ (path (label e)).edges
        rw [Walk.edges_copy]
    · have hh := (hOrient h).resolve_left hf
      have hd : piece h = (path (label e)).reverse.copy hh.1 hh.2 := dite_eq_right hf
      rw [hd]
      have hs : twWalkVertices ((path (label e)).reverse.copy hh.1 hh.2) =
          twWalkVertices (path (label e)) := by
        ext x
        change x ∈ ((path (label e)).reverse.copy _ _).support ↔ x ∈ (path (label e)).support
        rw [Walk.support_copy,Walk.support_reverse,List.mem_reverse]
      refine ⟨(Walk.isPath_copy _ _ _).mpr ((Walk.isPath_reverse_iff _).mpr (hPath _).1),
        ?_, ?_, ?_⟩
      · simpa only [Walk.length_copy, Walk.length_reverse] using (hPath (label e)).2
      · rw [hs]
        simp only [Vint, hh.1, hh.2, pair_comm]
      · ext x
        change x ∈ ((path (label e)).reverse.copy hh.1 hh.2).edges ↔ x ∈ (path (label e)).edges
        rw [Walk.edges_copy, Walk.edges_reverse,List.mem_reverse]
  have hAway (e : Set S) (he : e ∈ W.edges) :
      Disjoint (Vint (label e)) (g '' {x | x ∈ W.support}) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ hv ⟨x,hx,rfl⟩
    have hE := hWe e he
    have hL := hLabel e hE
    cases h : label e with
    | inl i =>
      have hOut := hℓout ⟨e,hE⟩ i (hL.symm.trans h)
      apply hInt i hOut (g x) (h ▸ hv)
      rw [hg (hWv x hx)]
      exact hBD (B.V_subset_U (hWv x hx))
    | inr f =>
      exact (hRealInt f ▸ h ▸ hv).elim
  have hLabelData {e d : Set S} (he : e ∈ W.edges) (hd : d ∈ W.edges) (hne : e ≠ d) :
      label e ≠ label d := by
    intro h
    exact hne (congrArg Subtype.val (hℓInj ((hLabel e (hWe e he)).symm.trans
      (h.trans (hLabel d (hWe d hd))))))
  have hInteriorDis {e d : Set S} (he : e ∈ W.edges) (hd : d ∈ W.edges) (hne : e ≠ d) :
      Disjoint (Vint (label e)) (Vint (label d)) := by
    have h := hLabelData he hd hne
    rcases h₁ : label e with i | f <;> rcases h₂ : label d with j | g'
    · refine Set.disjoint_left.mpr fun v hi hj => ?_
      have hij : i ≠ j := fun e => h (h₁.trans ((congrArg Sum.inl e).trans h₂.symm))
      have hV := hBlockDis hij hi.1 hj.1
      exact hi.2 (hV.imp (fun h => R.point.injective h) (fun h => R.point.injective h))
    · rw [hRealInt]
      exact disjoint_empty _
    · rw [hRealInt]
      exact empty_disjoint _
    · rw [hRealInt]
      exact empty_disjoint _
  have hRawIn {e : Set S} {f : G.edgeSet} (he : e ∈ W.edges) (h : label e = Sum.inr f) :
      Gd.line f ⊆ D := by
    have hr := (hLabel e (hWe e he)).symm.trans h
    have hc : closure e = U (Sum.inr f) := hr ▸ hℓ ⟨e,hWe e he⟩
    change U (Sum.inr f) ⊆ D
    rw [← hc]
    exact (B.closure_subset_U (hWe e he)).trans hBD
  have hEdgeDis {e d : Set S} (he : e ∈ W.edges) (hd : d ∈ W.edges) (hne : e ≠ d) :
      Disjoint (Edges (label e)) (Edges (label d)) := by
    have h := hLabelData he hd hne
    rcases h₁ : label e with i | f <;> rcases h₂ : label d with j | g'
    · refine Set.disjoint_left.mpr fun z hz hz' => ?_
      have hij : i ≠ j := fun e => h (h₁.trans ((congrArg Sum.inl e).trans h₂.symm))
      change z ∈ (C.path i).edges at hz
      change z ∈ (C.path j).edges at hz'
      exact List.disjoint_left.mp (hBlockEdges hij)
        ((C.path i).edges_eq_map_darts ▸ hz) ((C.path j).edges_eq_map_darts ▸ hz')
    · change Disjoint (C.path i).edgeSet ((path (Sum.inr g')).edgeSet)
      rw [hActual]
      have hOut := hℓout ⟨e,hWe e he⟩ i ((hLabel e (hWe e he)).symm.trans h₁)
      exact Set.disjoint_singleton_right.mpr (hNoReal i hOut g' (hRawIn hd h₂))
    · change Disjoint ((path (Sum.inr f)).edgeSet) (C.path j).edgeSet
      rw [hActual]
      have hOut := hℓout ⟨d,hWe d hd⟩ j ((hLabel d (hWe d hd)).symm.trans h₂)
      exact Set.disjoint_singleton_left.mpr (hNoReal j hOut f (hRawIn he h₁))
    · change Disjoint ((path (Sum.inr f)).edgeSet) ((path (Sum.inr g')).edgeSet)
      rw [hActual,hActual,Set.disjoint_singleton]
      exact fun hn => h (h₁.trans ((congrArg Sum.inr (Subtype.ext hn)).trans h₂.symm))
  obtain ⟨hCycle, _, hEdges⟩ := expandGraphWalk_isCycle W hW hWLen g hInjective
    (Vint ∘ label) (Edges ∘ label) piece hPiece hAway (fun {_ _} he hd hn => hInteriorDis he hd hn)
    (fun {_ _} he hd hn => hEdgeDis he hd hn)
  refine ⟨g u,expandGraphWalk g piece W,hCycle,?_,?_⟩
  · intro e he
    have he' : e ∈ ⋃ i ∈ {d | d ∈ W.edges}, Edges (label i) := hEdges ▸ he
    obtain ⟨d,hd,hde⟩ := mem_iUnion₂.mp he'
    have hL := hLabel d (hWe d hd)
    cases h : label d with
    | inl i =>
      have hEq := hL.symm.trans h
      have hU' : closure d = U (Sum.inl i) := hEq ▸ hℓ ⟨d,hWe d hd⟩
      have hE' : e ∈ Edges (Sum.inl i) := h ▸ hde
      exact Or.inr ⟨d,hWe d hd,i,hℓout ⟨d,hWe d hd⟩ i hEq,hU',hE'⟩
    | inr f =>
      have hEq := hL.symm.trans h
      have hU' : closure d = U (Sum.inr f) := hEq ▸ hℓ ⟨d,hWe d hd⟩
      have hEdge : e ∈ (path (Sum.inr f)).edgeSet := h ▸ hde
      rw [hActual] at hEdge
      exact Or.inl ⟨d,hWe d hd,f,hEdge.symm,hU'⟩
  · intro A hA
    have hAE : A ∈ W.edges := by
      change A ∈ {e | e ∈ W.edges}
      rwa [← hWE]
    have hL := hLabel A hA
    have hInclude : Edges (label A) ⊆ (expandGraphWalk g piece W).edgeSet := by
      intro e he
      rw [hEdges]
      exact mem_iUnion₂.mpr ⟨A,hAE,he⟩
    cases h : label A with
    | inl i =>
      have hEq := hL.symm.trans h
      have hU' : closure A = U (Sum.inl i) := hEq ▸ hℓ ⟨A,hA⟩
      have hInc : Edges (Sum.inl i) ⊆ (expandGraphWalk g piece W).edgeSet := h ▸ hInclude
      exact Or.inl ⟨i,hℓout ⟨A,hA⟩ i hEq,hU',hInc⟩
    | inr f =>
      have hEq := hL.symm.trans h
      have hU' : closure A = U (Sum.inr f) := hEq ▸ hℓ ⟨A,hA⟩
      have ho : f.val ∈ (path (Sum.inr f)).edgeSet := hActual f ▸ mem_singleton _
      exact Or.inr ⟨f,hU',hInclude (h.symm ▸ ho)⟩

end Paper2.ExtTW2022
