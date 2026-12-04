module

public import Paper2.ExtTW2022.CyclicCellBlocks
public import Paper2.ExtTW2022.GroundedCircuitExpansion
import Paper2.ExtTW2022.AnnularGrid
import GraphMinor.GM11.CircuitRegions

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem circuit_mem_iff_edge_closure {S : Type} [TopologicalSpace S] [T2Space S]
    (B : Drawing S) (hB : B.IsCircuit) {x : S} : x ∈ B.U ↔ ∃ E ∈ B.E, x ∈ closure E := by
  refine ⟨fun hx => ?_, fun ⟨E,hE,hx⟩ => B.closure_subset_U hE hx⟩
  rw [B.U_eq] at hx
  rcases hx with hx | hx
  · exact GM11.exists_edge_at_vertex hB hx
  · obtain ⟨E,hE,hxE⟩ := mem_iUnion₂.mp hx
    exact ⟨E,hE,hxE⟩

/-- The blocks of the expanded circuit replace inside drawing edges by their
graph paths and keep the virtual arcs of outside blocks. Their geometric
union equals the original circuit. -/
theorem exists_mixed_block_assignment {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle)
    {D L : Set S} (hD : IsClosedDisc D) (hDbd : discBd D = C.trace)
    (B : Drawing S) (hB : B.IsCircuit) (hBD : B.U ⊆ D) (hLB : discBd L = B.U)
    {u : V} {W : G.Walk u u} {cell : G.edgeSet → Set S}
    (K : CycleCellBlocks R.rendition.dec cell W)
    (hOwn : ∀ e E, E ∈ R.rendition.dec.cells → e ∈ R.rendition.dec.cellEdges E → cell e = E)
    (hOwnerIn : ∀ e, R.rendition.dec.drawing.line e ⊆ D → cell e ⊆ D)
    (hFrom : ∀ e ∈ W.edges, (∃ A ∈ B.E, ∃ f : G.edgeSet, f.val = e ∧
          closure A = R.rendition.dec.drawing.line f) ∨
        ∃ A ∈ B.E, ∃ i, ¬ C.cell i ⊆ D ∧ closure A = C.arc i ∧ e ∈ (C.path i).edges)
    (hTo : ∀ A ∈ B.E, (∃ i, ¬ C.cell i ⊆ D ∧ closure A = C.arc i ∧
        (C.path i).edgeSet ⊆ W.edgeSet) ∨
        ∃ e : G.edgeSet, closure A = R.rendition.dec.drawing.line e ∧ e.val ∈ W.edgeSet) :
    ∃ keep : Fin K.blocks → Option (Fin C.blocks),
      (∀ i j, keep i = some j → K.cells i = C.cell j ∧
        ((K.junction i = C.junction j ∧ K.junction (K.next i) = C.junction (C.next j)) ∨
          (K.junction i = C.junction (C.next j) ∧ K.junction (K.next i) = C.junction j))) ∧
      (∀ i, keep i = none → K.cells i ⊆ D) ∧
      discBd L = ⋃ i, match keep i with
        | none => walkDrawing R.rendition.dec.drawing (K.path i)
        | some j => C.arc j := by
  classical
  let dec := R.rendition.dec
  have hBlocks (e : Sym2 V) : e ∈ W.edges ↔ ∃ i, e ∈ (K.path i).edges := by
    simp only [Walk.edges_eq_map_darts, List.mem_map, K.cycle_blocks, List.mem_flatten, List.mem_ofFn]
    constructor
    · rintro ⟨d,⟨_,⟨i,rfl⟩,hd⟩,he⟩
      exact ⟨i,d,hd,he⟩
    · rintro ⟨i,d,hd,he⟩
      exact ⟨d,⟨(K.path i).darts,⟨i,rfl⟩,hd⟩,he⟩
  have hBlockNonempty (i : Fin K.blocks) : ¬ (K.path i).Nil :=
    fun h => (K.path_nonempty i).ne' h.length_eq_zero
  have hOldNonempty (j : Fin C.blocks) : ¬ (C.path j).Nil :=
    fun h => (C.path_nonempty j).ne' h.length_eq_zero
  have hIncident {a b v : V} (w : G.Walk a b) (hw : ¬ w.Nil) (hv : v ∈ w.support) :
      ∃ e : G.edgeSet, e.val ∈ w.edges ∧ v ∈ e.val := by
    obtain ⟨e,he,hv⟩ := (w.mem_support_iff_exists_mem_edges_of_not_nil hw).mp hv
    exact ⟨⟨e,w.edges_subset_edgeSet he⟩,he,hv⟩
  have hColorOld (j : Fin C.blocks) {e : G.edgeSet} (he : e.val ∈ (C.path j).edges) :
      cell e = C.cell j := hOwn e _ (C.cell_mem j) (C.path_in_cell j e he)
  have hRawIn {E : Set S} (hE : E ∈ B.E) {e : G.edgeSet}
      (he : closure E = dec.drawing.line e) : dec.drawing.line e ⊆ D := by
    rw [← he]
    exact (B.closure_subset_U hE).trans hBD
  let old (i : Fin K.blocks) (j : Fin C.blocks) :=
    ¬ C.cell j ⊆ D ∧ K.cells i = C.cell j ∧ ∃ E ∈ B.E, closure E = C.arc j
  let keep (i : Fin K.blocks) : Option (Fin C.blocks) :=
    if h : ∃ j, old i j then some (Classical.choose h) else none
  have hKeepOld {i j} (h : keep i = some j) : old i j := by
    by_cases he : ∃ j, old i j
    · have hj : Classical.choose he = j := Option.some.inj ((dite_eq_left he).symm.trans h)
      exact hj ▸ Classical.choose_spec he
    · have hf : keep i = none := dite_eq_right he
      rw [hf] at h
      cases h
  have hOldKeep {i j} (hj : old i j) : keep i = some j := by
    have he : ∃ j, old i j := ⟨j,hj⟩
    have hChosen : old i (Classical.choose he) := Classical.choose_spec he
    have hEq := grounded_block_cells_injective C (hChosen.2.1.symm.trans hj.2.1)
    simp only [keep,dite_eq_left he,hEq]
  have hInside (i : Fin K.blocks) (hi : keep i = none) : K.cells i ⊆ D := by
    obtain ⟨e,he,_⟩ := hIncident (K.path i) (hBlockNonempty i) (K.path i).start_mem_support
    have hCol := (K.path_cell i e he).1
    rcases hFrom _ ((hBlocks e.val).mpr ⟨i,he⟩) with ⟨E,hE,f,hf,hr⟩ | ⟨E,hE,j,hj,hr,hEdge⟩
    · have hEq : f = e := Subtype.ext hf
      exact hCol ▸ hEq ▸ hOwnerIn f (hRawIn hE hr)
    · have hj' := hOldKeep ⟨hj,hCol.symm.trans (hColorOld j hEdge),E,hE,hr⟩
      rw [hi] at hj'
      cases hj'
  have hOldEdges {i j} (hi : keep i = some j) (e : G.edgeSet) (he : e.val ∈ (K.path i).edges) :
      e.val ∈ (C.path j).edges := by
    have ⟨hOut,hCell,_⟩ := hKeepOld hi
    have hCol := (K.path_cell i e he).1.trans hCell
    rcases hFrom _ ((hBlocks e.val).mpr ⟨i,he⟩) with ⟨E,hE,f,hf,hr⟩ | ⟨_,_,k,_,_,hEdge⟩
    · have hEq : f = e := Subtype.ext hf
      exact (hOut (hCol ▸ hEq ▸ hOwnerIn f (hRawIn hE hr))).elim
    · have hk : k = j := grounded_block_cells_injective C ((hColorOld k hEdge).symm.trans hCol)
      exact hk ▸ hEdge
  have hOutside {j : Fin C.blocks} (hj : ¬ C.cell j ⊆ D) : Disjoint (C.cell j) (discInt D) := by
    have h := (dec.cell_in_crop_or_int_disjoint hS hD (C.cell_mem j)
      (hDbd ▸ C.trace_off_cell_interior (C.cell_mem j))).resolve_left hj
    have hSub : discInt (C.cell j) ⊆ (discInt D)ᶜ := fun _ hx hy => Set.disjoint_left.mp h hx hy.1
    exact Set.disjoint_left.mpr fun x hx hy => closure_minimal hSub
      (hD.isOpen_discInt (fun x => (hS.2.2 x).isManifoldPoint)).isClosed_compl
      ((dec.closedDisc _ (C.cell_mem j)).subset_closure_discInt hx) hy
  obtain ⟨_, hJunction, hInter⟩ := grounded_block_path_properties C
  have hTouchOld {i k : Fin K.blocks} (hik : i ≠ k) {j : Fin C.blocks} (hi : keep i = some j)
      {v : V} (hv : v ∈ (K.path i).support) (hw : v ∈ (K.path k).support) :
      v ∈ ({C.junction j,C.junction (C.next j)} : Set V) := by
    obtain ⟨e,he,hve⟩ := hIncident (K.path i) (hBlockNonempty i) hv
    have hvOld := Walk.mem_support_of_mem_edges (hOldEdges hi e he) hve
    obtain ⟨f,hf,hvf⟩ := hIncident (K.path k) (hBlockNonempty k) hw
    have hPair : R.point v ∈ ({R.point (C.junction j),R.point (C.junction (C.next j))} : Set S) := by
      rcases hFrom _ ((hBlocks f.val).mpr ⟨k,hf⟩) with ⟨E,hE,g,hg,hr⟩ | ⟨_,_,l,_,_,hEdge⟩
      · have hEq : g = f := Subtype.ext hg
        have hLine : dec.drawing.line f ⊆ D := hEq ▸ hRawIn hE hr
        have hvD := hLine ((dec.drawing.line_vertices f v).mpr hvf)
        have hNo : R.point v ∉ discInt D := fun h =>
          Set.disjoint_left.mp (hOutside (hKeepOld hi).1) (grounded_block_support_in_cell C j hvOld) h
        have hvBd : R.point v ∈ discBd D := by
          by_contra h; exact hNo ⟨hvD,h⟩
        obtain ⟨l,hl⟩ := (grounded_trace_vertex_mem_iff C v).mp (hDbd ▸ hvBd)
        exact hl ▸ hJunction j l (hl.symm ▸ hvOld)
      · have hk : K.cells k = C.cell l := (K.path_cell k f hf).1.symm.trans (hColorOld l hEdge)
        have hjl : j ≠ l := fun h => hik (K.cells_injective ((hKeepOld hi).2.1.trans
          ((congrArg C.cell h).trans hk.symm)))
        exact hInter hjl hvOld (Walk.mem_support_of_mem_edges hEdge hvf)
    exact hPair.imp (fun h => R.point.injective h) (fun h => R.point.injective h)
  have hKeepEnds (i : Fin K.blocks) (j : Fin C.blocks) (hi : keep i = some j) :
      (K.junction i = C.junction j ∧ K.junction (K.next i) = C.junction (C.next j)) ∨
      (K.junction i = C.junction (C.next j) ∧ K.junction (K.next i) = C.junction j) := by
    obtain ⟨k,hk⟩ := K.next_surjective i
    have hik : i ≠ k := fun h => K.next_ne k (hk.trans h)
    have ha := hTouchOld hik hi (K.path i).start_mem_support (hk ▸ (K.path k).end_mem_support)
    have hb := hTouchOld (K.next_ne i).symm hi (K.path i).end_mem_support
      (K.path (K.next i)).start_mem_support
    have hn : K.junction i ≠ K.junction (K.next i) := K.junction_injective.ne (K.next_ne i).symm
    rcases ha with ha | ha <;> rcases hb with hb | hb
    · exact (hn (ha.trans hb.symm)).elim
    · exact Or.inl ⟨ha,hb⟩
    · exact Or.inr ⟨ha,hb⟩
    · exact (hn (ha.trans hb.symm)).elim
  let M (i : Fin K.blocks) := match keep i with
    | none => walkDrawing dec.drawing (K.path i)
    | some j => C.arc j
  refine ⟨keep,fun i j h => ⟨(hKeepOld h).2.1,hKeepEnds i j h⟩,hInside,?_⟩
  change discBd L = ⋃ i, M i
  rw [hLB]
  apply Subset.antisymm
  · intro x hx
    obtain ⟨E,hE,hxE⟩ := (circuit_mem_iff_edge_closure B hB).mp hx
    rcases hTo E hE with ⟨j,hOut,hArc,hEdges⟩ | ⟨e,he,hEdge⟩
    · obtain ⟨e,he,_⟩ := hIncident (C.path j) (hOldNonempty j) (C.path j).start_mem_support
      obtain ⟨i,hi⟩ := (hBlocks e.val).mp (hEdges he)
      have hCell := (K.path_cell i e hi).1.symm.trans (hColorOld j he)
      have h := hOldKeep ⟨hOut,hCell,E,hE,hArc⟩
      exact mem_iUnion.mpr ⟨i,by simpa only [M,h] using (hArc ▸ hxE : x ∈ C.arc j)⟩
    · obtain ⟨i,hi⟩ := (hBlocks e.val).mp hEdge
      have hCIn : K.cells i ⊆ D := (K.path_cell i e hi).1 ▸ hOwnerIn e (hRawIn hE he)
      have h : keep i = none := by
        cases hk : keep i with
        | none => rfl
        | some j => exact ((hKeepOld hk).1 ((hKeepOld hk).2.1 ▸ hCIn)).elim
      have hx' := (mem_walkDrawing_iff_mem_edge_arc dec.drawing _ (hBlockNonempty i)).mpr
        ⟨e,hi,he ▸ hxE⟩
      exact mem_iUnion.mpr ⟨i,by simpa only [M,h] using hx'⟩
  · intro x hx
    obtain ⟨i,hx⟩ := mem_iUnion.mp hx
    cases hi : keep i with
    | none =>
      have hx' : x ∈ walkDrawing dec.drawing (K.path i) := by simpa only [M,hi] using hx
      obtain ⟨e,he,hxe⟩ := (mem_walkDrawing_iff_mem_edge_arc dec.drawing _ (hBlockNonempty i)).mp hx'
      rcases hFrom _ ((hBlocks e.val).mpr ⟨i,he⟩) with ⟨E,hE,f,hf,hr⟩ | ⟨_,_,j,hj,_,hEdge⟩
      · have hEq : f = e := Subtype.ext hf
        exact B.closure_subset_U hE (hr.symm ▸ hEq.symm ▸ hxe)
      · have hCol := (K.path_cell i e he).1.symm.trans (hColorOld j hEdge)
        exact (hj (hCol ▸ hInside i hi)).elim
    | some j =>
      obtain ⟨_,_,E,hE,hArc⟩ := hKeepOld hi
      exact B.closure_subset_U hE (hArc.symm ▸ (show x ∈ C.arc j by simpa only [M,hi] using hx))

end Paper2.ExtTW2022
