module

public import GraphMinor.GM17.Section2
import GraphMinor.Surface.Cuffs

@[expose] public section

namespace Paper2.ExtDT2014

open GraphMinor GraphMinor.GM17 GraphMinor.Surface Set

universe u v

variable {V : Type u} {E : Type v} {G : Hypergraph V E}

/-- An internal cell is retained separately, while the border cells of
each cuff are grouped into one society. -/
abbrev PortrayalPart (π : Portrayal G) :=
  {c : Set π.S // c ∈ π.Γ.C ∧ ¬ (c ∩ bd π.S).Nonempty} ⊕ cuffs π.S

def portrayalPartCells (π : Portrayal G) (i : PortrayalPart π) : Set (Set π.S) :=
  match i with
  | .inl c => {c.val}
  | .inr Θ => {c ∈ π.Γ.C | (c ∩ Θ.val).Nonempty}

def portrayalPartNodes (π : Portrayal G) (i : PortrayalPart π) : Set π.S :=
  match i with
  | .inl c => tilde c.val
  | .inr Θ => π.Γ.N ∩ Θ.val

theorem portrayalPartNodes_subset (π : Portrayal G) (i : PortrayalPart π) :
    portrayalPartNodes π i ⊆ π.Γ.N := by
  let : T2Space π.S := π.isSurface.2.1
  cases i with
  | inl c => exact π.Γ.tilde_subset_N c.2.1
  | inr _ => exact inter_subset_left

def portrayalPartBoundary (π : Portrayal G) (i : PortrayalPart π) : Set V :=
  π.gammaImage (portrayalPartNodes π i)

theorem portrayalPartCells_subset (π : Portrayal G) (i : PortrayalPart π) :
    portrayalPartCells π i ⊆ π.Γ.C := by
  cases i with
  | inl c => rintro _ rfl; exact c.2.1
  | inr Θ => exact sep_subset _ _

theorem portrayalPartCells_disjoint (π : Portrayal G) {i j : PortrayalPart π} (hij : i ≠ j) :
    Disjoint (portrayalPartCells π i) (portrayalPartCells π j) := by
  let : T2Space π.S := π.isSurface.2.1
  apply Set.disjoint_left.mpr
  intro c hi hj
  cases i with
  | inl a =>
    obtain rfl : c = a.val := hi
    cases j with
    | inl b => exact hij (congrArg Sum.inl (Subtype.ext (show a.val = b.val from hj)))
    | inr Θ =>
      exact a.2.2 ((π.Γ.border_cell_subset_cuff hj.1 Θ.2 hj.2).2.1 ▸ hj.2)
  | inr Θ =>
    cases j with
    | inl a =>
      obtain rfl : c = a.val := hj
      exact a.2.2 ((π.Γ.border_cell_subset_cuff hi.1 Θ.2 hi.2).2.1 ▸ hi.2)
    | inr Ψ =>
      have hΨΘ := (π.Γ.border_cell_subset_cuff hi.1 Θ.2 hi.2).2.2.2.2 Ψ Ψ.2 hj.2
      exact hij (congrArg Sum.inr (Subtype.ext hΨΘ.symm))

/-- Every original cell is retained as its own part or put in the part
of the unique cuff it borders. -/
theorem exists_portrayalPart_of_cell (π : Portrayal G) {c : Set π.S} (hc : c ∈ π.Γ.C) :
    ∃ i : PortrayalPart π, c ∈ portrayalPartCells π i := by
  by_cases h : (c ∩ bd π.S).Nonempty
  · obtain ⟨x, hxc, hx⟩ := h
    let Θ := connectedComponentIn (bd π.S) x
    exact ⟨.inr ⟨Θ, x, hx, rfl⟩, hc, x, hxc, mem_connectedComponentIn hx⟩
  · exact ⟨.inl ⟨c, hc, h⟩, rfl⟩

/-- The graph parts cover every host vertex and edge. -/
theorem portrayalParts_cover (π : Portrayal G) :
    (∀ x ∈ G.vertexSet, ∃ i, x ∈ (π.cellsUnion (portrayalPartCells π i)).vertexSet) ∧
    (∀ e ∈ G.edgeSet, ∃ i, e ∈ (π.cellsUnion (portrayalPartCells π i)).edgeSet) := by
  constructor
  · intro x hx
    obtain ⟨c, hc, hxc⟩ := π.p1_vertex x hx
    obtain ⟨i, hi⟩ := exists_portrayalPart_of_cell π hc
    exact ⟨i, (π.cellGraph_le_cellsUnion hi hc).vertexSet_subset hxc⟩
  · intro e he
    obtain ⟨c, hc, hec⟩ := π.p1_edge e he
    obtain ⟨i, hi⟩ := exists_portrayalPart_of_cell π hc
    exact ⟨i, (π.cellGraph_le_cellsUnion hi hc).edgeSet_subset hec⟩

/-- Distinct parts inherit the edge partition of the portrayal. -/
theorem portrayalParts_disjoint_edges (π : Portrayal G) :
    Pairwise (fun i j : PortrayalPart π => Disjoint
      (π.cellsUnion (portrayalPartCells π i)).edgeSet
      (π.cellsUnion (portrayalPartCells π j)).edgeSet) := by
  intro i j hij
  refine Set.disjoint_left.mpr ?_
  intro e hi hj
  rw [Portrayal.cellsUnion, mem_iUnion₂] at hi hj
  obtain ⟨c, ⟨hci, hc⟩, hec⟩ := hi
  obtain ⟨d, ⟨hdj, hd⟩, hed⟩ := hj
  have hcd : c ≠ d := fun h => Set.disjoint_left.mp (portrayalPartCells_disjoint π hij) hci (h.symm ▸ hdj)
  exact Set.disjoint_left.mp (π.p1_disjoint c hc d hd hcd) hec hed

/-- Every boundary vertex belongs to the graph of its part. -/
theorem portrayalPartBoundary_subset (π : Portrayal G) (i : PortrayalPart π) :
    portrayalPartBoundary π i ⊆ (π.cellsUnion (portrayalPartCells π i)).vertexSet := by
  let : T2Space π.S := π.isSurface.2.1
  cases i with
  | inl c =>
    exact (π.gammaImage_tilde_subset_cellGraph c.2.1).trans
      (π.cellGraph_le_cellsUnion (mem_singleton c.val) c.2.1).vertexSet_subset
  | inr Θ =>
    rintro _ ⟨n, ⟨⟨hnN, hnΘ⟩, hnγ⟩, rfl⟩
    have hΘarc : IsOArc Θ.val := (cuff_statement.{0} π.S π.isSurface).2.2 Θ.val Θ.2
    obtain ⟨C⟩ := π.Γ.exists_cuffEnumeration Θ.2 hΘarc
    obtain ⟨j, rfl⟩ : n ∈ range C.node := C.range_node.symm ▸ ⟨hnN, hnΘ⟩
    have hc : C.cell j ∈ {c ∈ π.Γ.C | (c ∩ Θ.val).Nonempty} := C.range_cell ▸ mem_range_self j
    have hn : C.node j ∈ tilde (C.cell j) := (C.cell_tilde j).symm ▸ mem_insert _ _
    exact (π.cellGraph_le_cellsUnion hc hc.1).vertexSet_subset (π.p2 _ hc.1 _ ⟨hn, hnγ⟩)

/-- The graph parts obtained by grouping the border cells of each cuff
intersect only at their common boundary vertices. -/
theorem portrayalParts_inter_subset_boundary (π : Portrayal G)
    {i j : PortrayalPart π} (hij : i ≠ j) :
    (π.cellsUnion (portrayalPartCells π i) ∩ π.cellsUnion (portrayalPartCells π j)).vertexSet ⊆
      portrayalPartBoundary π i ∩ portrayalPartBoundary π j := by
  let : T2Space π.S := π.isSurface.2.1
  rintro x ⟨hx, hy⟩
  rw [Portrayal.cellsUnion, mem_iUnion₂] at hx hy
  obtain ⟨a, ⟨ha, _⟩, hxa⟩ := hx
  obtain ⟨b, ⟨hb, _⟩, hxb⟩ := hy
  have hc (i j : PortrayalPart π) (h : i ≠ j) {a b : Set π.S}
      (ha : a ∈ portrayalPartCells π i) (hb : b ∈ portrayalPartCells π j)
      (hxa : x ∈ (π.cellGraph a).vertexSet) (hxb : x ∈ (π.cellGraph b).vertexSet) :
      x ∈ portrayalPartBoundary π i := by
    have haC := portrayalPartCells_subset π i ha
    have hbC := portrayalPartCells_subset π j hb
    have hab : a ≠ b := fun he => Set.disjoint_left.mp (portrayalPartCells_disjoint π h) ha (he.symm ▸ hb)
    have ho : x ∈ π.otherVertices a := ⟨b, hbC, hab.symm, hxb⟩
    cases i with
    | inl c =>
      obtain rfl : a = c.val := ha
      exact π.p5 c.val haC c.2.2 x hxa ho
    | inr Θ =>
      have haΘ : (a ∩ Θ.val).Nonempty := ha.2
      have hin : tilde a ⊆ π.Γ.N ∩ Θ.val := fun n hn =>
        ⟨π.Γ.tilde_subset_N haC hn, ((π.Γ.border_cell_subset_cuff haC Θ.2 haΘ).2.2.2.1 hn).2⟩
      by_cases hg : x ∈ π.gammaImage (tilde a)
      · exact π.gammaImage_mono hin hg
      · obtain ⟨_, n, hn, hxn⟩ := π.border_of_mem_otherVertices_notMem_gammaImage haC hxa ho hg
        have hbΘ : ¬ (b ∩ Θ.val).Nonempty := fun hne =>
          Set.disjoint_left.mp (portrayalPartCells_disjoint π h) ⟨hbC, hne⟩ hb
        obtain ⟨_, m, hm, hmΘ, he⟩ :=
          π.exists_node_of_not_borders_cuff haC hbC hab Θ.2 haΘ hbΘ hn hxn hxb
        exact ⟨m, ⟨⟨π.domγ_subset hm.2, hmΘ⟩, hm.2⟩, he.symm⟩
  exact ⟨hc i j hij ha hb hxa hxb, hc j i hij.symm hb ha hxb hxa⟩

end Paper2.ExtDT2014
