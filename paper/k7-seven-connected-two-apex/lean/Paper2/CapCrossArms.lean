module

public import Paper2.CapGridCells

/-! Extend the actual exterior cross by four disjoint collar arms.
The components of the exterior and the arms retain separate ownership
until they reach their nominated boundary cells. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {r : ℕ} {T : Template r}

/-- The two literal exterior paths and their four arms to the nominated
cells. The paths have been oriented to match the template cross edges.
A cross end at an extra stationary vertex can use an arm with its last
edge into that vertex. -/
structure ExteriorCrossArms (M : MarkedCells G T) where
  cell (i : Fin 2) (endSide : Bool) : Cell r
  edgeIndex : ∀ x y, (x,y) ∈ T.cross → ∃ i : Fin 2, x = cell i false ∧ y = cell i true
  outer (i : Fin 2) (endSide : Bool) : V
  inner (i : Fin 2) (endSide : Bool) : V
  assigned (i : Fin 2) (endSide : Bool) :
    inner i endSide ∈ M.region (.inl (cell i endSide))
  exterior (i : Fin 2) : G.Walk (outer i false) (outer i true)
  arm (i : Fin 2) (endSide : Bool) : G.Walk (inner i endSide) (outer i endSide)
  exteriorDisjoint : Disjoint (walkVertices (exterior 0)) (walkVertices (exterior 1))
  armsDisjoint : ∀ i j s t, i ≠ j → Disjoint (walkVertices (arm i s)) (walkVertices (arm j t))
  separated : ∀ i j s, i ≠ j → Disjoint (walkVertices (exterior i)) (walkVertices (arm j s))
  outsideGrid : ∀ i c, Disjoint (walkVertices (exterior i)) (M.cell c)
  armOnlyEnd : ∀ i s x, x ∈ walkVertices (arm i s) → x ≠ inner i s → ∀ c, x ∉ M.cell c
  exteriorAvoidsTriple : ∀ i j, M.stationary j ∉ walkVertices (exterior i)
  armsAvoidTriple : ∀ i s j, M.stationary j ∉ walkVertices (arm i s)

namespace ExteriorCrossArms

variable {M : MarkedCells G T} (C : ExteriorCrossArms M)

def joined (i : Fin 2) : G.Walk (C.inner i false) (C.inner i true) :=
  ((C.arm i false).append (C.exterior i)).append (C.arm i true).reverse

theorem joined_vertices (i : Fin 2) :
    walkVertices (C.joined i) ⊆ walkVertices (C.exterior i) ∪ ⋃ s, walkVertices (C.arm i s) := by
  intro x hx
  rcases (((C.arm i false).append (C.exterior i)).mem_support_append_iff _).mp hx with hx | hx
  · rcases ((C.arm i false).mem_support_append_iff _).mp hx with hx | hx
    · exact Or.inr (mem_iUnion.mpr ⟨false,hx⟩)
    · exact Or.inl hx
  · refine Or.inr (mem_iUnion.mpr ⟨true, ?_⟩)
    change x ∈ (C.arm i true).support
    simpa only [Walk.support_reverse,List.mem_reverse] using hx

theorem joined_disjoint : Disjoint (walkVertices (C.joined 0)) (walkVertices (C.joined 1)) := by
  apply Set.disjoint_left.mpr
  intro x h₀ h₁
  have ne : (0 : Fin 2) ≠ 1 := by decide
  rcases C.joined_vertices 0 h₀ with h₀ | h₀ <;> rcases C.joined_vertices 1 h₁ with h₁ | h₁
  · exact Set.disjoint_left.mp C.exteriorDisjoint h₀ h₁
  · obtain ⟨s,hs⟩ := mem_iUnion.mp h₁
    exact Set.disjoint_left.mp (C.separated 0 1 s ne) h₀ hs
  · obtain ⟨s,hs⟩ := mem_iUnion.mp h₀
    exact Set.disjoint_left.mp (C.separated 1 0 s ne.symm) h₁ hs
  · obtain ⟨s,hs⟩ := mem_iUnion.mp h₀
    obtain ⟨t,ht⟩ := mem_iUnion.mp h₁
    exact Set.disjoint_left.mp (C.armsDisjoint 0 1 s t ne) hs ht

/-- Prune the four-arm concatenations to paths, maintaining their
interior exclusion from every literal grid cell. -/
noncomputable def toCellCross : CellCross M := by
  classical
  refine {
    left i := C.cell i false
    right i := C.cell i true
    edgeIndex := C.edgeIndex
    begins i := C.inner i false
    ends i := C.inner i true
    begins_mem i := C.assigned i false
    ends_mem i := C.assigned i true
    walk i := (C.joined i).toPath.val
    path i := (C.joined i).toPath.property
    clean := ?_
    avoiding := ?_
    disjoint := C.joined_disjoint.mono
      (fun _ h => (C.joined 0).support_toPath_subset_support h)
      (fun _ h => (C.joined 1).support_toPath_subset_support h) }
  · intro i x hx h₀ h₁ c hc
    rcases C.joined_vertices i ((C.joined i).support_toPath_subset_support hx) with he | ha
    · exact Set.disjoint_left.mp (C.outsideGrid i c) he hc
    · obtain ⟨s,hs⟩ := mem_iUnion.mp ha
      cases s
      · exact C.armOnlyEnd i false x hs h₀ c hc
      · exact C.armOnlyEnd i true x hs h₁ c hc
  · intro i j h
    rcases C.joined_vertices i ((C.joined i).support_toPath_subset_support h) with he | ha
    · exact C.exteriorAvoidsTriple i j he
    · obtain ⟨s,hs⟩ := mem_iUnion.mp ha
      exact C.armsAvoidTriple i s j hs

end ExteriorCrossArms

theorem fourRight_of_exterior_arms {M : MarkedCells G fourRight} (C : ExteriorCrossArms M) : HasK7Minor G :=
  fourRight_of_cells C.toCellCross

theorem threeRight_of_exterior_arms {M : MarkedCells G threeRight} (C : ExteriorCrossArms M) : HasK7Minor G :=
  threeRight_of_cells C.toCellCross

theorem twoRight_of_exterior_arms {M : MarkedCells G twoRight} (C : ExteriorCrossArms M) : HasK7Minor G :=
  twoRight_of_cells C.toCellCross

end Paper2.CapModels
