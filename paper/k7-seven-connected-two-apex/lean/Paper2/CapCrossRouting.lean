module

public import Paper2.CapModels
public import Paper2.HandoffRouting
public import Paper2.Returns

/-! Lift the three explicit Figure 4 models from actual strip cells,
literal common neighbours of the stationary triple, and two cross paths. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {r : ℕ} {T : Template r}

def gridNext (x y : Cell r) : Prop :=
  (x.1 = y.1 ∧ x.2.val + 1 = y.2.val) ∨ (x.2 = y.2 ∧ x.1.val + 1 = y.1.val)

/-- The six-column grid, retaining a common neighbour of the stationary
triple in each bottom cell and two in the reserve. -/
structure MarkedCells (G : SimpleGraph V) (T : Template r) where
  cell : Cell r → Set V
  connected : ∀ i, (G.induce (cell i)).Connected
  disjoint : Pairwise (fun i j => Disjoint (cell i) (cell j))
  gridContact : ∀ x y, x ≠ T.reserve → y ≠ T.reserve → gridNext x y →
    ∃ u ∈ cell x, ∃ v ∈ cell y, G.Adj u v
  stationary : Fin 3 ↪ V
  outside : ∀ i x, stationary i ∉ cell x
  common : ∀ x, x.1 = T.bottom → ∃ u ∈ cell x, ∀ i, G.Adj u (stationary i)
  reserve : Fin 2 ↪ V
  reserve_mem : ∀ i, reserve i ∈ cell T.reserve
  reserve_common : ∀ i j, G.Adj (reserve i) (stationary j)

namespace MarkedCells

variable (M : MarkedCells G T)

private theorem singleton_connected (x : V) : (G.induce ({x} : Set V)).Connected := by
  apply (connected_iff_exists_forall_reachable _).mpr
  refine ⟨⟨x,rfl⟩, ?_⟩
  intro v
  have h : v = ⟨x,rfl⟩ := Subtype.ext (Set.mem_singleton_iff.mp v.property)
  rw [h]

def region : Vertex r → Set V
  | .inl x => if x = T.reserve then {M.reserve 0} else M.cell x
  | .inr i => Fin.lastCases {M.reserve 1} (fun i => {M.stationary i}) i

theorem region_cell {x : Cell r} (hx : x ≠ T.reserve) : M.region (.inl x) = M.cell x := by
  simp [region, hx]

theorem region_reserve : M.region (.inl T.reserve) = {M.reserve 0} := by simp [region]

theorem region_stationary (i : Fin 3) : M.region (.inr i.castSucc) = {M.stationary i} := by
  simp [region]

theorem region_extra : M.region (.inr (Fin.last 3)) = {M.reserve 1} := by rfl

theorem region_subset_cell (x : Cell r) : M.region (.inl x) ⊆ M.cell x := by
  by_cases h : x = T.reserve
  · subst x
    rw [M.region_reserve]
    exact Set.singleton_subset_iff.mpr (M.reserve_mem 0)
  · rw [M.region_cell h]

theorem region_connected (z : Vertex r) : (G.induce (M.region z)).Connected := by
  classical
  rcases z with z | z
  · by_cases h : z = T.reserve
    · subst z
      rw [M.region_reserve]
      exact singleton_connected _
    · rw [M.region_cell h]
      exact M.connected z
  · cases z using Fin.lastCases with
    | last => rw [M.region_extra]; exact singleton_connected _
    | cast z => rw [M.region_stationary]; exact singleton_connected _

private theorem cell_extra_disjoint (x : Cell r) :
    Disjoint (M.region (.inl x)) (M.region (.inr (Fin.last 3))) := by
  rw [M.region_extra]
  apply Set.disjoint_left.mpr
  intro v hv he
  obtain rfl := Set.mem_singleton_iff.mp he
  by_cases h : x = T.reserve
  · subst x
    rw [M.region_reserve] at hv
    exact (by decide : (1 : Fin 2) ≠ 0) (M.reserve.injective (Set.mem_singleton_iff.mp hv))
  · exact Set.disjoint_left.mp (M.disjoint h) (M.region_subset_cell x hv) (M.reserve_mem 1)

private theorem cell_stationary_disjoint (x : Cell r) (y : Fin 3) :
    Disjoint (M.region (.inl x)) (M.region (.inr y.castSucc)) := by
  rw [M.region_stationary]
  apply Set.disjoint_left.mpr
  intro z hz h
  obtain rfl := Set.mem_singleton_iff.mp h
  exact M.outside y x (M.region_subset_cell x hz)

theorem regions_disjoint : Pairwise (fun i j => Disjoint (M.region i) (M.region j)) := by
  intro i j h
  rcases i with i | i <;> rcases j with j | j
  · exact (M.disjoint (fun e => h (congrArg Sum.inl e))).mono (M.region_subset_cell i) (M.region_subset_cell j)
  · cases j using Fin.lastCases with
    | last => exact M.cell_extra_disjoint i
    | cast j => exact M.cell_stationary_disjoint i j
  · cases i using Fin.lastCases with
    | last => exact (M.cell_extra_disjoint j).symm
    | cast i => exact (M.cell_stationary_disjoint j i).symm
  · cases i using Fin.lastCases with
    | last =>
      cases j using Fin.lastCases with
      | last => exact (h rfl).elim
      | cast j =>
        rw [M.region_extra, M.region_stationary]
        exact Set.disjoint_singleton.2 (fun e => M.outside j T.reserve (e ▸ M.reserve_mem 1))
    | cast i =>
      cases j using Fin.lastCases with
      | last =>
        rw [M.region_stationary, M.region_extra]
        exact Set.disjoint_singleton.2 (fun e => M.outside i T.reserve (e.symm ▸ M.reserve_mem 1))
      | cast j =>
        rw [M.region_stationary, M.region_stationary]
        exact Set.disjoint_singleton.2 (fun e => h (congrArg (Sum.inr ∘ Fin.castSucc) (M.stationary.injective e)))

end MarkedCells

/-- The actual cross after the end collars have brought its four ends
to their nominated boundary cells. -/
structure CellCross (M : MarkedCells G T) where
  left : Fin 2 → Cell r
  right : Fin 2 → Cell r
  edgeIndex : ∀ x y, (x,y) ∈ T.cross → ∃ i : Fin 2, x = left i ∧ y = right i
  begins (i : Fin 2) : V
  ends (i : Fin 2) : V
  begins_mem (i : Fin 2) : begins i ∈ M.region (.inl (left i))
  ends_mem (i : Fin 2) : ends i ∈ M.region (.inl (right i))
  walk (i : Fin 2) : G.Walk (begins i) (ends i)
  path (i : Fin 2) : (walk i).IsPath
  clean : ∀ i x, x ∈ walkVertices (walk i) → x ≠ begins i → x ≠ ends i →
    ∀ c, x ∉ M.cell c
  avoiding : ∀ i j, M.stationary j ∉ walkVertices (walk i)
  disjoint : Disjoint (walkVertices (walk 0)) (walkVertices (walk 1))

namespace CellCross

variable {M : MarkedCells G T} (C : CellCross M)

private theorem empty_interior_of_edge {A B : Set V} {x y : V} (hx : x ∈ A) (hy : y ∈ B)
    (e : G.Adj x y) :
    ∃ P : ConnectingPath G A B, P.interior = ∅ := by
  refine ⟨⟨x,y,hx,hy,e.toWalk, e.isPath_toWalk⟩, ?_⟩
  apply eq_empty_of_forall_notMem
  rintro z ⟨hz, h₁, h₂⟩
  change z ∈ [x,y] at hz
  simp [h₁,h₂] at hz

private def reversed {A B : Set V} (P : ConnectingPath G A B) : ConnectingPath G B A :=
  ⟨P.finish,P.start,P.finish_mem,P.start_mem,P.walk.reverse,P.isPath.reverse⟩

private theorem reversed_interior {A B : Set V} (P : ConnectingPath G A B) :
    (reversed P).interior = P.interior := by
  ext x
  simp [reversed, ConnectingPath.interior, Walk.support_reverse, and_comm]

private theorem from_relation {x y : Vertex r} (h : T.relation x y) :
    ∃ P : ConnectingPath G (M.region x) (M.region y), P.interior = ∅ ∨
      ∃ i : Fin 2, x = .inl (C.left i) ∧ y = .inl (C.right i) ∧
        P.interior ⊆ walkVertices (C.walk i) ∧ ∀ c, Disjoint P.interior (M.region c) := by
  rcases x with x | x <;> rcases y with y | y
  · rcases h with ⟨hx,hy,hxy⟩ | h
    · obtain ⟨u,hu,v,hv,he⟩ := M.gridContact x y hx hy hxy
      obtain ⟨P,hP⟩ := empty_interior_of_edge ((M.region_cell hx).symm ▸ hu)
        ((M.region_cell hy).symm ▸ hv) he
      exact ⟨P, Or.inl hP⟩
    · obtain ⟨i,rfl,rfl⟩ := C.edgeIndex x y h
      let P : ConnectingPath G (M.region (.inl (C.left i))) (M.region (.inl (C.right i))) :=
        ⟨C.begins i,C.ends i,C.begins_mem i,C.ends_mem i,C.walk i,C.path i⟩
      refine ⟨P, Or.inr ⟨i,rfl,rfl,fun _ h => h.1, ?_⟩⟩
      intro c
      apply Set.disjoint_left.mpr
      intro v hv hp
      rcases c with c | c
      · exact C.clean i v hv.1 hv.2.1 hv.2.2 c (M.region_subset_cell c hp)
      · cases c using Fin.lastCases with
        | last =>
          rw [M.region_extra] at hp
          obtain rfl := Set.mem_singleton_iff.mp hp
          exact C.clean i _ hv.1 hv.2.1 hv.2.2 _ (M.reserve_mem 1)
        | cast c =>
          rw [M.region_stationary] at hp
          obtain rfl := Set.mem_singleton_iff.mp hp
          exact C.avoiding i c hv.1
  · have h' : x.1 = T.bottom ∧ y.val < 3 := h
    let j : Fin 3 := ⟨y.val,h'.2⟩
    have hj : j.castSucc = y := Fin.ext rfl
    have ht : ∃ u ∈ M.region (.inl x), ∀ c, G.Adj u (M.stationary c) := by
      by_cases hx : x = T.reserve
      · subst x
        exact ⟨M.reserve 0, M.region_reserve.symm ▸ Set.mem_singleton _, M.reserve_common 0⟩
      · rw [M.region_cell hx]
        exact M.common x h'.1
    obtain ⟨u,hu,he⟩ := ht
    have hv : M.stationary j ∈ M.region (.inr y) :=
      hj ▸ ((M.region_stationary j).symm ▸ Set.mem_singleton _)
    obtain ⟨P,hP⟩ := empty_interior_of_edge hu hv (he j)
    exact ⟨P, Or.inl hP⟩
  · exact h.elim
  · have h' : x = Fin.last 3 ∧ y.val < 3 := h
    obtain ⟨rfl,hy⟩ := h'
    let j : Fin 3 := ⟨y.val,hy⟩
    have hj : j.castSucc = y := Fin.ext rfl
    have hu : M.reserve 1 ∈ M.region (.inr (Fin.last 3)) := M.region_extra.symm ▸ Set.mem_singleton _
    have hv : M.stationary j ∈ M.region (.inr y) :=
      hj ▸ ((M.region_stationary j).symm ▸ Set.mem_singleton _)
    obtain ⟨P,hP⟩ := empty_interior_of_edge hu hv (M.reserve_common 1 j)
    exact ⟨P, Or.inl hP⟩

private theorem routed_edge {x y : Vertex r} (h : T.graph.Adj x y) :
    ∃ P : ConnectingPath G (M.region x) (M.region y), P.interior = ∅ ∨
      ∃ i : Fin 2, s(x,y) = s(.inl (C.left i),.inl (C.right i)) ∧
        P.interior ⊆ walkVertices (C.walk i) ∧ ∀ c, Disjoint P.interior (M.region c) := by
  have hRel : x ≠ y ∧ (T.relation x y ∨ T.relation y x) := h
  rcases hRel.2 with h | h
  · obtain ⟨P,hP | ⟨i,hx,hy,hsub,hdis⟩⟩ := C.from_relation h
    · exact ⟨P,Or.inl hP⟩
    · exact ⟨P,Or.inr ⟨i, by rw [hx,hy], hsub,hdis⟩⟩
  · obtain ⟨P,hP | ⟨i,hy,hx,hsub,hdis⟩⟩ := C.from_relation h
    · exact ⟨reversed P, Or.inl ((reversed_interior P).trans hP)⟩
    · refine ⟨reversed P, Or.inr ⟨i, ?_, ?_, ?_⟩⟩
      · rw [hx,hy,Sym2.eq_swap]
      · rw [reversed_interior]; exact hsub
      · rw [reversed_interior]; exact hdis

/-- Keep the actual strip regions and route the two exterior paths as
the two cross edges of the selected Figure 4 template. -/
theorem model (C : CellCross M) : IsMinor T.graph G := by
  classical
  let f := Fintype.equivFin (Vertex r)
  let : LinearOrder (Vertex r) := LinearOrder.lift' f f.injective
  let path := fun x y (h : T.graph.Adj x y) => (C.routed_edge h).choose
  let R : RoutedModel T.graph G := {
    region := M.region
    connected := M.region_connected
    disjoint := M.regions_disjoint
    path := by intro i j _ h; exact path i j h
    clean := by
      intro i j _ h c
      rcases (C.routed_edge h).choose_spec with hm | ⟨_, _, _, hdis⟩
      · change (path i j h).interior = ∅ at hm
        rw [hm]
        simp
      · exact hdis c
    independent := by
      intro i j k l hij hkl h h' hn
      rcases (C.routed_edge h).choose_spec with hm | ⟨a, ha, hsub, _⟩
      · change (path i j h).interior = ∅ at hm
        rw [hm]
        simp
      rcases (C.routed_edge h').choose_spec with hm | ⟨b, hb, hsub', _⟩
      · change (path k l h').interior = ∅ at hm
        rw [hm]
        simp
      have hab : a ≠ b := by
        intro e
        subst b
        rcases Sym2.eq_iff.mp (ha.trans hb.symm) with ⟨hi,_⟩ | ⟨hi,hj⟩
        · exact hn hi
        · have forward : f i < f j := hij
          have other : f k < f l := hkl
          exact (not_lt_of_ge forward.le) (hi ▸ hj ▸ other)
      fin_cases a <;> fin_cases b
      · exact (hab rfl).elim
      · exact C.disjoint.mono hsub hsub'
      · exact C.disjoint.symm.mono hsub hsub'
      · exact (hab rfl).elim }
  exact ⟨R.toMinorModel⟩

end CellCross

theorem fourRight_of_cells {M : MarkedCells G fourRight} (C : CellCross M) : HasK7Minor G :=
  fourRight_hasK7Minor.trans C.model

theorem threeRight_of_cells {M : MarkedCells G threeRight} (C : CellCross M) : HasK7Minor G :=
  threeRight_hasK7Minor.trans C.model

theorem twoRight_of_cells {M : MarkedCells G twoRight} (C : CellCross M) : HasK7Minor G :=
  twoRight_hasK7Minor.trans C.model

end Paper2.CapModels
