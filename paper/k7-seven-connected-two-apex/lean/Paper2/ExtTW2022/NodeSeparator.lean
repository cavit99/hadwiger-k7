module

public import Paper2.ExtTW2022.Linkage
import Paper2.ExtTW2022.RetainedSeparation
import Paper2.Surfaces.TWVortexFreeSide

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces SimpleGraph Set Surface

/-- Replace each contaminated small cell's internal separator vertices
by the contact on its smaller side, if that side has a contact. In the
vortex every contact outside the separator is on the target side. -/
theorem exists_node_separator_of_rim_separator {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) {Z : Set V}
    (hZ : ∀ ⦃x y⦄, x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
      ∀ p : G.Walk x y, p.IsPath → (twWalkVertices p ∩ Z).Nonempty) :
    ∃ X : Set V, X ⊆ R.rendition.dec.nodes ∧ X.ncard ≤ Z.ncard ∧
      ∀ ⦃x y⦄, x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
        ∀ p : G.Walk x y, (twWalkVertices p ∩ X).Nonempty := by
  classical
  let D := R.rendition.dec
  obtain ⟨A, B, hAB, hZeq, hSep, hRim, hVor, _⟩ := exists_reachable_shore_of_path_separator hZ
  let L := A \ B
  have hRimL {x : V} (hx : x ∈ Ω.bar) (hn : x ∉ Z) : x ∈ L := by
    have hxB : x ∉ B := fun h => hn (hZeq ▸ hRim ⟨hx,h⟩)
    have hxAB : x ∈ A ∪ B := hAB.symm ▸ mem_univ x
    exact ⟨hxAB.resolve_right hxB, hxB⟩
  have hL {x y : V} (hxy : G.Adj x y) (hx : x ∉ Z) (hy : y ∉ Z) : x ∈ L ↔ y ∈ L := by
    have hSide (z : V) (hz : z ∉ Z) (hn : z ∉ L) : z ∈ B \ A := by
      have hMem : z ∈ A ∪ B := hAB.symm ▸ mem_univ z
      have hNotA : z ∉ A := fun hzA => by
        have hzB : z ∈ B := by by_contra h; exact hn ⟨hzA,h⟩
        exact hz (hZeq ▸ ⟨hzA,hzB⟩)
      exact ⟨hMem.resolve_left hNotA, hNotA⟩
    exact ⟨fun h => by by_contra hn; exact hSep h (hSide y hy hn) hxy,
      fun h => by by_contra hn; exact hSep h (hSide x hx hn) hxy.symm⟩
  let bad : Set (Set S) := {C ∈ D.cells | ∃ z ∈ Z, R.point z ∈ discInt C}
  let left (C : Set S) := (D.boundary C \ Z) ∩ L
  let right (C : Set S) := (D.boundary C \ Z) \ L
  let keepLeft (C : Set S) : Prop := 1 < (left C).ncard
  let cut (C : Set S) : Set V := if keepLeft C then right C else left C
  have hCutBd (C : Set S) : cut C ⊆ D.boundary C := by
    intro v hv
    change v ∈ (if keepLeft C then right C else left C) at hv
    split_ifs at hv <;> exact hv.1.1
  have hCutOne {C : Set S} (hC : C ∈ D.cells) : (cut C).Subsingleton := by
    apply ncard_le_one_iff_subsingleton.mp
    change (if keepLeft C then right C else left C).ncard ≤ 1
    split_ifs with h
    · have hCv : C ≠ R.vortex := by
        rintro rfl
        have he : left R.vortex = ∅ := by
          apply eq_empty_iff_forall_notMem.mpr
          exact fun z hz => Set.disjoint_left.mp hVor hz.2 hz.1.1
        simp [keepLeft, he] at h
      have hSmall := R.only_vortex C hC
      have hLe : ((left C) ∪ right C).ncard ≤ (D.boundary C).ncard :=
        ncard_le_ncard (union_subset (fun _ hz => hz.1.1) (fun _ hz => hz.1.1))
      have hDis : Disjoint (left C) (right C) := Set.disjoint_left.mpr fun _ hx hy => hy.2 hx.2
      rw [ncard_union_eq hDis] at hLe
      have h' : (D.boundary C).ncard < 4 := Nat.lt_of_not_ge (fun h => hCv (hSmall h))
      change 1 < (left C).ncard at h
      omega
    · exact Nat.le_of_not_gt h
  let Y : Set V := ⋃ C ∈ bad, cut C
  let X := (Z ∩ D.nodes) ∪ Y
  have hX : X ⊆ D.nodes := by
    rintro v (hv | hv)
    · exact hv.2
    · obtain ⟨C,hC,hvC⟩ := mem_iUnion₂.mp hv
      exact ((D.cell_nodes_eq_boundary hS hC.1).symm.subset (hCutBd C hvC)).1
  have hSize : X.ncard ≤ Z.ncard := by
    have hBadCount : Y.ncard ≤ (Z \ D.nodes).ncard := by
      have hMap (v : Y) : ∃ C ∈ bad, v.val ∈ cut C := by
        obtain ⟨C, hC, hv⟩ := mem_iUnion₂.mp
          (show (v : V) ∈ ⋃ C ∈ bad, cut C from v.property)
        exact ⟨C, hC, hv⟩
      choose cell hcell hCut using hMap
      have hRep (v : Y) : ∃ z ∈ Z, R.point z ∈ discInt (cell v) := (hcell v).2
      choose z hz hInterior using hRep
      let f (v : Y) : ↥(Z \ D.nodes) := ⟨z v, hz v, fun h => h _ (hcell v).1 (hInterior v)⟩
      have hInj : Function.Injective f := by
        intro u v he
        have hCell : cell u = cell v := by
          by_contra hn
          have hzEq : z u = z v := congrArg Subtype.val he
          exact Set.disjoint_left.mp (D.disjoint_interiors (hcell u).1 (hcell v).1 hn)
            (hInterior u) (hzEq.symm ▸ hInterior v)
        exact Subtype.ext (hCutOne (hcell u).1 (hCut u) (hCell.symm ▸ hCut v))
      rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
      exact Nat.card_le_card_of_injective f hInj
    have hParts : Z = (Z ∩ D.nodes) ∪ (Z \ D.nodes) := by aesop
    have hDis : Disjoint (Z ∩ D.nodes) (Z \ D.nodes) :=
      Set.disjoint_left.mpr fun _ h1 h2 => h2.2 h1.2
    calc
      X.ncard ≤ (Z ∩ D.nodes).ncard + Y.ncard := ncard_union_le _ _
      _ ≤ (Z ∩ D.nodes).ncard + (Z \ D.nodes).ncard := Nat.add_le_add_left hBadCount _
      _ = Z.ncard := (ncard_union_eq hDis).symm.trans (congrArg Set.ncard hParts.symm)
  let side (v : V) : Prop :=
    ((∀ C ∈ bad, R.point v ∉ discInt C) ∧ v ∈ L) ∨
    ∃ C ∈ bad, R.point v ∈ discInt C ∧ keepLeft C
  have hNode {v : V} (hv : v ∈ D.nodes) : side v ↔ v ∈ L := by
    refine ⟨fun h => h.elim And.right ?_, fun h => Or.inl ⟨fun C hC => hv C hC.1,h⟩⟩
    rintro ⟨C,hC,hInt,_⟩
    exact (hv C hC.1 hInt).elim
  have hInt {C : Set S} (hC : C ∈ D.cells) {v : V} (hv : v ∈ D.cellVertices C)
      (hn : v ∉ D.nodes) : R.point v ∈ discInt C := by
    refine ⟨hv, fun h => hn ?_⟩
    exact ((D.cell_nodes_eq_boundary hS hC).symm.subset h).1
  have hSame {C B : Set S} {v : V} (hC : C ∈ D.cells) (hB : B ∈ D.cells)
      (hv : v ∈ D.cellVertices C) (hInt : R.point v ∈ discInt B) : C = B := by
    by_contra hn
    have hNode := D.shared_cell_vertices hS hC hB hn ⟨hv, hInt.1⟩
    exact hNode B hB hInt
  have hGood {C : Set S} (hC : C ∈ D.cells) (hG : C ∉ bad) {v : V}
      (hv : v ∈ D.cellVertices C) (hn : v ∉ X) : v ∉ Z ∧ (side v ↔ v ∈ L) := by
    have hNo (B : Set S) (hB : B ∈ bad) : R.point v ∉ discInt B := fun hi =>
      hG (hSame hC hB.1 hv hi ▸ hB)
    refine ⟨fun hz => ?_, ⟨fun h => h.elim And.right ?_, fun h => Or.inl ⟨hNo,h⟩⟩⟩
    · by_cases h : v ∈ D.nodes
      · exact hn (Or.inl ⟨hz,h⟩)
      · exact hG ⟨hC,v,hz,hInt hC hv h⟩
    · rintro ⟨B,hB,hi,_⟩
      exact (hNo B hB hi).elim
  have hBad {C : Set S} (hC : C ∈ bad) {v : V} (hv : v ∈ D.cellVertices C) (hn : v ∉ X) :
      side v ↔ keepLeft C := by
    by_cases h : v ∈ D.nodes
    · have hBd : v ∈ D.boundary C := (D.cell_nodes_eq_boundary hS hC.1).subset ⟨h,hv⟩
      have hvZ : v ∉ Z := fun hz => hn (Or.inl ⟨hz,h⟩)
      have hNot : v ∉ cut C := fun hc => hn (Or.inr (mem_iUnion₂.mpr ⟨C,hC,hc⟩))
      rw [hNode h]
      by_cases hh : keepLeft C
      · exact ⟨fun _ => hh, fun _ => by
          by_contra hnv
          apply hNot
          change v ∈ (if keepLeft C then right C else left C)
          rw [ite_eq_left hh]
          exact ⟨⟨hBd,hvZ⟩,hnv⟩⟩
      · refine ⟨fun hl => (hNot ?_).elim, fun hl => (hh hl).elim⟩
        change v ∈ (if keepLeft C then right C else left C)
        rw [ite_eq_right hh]
        exact ⟨⟨hBd,hvZ⟩,hl⟩
    · have hi := hInt hC.1 hv h
      refine ⟨fun h => ?_, fun hp => Or.inr ⟨C,hC,hi,hp⟩⟩
      rcases h with ⟨hNo,_⟩ | ⟨B,hB,hBi,hl⟩
      · exact (hNo C hC hi).elim
      · exact hSame hC.1 hB.1 hv hBi ▸ hl
  have hAdj {x y : V} (hxy : G.Adj x y) (hx : x ∉ X) (hy : y ∉ X) : side x ↔ side y := by
    obtain ⟨C,hC,hEdge⟩ := D.exists_cell_edge hxy
    have hxC : x ∈ D.cellVertices C := (D.cellSubgraph C).edge_vert hEdge
    have hyC : y ∈ D.cellVertices C := (D.cellSubgraph C).edge_vert ((D.cellSubgraph C).symm.symm _ _ hEdge)
    by_cases hc : C ∈ bad
    · exact (hBad hc hxC hx).trans (hBad hc hyC hy).symm
    · obtain ⟨hxZ, hx'⟩ := hGood hC hc hxC hx
      obtain ⟨hyZ, hy'⟩ := hGood hC hc hyC hy
      exact hx'.trans ((hL hxy hxZ hyZ).trans hy'.symm)
  have hWalk {x y : V} (p : G.Walk x y) (hAvoid : ∀ v ∈ p.support, v ∉ X) : side x ↔ side y := by
    induction p with
    | nil => rfl
    | cons h p ih =>
      apply (hAdj h (hAvoid _ (by simp))
        (hAvoid _ (List.mem_cons_of_mem _ p.start_mem_support))).trans
      exact ih (fun _ hv => hAvoid _ (List.mem_cons_of_mem _ hv))
  refine ⟨X, hX, hSize, fun x y hx hy p => ?_⟩
  by_contra h
  have hAvoid (v : V) (hv : v ∈ p.support) : v ∉ X := fun hvX => h ⟨v,hv,hvX⟩
  have hxN := R.rendition.rim_nodes hx
  have hyN := ((D.cell_nodes_eq_boundary hS R.vortex_mem).symm.subset hy).1
  have hxZ : x ∉ Z := fun hz => hAvoid x p.start_mem_support (Or.inl ⟨hz,hxN⟩)
  exact Set.disjoint_left.mp hVor ((hNode hyN).mp ((hWalk p hAvoid).mp
    ((hNode hxN).mpr (hRimL hx hxZ)))) hy

/-- A minimum node separator supports a linkage of its own order. -/
theorem exists_minimum_node_separator_linkage {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) :
    ∃ X : Set V, X ⊆ R.rendition.dec.nodes ∧
      (∀ ⦃x y⦄, x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
        ∀ p : G.Walk x y, (twWalkVertices p ∩ X).Nonempty) ∧
      Nonempty (TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) X.ncard) := by
  obtain ⟨Z, hZ, ⟨L⟩⟩ := exists_minimum_separator_linkage G Ω.bar
    (R.rendition.dec.boundary R.vortex)
  obtain ⟨X,hX,hSize,hHit⟩ := exists_node_separator_of_rim_separator hS R hZ
  let f : Fin X.ncard → Fin Z.ncard := Fin.castLE hSize
  exact ⟨X,hX,hHit,⟨{
    first := fun i => L.first (f i)
    last := fun i => L.last (f i)
    path := fun i => L.path (f i)
    isPath := fun i => L.isPath (f i)
    first_mem := fun i => L.first_mem (f i)
    last_mem := fun i => L.last_mem (f i)
    disjoint := fun _ _ h => L.disjoint ((Fin.castLE_injective hSize).ne h) }⟩⟩

end Paper2.ExtTW2022
