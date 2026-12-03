module

public import Paper2.Surfaces.TWVortexCollar
public import Paper2.Surfaces.TWCropPreparation
public import Paper2.Surfaces.TWTraceHomotopy

/-! Literal nests in a collar and normalisation of shifted traces. -/

@[expose] public section

namespace Paper2.Surfaces.TWVortexCollar

open GraphMinor Surface SimpleGraph Set Function

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
  (B : TWVortexCollar S V G)

/-- A cycle in the embedded part of the collar and its literal disc. -/
structure LiteralCycle where
  start : V
  walk : G.Walk start start
  isCycle : walk.IsCycle
  outside : ∀ e : G.edgeSet, e.val ∈ walk.edges → e.val ∉ B.society.edgeSet
  disk : Set S
  disk_closed : IsClosedDisc disk
  disk_le : disk ⊆ B.disk
  surrounds : B.vortex ⊆ disk
  rim_eq : discBd disk = ⋃ e : B.Edge, ⋃ (_ : e.val.val ∈ walk.edges), B.line e

/-- Disjoint literal cycles with strictly nested discs around the vortex. -/
structure LiteralNest (n : ℕ) where
  cycle : Fin n → B.LiteralCycle
  disjoint : Pairwise fun i j => Disjoint (twWalkVertices (cycle i).walk) (twWalkVertices (cycle j).walk)
  nested : StrictMono fun i => (cycle i).disk

private theorem mem_cellEdges_iff {D : TWDecomposition S G} {Δ : Set S} {e : G.edgeSet} :
    e ∈ D.cellEdges Δ ↔ e.val ∈ (D.cellSubgraph Δ).edgeSet := by
  obtain ⟨e,he⟩ := e
  induction e using Sym2.ind with
  | _ u v =>
    change (⟨s(u,v),he⟩ : G.edgeSet) ∈ D.cellEdges Δ ↔
      ∃ f ∈ D.cellEdges Δ, f.val = s(u,v)
    refine ⟨fun h => ⟨_,h,rfl⟩,?_⟩
    rintro ⟨f,hf,heq⟩
    exact (Subtype.ext heq : f = ⟨s(u,v),he⟩) ▸ hf

/-- Every competing nest in a refitted collar gives literal cycles in
the original collar. Its closed discs carry the same vertex sets. -/
theorem Refitted.exists_literal_nest [T2Space S] (hS : IsClosedSurface S)
    {cycleDisk : B.Edge → Option (Set S)} (A : B.Refitted cycleDisk) {n : ℕ}
    (N : A.cylindrical.Nest n) :
    ∃ L : B.LiteralNest n, ∀ i,
      B.point ⁻¹' (L.cycle i).disk = A.cylindrical.rendition.dec.discVertices (N.disk i) := by
  let R := A.cylindrical
  have hPoint : R.point = B.point := A.point_eq
  have hLens (i : Fin n) (j : Fin (N.cycle i).blocks) :
      ∃ e : B.Edge, (N.cycle i).cell j = (A.edge e).cell := by
    have hCell := (N.cycle i).cell_mem j
    rw [A.cells_eq] at hCell
    rcases hCell with h | h
    · exact ((N.cycle i).cell_small j ((h.trans A.vortex_eq.symm).symm ▸ R.isVortex)).elim
    · obtain ⟨e,he⟩ := h
      exact ⟨e,he.symm⟩
  choose edge hEdge using hLens
  have hOwned (i : Fin n) (j : Fin (N.cycle i).blocks) (e : G.edgeSet)
      (he : e ∈ R.rendition.dec.cellEdges ((N.cycle i).cell j)) : e.val = (edge i j).val.val := by
    have h := mem_cellEdges_iff.mp he
    rw [hEdge i j, A.edge_cell_eq, B.edgeGraph_edges] at h
    exact h
  have hOne (i : Fin n) (j : Fin (N.cycle i).blocks) : ((N.cycle i).path j).length = 1 :=
    (N.cycle i).path_length_one_of_single_edges
      (fun k e he f hf => Subtype.ext ((hOwned i k e he).trans (hOwned i k f hf).symm)) j
  let first (i : Fin n) (j : Fin (N.cycle i).blocks) := (N.cycle i).junction j
  let last (i : Fin n) (j : Fin (N.cycle i).blocks) := (N.cycle i).junction ((N.cycle i).next j)
  have hPath (i : Fin n) (j : Fin (N.cycle i).blocks) :
      ((N.cycle i).path j).edges = [s(first i j,last i j)] := by
    have h := Walk.adj_of_length_eq_one (hOne i j)
    rw [Walk.eq_of_length_le_one (hOne i j).le (by simp : h.toWalk.length ≤ 1)]
    rfl
  have hLabel (i : Fin n) (j : Fin (N.cycle i).blocks) :
      (edge i j).val.val = s(first i j,last i j) := by
    let e : G.edgeSet := ⟨s(first i j,last i j),Walk.adj_of_length_eq_one (hOne i j)⟩
    have he : e.val ∈ ((N.cycle i).path j).edges := by
      rw [hPath]
      exact List.mem_cons_self
    exact (hOwned i j e ((N.cycle i).path_in_cell j e he)).symm
  have hFirstLast (i : Fin n) (j : Fin (N.cycle i).blocks) :
      s(B.first (edge i j),B.last (edge i j)) = s(first i j,last i j) :=
    (B.label (edge i j)).symm.trans (hLabel i j)
  have hPathLabel (i : Fin n) (j : Fin (N.cycle i).blocks) :
      ((N.cycle i).path j).edges = [(edge i j).val.val] := by rw [hPath,hLabel]
  have hFlatten (l : List (Sym2 V)) : (l.map fun e => [e]).flatten = l := by
    induction l with
    | nil => rfl
    | cons e l ih => simp [ih]
  have hList (i : Fin n) : (N.cycle i).cycle.edges = List.ofFn fun j => (edge i j).val.val := by
    rw [Walk.edges_eq_map_darts,(N.cycle i).cycle_blocks]
    simp only [List.map_flatten,List.map_ofFn,Function.comp_def,← Walk.edges_eq_map_darts,hPathLabel]
    simpa only [List.map_ofFn,Function.comp_def] using hFlatten (List.ofFn fun j => (edge i j).val.val)
  have hEdgeInj (i : Fin n) : Injective (edge i) := by
    have hNodup : (List.ofFn fun j => (edge i j).val.val).Nodup :=
      hList i ▸ (N.cycle i).isCycle.isCircuit.isTrail.edges_nodup
    exact fun j k he => (List.nodup_ofFn.mp hNodup) (congrArg (fun e : B.Edge => e.val.val) he)
  have hWalkEdge (i : Fin n) (j : Fin (N.cycle i).blocks) :
      (edge i j).val.val ∈ (N.cycle i).cycle.edges := by
    rw [hList]
    exact (List.mem_ofFn' _ _).mpr ⟨j,rfl⟩
  have hEnds (i : Fin n) (j : Fin (N.cycle i).blocks) :
      ({B.point (B.first (edge i j)), B.point (B.last (edge i j))} : Set S) =
      {R.point (first i j),R.point (last i j)} := by
    rw [hPoint]
    rcases Sym2.eq_iff.mp (hFirstLast i j) with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · rw [ha,hb]
    · rw [ha,hb,pair_comm]
  let L (i : Fin n) (j : Fin (N.cycle i).blocks) := B.line (edge i j)
  let M (i : Fin n) (j : Fin (N.cycle i).blocks) := (A.edge (edge i j)).region
  have hL (i : Fin n) (j : Fin (N.cycle i).blocks) :
      IsLineWithEnds (L i j) (R.point (first i j)) (R.point (last i j)) := by
    change IsLineWithEnds (B.line (edge i j)) _ _
    rw [hPoint]
    rcases Sym2.eq_iff.mp (hFirstLast i j) with ⟨ha,hb⟩ | ⟨ha,hb⟩
    · exact ha ▸ hb ▸ B.arc (edge i j)
    · exact ha ▸ hb ▸ (B.arc (edge i j)).symm
  have hMeet (i : Fin n) : Pairwise fun j k => L i j ∩ L i k ⊆
      {R.point (first i j),R.point (last i j)} ∩ {R.point (first i k),R.point (last i k)} := by
    intro j k hjk
    rw [← hEnds i j,← hEnds i k]
    exact B.line_meet ((hEdgeInj i).ne hjk)
  have hOwner (i : Fin n) {e : B.Edge} (he : e.val.val ∈ (N.cycle i).cycle.edges)
      {v : V} (hv : v ∈ ({B.first e,B.last e} : Set V)) : v ∈ (N.cycle i).vertices := by
    apply Walk.mem_support_of_mem_edges he
    rw [B.label,Sym2.mem_iff]
    exact hv
  have hRimDisj : Pairwise fun i k => Disjoint (⋃ j, L i j) (⋃ j, L k j) := by
    intro i k hik
    refine Set.disjoint_left.mpr ?_
    intro p hp hq
    obtain ⟨j,hp⟩ := mem_iUnion.mp hp
    obtain ⟨l,hq⟩ := mem_iUnion.mp hq
    by_cases heq : edge i j = edge k l
    · exact Set.disjoint_left.mp (N.disjoint hik)
        (hOwner i (hWalkEdge i j) (Or.inl rfl : B.first (edge i j) ∈ _))
        (hOwner k (hWalkEdge k l) (Or.inl (congrArg B.first heq)))
    · have hx := B.line_meet heq ⟨hp,hq⟩
      rcases hx.1 with he | he
      · have hv : B.point (B.first (edge i j)) ∈
            ({B.point (B.first (edge k l)),B.point (B.last (edge k l))} : Set S) := he ▸ hx.2
        exact Set.disjoint_left.mp (N.disjoint hik)
          (hOwner i (hWalkEdge i j) (Or.inl rfl : B.first (edge i j) ∈ _))
          (hOwner k (hWalkEdge k l) (hv.imp (fun h => B.point.injective h) (fun h => B.point.injective h)))
      · have hv : B.point (B.last (edge i j)) ∈
            ({B.point (B.first (edge k l)),B.point (B.last (edge k l))} : Set S) := he ▸ hx.2
        exact Set.disjoint_left.mp (N.disjoint hik)
          (hOwner i (hWalkEdge i j) (Or.inr rfl : B.last (edge i j) ∈ _))
          (hOwner k (hWalkEdge k l) (hv.imp (fun h => B.point.injective h) (fun h => B.point.injective h)))
  have hMR (i : Fin n) (j : Fin (N.cycle i).blocks) : M i j ⊆ R.rendition.disk :=
    A.disk_eq.symm ▸ (A.regions (edge i j)).1
  have hCell (i : Fin n) (j : Fin (N.cycle i).blocks) : (N.cycle i).cell j ⊆ M i j :=
    (hEdge i j).symm ▸ (A.edge (edge i j)).cell_in_region
  have hAvoid (i : Fin n) (j : Fin (N.cycle i).blocks) :
      M i j ∩ (range R.point ∪ R.vortex) ⊆ {R.point (first i j),R.point (last i j)} := by
    rw [← hEnds i j,hPoint,A.vortex_eq,union_comm]
    exact (A.regions (edge i j)).2.2
  obtain ⟨E,hNested,hE⟩ := N.exists_literal_discs hS hOne L M hL hMeet hRimDisj
    (fun i j => (A.edge (edge i j)).region_closed) hMR hCell
    (fun i j => (A.regions (edge i j)).2.1) hAvoid
  have hOfEdge (i : Fin n) (e : G.edgeSet) (he : e.val ∈ (N.cycle i).cycle.edges) :
      ∃ j, e.val = (edge i j).val.val := by
    obtain ⟨j,hj⟩ := ((N.cycle i).mem_edges_iff e.val).mp he
    exact ⟨j,hOwned i j e ((N.cycle i).path_in_cell j e hj)⟩
  let cyc (i : Fin n) : B.LiteralCycle := {
    start := (N.cycle i).start
    walk := (N.cycle i).cycle
    isCycle := (N.cycle i).isCycle
    outside := by
      intro e he
      obtain ⟨j,hj⟩ := hOfEdge i e he
      exact hj.symm ▸ (edge i j).property
    disk := E i
    disk_closed := (hE i).1
    disk_le := A.disk_eq ▸ (hE i).2.1
    surrounds := A.vortex_eq ▸ (hE i).2.2.2.1
    rim_eq := by
      rw [(hE i).2.2.1]
      ext p
      simp only [mem_iUnion]
      constructor
      · rintro ⟨j,hp⟩
        exact ⟨edge i j,hWalkEdge i j,hp⟩
      · rintro ⟨e,he,hp⟩
        obtain ⟨j,hj⟩ := hOfEdge i e.val he
        have heq : e = edge i j := Subtype.ext (Subtype.ext hj)
        refine ⟨j,?_⟩
        change p ∈ B.line (edge i j)
        rwa [← heq] }
  refine ⟨⟨cyc,N.disjoint,hNested⟩,fun i => ?_⟩
  change B.point ⁻¹' E i = R.rendition.dec.discVertices (N.disk i)
  rw [← hPoint]
  exact (hE i).2.2.2.2

end Paper2.Surfaces.TWVortexCollar
