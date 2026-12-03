module

public import Paper2.ExtHT2018.TwinRepair
public import Paper2.ExtHT2018.TwinLinkedSplit
public import Paper2.ExtHT2018.TwinSplit
public import Paper2.ExtHT2018.TwinGeometry

/-! Resolve the split outcomes of cubic twin repair by strict
descent, leaving only a cross with all four feet at branch vertices. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

private abbrev base : GraphWithDisks :=
  ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩

/-- A branch cross occurs when a lifted face has four vertices in
cyclic order and the host has a minor with the two diagonals added. -/
def HasBranchCross (A : GraphWithDisks) {V : Type} (G : SimpleGraph V) : Prop :=
  ∃ C ∈ A.disks, ∃ a b c d : A.Vertex, CyclicFour C a b c d ∧
    IsMinor (addEdge (addEdge A.graph a c) b d) G

private theorem cubic_neighbour_unique_edge {U : Type} [Finite U] {F : SimpleGraph U} {v : U}
    (hv : (F.neighborSet v).ncard = 3)
    {w : U} (hw : F.Adj v w) (hwi : ∀ u, F.Adj v u → ¬ F.Adj w u)
    {a b c d : U} (hab : F.Adj a b) (hcd : F.Adj c d)
    (ha : F.Adj v a) (hb : F.Adj v b) (hc : F.Adj v c) (hd : F.Adj v d) :
    s(a,b) = s(c,d) := by
  have hQ : (F.neighborSet v \ {w}).ncard = 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem (show w ∈ F.neighborSet v from hw),hv]
  have sub {a b : U} (hab : F.Adj a b) (ha : F.Adj v a) (hb : F.Adj v b) :
      ({a,b} : Set U) = F.neighborSet v \ {w} := by
    apply Set.eq_of_subset_of_ncard_le (ht := Set.toFinite _)
    · rintro u (rfl | rfl)
      · exact ⟨ha,fun e => hwi b hb (e ▸ hab)⟩
      · exact ⟨hb,fun e => hwi a ha (e ▸ hab.symm)⟩
    · rw [Set.ncard_pair hab.ne,hQ]
  have he := (sub hab ha hb).trans (sub hcd hc hd).symm
  have h₁ : a ∈ ({c,d} : Set U) := he ▸ (show a ∈ ({a,b} : Set U) from Or.inl rfl)
  have h₂ : b ∈ ({c,d} : Set U) := he ▸ (show b ∈ ({a,b} : Set U) from Or.inr rfl)
  rcases h₁ with e | e <;> rcases h₂ with f | f
  · exact (hab.ne (e.trans f.symm)).elim
  · exact Sym2.eq_iff.mpr (Or.inl ⟨e,f⟩)
  · exact Sym2.eq_iff.mpr (Or.inr ⟨e,f⟩)
  · exact (hab.ne (e.trans f.symm)).elim

/-- The weak connectivity of the host turns a cubic twin into a
branch cross at the same order or a cubic twin of smaller order.
The complete minor is excluded by hypothesis. -/
theorem fixed_mesh_twin_repair_or_descend {V : Type} [Finite V] {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A)
    (hG : WeaklyFourConnected G) (hfree : ¬ HasK7Minor G)
    {v : A.Vertex} (hdeg : (A.graph.neighborSet v).ncard = 3)
    (hm : IsMinor (cubicTwin A.graph v) G) :
    HasBranchCross A G ∨
      ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
          ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ B ∧
        Nat.card B.Vertex < Nat.card A.Vertex ∧
        ∃ w : B.Vertex, (B.graph.neighborSet w).ncard = 3 ∧ IsMinor (cubicTwin B.graph w) G := by
  classical
  obtain ⟨hfin,hc⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  have hcover := (circuit_double_cover_of_expansion hexp
    (triangular_disks (j := 4) le_rfl).1 (triangular_disks (j := 4) le_rfl).2.1).2
  have hi := diskIntersections_of_expansion hexp triangular_diskIntersections
  obtain ⟨w,hw,hwi⟩ := fixed_mesh_cubic_vertex_fibre_neighbour hexp hdeg
  have hunique := @cubic_neighbour_unique_edge _ hfin A.graph v hdeg w hw hwi
  obtain ⟨P⟩ := exists_expansionProjection hexp
  have hsize : 6 ≤ Nat.card A.Vertex :=
    (show 6 ≤ Nat.card (Vertex 4) by simp).trans (minor_card_le P.toMinorModel)
  rcases cubicTwin_minor_repair hG hdeg hsize hm with ⟨p,hp,r,hr,hn,hm'⟩ | ⟨q,hq,S,hS,hS',hm'⟩
  · rcases cubicTwin_escape_jump_or_cross hc hdeg hr hn hunique hp with ⟨hj,hm''⟩ | h
    · exact (hfree ((fixed_mesh_K7_of_expansion_branch_jump hexp hr.symm hj).trans (hm''.trans hm'))).elim
    · obtain ⟨C,hC,a,b,hCyc,hm''⟩ := h
      exact Or.inl ⟨C,hC,v,a,r,b,hCyc,hm''.trans hm'⟩
  · by_cases linked : ∃ a, A.graph.Adj v a ∧ A.graph.Adj q a
    · obtain ⟨a,ha,hqa⟩ := linked
      obtain ⟨T,hT,hmT⟩ := cubicTwin_linked_split_nonconforming hi hc hcover hdeg hq ha hqa
        (fun h hx hy => hunique h hqa hx hy hq ha) S hS hS'
      obtain ⟨u,R,hR,hmR⟩ := nonconformingSplitMinor_descends hexp fixed_mesh_connected_diskLinks
        ⟨q,T,hT,hmT.trans hm'⟩
      exact (hfree ((fixed_mesh_enlargement_hasK7Minor (.split u R hR)).trans hmR)).elim
    · exact Or.inr (fixed_mesh_twin_descent_of_unlinked_split hexp hfree hq hdeg
        (fun a ha hqa => linked ⟨a,ha,hqa⟩) S hS hS' hm')

/-- Iterating the strict part of the twin repair either exposes a
branch cross or contradicts exclusion of the complete minor. -/
theorem fixed_mesh_branch_cross_of_twin {V : Type} [Finite V] {G : SimpleGraph V}
    {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ A)
    (hG : WeaklyFourConnected G) (hfree : ¬ HasK7Minor G)
    {v : A.Vertex} (hdeg : (A.graph.neighborSet v).ncard = 3)
    (hm : IsMinor (cubicTwin A.graph v) G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4, kleinMesh 4, TriangularDisks (kleinMesh 4)⟩ B ∧
      Nat.card B.Vertex ≤ Nat.card A.Vertex ∧ HasBranchCross B G := by
  have step (n : ℕ) : ∀ A : GraphWithDisks, Nat.card A.Vertex = n →
      Relation.ReflTransGen ConformingStep base A →
      ∀ v : A.Vertex, (A.graph.neighborSet v).ncard = 3 → IsMinor (cubicTwin A.graph v) G →
      ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep base B ∧
        Nat.card B.Vertex ≤ n ∧ HasBranchCross B G := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro A hn hA v hdeg hm
      rcases fixed_mesh_twin_repair_or_descend hA hG hfree hdeg hm with hcross | ⟨B,hB,hlt,w,hwd,hwm⟩
      · exact ⟨A,hA,hn.le,hcross⟩
      · obtain ⟨C,hC,hle,hcross⟩ := ih _ (hn ▸ hlt) B rfl hB w hwd hwm
        exact ⟨C,hC,hle.trans (hn ▸ hlt.le),hcross⟩
  exact step _ A rfl hexp v hdeg hm

end Paper2.Surfaces.KleinSquareMesh
