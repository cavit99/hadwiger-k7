module

public import Paper2.ExtHT2018.TEdgeDescent
public import Paper2.ExtHT2018.TwinGeometry

/-! Strict descent for the T-edge left by splitting a cubic
neighbour of a cubic twin. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {A : GraphWithDisks} {V : Type} {G : SimpleGraph V}

/-- A T-edge at a cubic endpoint descends to a strictly smaller
expansion when its third vertex is joined to the endpoint's neighbour
outside the subdivided edge. That neighbour must miss the opposite end. -/
theorem fixed_mesh_tEdge_strict_descent_of_cubic_endpoint
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A) (hfree : ¬ HasK7Minor G)
    {q b u v : A.Vertex} (hqb : A.graph.Adj q b) (huq : u ≠ q) (hub : u ≠ b)
    (hqdeg : (A.graph.neighborSet q).ncard = 3)
    (hqv : A.graph.Adj q v) (hvu : A.graph.Adj v u) (hvb : v ≠ b)
    (hvb' : ¬ A.graph.Adj v b)
    (hno : ∀ C ∈ A.disks, C.Adj q b → u ∉ C.verts)
    (hm : IsMinor (addEdge (subdivideEdge A.graph q b) none (some u)) G) :
    ∃ B : GraphWithDisks, Relation.ReflTransGen ConformingStep
        ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ B ∧
      Nat.card B.Vertex < Nat.card A.Vertex ∧
      ∃ w : B.Vertex, (B.graph.neighborSet w).ncard = 3 ∧ IsMinor (cubicTwin B.graph w) G := by
  obtain ⟨B,hB,horder,hsame,hmB⟩ := fixed_mesh_tEdge_descent_with_order hexp hfree hqb huq hub hno hm
  refine ⟨B,hB,lt_of_le_of_ne horder (fun h => ?_),hmB⟩
  obtain ⟨m,hm⟩ := hsame h
  obtain ⟨P,hP⟩ := exists_expansionProjection_trees hexp
  have hfinite := (circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1).1
  have hmdeg : (A.graph.neighborSet m).ncard = 3 := by
    rw [hm,Set.ncard_insert_of_notMem (by simp [hqb.ne,huq.symm]),Set.ncard_pair hub.symm]
  have hmq : A.graph.Adj m q := show q ∈ A.graph.neighborSet m from hm.symm ▸ Or.inl rfl
  have hmb : A.graph.Adj m b := show b ∈ A.graph.neighborSet m from hm.symm ▸ Or.inr (Or.inl rfl)
  have hmu : A.graph.Adj m u := show u ∈ A.graph.neighborSet m from hm.symm ▸ Or.inr (Or.inr rfl)
  have hmv : m ≠ v := fun e => hvb' (e ▸ hmb)
  have hNq : A.graph.neighborSet q = ({b,m,v} : Set A.Vertex) := by
    have hsub : ({b,m,v} : Set A.Vertex) ⊆ A.graph.neighborSet q := by
      rintro _ (rfl | rfl | rfl)
      · exact hqb
      · exact hmq.symm
      · exact hqv
    refine (Set.eq_of_subset_of_ncard_le hsub ?_).symm
    rw [hqdeg,Set.ncard_insert_of_notMem (by simp [hmb.ne.symm,hvb.symm]),Set.ncard_pair hmv]
  have htri : A.graph.IsClique ({q,b,m} : Set A.Vertex) := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hn
    all_goals first
      | exact (hn rfl).elim
      | exact hqb | exact hqb.symm
      | exact hmq | exact hmq.symm
      | exact hmb | exact hmb.symm
  have htric : 3 ≤ ({q,b,m} : Set A.Vertex).ncard := by
    rw [Set.ncard_insert_of_notMem (by simp [hqb.ne,hmq.ne.symm]),Set.ncard_pair hmb.ne.symm]
  have hi := P.injOn_clique_of_three (fun a => (hP a).2) htri htric
  have iqb : P.project q ≠ P.project b :=
    fun e => hqb.ne (hi (Or.inl rfl) (Or.inr (Or.inl rfl)) e)
  have iqm : P.project q ≠ P.project m :=
    fun e => hmq.ne.symm (hi (Or.inl rfl) (Or.inr (Or.inr rfl)) e)
  have imb : P.project m ≠ P.project b :=
    fun e => hmb.ne (hi (Or.inr (Or.inr rfl)) (Or.inr (Or.inl rfl)) e)
  have smaller {w : A.Vertex} (h : (A.graph.neighborSet w).ncard = 3) :
      (A.graph.neighborSet w).ncard < ((kleinMesh 4).neighborSet (P.project w)).ncard :=
    h.symm ▸ minDegree_of_connected (kleinMesh_fourConnected le_rfl) (P.project w)
  have hqv' : P.project q = P.project v := by
    obtain ⟨z,hz,he⟩ := P.exists_neighbour_in_fibre q (smaller hqdeg)
    have hz' : z ∈ ({b,m,v} : Set A.Vertex) := hNq ▸ (show z ∈ A.graph.neighborSet q from hz)
    rcases hz' with rfl | rfl | rfl
    · exact (iqb he.symm).elim
    · exact (iqm he.symm).elim
    · exact he.symm
  have hmu' : P.project m = P.project u := by
    obtain ⟨z,hz,he⟩ := P.exists_neighbour_in_fibre m (smaller hmdeg)
    have hz' : z ∈ ({q,b,u} : Set A.Vertex) := hm ▸ (show z ∈ A.graph.neighborSet m from hz)
    rcases hz' with rfl | rfl | rfl
    · exact (iqm he).elim
    · exact (imb he.symm).elim
    · exact he.symm
  exact hqv.ne (P.unique_contact hmq.symm hvu hqv' hmu' iqm).1

end Paper2.Surfaces.KleinSquareMesh
