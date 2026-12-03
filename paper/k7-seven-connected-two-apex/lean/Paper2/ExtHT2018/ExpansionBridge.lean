module

public import Paper2.ExtHT2018.OppositeJump
public import Paper2.ExtHT2018.ProjectedBridge

/-! Apply branch-jump descent to the carrier vertices of paths in the host. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {G : SimpleGraph V} {A : GraphWithDisks}

private theorem confluent_of_expansion_adj
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    {a b : A.Vertex} (h : A.graph.Adj a b) : Confluent A.disks a b := by
  have hcover := (circuit_double_cover_of_expansion hexp
    (triangular_disks (j := 4) le_rfl).1 (triangular_disks (j := 4) le_rfl).2.1).2
  obtain ⟨C,D,_,hCD⟩ := Set.ncard_eq_two.mp (hcover s(a,b) h)
  have hC : C ∈ {D ∈ A.disks | s(a,b) ∈ D.edgeSet} := by rw [hCD]; exact Or.inl rfl
  have h' : C.Adj a b := hC.2
  exact ⟨C,hC.1,h'.fst_mem,h'.snd_mem⟩

/-- Nonconfluent carrier vertices of the ends of a clean host path
give a branch jump on the conforming expansion. -/
theorem fixed_mesh_K7_of_expansion_carrier_jump
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (M : Subdivision A.graph G) {x y : V} {X Y : Set A.Vertex}
    (hX : M.Carrier x X) (hY : M.Carrier y Y)
    {a b : A.Vertex} (ha : a ∈ X) (hb : b ∈ Y) (hab : a ≠ b)
    (hjump : ¬ Confluent A.disks a b) (hxy : x ≠ y) (p : G.Walk x y)
    (hp : ∀ z ∈ p.dropLast.support, z ∈ (M.image ⊤).verts → z = x) :
    HasK7Minor G := by
  obtain ⟨hfinite,_⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  have hna : ¬ A.graph.Adj a b := fun h => hjump (confluent_of_expansion_adj hexp h)
  exact (fixed_mesh_K7_of_expansion_branch_jump hexp hab hjump).trans
    (M.isMinor_addEdge_of_carriers hX hY ha hb hab hna hxy p hp)

/-- Any two distinct carrier vertices of bridge attachments in a
Klein expansion share an actual lifted disk in a host with no complete
minor of order seven. -/
theorem fixed_mesh_bridge_carriers_confluent
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    (M : Subdivision A.graph G) (hfree : ¬ HasK7Minor G)
    {B : G.Subgraph} (hBridge : IsBridge (M.image ⊤) B)
    {x y : V} (hx : x ∈ B.verts ∩ (M.image ⊤).verts) (hy : y ∈ B.verts ∩ (M.image ⊤).verts)
    {X Y : Set A.Vertex} (hX : M.Carrier x X) (hY : M.Carrier y Y)
    {a b : A.Vertex} (ha : a ∈ X) (hb : b ∈ Y) (hab : a ≠ b) :
    Confluent A.disks a b := by
  by_cases hxy : x = y
  · subst y
    have he := hX.unique hY
    exact confluent_of_expansion_adj hexp (hX.isClique ha (he.symm ▸ hb) hab)
  · by_contra hjump
    obtain ⟨p,hp⟩ := hBridge.exists_attachment_walk hx hy hxy
    exact hfree (fixed_mesh_K7_of_expansion_carrier_jump hexp M hX hY ha hb hab hjump hxy p hp)

end Paper2.Surfaces.KleinSquareMesh
