module

public import Paper2.ExtHT2018.ExpansionProjection
public import Paper2.ExtHT2018.KleinJump

/-! Localise bridges of arbitrary conforming expansions in original
Klein mesh faces by projecting their carrier vertices. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V W : Type} {F : SimpleGraph U} {H : SimpleGraph V} {G : SimpleGraph W}

theorem ExpansionProjection.carrier_image_clique (P : ExpansionProjection F H) (M : Subdivision H G)
    {x : W} {A : Set V} (h : M.Carrier x A) : F.IsClique (P.project '' A) := by
  rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩ hne
  exact P.adj_of_ne (h.isClique hx hy (fun e => hne (congrArg P.project e))) hne

/-- A clean path with carrier vertices in nonadjacent original fibres
gives an added-edge minor of the original graph. -/
theorem ExpansionProjection.addEdge_of_projected_carriers [Finite V] (P : ExpansionProjection F H)
    (M : Subdivision H G) {x y : W} {A B : Set V} (hA : M.Carrier x A) (hB : M.Carrier y B)
    {a b : V} (ha : a ∈ A) (hb : b ∈ B) (hne : P.project a ≠ P.project b)
    (hna : ¬ F.Adj (P.project a) (P.project b))
    (hxy : x ≠ y) (p : G.Walk x y)
    (hp : ∀ z ∈ p.dropLast.support, z ∈ (M.image ⊤).verts → z = x) :
    IsMinor (addEdge F (P.project a) (P.project b)) G :=
  (P.addEdge_isMinor a b).trans (M.isMinor_addEdge_of_carriers hA hB ha hb
    (fun h => hne (congrArg P.project h)) (fun h => hna (P.adj_of_ne h hne)) hxy p hp)

end Paper2.Surfaces.HegdeThomas

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {U V : Type} [Finite U] {H : SimpleGraph U} {G : SimpleGraph V}

/-- Any two attachments of a bridge have all their projected carriers
pairwise adjacent whenever the corresponding original vertices differ. -/
theorem fixed_mesh_projected_carriers_clique
    (P : ExpansionProjection (kleinMesh 4) H) (M : Subdivision H G) (hfree : ¬ HasK7Minor G)
    {B : G.Subgraph} (hB : IsBridge (M.image ⊤) B)
    {x y : V} (hx : x ∈ B.verts ∩ (M.image ⊤).verts) (hy : y ∈ B.verts ∩ (M.image ⊤).verts)
    {A A' : Set U} (hA : M.Carrier x A) (hA' : M.Carrier y A')
    {a b : U} (ha : a ∈ A) (hb : b ∈ A') (hne : P.project a ≠ P.project b) :
    (kleinMesh 4).Adj (P.project a) (P.project b) := by
  by_cases hxy : x = y
  · subst y
    have hEq := hA.unique hA'
    exact (P.carrier_image_clique M hA) ⟨a,ha,rfl⟩ ⟨b,hEq.symm ▸ hb,rfl⟩ hne
  · by_contra hn
    obtain ⟨p,hp⟩ := hB.exists_attachment_walk hx hy hxy
    exact hfree ((fixed_mesh_jump_hasK7Minor _ _ hne hn).trans
      (P.addEdge_of_projected_carriers M hA hA' ha hb hne hn hxy p hp))

/-- Each bridge attaches within a single original triangular face after
projection. A point in a segment belongs to the projected face only
when both original ends of its carrier lie there. -/
theorem fixed_mesh_bridge_assignment_after_projection
    (P : ExpansionProjection (kleinMesh 4) H) (M : Subdivision H G) (hfree : ¬ HasK7Minor G) :
    ∃ assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → (kleinMesh 4).Subgraph,
      ∀ B, assign B ∈ TriangularDisks (kleinMesh 4) ∧
        ∀ x ∈ B.val.verts ∩ (M.image ⊤).verts, ∀ A, M.Carrier x A →
          P.project '' A ⊆ (assign B).verts := by
  classical
  have face (B : {B : G.Subgraph // IsBridge (M.image ⊤) B}) :
      ∃ C ∈ TriangularDisks (kleinMesh 4),
        ∀ x ∈ B.val.verts ∩ (M.image ⊤).verts, ∀ A, M.Carrier x A → P.project '' A ⊆ C.verts := by
    let roots : Set (Vertex 4) :=
      {v | ∃ x ∈ B.val.verts ∩ (M.image ⊤).verts, ∃ A, M.Carrier x A ∧ v ∈ P.project '' A}
    have hc : (kleinMesh 4).IsClique roots := by
      rintro _ ⟨x,hx,A,hA,a,ha,rfl⟩ _ ⟨y,hy,A',hA',b,hb,rfl⟩ hn
      exact fixed_mesh_projected_carriers_clique P M hfree B.property hx hy hA hA' ha hb hn
    obtain ⟨C,hC,hcover,_⟩ := clique_in_triangular_disk le_rfl roots hc
    exact ⟨C,hC,fun x hx A hA v hv => hcover ⟨x,hx,A,hA,hv⟩⟩
  choose C hC hface using face
  exact ⟨C,fun B => ⟨hC B,hface B⟩⟩

end Paper2.Surfaces.KleinSquareMesh
