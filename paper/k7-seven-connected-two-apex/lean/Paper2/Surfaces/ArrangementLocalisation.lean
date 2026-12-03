module

public import Paper2.Surfaces.GeneralVortexCut
import GraphMinor.GM10.TangleLemmas

/-! The linked skeleton of a segregation after the apex neighbours have
been absorbed into the distinguished societies. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set Topology

namespace ApexSegregation

variable {V I J : Type} {G : SimpleGraph V} {A : Set V} (S : ApexSegregation G A I)

/-- Collapse each fibre of a map of societies to its union graph. The
new boundary of a fibre consists of vertices of that union and includes
all vertices it shares with another fibre. -/
def merge (f : I → J) (B : J → Set V)
    (hB : ∀ j, B j ⊆ ⋃ i : {i // f i = j}, (S.society i.val).verts)
    (hShared : ∀ ⦃i i' : I⦄, f i ≠ f i' →
      (S.society i).verts ∩ (S.society i').verts ⊆ B (f i)) :
    ApexSegregation G A J where
  society j := ⨆ i : {i // f i = j}, S.society i.val
  boundary := B
  boundary_subset j := by simpa only [Subgraph.verts_iSup] using hB j
  verts_outside j := by
    refine Set.disjoint_left.mpr ?_
    intro x hx hA
    simp only [Subgraph.verts_iSup, mem_iUnion] at hx
    obtain ⟨i, hi⟩ := hx
    exact Set.disjoint_left.mp (S.verts_outside i.val) hi hA
  cover := by
    intro x y hx hy hxy
    obtain ⟨i, hi⟩ := S.cover hx hy hxy
    exact ⟨f i, Subgraph.iSup_adj.mpr ⟨⟨i,rfl⟩,hi⟩⟩
  shared := by
    intro j j' hne x hx
    have hx₁ := hx.1
    have hx₂ := hx.2
    simp only [Subgraph.verts_iSup, mem_iUnion] at hx₁ hx₂
    obtain ⟨⟨i, hi⟩, hxi⟩ := hx₁
    obtain ⟨⟨i', hi'⟩, hxi'⟩ := hx₂
    have hij : f i ≠ f i' := by simpa only [hi,hi'] using hne
    simpa only [hi] using hShared hij ⟨hxi,hxi'⟩
  unique := by
    intro j j' x y hj hj'
    obtain ⟨⟨i,hi⟩,hxi⟩ := Subgraph.iSup_adj.mp hj
    obtain ⟨⟨i',hi'⟩,hxi'⟩ := Subgraph.iSup_adj.mp hj'
    exact hi.symm.trans ((congrArg f (S.unique hxi hxi')).trans hi')

/-- Society membership is preserved by extending the society to the
union of all cells in its fibre. -/
theorem society_le_merge (f : I → J) (B : J → Set V)
    (hB : ∀ j, B j ⊆ ⋃ i : {i // f i = j}, (S.society i.val).verts)
    (hShared : ∀ ⦃i i' : I⦄, f i ≠ f i' →
      (S.society i).verts ∩ (S.society i').verts ⊆ B (f i)) (i : I) :
    S.society i ≤ (S.merge f B hB hShared).society (f i) :=
  le_iSup (fun j : {j // f j = f i} => S.society j.val) ⟨i,rfl⟩

/-- The linked-cell drawing retains one edge for each unordered pair of
boundary vertices in each ordinary society. Its vertices keep their
original graph labels. -/
structure LinkedDrawing (ordinary : Set I) (s : SurfaceKind) where
  vertices : Set V
  vertex_mem : ∀ x : V, x ∈ vertices ↔ ∃ i ∈ ordinary, x ∈ S.boundary i
  Edge : Type
  graph : LooplessMultigraph vertices Edge
  drawing : MultigraphDrawing s graph
  owner : Edge → I
  ordinary_owner : ∀ e, owner e ∈ ordinary
  ends : ∀ e, (graph.left e).val ∈ S.boundary (owner e) ∧
    (graph.right e).val ∈ S.boundary (owner e)
  each_pair : ∀ {i : I} (x y : vertices), i ∈ ordinary →
    x.val ∈ S.boundary i → y.val ∈ S.boundary i → x ≠ y →
    ∃! e, owner e = i ∧ s(graph.left e, graph.right e) = s(x,y)

namespace LinkedDrawing

variable {S} {ordinary : Set I} {s : SurfaceKind} (D : S.LinkedDrawing ordinary s)

/-- The order of the respectful tangle bounds the number of distinct
ordinary boundary labels from below. -/
theorem order_le_ncard_linked_boundary (τ : RespectfulTangle D.drawing.drawing) :
    τ.order ≤ (⋃ i ∈ ordinary, S.boundary i).ncard := by
  have hUnion : (⋃ i ∈ ordinary, S.boundary i) = D.vertices := by
    ext x
    simp only [mem_iUnion, D.vertex_mem, exists_prop]
  have hRange : range (fun x : D.vertices => (D.drawing.vertex x).val) = D.drawing.drawing.V := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨x,rfl⟩
      exact (D.drawing.vertex x).property
    · intro p hp
      exact ⟨D.drawing.vertex.symm ⟨p,hp⟩,congrArg Subtype.val
        (D.drawing.vertex.apply_symm_apply ⟨p,hp⟩)⟩
  have hCard : D.drawing.drawing.V.ncard = D.vertices.ncard := by
    rw [← hRange, ncard_range_of_injective (fun _ _ h => D.drawing.vertex.injective (Subtype.ext h)),
      Nat.card_coe_set_eq]
  have hDrawing : τ.order ≤ D.drawing.drawing.V.ncard := τ.tangle.order_le_ncard_vertexSet
  rw [hUnion,← hCard]
  exact hDrawing

/-- High respectful order supplies enough vertices for the connectivity
argument that removes all ordinary society interiors. -/
theorem ordinary_verts_eq_boundary [Finite V] {major : Set V}
    (hConn : IsSevenConnected G) (hMajor : major.ncard ≤ 2) (hMajorA : major ⊆ A)
    (τ : RespectfulTangle D.drawing.drawing) (hOrder : 4 ≤ τ.order)
    (hSmall : ∀ i ∈ ordinary, (S.boundary i).ncard ≤ 3)
    (hAbsorb : ∀ x ∉ A, ∀ a ∈ A \ major, G.Adj x a →
      ∃ i ∉ ordinary, x ∈ (S.society i).verts) :
    ∀ i ∈ ordinary, (S.society i).verts = S.boundary i := by
  have hSkeleton := hOrder.trans (D.order_le_ncard_linked_boundary τ)
  refine S.verts_eq_boundary_of_localised hConn hMajor hMajorA hSkeleton hSmall ?_
  intro i hi x hx a ha hxa
  have hxA : x ∉ A := fun h => Set.disjoint_left.mp (S.verts_outside i) hx.1 h
  obtain ⟨j,hj,hxj⟩ := hAbsorb x hxA a ha hxa
  have hne : i ≠ j := fun h => hj (h ▸ hi)
  exact hx.2 (S.shared hne ⟨hx.1,hxj⟩)

/-- The unordered pair of ends of a drawn multigraph edge. -/
def endpoints (e : D.Edge) : Sym2 D.vertices := s(D.graph.left e,D.graph.right e)

private theorem edge_owner_adj
    (hVerts : ∀ i ∈ ordinary, (S.society i).verts = S.boundary i)
    (hLinked : ∀ i ∈ ordinary,
      ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i)) (S.society i).coe,
        ∀ x : S.boundary i, (⟨x.val,S.boundary_subset i x.property⟩ :
          (S.society i).verts) ∈ M.bag x) (e : D.Edge) :
    (S.society (D.owner e)).Adj (D.graph.left e).val (D.graph.right e).val := by
  obtain ⟨M,hRoot⟩ := hLinked (D.owner e) (D.ordinary_owner e)
  exact linked_cell_adj_of_verts_eq_boundary (hVerts (D.owner e) (D.ordinary_owner e)) M hRoot
    (D.ends e).1 (D.ends e).2 (fun h => D.graph.loopless e (Subtype.ext h))

/-- Different edge owners cannot contain the same actual host edge. -/
theorem simple_endpoints
    (hVerts : ∀ i ∈ ordinary, (S.society i).verts = S.boundary i)
    (hLinked : ∀ i ∈ ordinary,
      ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i)) (S.society i).coe,
        ∀ x : S.boundary i, (⟨x.val,S.boundary_subset i x.property⟩ :
          (S.society i).verts) ∈ M.bag x) : Function.Injective D.endpoints := by
  intro e f h
  have he := D.edge_owner_adj hVerts hLinked e
  have hf := D.edge_owner_adj hVerts hLinked f
  change s(D.graph.left e,D.graph.right e) = s(D.graph.left f,D.graph.right f) at h
  have hOwner : D.owner e = D.owner f := by
    rcases Sym2.eq_iff.mp h with ⟨hl,hr⟩ | ⟨hl,hr⟩
    · exact S.unique (by simpa only [hl,hr] using he) hf
    · exact S.unique (by simpa only [hl,hr] using he)
        ((S.society (D.owner f)).symm.symm _ _ hf)
  obtain ⟨k,_,hUnique⟩ := D.each_pair (D.graph.left f) (D.graph.right f)
    (D.ordinary_owner f) (D.ends f).1 (D.ends f).2 (D.graph.loopless f)
  exact (hUnique e ⟨hOwner,h⟩).trans (hUnique f ⟨rfl,rfl⟩).symm

/-- Index the drawn edges by their unordered pairs when there are no parallel edges. -/
noncomputable def edgeEquiv (h : Function.Injective D.endpoints) :
    D.Edge ≃ D.graph.underlying.edgeSet :=
  Equiv.ofBijective (fun e => ⟨D.endpoints e,D.graph.endpoint_adj e⟩) ⟨
    fun _ _ he => h (congrArg Subtype.val he), by
      rintro ⟨⟨x,y⟩,hxy⟩
      rcases hxy.2 with ⟨e,he,hf⟩ | ⟨e,he,hf⟩
      · exact ⟨e,Subtype.ext (congrArg₂ (fun u v => s(u,v)) he hf)⟩
      · exact ⟨e,Subtype.ext ((congrArg₂ (fun u v => s(u,v)) he hf).trans Sym2.eq_swap)⟩⟩

/-- Every edge of the linked skeleton becomes an actual host edge once
ordinary societies have empty interiors. The underlying surface drawing
and its labelled vertices are preserved. -/
noncomputable def literalDrawing
    (hVerts : ∀ i ∈ ordinary, (S.society i).verts = S.boundary i)
    (hLinked : ∀ i ∈ ordinary,
      ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i)) (S.society i).coe,
        ∀ x : S.boundary i, (⟨x.val,S.boundary_subset i x.property⟩ :
          (S.society i).verts) ∈ M.bag x) : LiteralDrawing G s where
  vertices := D.vertices
  graph := D.graph.underlying
  literal := by
    intro x y hxy
    rcases hxy.2 with ⟨e,he,hf⟩ | ⟨e,he,hf⟩
    · rw [← he,← hf]
      exact (S.society (D.owner e)).adj_sub (D.edge_owner_adj hVerts hLinked e)
    · rw [← he,← hf]
      exact ((S.society (D.owner e)).adj_sub (D.edge_owner_adj hVerts hLinked e)).symm
  drawing := {
    drawing := D.drawing.drawing
    vertex := D.drawing.vertex
    edge := (D.edgeEquiv (D.simple_endpoints hVerts hLinked)).symm.trans D.drawing.edge
    incident := by
      intro x f
      let e := (D.edgeEquiv (D.simple_endpoints hVerts hLinked)).symm f
      change (D.drawing.vertex x).val ∈ closure (D.drawing.edge e).val ↔ x ∈ f.val
      have hEq : D.endpoints e = f.val := congrArg Subtype.val
        ((D.edgeEquiv (D.simple_endpoints hVerts hLinked)).apply_symm_apply f)
      rw [D.drawing.incident x e,← hEq]
      exact Sym2.mem_iff.symm }

/-- If every non-major apex neighbour occurs in a distinguished society,
any edge incident with a drawn vertex off the designated regions occurs
in an ordinary society and is represented by its literal skeleton edge. -/
theorem incidence_of_absorbed_neighbours
    {major : Set V} {designated : Set (Set s.Space)}
    (hVerts : ∀ i ∈ ordinary, (S.society i).verts = S.boundary i)
    (hLinked : ∀ i ∈ ordinary,
      ∃ M : MinorModel (⊤ : SimpleGraph (S.boundary i)) (S.society i).coe,
        ∀ x : S.boundary i, (⟨x.val,S.boundary_subset i x.property⟩ :
          (S.society i).verts) ∈ M.bag x)
    (hAbsorb : ∀ x ∉ A, ∀ a ∈ A \ major, G.Adj x a →
      ∃ i ∉ ordinary, x ∈ (S.society i).verts)
    (hFaces : ∀ i ∉ ordinary, ∃ f ∈ designated,
      ∀ x : D.vertices, x.val ∈ S.boundary i → (D.drawing.vertex x).val ∈ closure f) :
    (D.literalDrawing hVerts hLinked).IncidenceOutsideFaces major designated := by
  classical
  intro x y _ hyMajor hxy hAway
  obtain ⟨j,hj,hxj⟩ := (D.vertex_mem x.val).mp x.property
  have hxA : x.val ∉ A := fun h =>
    Set.disjoint_left.mp (S.verts_outside j) (S.boundary_subset j hxj) h
  have hOutside (i : I) (hi : i ∉ ordinary) (hxi : x.val ∈ (S.society i).verts) : False := by
    obtain ⟨f,hf,hfBoundary⟩ := hFaces i hi
    have hne : i ≠ j := fun h => hi (h.symm ▸ hj)
    exact hAway f hf (hfBoundary x (S.shared hne ⟨hxi,S.boundary_subset j hxj⟩))
  have hyA : y ∉ A := fun h => by
    obtain ⟨i,hi,hxi⟩ := hAbsorb x.val hxA y ⟨h,hyMajor⟩ hxy
    exact hOutside i hi hxi
  obtain ⟨i,hi⟩ := S.cover hxA hyA hxy
  have hiOrd : i ∈ ordinary := by
    by_contra hn
    exact hOutside i hn ((S.society i).edge_vert hi)
  have hxB : x.val ∈ S.boundary i := hVerts i hiOrd ▸ (S.society i).edge_vert hi
  have hyB : y ∈ S.boundary i := hVerts i hiOrd ▸
    (S.society i).edge_vert ((S.society i).symm.symm _ _ hi)
  let z : D.vertices := ⟨y,(D.vertex_mem y).mpr ⟨i,hiOrd,hyB⟩⟩
  have hne : x ≠ z := fun h => G.ne_of_adj hxy (congrArg Subtype.val h)
  obtain ⟨e,⟨_,hEnds⟩,_⟩ := D.each_pair x z hiOrd hxB hyB hne
  refine ⟨z,rfl,hne,?_⟩
  rcases Sym2.eq_iff.mp hEnds with ⟨hl,hr⟩ | ⟨hl,hr⟩
  · exact Or.inl ⟨e,hl,hr⟩
  · exact Or.inr ⟨e,hl,hr⟩

end LinkedDrawing
end ApexSegregation
end Paper2.Surfaces
