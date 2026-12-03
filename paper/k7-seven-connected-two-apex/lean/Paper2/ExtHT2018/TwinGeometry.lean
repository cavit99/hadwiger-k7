module

public import Paper2.ExtHT2018.ExpandedCliques

/-! The neighbours of a cubic vertex in a Klein mesh expansion. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.ExpansionProjection

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

/-- A vertex whose degree drops below the degree of its projection has
an incident edge inside its fibre. -/
theorem exists_neighbour_in_fibre [Finite U] [Finite V]
    (P : ExpansionProjection F H) (v : V)
    (hdeg : (H.neighborSet v).ncard < (F.neighborSet (P.project v)).ncard) :
    ∃ u, H.Adj v u ∧ P.project u = P.project v := by
  by_contra! hn
  let X := {x | P.project x = P.project v}
  let root : X := ⟨v,rfl⟩
  have only (z : X) : root = z := by
    obtain ⟨p⟩ := (P.connected (P.project v)).preconnected root z
    cases p with
    | nil => rfl
    | @cons _ w _ h _ =>
      exact (hn w.val (show H.Adj v w.val from h) w.property).elim
  have port (b : F.neighborSet (P.project v)) : ∃ w : H.neighborSet v, P.project w = b := by
    obtain ⟨x,y,hx,hy,hxy⟩ := P.contact b.property
    have h : v = x := congrArg Subtype.val (only ⟨x,hx⟩)
    exact ⟨⟨y,show H.Adj v y from h.symm ▸ hxy⟩,hy⟩
  choose f hf using port
  have hinj : Function.Injective f :=
    fun a b he => Subtype.ext ((hf a).symm.trans ((congrArg (P.project ∘ Subtype.val) he).trans (hf b)))
  exact (not_le_of_gt hdeg) (Nat.card_le_card_of_injective f hinj)

/-- A neighbour in the same fibre as a vertex is nonadjacent to any
other neighbour of that vertex. -/
theorem not_adj_to_other_neighbour [Finite V] (P : ExpansionProjection F H)
    (hT : ∀ a, (H.induce {z | P.project z = a}).IsAcyclic)
    {v u x : V} (hvu : H.Adj v u) (hvx : H.Adj v x) (hvu' : P.project u = P.project v) :
    ¬ H.Adj u x := by
  intro hux
  have hc : H.IsClique ({v,u,x} : Set V) := by
    rintro a (rfl | rfl | rfl) b (rfl | rfl | rfl) hn
    all_goals first
      | exact (hn rfl).elim
      | exact hvu | exact hvu.symm | exact hvx | exact hvx.symm | exact hux | exact hux.symm
  have hcard : ({v,u,x} : Set V).ncard = 3 :=
    Set.ncard_eq_three.mpr ⟨v,u,x,hvu.ne,hvx.ne,hux.ne,rfl⟩
  have hi := P.injOn_clique_of_three hT hc hcard.ge
  exact hvu.ne (hi (Or.inl rfl) (Or.inr (Or.inl rfl)) hvu'.symm)

end Paper2.Surfaces.HegdeThomas.ExpansionProjection

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- In a conforming expansion of the fixed mesh, a cubic vertex has a
neighbour in its own fibre. In particular, at most one edge can join
two of its three neighbours. -/
theorem fixed_mesh_cubic_vertex_fibre_neighbour {A : GraphWithDisks}
    (hexp : Relation.ReflTransGen ConformingStep
      ⟨Vertex 4,kleinMesh 4,TriangularDisks (kleinMesh 4)⟩ A)
    {v : A.Vertex} (hdeg : (A.graph.neighborSet v).ncard = 3) :
    ∃ u ∈ A.graph.neighborSet v, ∀ x ∈ A.graph.neighborSet v, ¬ A.graph.Adj u x := by
  obtain ⟨P,hP⟩ := exists_expansionProjection_trees hexp
  have hfin := (circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1).1
  have hlt : (A.graph.neighborSet v).ncard < ((kleinMesh 4).neighborSet (P.project v)).ncard :=
    hdeg.symm ▸ minDegree_of_connected (kleinMesh_fourConnected le_rfl) (P.project v)
  obtain ⟨u,hvu,he⟩ := P.exists_neighbour_in_fibre v hlt
  exact ⟨u,hvu,fun _ hx => P.not_adj_to_other_neighbour (fun a => (hP a).2) hvu hx he⟩

end Paper2.Surfaces.KleinSquareMesh
