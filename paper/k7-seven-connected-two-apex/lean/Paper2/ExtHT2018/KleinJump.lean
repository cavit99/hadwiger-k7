module

public import Paper2.ExtHT2018.Bridge
public import Paper2.Surfaces.KleinFixedExclusion

/-! The jump case for subdivisions of Paper 2's Klein triangulations. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {j : ℕ}

private theorem link_triangle_free (a b c : Fin 6) :
    ¬ (LinkAdj a b ∧ LinkAdj b c ∧ LinkAdj c a) := by
  let _ : DecidableRel LinkAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
  exact (show ∀ i k l : Fin 6, ¬ (LinkAdj i k ∧ LinkAdj k l ∧ LinkAdj l i) by decide) a b c

private theorem no_four_clique (hj : 4 ≤ j) {a b c d : Vertex j}
    (hab : (kleinMesh j).Adj a b) (hac : (kleinMesh j).Adj a c) (had : (kleinMesh j).Adj a d)
    (hbc : (kleinMesh j).Adj b c) (hcd : (kleinMesh j).Adj c d) (hdb : (kleinMesh j).Adj d b) :
    False := by
  obtain ⟨e, he⟩ := chordless_six_links hj a
  have pull {x y : Vertex j} (hx : (kleinMesh j).Adj a x) (hy : (kleinMesh j).Adj a y)
      (h : (kleinMesh j).Adj x y) : LinkAdj (e.symm ⟨x, hx⟩) (e.symm ⟨y, hy⟩) :=
    (he _ _).mp (by simpa using h)
  exact link_triangle_free _ _ _ ⟨pull hab hac hbc, pull hac had hcd, pull had hab hdb⟩

/-- Every clique of the Klein mesh is contained in the induced subgraph
of a facial triangle. -/
theorem clique_in_triangular_disk (hj : 4 ≤ j) (A : Set (Fin j × Fin (2 * j)))
    (hA : (kleinMesh j).IsClique A) :
    ∃ C ∈ TriangularDisks (kleinMesh j), A ⊆ C.verts ∧
      ∀ a ∈ A, ∀ b ∈ A, (kleinMesh j).Adj a b → C.Adj a b := by
  classical
  suffices ∃ a b c : Vertex j, (kleinMesh j).Adj a b ∧
      (kleinMesh j).Adj b c ∧ (kleinMesh j).Adj c a ∧ A ⊆ {a, b, c} by
    obtain ⟨a, b, c, hab, hbc, hca, hsub⟩ := this
    exact ⟨inducedSubgraph (kleinMesh j) {a, b, c}, triangle_on hab hbc hca, hsub,
      fun _ hx _ hy h => ⟨hsub hx, hsub hy, h⟩⟩
  have throughEdge {a b : Vertex j} (hab : (kleinMesh j).Adj a b) :
      ∃ c, (kleinMesh j).Adj b c ∧ (kleinMesh j).Adj c a := by
    obtain ⟨e, he⟩ := chordless_six_links hj a
    let i := e.symm ⟨b, hab⟩
    refine ⟨(e (i + 1)).val, ?_, (e (i + 1)).property.symm⟩
    have h := (he i (i + 1)).mpr (Or.inl rfl)
    simpa [i] using h
  have throughVertex (a : Vertex j) :
      ∃ b c, (kleinMesh j).Adj a b ∧ (kleinMesh j).Adj b c ∧ (kleinMesh j).Adj c a := by
    obtain ⟨e, _⟩ := chordless_six_links hj a
    obtain ⟨c, hbc, hca⟩ := throughEdge (e 0).property
    exact ⟨(e 0).val, c, (e 0).property, hbc, hca⟩
  by_cases hn : A.Nonempty
  · obtain ⟨a, ha⟩ := hn
    by_cases hb : (A \ {a}).Nonempty
    · obtain ⟨b, hb, hba⟩ := hb
      have hab := hA ha hb (Ne.symm hba)
      by_cases hc : (A \ {a, b}).Nonempty
      · obtain ⟨c, hc, hcne⟩ := hc
        have hca : c ≠ a := fun he => hcne (Or.inl he)
        have hcb : c ≠ b := fun he => hcne (Or.inr he)
        refine ⟨a, b, c, hab, hA hb hc hcb.symm, hA hc ha hca, ?_⟩
        intro d hd
        by_contra hne
        have hda : d ≠ a := fun he => hne (Or.inl he)
        have hdb : d ≠ b := fun he => hne (Or.inr (Or.inl he))
        have hdc : d ≠ c := fun he => hne (Or.inr (Or.inr he))
        exact no_four_clique hj hab (hA ha hc hca.symm) (hA ha hd hda.symm)
          (hA hb hc hcb.symm) (hA hc hd hdc.symm) (hA hd hb hdb)
      · obtain ⟨c, hbc, hca⟩ := throughEdge hab
        refine ⟨a, b, c, hab, hbc, hca, ?_⟩
        intro d hd
        have hd' : d ∈ ({a, b} : Set _) := by
          by_contra h
          exact hc ⟨d, hd, h⟩
        exact hd'.imp id Or.inl
    · obtain ⟨b, c, hab, hbc, hca⟩ := throughVertex a
      refine ⟨a, b, c, hab, hbc, hca, ?_⟩
      intro d hd
      by_cases he : d = a
      · exact Or.inl he
      · exact (hb ⟨d, hd, he⟩).elim
  · let a : Vertex j := ⟨⟨0, by omega⟩, ⟨0, by omega⟩⟩
    obtain ⟨b, c, hab, hbc, hca⟩ := throughVertex a
    exact ⟨a, b, c, hab, hbc, hca, fun d hd => (hn ⟨d, hd⟩).elim⟩

/-- Any jump on a subdivision of the Klein triangulation gives a type 1
enlargement of that triangulation in the host. -/
theorem enlargement_of_jump {V : Type} {G : SimpleGraph V} (hj : 4 ≤ j)
    (M : Subdivision (kleinMesh j) G)
    {x y : V} (hx : x ∈ (M.image ⊤).verts) (hy : y ∈ (M.image ⊤).verts)
    (hxy : x ≠ y) (p : G.Walk x y)
    (hpath : ∀ z ∈ p.dropLast.support, z ∈ (M.image ⊤).verts → z = x)
    (hjump : ¬ Confluent (M.image '' TriangularDisks (kleinMesh j)) x y) :
    ∃ (W : Type) (E : SimpleGraph W),
      Enlargement (TriangularDisks (kleinMesh j)) E ∧ IsMinor E G :=
  M.enlargement_of_jump_of_clique_disks (fun _ h _ ha _ hb hne => h.2.2 ha hb hne)
    (clique_in_triangular_disk hj) hx hy hxy p hpath hjump

/-- In a host with no complete minor of order seven, every bridge of a
subdivision of the fixed mesh can be assigned to a facial triangle. -/
theorem fixed_mesh_bridge_assignment {V : Type} {G : SimpleGraph V}
    (M : Subdivision (kleinMesh 4) G) (hfree : ¬ HasK7Minor G) :
    ∃ assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph,
      ∀ B, assign B ∈ M.image '' TriangularDisks (kleinMesh 4) ∧
        B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts := by
  apply M.exists_bridge_assignment_of_clique_disks
    (fun _ h _ ha _ hb hne => h.2.2 ha hb hne) (clique_in_triangular_disk le_rfl)
  rintro ⟨W, E, hE, ⟨N⟩⟩
  obtain ⟨K⟩ := fixed_mesh_enlargement_hasK7Minor hE
  exact hfree ⟨K.comp N⟩

end Paper2.Surfaces.KleinSquareMesh
