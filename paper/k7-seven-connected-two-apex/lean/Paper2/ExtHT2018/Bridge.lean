module

public import Paper2.ExtHT2018.Jump

/-! Bridge attachments in disk systems whose disks contain all cliques. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

/-- Two distinct attachments of a bridge can be joined with no other
subdivision vertex on the walk. -/
theorem IsBridge.exists_attachment_walk {S B : G.Subgraph} (hB : IsBridge S B)
    {x y : V} (hx : x ∈ B.verts ∩ S.verts) (hy : y ∈ B.verts ∩ S.verts) (hne : x ≠ y) :
    ∃ p : G.Walk x y, ∀ z ∈ p.dropLast.support, z ∈ S.verts → z = x := by
  rcases hB with ⟨a, _, b, _, hab, _, hverts, _⟩ | ⟨C, hverts, _⟩
  · have hx' : x ∈ ({a, b} : Set V) := hverts ▸ hx.1
    have hy' : y ∈ ({a, b} : Set V) := hverts ▸ hy.1
    have hxy : G.Adj x y := by
      rcases hx' with rfl | rfl <;> rcases hy' with rfl | rfl
      · exact (hne rfl).elim
      · exact hab
      · exact hab.symm
      · exact (hne rfl).elim
    exact ⟨.cons hxy .nil, by simp⟩
  · let J := Subtype.val '' C.supp
    have off {z : V} (hz : z ∈ J) : z ∉ S.verts := by
      obtain ⟨w, _, rfl⟩ := hz
      exact w.property
    have attach {z : V} (hz : z ∈ B.verts ∩ S.verts) :
        ∃ w ∈ J, G.Adj z w := by
      have hz' : z ∈ J ∪ {v ∈ S.verts | ∃ w ∈ J, G.Adj v w} := hverts ▸ hz.1
      exact (hz'.resolve_left (fun h => off h hz.2)).2
    obtain ⟨a, ⟨a', ha', rfl⟩, hxa⟩ := attach hx
    obtain ⟨b, ⟨b', hb', rfl⟩, hyb⟩ := attach hy
    have hab := ConnectedComponent.exact
      (((ConnectedComponent.mem_supp_iff C a').mp ha').trans
        ((ConnectedComponent.mem_supp_iff C b').mp hb').symm)
    obtain ⟨p⟩ := hab
    let q : G.Walk a'.val b'.val := p.map (SimpleGraph.Embedding.induce S.vertsᶜ).toHom
    refine ⟨(Walk.cons hxa q).concat hyb.symm, ?_⟩
    intro z hz hS
    change z ∈ ((Walk.cons hxa q).concat hyb.symm).dropLast.support at hz
    rw [Walk.dropLast_concat, Walk.support_copy, Walk.support_cons, List.mem_cons] at hz
    rcases hz with rfl | hz
    · rfl
    · exfalso
      have hmap : z ∈ p.support.map Subtype.val := by
        rw [show p.support.map Subtype.val = q.support from
          (p.support_map (SimpleGraph.Embedding.induce S.vertsᶜ).toHom).symm]
        exact hz
      obtain ⟨w, _, hw⟩ := List.mem_map.mp hmap
      exact w.property (hw.symm ▸ hS)

/-- If no enlargement minor exists, every bridge of the subdivision
attaches entirely to the image of one disk. -/
theorem Subdivision.exists_disk_for_bridge_of_clique_disks [Finite U]
    {D : Disks F} (M : Subdivision F G)
    (hfaces : ∀ C ∈ D, F.IsClique C.verts)
    (hclique : ∀ A : Set U, F.IsClique A →
      ∃ C ∈ D, A ⊆ C.verts ∧ ∀ a ∈ A, ∀ b ∈ A, F.Adj a b → C.Adj a b)
    (hfree : ¬ ∃ (W : Type) (E : SimpleGraph W), Enlargement D E ∧ IsMinor E G)
    {B : G.Subgraph} (hB : IsBridge (M.image ⊤) B) :
    ∃ C ∈ D, B.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts := by
  refine M.exists_disk_of_pairwise_confluent hfaces hclique inter_subset_right ?_
  intro x hx y hy hne
  by_contra hjump
  obtain ⟨p, hp⟩ := hB.exists_attachment_walk hx hy hne
  exact hfree (M.enlargement_of_jump_of_clique_disks hfaces hclique hx.2 hy.2 hne p hp hjump)

/-- Choose a disk for every bridge simultaneously. -/
theorem Subdivision.exists_bridge_assignment_of_clique_disks [Finite U]
    {D : Disks F} (M : Subdivision F G)
    (hfaces : ∀ C ∈ D, F.IsClique C.verts)
    (hclique : ∀ A : Set U, F.IsClique A →
      ∃ C ∈ D, A ⊆ C.verts ∧ ∀ a ∈ A, ∀ b ∈ A, F.Adj a b → C.Adj a b)
    (hfree : ¬ ∃ (W : Type) (E : SimpleGraph W), Enlargement D E ∧ IsMinor E G) :
    ∃ assign : {B : G.Subgraph // IsBridge (M.image ⊤) B} → G.Subgraph,
      ∀ B, assign B ∈ M.image '' D ∧ B.val.verts ∩ (M.image ⊤).verts ⊆ (assign B).verts := by
  choose C hC hsub using fun (B : {B : G.Subgraph // IsBridge (M.image ⊤) B}) =>
    M.exists_disk_for_bridge_of_clique_disks hfaces hclique hfree B.property
  exact ⟨fun B => M.image (C B), fun B => ⟨mem_image_of_mem _ (hC B), hsub B⟩⟩

end Paper2.Surfaces.HegdeThomas
