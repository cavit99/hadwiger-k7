module

public import Paper2.Surfaces.KleinClosedMesh
public import Paper2.Surfaces.KleinMeshLinks
public import Paper2.Surfaces.DrawingRelabel
public import Paper2.Surfaces.ExclusionTransfer

/-! Identify the combinatorial disk system with the cells of the Klein drawing. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set Topology HegdeThomas

noncomputable section

variable {j : ℕ}

def facialDisk (c : Cell j) : (kleinMesh j).Subgraph :=
  inducedSubgraph (kleinMesh j) (corners c)

private theorem corner_edges (hj : 4 ≤ j) (c : Cell j) :
    (kleinMesh j).Adj (corner c false false) (corner c true false) ∧
    (kleinMesh j).Adj (corner c true false) (corner c false true) ∧
    (kleinMesh j).Adj (corner c false false) (corner c false true) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := (edgeEquiv hj (horizontalSegment c)).property
    rwa [horizontal_ends] at h
  · have h := (edgeEquiv hj (diagonalSegment c)).property
    rwa [diagonal_ends] at h
  · have h := (edgeEquiv hj (verticalSegment c)).property
    rwa [vertical_ends] at h

theorem facialDisk_mem (hj : 4 ≤ j) (c : Cell j) :
    facialDisk c ∈ TriangularDisks (kleinMesh j) := by
  obtain ⟨hab, hbc, hac⟩ := corner_edges hj c
  exact triangle_on hab hbc hac.symm

private theorem facialDisk_edgeSet (hj : 4 ≤ j) (c : Cell j) :
    (facialDisk c).edgeSet = {(edgeEquiv hj (horizontalSegment c)).val,
      (edgeEquiv hj (diagonalSegment c)).val, (edgeEquiv hj (verticalSegment c)).val} := by
  obtain ⟨hab, hbc, hac⟩ := corner_edges hj c
  rw [horizontal_ends, diagonal_ends, vertical_ends]
  exact induced_triangle_edgeSet hab hbc hac.symm

private theorem segment_in_facialDisk (hj : 4 ≤ j) (c : Cell j) (e : Segment j) :
    (edgeEquiv hj e).val ∈ (facialDisk c).edgeSet ↔
      e = horizontalSegment c ∨ e = diagonalSegment c ∨ e = verticalSegment c := by
  rw [facialDisk_edgeSet hj]
  simp only [mem_insert_iff, mem_singleton_iff, Subtype.val_inj, Equiv.apply_eq_iff_eq]

theorem facialDisk_injective (hj : 4 ≤ j) : Function.Injective (facialDisk (j := j)) := by
  intro c d heq
  have hδ : (edgeEquiv hj (diagonalSegment c)).val ∈ (facialDisk d).edgeSet := by
    rw [← heq, segment_in_facialDisk hj]
    exact Or.inr (Or.inl rfl)
  rw [segment_in_facialDisk hj] at hδ
  have hbase : c.1 = d.1 := by
    rcases hδ with h | h | h
    · exact ((by decide : (2 : Fin 3) ≠ 0) (congrArg Prod.fst h)).elim
    · exact congrArg Prod.snd h
    · exact ((by decide : (2 : Fin 3) ≠ 1) (congrArg Prod.fst h)).elim
  have hH : (edgeEquiv hj (horizontalSegment c)).val ∈ (facialDisk d).edgeSet := by
    rw [← heq, segment_in_facialDisk hj]
    exact Or.inl rfl
  rw [segment_in_facialDisk hj] at hH
  have hrow : topRow c % (2*j) = topRow d % (2*j) := by
    rcases hH with h | h | h
    · exact congrArg (fun x : Segment j => x.2.2.val) h
    · exact ((by decide : (0 : Fin 3) ≠ 2) (congrArg Prod.fst h)).elim
    · exact ((by decide : (0 : Fin 3) ≠ 1) (congrArg Prod.fst h)).elim
  obtain ⟨p,b⟩ := c
  obtain ⟨q,d⟩ := d
  change p = q at hbase
  subst q
  have hr := p.2.isLt
  cases b <;> cases d <;> simp [topRow, bitNat, Nat.mod_eq_of_lt hr] at hrow ⊢
  all_goals
    by_cases ht : p.2.val + 1 = 2 * j
    · rw [ht, Nat.mod_self] at hrow
      omega
    · rw [Nat.mod_eq_of_lt (by omega)] at hrow
      omega

/-- Every abstract triangle is a face of the drawing, including at the
reflected seam. The proof counts edge-disk incidences and uses the distinct
diagonal and horizontal edges to identify each cell. -/
theorem triangular_disks_are_facial (hj : 4 ≤ j) :
    TriangularDisks (kleinMesh j) = range (facialDisk (j := j)) := by
  have hsub : range (facialDisk (j := j)) ⊆ TriangularDisks (kleinMesh j) := by
    rintro _ ⟨c, rfl⟩
    exact facialDisk_mem hj c
  symm
  apply eq_of_subset_of_ncard_le hsub
  have hc := triangularDisks_card (triangular_disks hj)
  have he : edgeCount (kleinMesh j) = 3 * order (Vertex j) := by
    have he := Nat.card_congr (edgeEquiv hj)
    rw [Nat.card_prod, Nat.card_fin] at he
    exact he.symm
  have hf : (range (facialDisk (j := j))).ncard = 2 * order (Vertex j) := by
    rw [ncard_range_of_injective (facialDisk_injective hj), Nat.card_prod,
      Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool, Nat.mul_comm]
  rw [he] at hc
  omega

theorem facialDisk_frontier (hj : 4 ≤ j) (c : Cell j) :
    frontier (face c) = ⋃ e : (kleinMesh j).edgeSet, ⋃ (_ : e.val ∈ (facialDisk c).edgeSet),
      closure ((drawing hj).edge e).val := by
  rw [frontier_face_edges hj]
  ext x
  simp only [mem_union, mem_iUnion, facialDisk_edgeSet hj, mem_insert_iff, mem_singleton_iff,
    Subtype.val_inj]
  constructor
  · rintro ((h | h) | h)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inr rfl), h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
  · rintro ⟨e, (rfl | rfl | rfl), h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)

/-- Theorem 3.2 for a concrete mesh size, given the locally planar
extension result and the realisation of those extensions. -/
theorem klein_exclusion_of_mesh (hj : 4 ≤ j)
    (hExtension : ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      WeaklyFourConnected G → IsMinor (kleinMesh j) G → ¬ HasK7Minor G →
      HasLocallyPlanarExtension (TriangularDisks (kleinMesh j)) G)
    (hEmbed : ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      HasLocallyPlanarExtension (TriangularDisks (kleinMesh j)) G → HasSurfaceEmbedding .klein G) :
    KleinTriangulationExclusion := by
  let e : Fin (Fintype.card (Vertex j)) ≃ Vertex j := (Fintype.equivFin (Vertex j)).symm
  let r : (kleinMesh j).comap e ≃g kleinMesh j := ⟨e, Iff.rfl⟩
  refine ⟨_, _, (drawing hj).relabel r, (triangulates hj).relabel r,
    connected_order_of_iso r (kleinMesh_fourConnected hj), ?_⟩
  intro V _ G hc hminor
  classical
  by_cases hfree : HasK7Minor G
  · exact Or.inr hfree
  · have hMesh : IsMinor (kleinMesh j) ((kleinMesh j).comap e) :=
      ⟨MinorModel.ofHom r.symm.toHom r.symm.injective⟩
    exact Or.inl (hEmbed (hExtension hc (hMesh.trans hminor) hfree))

end

end Paper2.Surfaces.KleinSquareMesh
