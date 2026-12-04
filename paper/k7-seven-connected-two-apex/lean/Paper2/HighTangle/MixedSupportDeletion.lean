module

public import GraphMinor.Crossing.PlanarEulerFaces
import GraphMinor.Surface.SurfaceGraph
import Paper2.HighTangle.PlaneStar

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- The only face changed by an edge deletion has precisely the vertex
incidences of the two faces at that edge. -/
theorem delete_edge_face_vertex_incidences (d : PlaneEmbedding G univ) {u v : V} (e : G.Adj u v) :
    let b := d.deleteEdge u v
    ∃ (p q r : Set ℂ), p ∈ d.faces ∧ q ∈ d.faces ∧ r ∈ b.faces ∧
      d.line u v ⊆ frontier p ∧ d.line u v ⊆ frontier q ∧
      b.faces = insert r (d.faces \ {p, q}) ∧
      (∀ t ∈ d.faces, d.line u v ⊆ frontier t → t = p ∨ t = q) ∧
      (∀ w, d.pt w ∈ frontier r ↔ d.pt w ∈ frontier p ∨ d.pt w ∈ frontier q) := by
  let b := d.deleteEdge u v
  obtain ⟨p, hp, q, hq, r, hr, hpL, hqL, _, hfaces, hnew⟩ :=
    d.faces_deleteEdge (mem_univ u) (mem_univ v) e
  have hrest : b.U = d.rest u v := by
    ext x
    simp [b, PlaneEmbedding.U, PlaneEmbedding.rest, PlaneEmbedding.deleteEdge, PlaneEmbedding.mono,
      SimpleGraph.deleteEdges_adj]
  have hU : d.U = b.U ∪ d.line u v := by
    rw [hrest]
    exact d.U_eq_rest (mem_univ u) (mem_univ v) e
  have hsub : b.U ⊆ d.U := hU.symm ▸ subset_union_left
  obtain ⟨z, hzL, hzu, hzv⟩ := exists_inner_point (d.isLine u (mem_univ _) v (mem_univ _) e)
  have hzU : z ∈ d.U := d.line_subset_U (mem_univ _) (mem_univ _) e hzL
  have hzb : z ∉ b.U := by
    intro hz
    rcases d.line_inter_rest (mem_univ u) (mem_univ v) e ⟨hzL, hrest ▸ hz⟩ with h | h
    · exact hzu h
    · exact hzv h
  have hzr : z ∈ r := by
    obtain ⟨ht, hzt⟩ := b.mem_faces_of_notMem hzb
    let t := connectedComponentIn (univ \ b.U) z
    rcases (show t ∈ insert r (d.faces \ {p, q}) from hfaces ▸ ht) with he | he
    · exact he ▸ hzt
    · exact ((d.isOpen_of_mem_faces he.1).2.2 hzt hzU).elim
  have carry (t : Set ℂ) (ht : t ∈ d.faces) (hit : z ∈ closure t) : t ⊆ r := by
    obtain ⟨w, hwr, hwt⟩ := mem_closure_iff.1 hit r (b.isOpen_of_mem_faces hr).1 hzr
    obtain ⟨_, hconn, htU⟩ := d.isOpen_of_mem_faces ht
    exact b.subset_face hr hconn.isPreconnected (htU.trans (compl_subset_compl.2 hsub)) hwt hwr
  have hpR := carry p hp (frontier_subset_closure (hpL hzL))
  have hqR := carry q hq (frontier_subset_closure (hqL hzL))
  have atEdge (t : Set ℂ) (ht : t ∈ d.faces) (htL : d.line u v ⊆ frontier t) : t = p ∨ t = q := by
    by_contra h
    have htOld : t ∈ d.faces \ {p, q} := ⟨ht, h⟩
    have htb : t ∈ b.faces := hfaces.symm ▸ Or.inr htOld
    obtain ⟨w, hw⟩ := (d.isOpen_of_mem_faces ht).2.1.nonempty
    have he := b.eq_of_mem_faces hr htb (carry t ht (frontier_subset_closure (htL hzL)) hw) hw
    exact hnew (he.symm ▸ htOld)
  have hcover : r ⊆ p ∪ q ∪ d.line u v := by
    intro w hw
    by_cases h : w ∈ d.U
    · exact Or.inr ((hU ▸ h).resolve_left ((b.isOpen_of_mem_faces hr).2.2 hw))
    · obtain ⟨ht, hwt⟩ := d.mem_faces_of_notMem h
      let t := connectedComponentIn (univ \ d.U) w
      by_cases he : t = p ∨ t = q
      · rcases he with h | h
        · exact Or.inl (Or.inl (h ▸ hwt))
        · exact Or.inl (Or.inr (h ▸ hwt))
      · have htOld : t ∈ d.faces \ {p, q} := ⟨ht, he⟩
        have htb : t ∈ b.faces := hfaces.symm ▸ Or.inr htOld
        exact (hnew ((b.eq_of_mem_faces hr htb hw hwt).symm ▸ htOld)).elim
  have hclosure : closure r ⊆ closure p ∪ closure q ∪ d.line u v := by
    have hLine : IsLineWithEnds (d.line u v) (d.pt u) (d.pt v) := d.isLine u (mem_univ _) v (mem_univ _) e
    refine closure_minimal (hcover.trans ?_) ?_
    · exact union_subset_union_left _ (union_subset_union subset_closure subset_closure)
    · exact (isClosed_closure.union isClosed_closure).union hLine.isCompact.isClosed
  refine ⟨p, q, r, hp, hq, hr, hpL, hqL, hfaces, atEdge, fun w => ⟨?_, ?_⟩⟩
  · intro hw
    have off (t : Set ℂ) (ht : t ∈ d.faces) : d.pt w ∉ interior t :=
      fun hi => (d.isOpen_of_mem_faces ht).2.2 (interior_subset hi) (d.pt_mem_U (mem_univ w))
    rcases hclosure (frontier_subset_closure hw) with (h | h) | h
    · exact Or.inl ⟨h, off p hp⟩
    · exact Or.inr ⟨h, off q hq⟩
    · exact Or.inl (hpL h)
  · intro hw
    have hc : d.pt w ∈ closure r := hw.elim (fun h => closure_mono hpR (frontier_subset_closure h))
      (fun h => closure_mono hqR (frontier_subset_closure h))
    exact ⟨hc, fun hi => (b.isOpen_of_mem_faces hr).2.2 (interior_subset hi) (b.pt_mem_U (mem_univ w))⟩

/-- Deleting an edge of a facial triangle preserves the marked supports
seen together on a face, if each label on the triangle is already seen
at an end of the deleted edge. -/
theorem delete_facial_edge_preserves_support_incidences {I : Type} (d : PlaneEmbedding G univ)
    {u v : V} (e : G.Adj u v) (label : V → Option I) {T : Set ℂ} (hT : T ∈ d.faces)
    (hline : d.line u v ⊆ frontier T)
    (hsupp : ∀ i w, label w = some i → d.pt w ∈ frontier T → label u = some i ∨ label v = some i)
    {q : Set ℂ} (hq : q ∈ (d.deleteEdge u v).faces) :
    ∃ r ∈ d.faces, ∀ i, (∃ w, label w = some i ∧ d.pt w ∈ frontier q) ↔
      (∃ w, label w = some i ∧ d.pt w ∈ frontier r) := by
  obtain ⟨p, r, f, hp, hr, _, hpL, hrL, hfaces, hat, hVertices⟩ :=
    delete_edge_face_vertex_incidences d e
  have hEnds : IsLineWithEnds (d.line u v) (d.pt u) (d.pt v) := d.isLine u (mem_univ _) v (mem_univ _) e
  rcases (show q ∈ insert f (d.faces \ {p, r}) from hfaces ▸ hq) with hqf | hOld
  · subst q
    have lift {a b : Set ℂ} (hb : b ∈ d.faces) (ha : a = T)
        (hbL : d.line u v ⊆ frontier b)
        (hFront : ∀ w, d.pt w ∈ frontier f ↔ d.pt w ∈ frontier a ∨ d.pt w ∈ frontier b) :
        ∃ r ∈ d.faces, ∀ i, (∃ w, label w = some i ∧ d.pt w ∈ frontier f) ↔
          (∃ w, label w = some i ∧ d.pt w ∈ frontier r) := by
      refine ⟨b, hb, fun i => ⟨?_, ?_⟩⟩
      · rintro ⟨w, hw, hwf⟩
        rcases (hFront w).1 hwf with h | h
        · rcases hsupp i w hw (ha ▸ h) with h | h
          · exact ⟨u, h, hbL hEnds.left_mem⟩
          · exact ⟨v, h, hbL hEnds.right_mem⟩
        · exact ⟨w, hw, h⟩
      · rintro ⟨w, hw, hwb⟩
        exact ⟨w, hw, (hFront w).2 (Or.inr hwb)⟩
    rcases hat T hT hline with he | he
    · exact lift hr he.symm hrL hVertices
    · exact lift hp he.symm hpL (fun w => (hVertices w).trans or_comm)
  · exact ⟨q, hOld.1, fun _ => Iff.rfl⟩

end Paper2.HighTangle
