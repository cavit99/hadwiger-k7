module

public import Paper2.HighTangle.MixedSupportDeletion
import GraphMinor.HP25.Rib
import GraphMinor.HP25.SplitTools

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private def deleteEdgesDrawing (d : PlaneEmbedding G univ) (D : Set (Sym2 V)) :
    PlaneEmbedding (G.deleteEdges D) univ := d.mono (fun _ _ _ _ e => G.deleteEdges_le D e) Subset.rfl

/-- Delete a family of redundant parallel representatives before
contracting the disjoint supports. Each deleted edge has a facial
triangle whose other two edges survive, and no support label is gained
by absorbing that triangular face. -/
theorem delete_facial_edge_family_preserves_supports {I : Type} (d : PlaneEmbedding G univ)
    (label : V → Option I) (D : Finset (Sym2 V))
    (hD : ∀ e ∈ D, ∃ a b c : V, e = s(a, b) ∧ IsTriangleOn G univ a b c ∧
      s(a, c) ∉ D ∧ s(b, c) ∉ D ∧
      (∀ i, label c = some i → label a = some i ∨ label b = some i) ∧
      ∃ T ∈ d.faces, frontier T = d.cycleImage [a, b, c]) :
    ∃ d' : PlaneEmbedding (G.deleteEdges (D : Set (Sym2 V))) univ, (∀ v, d'.pt v = d.pt v) ∧
      ∀ q ∈ d'.faces, ∃ r ∈ d.faces, ∀ i, (∃ w, label w = some i ∧ d'.pt w ∈ frontier q) ↔
        (∃ w, label w = some i ∧ d.pt w ∈ frontier r) := by
  classical
  have subsetOrig (S : Finset (Sym2 V)) : (deleteEdgesDrawing d S).U ⊆ d.U := by
    rintro z (h | h)
    · exact Or.inl h
    · obtain ⟨a, _, ha⟩ := mem_iUnion₂.1 h
      obtain ⟨b, _, hb⟩ := mem_iUnion₂.1 ha
      obtain ⟨e, he⟩ := mem_iUnion.1 hb
      exact d.line_subset_U (mem_univ a) (mem_univ b) (G.deleteEdges_le _ e) he
  have all : ∀ S : Finset (Sym2 V), S ⊆ D → ∀ q ∈ (deleteEdgesDrawing d S).faces,
      ∃ r ∈ d.faces, ∀ i, (∃ w, label w = some i ∧ d.pt w ∈ frontier q) ↔
        (∃ w, label w = some i ∧ d.pt w ∈ frontier r) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ q hq
      have hU : (deleteEdgesDrawing d (∅ : Finset (Sym2 V))).U = d.U := by
        ext z
        simp [PlaneEmbedding.U, deleteEdgesDrawing, PlaneEmbedding.mono]
      have hfaces : (deleteEdgesDrawing d (∅ : Finset (Sym2 V))).faces = d.faces := by
        unfold PlaneEmbedding.faces
        rw [hU]
      exact ⟨q, hfaces ▸ hq, fun _ => Iff.rfl⟩
    | @insert e S heS ih =>
      intro hSD q hq
      have heD : e ∈ D := hSD (Finset.mem_insert_self e S)
      have hSD' : S ⊆ D := fun t ht => hSD (Finset.mem_insert_of_mem ht)
      obtain ⟨a, b, c, rfl, hT, hAcD, hBcD, hLabel, T, hTf, hfront⟩ := hD e heD
      let H := G.deleteEdges (S : Set (Sym2 V))
      let b₀ := deleteEdgesDrawing d S
      have hAb : H.Adj a b := SimpleGraph.deleteEdges_adj.2 ⟨hT.2.2.2.1, heS⟩
      have hAc : H.Adj a c := SimpleGraph.deleteEdges_adj.2 ⟨hT.2.2.2.2.2, fun h => hAcD (hSD' h)⟩
      have hBc : H.Adj b c := SimpleGraph.deleteEdges_adj.2 ⟨hT.2.2.2.2.1, fun h => hBcD (hSD' h)⟩
      have hC : IsCycleList H [a, b, c] := (show IsTriangleOn H univ a b c from
        ⟨mem_univ _, mem_univ _, mem_univ _, hAb, hBc, hAc⟩).isCycleList
      have hfront₀ : frontier T = b₀.cycleImage [a, b, c] := hfront
      have hTf₀ : T ∈ b₀.faces := by
        obtain ⟨hopen, hconn, haway⟩ := d.isOpen_of_mem_faces hTf
        refine b₀.mem_faces_of_frontier hopen hconn (haway.trans (compl_subset_compl.2 (subsetOrig S))) ?_
        rw [hfront₀]
        exact b₀.cycleImage_subset_U hC (fun _ _ => mem_univ _)
      have htL : b₀.line a b ⊆ frontier T := by
        rw [hfront₀, b₀.cycleImage_three]
        exact subset_union_left.trans subset_union_left
      have tags (i : I) (v : V) (hv : label v = some i) (ht : b₀.pt v ∈ frontier T) :
          label a = some i ∨ label b = some i := by
        rw [hfront₀, b₀.cycleImage_three] at ht
        have hmem : v = a ∨ v = b ∨ v = c := by
          rcases ht with (h | h) | h
          · exact (b₀.avoid a (mem_univ _) b (mem_univ _) hAb v (mem_univ _) h).imp id Or.inl
          · exact Or.inr (b₀.avoid b (mem_univ _) c (mem_univ _) hBc v (mem_univ _) h)
          · exact (b₀.avoid c (mem_univ _) a (mem_univ _) hAc.symm v (mem_univ _) h).elim
              (fun h => Or.inr (Or.inr h)) Or.inl
        rcases hmem with rfl | rfl | rfl
        · exact Or.inl hv
        · exact Or.inr hv
        · exact hLabel i hv
      let next := deleteEdgesDrawing d ((insert s(a, b) S : Finset (Sym2 V)) : Set (Sym2 V))
      have hu : next.U = (b₀.deleteEdge a b).U := by
        ext z
        simp [next, b₀, PlaneEmbedding.U, deleteEdgesDrawing, PlaneEmbedding.deleteEdge, PlaneEmbedding.mono,
          SimpleGraph.deleteEdges_adj, and_left_comm, and_comm]
      have hfaces : next.faces = (b₀.deleteEdge a b).faces := by
        unfold PlaneEmbedding.faces
        rw [hu]
      have hq' : q ∈ next.faces := hq
      obtain ⟨r, hr, hqr⟩ := delete_facial_edge_preserves_support_incidences b₀ hAb label hTf₀ htL tags
        (hfaces ▸ hq')
      obtain ⟨f, hf, hrf⟩ := ih hSD' r hr
      exact ⟨f, hf, fun i => (hqr i).trans (hrf i)⟩
  exact ⟨deleteEdgesDrawing d D, fun _ => rfl, all D Subset.rfl⟩

end Paper2.HighTangle
