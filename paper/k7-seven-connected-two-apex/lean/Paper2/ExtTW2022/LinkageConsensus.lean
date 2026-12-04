module

public import GraphMinor.GM21.Defs
import GraphMinor.GM21.Final
import GraphMinor.GM21.LinkageLemmas

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM10 GraphMinor.GM21 Hypergraph Set

private theorem incidentEdges_finite {α β : Type*} (H : Hypergraph α β) (x : α) :
    (incidentEdges H x).Finite := H.edgeSet_finite.subset inter_subset_left

private theorem even_incident_of_not_terminal {α β : Type*} {G L : Hypergraph α β}
    (hL : IsLinkage G L) {x : α} (hx : x ∉ terminals L) : (incidentEdges L x).ncard % 2 = 0 := by
  by_cases h : x ∈ L.vertexSet
  · rw [(hL.notMem_terminals_iff h).mp hx]
  · rw [show incidentEdges L x = ∅ from eq_empty_iff_forall_notMem.mpr fun _ he =>
      h (L.vertex_mem_of_inc he.2)]
    simp

/-- In a graph covered by a spanning linkage and a family of disjoint paths,
a linkage of minimum disagreement with the path family is vital. The
symmetric difference of two linkages of the same pattern has even incidence
at every vertex. If it has an edge, the path family would give it a leaf. -/
theorem isVitalPLinkage_of_minimum_disagreement {α β : Type*} {G L B : Hypergraph α β}
    {p : ℕ} (hL : IsPLinkage G L p) (hB : IsLinkage G B)
    (hSpan : L.vertexSet = G.vertexSet) (hCover : G.edgeSet = L.edgeSet ∪ B.edgeSet)
    (hMin : ∀ Q, IsLinkage G Q → linkagePattern Q = linkagePattern L →
      (L.edgeSet \ B.edgeSet).ncard ≤ (Q.edgeSet \ B.edgeSet).ncard) :
    IsVitalPLinkage G L p := by
  classical
  refine ⟨⟨hL.1, hSpan, ?_⟩, hL⟩
  intro Q hQ hPattern
  have hOutside : Q.edgeSet \ B.edgeSet = L.edgeSet \ B.edgeSet := by
    apply eq_of_subset_of_ncard_le ?_ (hMin Q hQ hPattern) L.edgeSet_finite.sdiff
    rintro e ⟨he, hn⟩
    exact ⟨(hCover ▸ hQ.1.edgeSet_subset he : e ∈ L.edgeSet ∪ B.edgeSet).resolve_right hn, hn⟩
  let D₀ := (L.edgeSet \ Q.edgeSet) ∪ (Q.edgeSet \ L.edgeSet)
  have hDB : D₀ ⊆ B.edgeSet := by
    intro e he
    by_contra hn
    rcases he with ⟨hl, hq⟩ | ⟨hq, hl⟩
    · exact hq (show e ∈ Q.edgeSet \ B.edgeSet from hOutside.symm ▸ ⟨hl, hn⟩).1
    · exact hl (show e ∈ L.edgeSet \ B.edgeSet from hOutside ▸ ⟨hq, hn⟩).1
  let D := B.deleteEdges D₀ᶜ
  have hD : D ≤ B := ⟨Subset.rfl, sdiff_subset, fun e he => by
    ext x
    exact ⟨fun h => ⟨h, he.2⟩, And.left⟩⟩
  have hEdges : D.edgeSet = D₀ := by
    ext e
    change (e ∈ B.edgeSet ∧ e ∉ D₀ᶜ) ↔ e ∈ D₀
    simp only [mem_compl_iff, not_not]
    exact ⟨And.right, fun h => ⟨hDB h, h⟩⟩
  have hI (x : α) : incidentEdges D x =
      (incidentEdges L x \ incidentEdges Q x) ∪ (incidentEdges Q x \ incidentEdges L x) := by
    rw [incidentEdges_eq_inter_edgeSet_of_le (hD.trans hB.1),
      incidentEdges_eq_inter_edgeSet_of_le hL.1.1, incidentEdges_eq_inter_edgeSet_of_le hQ.1, hEdges]
    ext e
    simp only [D₀, mem_inter_iff, mem_union, mem_sdiff]
    tauto
  have hTerm := terminals_eq_of_linkagePattern_eq hQ hL.1 hPattern
  have hParity (x : α) : (incidentEdges L x).ncard % 2 = (incidentEdges Q x).ncard % 2 := by
    by_cases hx : x ∈ terminals L
    · exact congrArg (· % 2) (ncard_incidentEdges_eq_of_linkagePattern_eq hQ hL.1 hPattern
        (hTerm.symm ▸ hx)).symm
    · rw [even_incident_of_not_terminal hL.1 hx, even_incident_of_not_terminal hQ (hTerm.symm ▸ hx)]
  have hEmpty : D₀ = ∅ := by
    by_contra hn
    have hNonempty : D.edgeSet.Nonempty := hEdges.symm ▸ Set.nonempty_iff_ne_empty.mpr hn
    obtain ⟨x, _, hOne⟩ := hB.exists_deg_one_of_le hD hNonempty
    let A := incidentEdges L x
    let C := incidentEdges Q x
    have hA := incidentEdges_finite L x
    have hC := incidentEdges_finite Q x
    have hDis : Disjoint (A \ C) (C \ A) :=
      Set.disjoint_left.mpr fun _ ha hc => ha.2 hc.1
    rw [hI, ncard_union_eq hDis hA.sdiff hC.sdiff] at hOne
    have h₁ := ncard_inter_add_ncard_sdiff_eq_ncard A C hA
    have h₂ := ncard_inter_add_ncard_sdiff_eq_ncard C A hC
    rw [inter_comm C A] at h₂
    have hp : A.ncard % 2 = C.ncard % 2 := hParity x
    omega
  have hEq : L.edgeSet = Q.edgeSet := by
    apply Subset.antisymm
    · intro e he
      by_contra hn
      exact (show e ∈ (∅ : Set β) from hEmpty ▸ (show e ∈ D₀ from Or.inl ⟨he, hn⟩)).elim
    · intro e he
      by_contra hn
      exact (show e ∈ (∅ : Set β) from hEmpty ▸ (show e ∈ D₀ from Or.inr ⟨he, hn⟩)).elim
  have hV : L.vertexSet ⊆ Q.vertexSet := by
    intro x hx
    by_cases ht : x ∈ terminals L
    · exact (hTerm.symm ▸ ht : x ∈ terminals Q).1
    · have hTwo := (hL.1.notMem_terminals_iff hx).mp ht
      have hI := (incidentEdges_eq_inter_edgeSet_of_le hL.1.1 x).trans
        (hEq.symm ▸ (incidentEdges_eq_inter_edgeSet_of_le hQ.1 x).symm)
      have hNonempty : (incidentEdges Q x).Nonempty := by
        apply nonempty_of_ncard_ne_zero
        rw [← hI, hTwo]
        decide
      obtain ⟨e, he⟩ := hNonempty
      exact Q.vertex_mem_of_inc he.2
  have hV' : Q.vertexSet ⊆ L.vertexSet := hSpan.symm ▸ hQ.1.vertexSet_subset
  apply le_antisymm
  · exact (show IsSubhypergraph Q L from
      ⟨hV', hEq.symm.le, fun e he => (hL.1.1.ends_eq e (hEq.symm ▸ he)).symm.trans (hQ.1.ends_eq e he)⟩)
  · exact (show IsSubhypergraph L Q from
      ⟨hV, hEq.le, fun e he => (hQ.1.ends_eq e (hEq ▸ he)).symm.trans (hL.1.1.ends_eq e he)⟩)

/-- The Unique Linkage Theorem bounds the treewidth of the spanning case of
TW Proposition 36 when the comparison graph is a union of disjoint paths.
The parameter counts linkage terminals. -/
theorem treeWidthPlusOne_le_of_spanning_minimum_disagreement (p : ℕ) :
    ∃ w : ℕ, ∀ {α β : Type} {G L B : Hypergraph α β}, G.IsGraph →
      IsPLinkage G L p → IsLinkage G B → L.vertexSet = G.vertexSet →
      G.edgeSet = L.edgeSet ∪ B.edgeSet →
      (∀ Q, IsLinkage G Q → linkagePattern Q = linkagePattern L →
        (L.edgeSet \ B.edgeSet).ncard ≤ (Q.edgeSet \ B.edgeSet).ncard) →
      treeWidthPlusOne G ≤ w + 1 := by
  obtain ⟨w, hw⟩ := Final.hypergraph_treeWidthPlusOne_le_of_hasVitalPLinkage.{0, 0} p
  exact ⟨w, fun hG hL hB hSpan hCover hMin =>
    hw _ hG ⟨_, isVitalPLinkage_of_minimum_disagreement hL hB hSpan hCover hMin⟩⟩

end Paper2.ExtTW2022
