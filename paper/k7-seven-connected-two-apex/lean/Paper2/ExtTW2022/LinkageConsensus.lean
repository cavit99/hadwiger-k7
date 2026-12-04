module

public import GraphMinor.GM21.Defs
public import GraphMinor.GM21.Section11Contract
import Paper2.ExtTW2022.ContractionWidth
import GraphMinor.GM21.Final
import GraphMinor.GM21.LinkageLemmas
import GraphMinor.GM21.Section11Lift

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

/-- Contract a comparison edge at a vertex outside the linkage. The
linkage keeps its terminal pattern and a competitor in the contracted
graph lifts with precisely the same edges outside the comparison graph. -/
theorem contract_preserves_minimum_disagreement {α β : Type*} {G L B : Hypergraph α β}
    (hG : G.IsGraph) {p : ℕ} (hL : IsPLinkage G L p) (hB : IsLinkage G B)
    (hCover : G = L ∪ B) {x y : α} {e : β} (hx : B.Inc e x) (hy : B.Inc e y) (hne : x ≠ y)
    (hyL : y ∉ L.vertexSet)
    (hMin : ∀ Q, IsLinkage G Q → linkagePattern Q = linkagePattern L →
      (L.edgeSet \ B.edgeSet).ncard ≤ (Q.edgeSet \ B.edgeSet).ncard) :
    IsPLinkage (contract x y e G) L p ∧
    IsLinkage (contract x y e G) (contract x y e B) ∧
    contract x y e G = L ∪ contract x y e B ∧
    ∀ Q, IsLinkage (contract x y e G) Q → linkagePattern Q = linkagePattern L →
      (L.edgeSet \ (contract x y e B).edgeSet).ncard ≤
        (Q.edgeSet \ (contract x y e B).edgeSet).ncard := by
  classical
  have heB := B.edge_mem_of_inc hx
  have hxG := GM10.inc_of_le hB.1 hx
  have hyG := GM10.inc_of_le hB.1 hy
  have heL : e ∉ L.edgeSet := fun h => hyL (L.vertex_mem_of_inc ((GM10.inc_iff_of_le hL.1.1 h).mpr hyG))
  have hL' : contract x y e L = L := contract_eq_self hyL heL
  have hInG (z : α) (hz : G.Inc e z) : z = x ∨ z = y := by
    have hEnds : G.ends e = {x, y} := (hB.1.ends_eq e heB).trans
      (ends_eq_pair_of_ncard (hB.ends_ncard_eq_two heB) hx hy hne)
    have hz' : z ∈ G.ends e := hz
    rw [hEnds] at hz'
    exact hz'
  refine ⟨⟨?_, hL.2⟩, isLinkage_contract hB heB hx hy hne hB.1, ?_, ?_⟩
  · exact hL.1.mono_ambient (hL' ▸ contract_le (x := x) (y := y) (e := e) hL.1.1)
  · rw [hCover, contract_union, hL']
  · intro Q hQ hPattern
    have hMap : image (mergeVertex x y) '' linkagePattern L = linkagePattern L := by
      apply image_eq_self_of_forall
      intro A hA
      apply image_mergeVertex_of_notMem
      intro hyA
      have ht : y ∈ terminals L := by
        rw [hL.1.terminals_eq_sUnion_linkagePattern]
        exact ⟨A, hA, hyA⟩
      exact hyL ht.1
    obtain ⟨K, hK, hKp, hKq⟩ := exists_lift hG hxG hyG hne hInG hL.1
      (fun _ h => (hyL h.1).elim) hQ (hPattern.trans hMap.symm)
    have hDiff (J : Hypergraph α β) : (contract x y e J).edgeSet \ (contract x y e B).edgeSet =
        J.edgeSet \ B.edgeSet := by
      ext f
      change f ∈ (J.edgeSet \ {e}) \ (B.edgeSet \ {e}) ↔ f ∈ J.edgeSet \ B.edgeSet
      by_cases hf : f = e
      · subst f
        simp [heB]
      · simp [hf]
    rw [← hL', ← hKq, hDiff, hDiff]
    exact hMin K hK hKp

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

/-- The comparison paths in the disagreement bound may have vertices
outside the linkage, provided each of their components meets the linkage.
Contracting edges at those vertices preserves disagreement and allows
the treewidth bound to lift with bags of size at most three. -/
theorem treeWidthPlusOne_le_of_minimum_disagreement_on_path_family (p : ℕ) :
    ∃ w : ℕ, ∀ {α β : Type} {G L B : Hypergraph α β}, G.IsGraph →
      IsPLinkage G L p → IsLinkage G B → G = L ∪ B →
      (∀ y ∈ G.vertexSet \ L.vertexSet, ∃ z ∈ L.vertexSet, B.skeleton.Reachable y z) →
      (∀ Q, IsLinkage G Q → linkagePattern Q = linkagePattern L →
        (L.edgeSet \ B.edgeSet).ncard ≤ (Q.edgeSet \ B.edgeSet).ncard) →
      treeWidthPlusOne G ≤ w + 1 := by
  classical
  obtain ⟨w, hw⟩ := treeWidthPlusOne_le_of_spanning_minimum_disagreement p
  refine ⟨max w 2, ?_⟩
  intro α β G
  suffices key : ∀ n {G L B : Hypergraph α β}, G.vertexSet.ncard = n → G.IsGraph →
      IsPLinkage G L p → IsLinkage G B → G = L ∪ B →
      (∀ y ∈ G.vertexSet \ L.vertexSet, ∃ z ∈ L.vertexSet, B.skeleton.Reachable y z) →
      (∀ Q, IsLinkage G Q → linkagePattern Q = linkagePattern L →
        (L.edgeSet \ B.edgeSet).ncard ≤ (Q.edgeSet \ B.edgeSet).ncard) →
      treeWidthPlusOne G ≤ max w 2 + 1 by
    intro L B hG hL hB hCover hReach hMin
    exact key G.vertexSet.ncard rfl hG hL hB hCover hReach hMin
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
      intro G L B hSize hG hL hB hCover hReach hMin
      by_cases hSpan : G.vertexSet ⊆ L.vertexSet
      · exact (hw hG hL hB (hL.1.1.vertexSet_subset.antisymm hSpan)
          (congrArg edgeSet hCover) hMin).trans (Nat.add_le_add_right (le_max_left _ _) _)
      · obtain ⟨y, hy, hyL⟩ := not_subset.mp hSpan
        obtain ⟨z, hz, hPath⟩ := hReach y ⟨hy, hyL⟩
        have hAdj : ∃ x, B.skeleton.Adj y x := by
          obtain ⟨a⟩ := hPath
          cases a with
          | nil => exact (hyL hz).elim
          | cons h _ => exact ⟨_, h⟩
        obtain ⟨x, hyx, e, heY, heX⟩ := hAdj
        obtain ⟨hL', hB', hCover', hMin'⟩ :=
          contract_preserves_minimum_disagreement hG hL hB hCover heX heY hyx.symm hyL hMin
        let G' := contract x y e G
        let B' := contract x y e B
        have hX : x ∈ G.vertexSet := hB.1.vertexSet_subset (B.vertex_mem_of_inc heX)
        have hNV : G'.vertexSet = G.vertexSet \ {y} := by
          ext v
          exact ⟨fun h => h.elim id (fun ⟨hv, _⟩ => hv.symm ▸ ⟨hX, hyx.symm⟩), Or.inl⟩
        have hStrict : G'.vertexSet ⊂ G.vertexSet := by
          rw [hNV]
          exact (ssubset_iff_of_subset sdiff_subset).mpr ⟨y, hy, fun h => h.2 rfl⟩
        have hSmall : G'.vertexSet.ncard < n :=
          hSize ▸ ncard_lt_ncard hStrict G.vertexSet_finite
        have hReach' (v : α) (hv : v ∈ G'.vertexSet \ L.vertexSet) :
            ∃ z ∈ L.vertexSet, B'.skeleton.Reachable v z := by
          have hv' : v ∈ G.vertexSet \ {y} := hNV ▸ hv.1
          obtain ⟨z, hz, hc⟩ := hReach v ⟨hv'.1, hv.2⟩
          have hEnds : B.ends e = {x, y} := ends_eq_pair_of_ncard
            (hB.ends_ncard_eq_two (B.edge_mem_of_inc heX)) heX heY hyx.symm
          have hC := reachable_contract_of_reachable (e := e) (x := x) (y := y)
            (fun u hu => show u ∈ ({x, y} : Set α) from hEnds ▸ (show u ∈ B.ends e from hu)) hc
          have hzy : z ≠ y := fun he => hyL (he ▸ hz)
          exact ⟨z, hz, by rwa [mergeVertex_of_ne hv'.2, mergeVertex_of_ne hzy] at hC⟩
        have hw' := ih _ hSmall rfl (isGraph_contract (x := x) (y := y) (e := e) hG)
          hL' hB' hCover' hReach' hMin'
        have hInc : incidentEdges G y = incidentEdges B y := by
          rw [incidentEdges_eq_inter_edgeSet_of_le hB.1, eq_comm, inter_eq_left]
          intro f hf
          have hf' : f ∈ (L ∪ B).edgeSet := hCover ▸ hf.1
          change f ∈ L.edgeSet ∪ B.edgeSet at hf'
          exact hf'.resolve_left fun he => hyL
            (L.vertex_mem_of_inc ((GM10.inc_iff_of_le hL.1.1 he).mpr hf.2))
        have hWidth := treeWidthPlusOne_le_max_contract_at_degree_two hG
          (GM10.inc_of_le hB.1 heX) (GM10.inc_of_le hB.1 heY) hyx.symm
          (hInc.symm ▸ hB.ncard_incidentEdges_le_two y)
        exact hWidth.trans (max_le hw' (by have := le_max_right w 2; omega))

end Paper2.ExtTW2022
