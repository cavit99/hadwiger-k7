module

public import GraphMinor.GM21.Section11Contract
import GraphMinor.GM21.Section6Separation
import GraphMinor.GM10.Section9
import GraphMinor.GM10.TreeWidthBasic

public section

namespace Paper2.ExtTW2022

open GraphMinor GM10 GM21 Hypergraph Set SimpleGraph

/-- Restoring a vertex with at most two incident edges after contraction
requires one extra bag of size at most three. -/
theorem treeWidthPlusOne_le_max_contract_at_degree_two {α β : Type*} {G : Hypergraph α β}
    (hG : G.IsGraph) {x y : α} {e : β} (hx : G.Inc e x) (hy : G.Inc e y)
    (hxy : x ≠ y) (hDeg : (incidentEdges G y).ncard ≤ 2) :
    treeWidthPlusOne G ≤ max (treeWidthPlusOne (contract x y e G)) 3 := by
  classical
  let H := contract x y e G
  let F := incidentEdges G y
  let U := ⋃ f ∈ F, G.ends f
  have he : e ∈ F := ⟨G.edge_mem_of_inc hy, hy⟩
  have hyU : y ∈ U := mem_iUnion₂.mpr ⟨e, he, hy⟩
  have hUE : U ⊆ G.vertexSet := by
    intro z hz
    obtain ⟨f, _, hz⟩ := mem_iUnion₂.mp hz
    exact G.vertex_mem_of_inc hz
  have hHV : H.vertexSet = G.vertexSet \ {y} := by
    ext z
    exact ⟨fun h => h.elim id (fun ⟨hz, _⟩ => hz.symm ▸ ⟨G.vertex_mem_of_inc hx, hxy⟩), Or.inl⟩
  have hEnds : G.ends e = {x, y} := by
    refine ((eq_of_subset_of_ncard_le ?_ ?_ (G.vertexSet_finite.subset fun _ h => G.vertex_mem_of_inc h))).symm
    · rintro _ (rfl | rfl)
      · exact hx
      · exact hy
    · rw [ncard_pair hxy]
      exact (hG e he.1).2
  obtain ⟨ι, _, T, B, hB, hWidth⟩ := exists_treeDecomposition_eq_treeWidthPlusOne H
  have hAttach : ∃ t, U \ {y} ⊆ (B t).vertexSet ∧ U.ncard ≤ 3 := by
    by_cases hs : (F \ {e}).Nonempty
    · obtain ⟨f, hf, hfe⟩ := hs
      have hF : F = {e, f} := by
        symm
        refine eq_of_subset_of_ncard_le ?_ ?_ (G.edgeSet_finite.subset inter_subset_left)
        · rintro _ (rfl | rfl)
          · exact he
          · exact hf
        · rwa [ncard_pair (Ne.symm hfe)]
      have hfH : f ∈ H.edgeSet := ⟨hf.1, hfe⟩
      obtain ⟨t, ht⟩ := hB.edge_mem_iff.mp hfH
      refine ⟨t, ?_, ?_⟩
      · rintro z ⟨hz, hzy⟩
        obtain ⟨g, hg, hz⟩ := mem_iUnion₂.mp hz
        apply hB.ends_subset_vertexSet_of_edge_mem ht
        change H.Inc f z
        rw [hF] at hg
        rcases hg with rfl | rfl
        · rw [hEnds] at hz
          rcases hz with rfl | rfl
          · exact ⟨hfe, Or.inr ⟨rfl, hf.2⟩⟩
          · exact (hzy rfl).elim
        · exact ⟨hfe, Or.inl ⟨hz, hzy⟩⟩
      · have hSub : U ⊆ insert x (G.ends f) := by
          intro z hz
          obtain ⟨g, hg, hz⟩ := mem_iUnion₂.mp hz
          rw [hF] at hg
          rcases hg with rfl | rfl
          · rw [hEnds] at hz
            exact hz.elim Or.inl (fun he => Or.inr (he.symm ▸ hf.2))
          · exact Or.inr hz
        exact (ncard_le_ncard hSub ((G.vertexSet_finite.subset fun _ h => G.vertex_mem_of_inc h).insert _)).trans
          ((ncard_insert_le _ _).trans (by have := (hG f hf.1).2; omega))
    · have hF : F = {e} := by
        refine Subset.antisymm ?_ (singleton_subset_iff.mpr he)
        intro f hf
        by_contra hn
        exact hs ⟨f, hf, hn⟩
      have hU : U = {x, y} := by simp [U, hF, hEnds]
      obtain ⟨t, ht⟩ := hB.vertex_mem_iff.mp (show x ∈ H.vertexSet from
        hHV.symm ▸ (show x ∈ G.vertexSet \ {y} from ⟨G.vertex_mem_of_inc hx, hxy⟩))
      refine ⟨t, ?_, by rw [hU, ncard_pair hxy]; decide⟩
      rintro z ⟨hz, hzy⟩
      rw [hU] at hz
      exact hz.elim (fun h => h.symm ▸ ht) (fun h => (hzy h).elim)
  obtain ⟨t₀, hAttach, hUsize⟩ := hAttach
  let old (t : ι) := subOn G (B t).vertexSet ((B t).edgeSet \ F)
  let leaf := subOn G U F
  let B' : Option ι → Hypergraph α β
    | none => leaf
    | some t => old t
  have hV (t : ι) : (old t).vertexSet = (B t).vertexSet :=
    inter_eq_left.mpr ((hB.le t).vertexSet_subset.trans (hHV ▸ sdiff_subset))
  have hEdge (t : ι) : (old t).edgeSet = (B t).edgeSet \ F :=
    inter_eq_left.mpr (sdiff_subset.trans ((hB.le t).edgeSet_subset.trans sdiff_subset))
  have hLV : leaf.vertexSet = U := inter_eq_left.mpr hUE
  have hLE : leaf.edgeSet = F := inter_eq_left.mpr inter_subset_left
  have hLe : ∀ t, B' t ≤ G := by
    rintro (_ | t)
    · exact subOn_le (fun f hf _ z hz => mem_iUnion₂.mpr ⟨f, hf, hz⟩)
    · apply subOn_le
      intro f hf hfG z hz
      have hne : f ≠ e := fun h => hf.2 (h.symm ▸ he)
      have hzy : z ≠ y := fun h => hf.2 ⟨hfG, h ▸ hz⟩
      exact hB.ends_subset_vertexSet_of_edge_mem hf.1 ⟨hne, Or.inl ⟨hz, hzy⟩⟩
  have hEdges : ∀ f ∈ G.edgeSet, ∃ t, f ∈ (B' t).edgeSet := by
    intro f hf
    by_cases h : f ∈ F
    · exact ⟨none, hLE.symm ▸ h⟩
    · obtain ⟨t, ht⟩ := hB.edge_mem_iff.mp (show f ∈ H.edgeSet from
        ⟨hf, fun heq => h (heq.symm ▸ he)⟩)
      exact ⟨some t, (hEdge t).symm ▸ ⟨ht, h⟩⟩
  have hT : (attachLeaf T t₀).IsTree := isTree_attachLeaf hB.isTree t₀
  have hDis {i j : Option ι} (hij : i ≠ j) : (B' i ∩ B' j).edgeSet = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun f hf => ?_
    rcases i with _ | i <;> rcases j with _ | j
    · exact hij rfl
    · exact (show f ∉ F from ((hEdge j) ▸ hf.2).2) (hLE ▸ hf.1)
    · exact (show f ∉ F from ((hEdge i) ▸ hf.1).2) (hLE ▸ hf.2)
    · have h₁ := ((hEdge i) ▸ hf.1).1
      have h₂ := ((hEdge j) ▸ hf.2).1
      exact (show f ∈ (∅ : Set β) from
        hB.edgeSet_inter_eq (fun h => hij (congrArg Option.some h)) ▸ ⟨h₁, h₂⟩).elim
  have hDecomp : IsTreeDecomposition G (attachLeaf T t₀) B' := by
    refine ⟨hT, hLe, ?_, fun _ _ h => hDis h, ?_⟩
    · refine le_antisymm (biUnion_le_of_le fun t _ => hLe t) ?_
      apply (le_iff_of_le le_rfl (biUnion_le_of_le fun t _ => hLe t)).mpr
      constructor
      · intro z hz
        apply mem_iUnion₂.mpr
        by_cases hzy : z = y
        · exact ⟨none, Finset.mem_univ _, hLV.symm ▸ hzy.symm ▸ hyU⟩
        · obtain ⟨t, ht⟩ := hB.vertex_mem_iff.mp (show z ∈ H.vertexSet from hHV.symm ▸ ⟨hz, hzy⟩)
          exact ⟨some t, Finset.mem_univ _, (hV t).symm ▸ ht⟩
      · intro f hf
        obtain ⟨t, ht⟩ := hEdges f hf
        exact mem_iUnion₂.mpr ⟨t, Finset.mem_univ _, ht⟩
    · intro i k j hPath
      apply (le_iff_of_le (GM10.inter_le (hLe i) (hLe j)) (hLe k)).mpr
      constructor
      · intro z hz
        cases k with
        | none =>
          rcases eq_or_eq_of_onTreePath_of_unique_adj hT.connected
              (fun _ _ h₁ h₂ => (adj_attachLeaf_none_iff.mp h₁).trans
                (adj_attachLeaf_none_iff.mp h₂).symm) hPath with rfl | rfl
          · exact hz.1
          · exact hz.2
        | some k =>
          have hProj : ∀ i, z ∈ (B' i).vertexSet → z ≠ y →
              z ∈ (B (projAttach t₀ i)).vertexSet := by
            rintro (_ | t) hi hzy
            · exact hAttach ⟨hLV ▸ hi, hzy⟩
            · exact hV t ▸ hi
          have hzy : z ≠ y := by
            by_contra! hn
            subst z
            have hOld (t : ι) : y ∉ (B' (some t)).vertexSet := fun ht =>
              (show y ∈ G.vertexSet \ {y} from hHV ▸ (hB.le t).vertexSet_subset (hV t ▸ ht)).2 rfl
            have hi : i = none := by cases i with | none => rfl | some t => exact (hOld t hz.1).elim
            have hj : j = none := by cases j with | none => rfl | some t => exact (hOld t hz.2).elim
            rw [hi, hj] at hPath
            have hNone : (some k : Option ι) = none := onTreePath_self_iff.mp hPath
            cases hNone
          exact (hV k).symm ▸ (hB.inter_le (onTreePath_projAttach_of_some hPath)).vertexSet_subset
            ⟨hProj i hz.1 hzy, hProj j hz.2 hzy⟩
      · intro f hf
        by_cases h : i = j
        · obtain rfl := h
          exact (onTreePath_self_iff.mp hPath).symm ▸ hf.1
        · exact (show f ∈ (∅ : Set β) from hDis h ▸ hf).elim
  refine (treeWidthPlusOne_le_of_isTreeDecomposition hDecomp).trans ?_
  rw [← hWidth, treeDecompWidthPlusOne_le_iff]
  rintro (_ | t)
  · exact (hLV.symm ▸ hUsize).trans (le_max_right _ _)
  · exact ((hV t).symm ▸ ncard_vertexSet_le_treeDecompWidthPlusOne B t).trans (le_max_left _ _)

end Paper2.ExtTW2022
