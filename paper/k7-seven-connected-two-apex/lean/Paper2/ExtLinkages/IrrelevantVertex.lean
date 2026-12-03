module

public import Paper2.ExtLinkages.PairedLinkage
public import GraphMinor.GM13.Section10
import GraphMinor.GM10.Section7TreeWidth

/-! A bounded-branchwidth or irrelevant-vertex alternative for the original
graph. This uses the clique and homogeneous-wall branches of Graph Minors
XIII (10.5) before the algorithm's edge sparsification step. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM13

/-- For fixed root and folio detail bounds, a graph either has bounded
branchwidth or admits deletion of a vertex preserving that folio. -/
theorem branchwidth_or_irrelevantVertex (ξ δ : ℕ) :
    ∃ w : ℕ, ∀ {V E : Type} [Nonempty E] (G : Digraph V E) (Z : Set V),
      G.IsFinite → Z ⊆ G.vertexSet → Z.ncard ≤ ξ →
      GraphBranchWidthLE G.toGraph w ∨ ∃ v ∈ G.vertexSet \ Z, IsIrrelevantVertex G δ Z v := by
  let p := 5 * ξ / 2 + 3 * δ + 1
  let q := p.choose 2 + ξ - 1
  let h := sec10MaxWallHeight theorem_10_2_proof.{0, 0} q δ
  have hh : 2 ≤ h ∧ Even h := two_le_and_even_sec10MaxWallHeight q δ
  obtain ⟨ω, hω⟩ := theorem_9_8_parallel.{0, 0} p h hh.1 hh.2
  refine ⟨max ω 2 + ξ, ?_⟩
  intro V E _ G Z hG hZ hZcard
  let D := G.deleteVertices Z
  have hD : D.IsFinite :=
    ⟨hG.finite_V.subset (G.deleteVertices_isSubdigraph Z).vertexSet_subset,
      hG.finite_E.subset (G.deleteVertices_isSubdigraph Z).edgeSet_subset⟩
  rcases hω D.toGraph hD.1 hD.2 with hwidth | hclique | ⟨X, H, S, A, hX, hXcard, hflat, hH, hS, hA, hbw⟩
  · left
    apply graphBranchWidthLE_of_deleteVertices hG.1 hG.2 hZ hZcard
    rw [deleteVertices_toGraph_eq]
    exact hwidth
  · right
    exact exists_irrelevantVertex_of_completeGraph_minor hG hZ hZcard rfl
      (hclique.mono_isSubdigraph (G.deleteVertices_isSubdigraph Z))
  · right
    obtain ⟨hXZ, hC⟩ := hypothesisC_union_of_deleteVertices hG hZ hZcard hX hXcard hflat hS hA
    have hheight : sec10WallHeight theorem_10_2_proof.{0, 0} (X ∪ Z).ncard δ ≤ H.height := by
      rw [hH]
      exact sec10WallHeight_le_sec10MaxWallHeight hXZ δ
    obtain ⟨v, hv, hirr⟩ := algorithm_10_4_correct (X ∪ Z).ncard δ ω G (X ∪ Z) H S A hC hheight hbw
    exact ⟨v, ⟨hv.1, fun hvZ => hv.2 (Or.inr hvZ)⟩,
      IsIrrelevantVertex.mono subset_union_right hirr⟩


private theorem treewidth_of_symmetric_branchwidth {V : Type} [Finite V] (G : SimpleGraph V)
    {w : ℕ} (h : GraphBranchWidthLE (symmetricDigraph G).toGraph w) :
    Treewidth G ≤ (max (3 * w / 2) 2 : ℕ) := by
  let D := symmetricDigraph G
  have hD : D.IsFinite := ⟨toFinite _, toFinite _⟩
  let H := Hypergraph.ofGraph D.toGraph hD.1 hD.2
  have hbw : GM10.branchWidth H ≤ w :=
    (graphBranchWidthLE_iff_branchWidth_le D.toGraph hD.1 hD.2 w).mp h
  have hsize : GM10.maxEdgeSize H ≤ 2 := maxEdgeSize_graphToHypergraph_le_two D.toGraph hD.1 hD.2
  have hH : GM10.treeWidthPlusOne H ≤ max (3 * w / 2) 2 := by
    have h51 := (GM10.theorem_5_1_proof H).2
    omega
  obtain ⟨I, hI, T, τ, hT, hτ⟩ := GM10.exists_treeDecomposition_eq_treeWidthPlusOne H
  let _ : Fintype I := hI
  let _ : Nonempty I := hT.nonempty
  let χ (t : I) := (τ t).vertexSet
  have hcover : ⋃ t, χ t = (asHypergraph G).vertexSet := by
    ext x
    exact mem_iUnion.trans hT.vertex_mem_iff.symm
  have hedge : ∀ e ∈ (asHypergraph G).edgeSet, ∃ t, (asHypergraph G).ends e ⊆ χ t := by
    intro e he
    obtain ⟨x, y, hxy⟩ := Graph.exists_isLink_of_mem_edgeSet (G := Graph.ofSimpleGraph G) he
    have ha : G.Adj x y := by
      rw [Graph.ofSimpleGraph_isLink] at hxy
      obtain ⟨rfl, he'⟩ := hxy
      exact he'
    have hl : D.toGraph.IsLink (x, y) x y := ⟨ha, Or.inr ⟨rfl, rfl⟩⟩
    obtain ⟨t, ht⟩ := hT.edge_mem_iff.mp hl.edge_mem
    refine ⟨t, fun z hz => ?_⟩
    rcases Graph.Inc.eq_or_eq_of_isLink hz hxy with rfl | rfl
    · exact hT.ends_subset_vertexSet_of_edge_mem ht hl.inc_left
    · exact hT.ends_subset_vertexSet_of_edge_mem ht hl.inc_right
  have hpath : ∀ ⦃a b c⦄, GM10.OnTreePath T a b c → χ a ∩ χ b ⊆ χ c := by
    intro a b c hp
    exact (hT.inter_le hp).vertexSet_subset
  obtain ⟨τ', hτ', hχ⟩ := GM10.exists_treeDecomposition_of_vertex_bags
    (asHypergraph G) T χ hT.isTree hcover hedge hpath
  have hw' : GM10.treeDecompWidthPlusOne τ' ≤ max (3 * w / 2) 2 := by
    apply GM10.treeDecompWidthPlusOne_le_iff.mpr
    intro t
    rw [hχ]
    exact (GM10.ncard_vertexSet_le_treeDecompWidthPlusOne τ t).trans (hτ ▸ hH)
  have hw := (GM10.treeWidthPlusOne_le_of_isTreeDecomposition hτ').trans hw'
  unfold Treewidth GM10.treeWidth
  omega

/-- An equivalent linkage omitting a vertex exists above a treewidth
threshold depending only on an upper bound on the number of pairs. -/
theorem kw2010_irrelevant_vertex (K : ℕ) :
    ∃ w : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V} {k : ℕ} {a b : Fin k → V},
      k ≤ K → (w : ℤ) ≤ Treewidth G → PairedLinkage G a b →
      ∃ v : V, ∃ Q : PairedLinkage G a b, v ∉ Q.support := by
  obtain ⟨w, hw⟩ := branchwidth_or_irrelevantVertex (2 * K) K
  refine ⟨max (3 * w / 2) 2 + 1, ?_⟩
  intro V _ G k a b hk hwidth P
  rcases isEmpty_or_nonempty V with e | e
  · let _ : IsEmpty V := e
    have hn : (asHypergraph G).vertexSet.ncard = 0 := by
      change (univ : Set V).ncard = 0
      simp
    have h := GM10.treeWidthPlusOne_le_ncard_vertexSet (asHypergraph G)
    unfold Treewidth GM10.treeWidth at hwidth
    omega
  · let _ : Nonempty V := e
    have hcard := (PairedLinkage.terminals_ncard_le a b).trans (Nat.mul_le_mul_left 2 hk)
    rcases hw (symmetricDigraph G) (PairedLinkage.terminals a b) ⟨toFinite _, toFinite _⟩
        (subset_univ _) hcard with hbw | ⟨v, _, hv⟩
    · have h := treewidth_of_symmetric_branchwidth G hbw
      omega
    · exact ⟨v, P.exists_avoiding_of_irrelevant hk hv⟩

/-- Kawarabayashi–Wollan Theorem 1, in its vertex-support formulation.
Equivalent linkages are allowed to use different edges and paths. -/
theorem kw2010_unique_linkage (k : ℕ) :
    ∃ w : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V} {a b : Fin k → V}
      (P : PairedLinkage G a b), P.support = univ →
      (∀ Q : PairedLinkage G a b, Q.support = P.support) → Treewidth G ≤ w := by
  obtain ⟨w, hw⟩ := kw2010_irrelevant_vertex k
  refine ⟨w, ?_⟩
  intro V _ G a b P hP hEq
  by_contra! h
  obtain ⟨v, Q, hv⟩ := hw le_rfl (le_of_lt h) P
  rw [hEq Q, hP] at hv
  exact hv (mem_univ _)

/-- In the high-treewidth reduction of KNTW (10.5), a bounded set of
protected vertices can be kept off the rerouted paths. Use a trivial path
for each protected vertex in the support-level Unique Linkage Theorem. -/
theorem kw2010_irrelevant_vertex_with_pins (K : ℕ) :
    ∃ w : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V} {k l : ℕ} {a b : Fin k → V}
      (pins : Fin l ↪ V) (P : PairedLinkage G a b),
      k + l ≤ K → (w : ℤ) ≤ Treewidth G → Disjoint P.support (range pins) →
      ∃ v ∉ range pins, ∃ Q : PairedLinkage G a b,
        Disjoint Q.support (range pins) ∧ v ∉ Q.support := by
  obtain ⟨w, hw⟩ := kw2010_irrelevant_vertex K
  refine ⟨w, ?_⟩
  intro V _ G k l a b pins P hsize hwidth hd
  let a' : Fin k ⊕ Fin l → V := Sum.elim a pins
  let b' : Fin k ⊕ Fin l → V := Sum.elim b pins
  let W : ∀ i, G.Walk (a' i) (b' i)
    | .inl i => P.walk i
    | .inr _ => .nil
  have hW : Pairwise fun i j => Disjoint {x | x ∈ (W i).support} {x | x ∈ (W j).support} := by
    rintro (i | i) (j | j) hij
    · exact P.disjoint (fun he => hij (congrArg Sum.inl he))
    · refine Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp hd ⟨i, hx⟩ ?_)
      exact ⟨j, (List.mem_singleton.mp hy).symm⟩
    · refine Set.disjoint_left.mpr (fun x hx hy => Set.disjoint_left.mp hd ⟨j, hy⟩ ?_)
      exact ⟨i, (List.mem_singleton.mp hx).symm⟩
    · refine Set.disjoint_left.mpr (fun x hx hy => hij (congrArg Sum.inr (pins.injective ?_)))
      exact (List.mem_singleton.mp hx).symm.trans (List.mem_singleton.mp hy)
  let e : Fin (k + l) ≃ Fin k ⊕ Fin l := finSumFinEquiv.symm
  let P' : PairedLinkage G (a' ∘ e) (b' ∘ e) := {
    walk i := W (e i)
    isPath i := by
      change (W (e i)).IsPath
      cases he : e i with
      | inl j => exact P.isPath j
      | inr j => exact SimpleGraph.Walk.IsPath.nil
    disjoint := fun _ _ hi => hW (e.injective.ne hi) }
  obtain ⟨v, R, hv⟩ := hw hsize hwidth P'
  let L (i : Fin k) := e.symm (Sum.inl i)
  let M (i : Fin l) := e.symm (Sum.inr i)
  have ha (i : Fin k) : (a' ∘ e) (L i) = a i := by simp [L, a']
  have hb (i : Fin k) : (b' ∘ e) (L i) = b i := by simp [L, b']
  have hm (i : Fin l) : pins i ∈ (R.walk (M i)).support := by
    simpa [M, a'] using (R.walk (M i)).start_mem_support
  let Q : PairedLinkage G a b := {
    walk i := (R.walk (L i)).copy (ha i) (hb i)
    isPath i := by simpa only [SimpleGraph.Walk.isPath_copy] using R.isPath (L i)
    disjoint := by
      intro i j hij
      simpa only [SimpleGraph.Walk.support_copy] using
        R.disjoint (fun h => hij (Sum.inl.inj (e.symm.injective h))) }
  have hQR : Q.support ⊆ R.support := by
    rintro x ⟨i, hx⟩
    exact ⟨L i, by simpa only [Q, SimpleGraph.Walk.support_copy] using hx⟩
  refine ⟨v, ?_, Q, ?_, fun h => hv (hQR h)⟩
  · rintro ⟨i, rfl⟩
    exact hv ⟨M i, hm i⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨i, hi⟩ ⟨j, rfl⟩
    have hij : L i ≠ M j := by
      intro h
      have he : (Sum.inl i : Fin k ⊕ Fin l) = Sum.inr j := e.symm.injective h
      cases he
    apply Set.disjoint_left.mp (R.disjoint hij) _ (hm j)
    change pins j ∈ (R.walk (L i)).support
    simpa only [Q, SimpleGraph.Walk.support_copy] using hi

end Paper2.ExtLinkages
