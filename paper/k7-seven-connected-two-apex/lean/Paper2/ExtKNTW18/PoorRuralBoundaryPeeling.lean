module

public import Paper2.ExtKNTW18.RuralBoundaryEuler
import Paper2.ExtKNTW18.RuralLift
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section7

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.Surface GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type}

/-- Deleting vertices preserves connectivity when the remaining marks include
all surviving old marks and all neighbours of the deleted vertices. -/
private theorem connected_delete_with_neighbours_marked {C D : Society V E} {W : Set V} {k : ℕ}
    (hc : C.IsKConnected k) (hW : W ⊆ V(C.G)) (hDG : D.G = deleteVertices C.G W)
    (hmarks : C.Ω.bar \ W ⊆ D.Ω.bar)
    (hadj : ∀ x ∈ W, ∀ y ∉ W, C.G.Adj x y → y ∈ D.Ω.bar) :
    D.IsKConnected k := by
  intro j hj A B hAB
  have hDG' : D.G ≤ C.G := hDG ▸ deleteVertices_le _ _
  have hA := hAB.1.1.1.trans hDG'
  have hB := hAB.1.1.2.1.trans hDG'
  have hAW : Disjoint V(A) W := Set.disjoint_left.mpr fun _ h =>
    (show _ ∈ V(deleteVertices C.G W) from hDG ▸ hAB.1.1.1.vertexSet_mono h).2
  let J := (C.G.induce (W ∪ V(B))).restrict {e | ∃ x ∈ W, C.G.Inc e x}
  have hJ : J ≤ C.G := restrict_le.trans (induce_le (union_subset hW hB.vertexSet_mono))
  let B' := subgraphUnion C.G B J
  have hB' := subgraphUnion_le hB hJ
  have hBv : V(B') = W ∪ V(B) := by
    rw [vertexSet_subgraphUnion]
    exact union_eq_right.mpr subset_union_right
  have hnew : IsGraphSeparation C.G A B' := by
    refine ⟨hA, hB', ?_, ?_, ?_⟩
    · apply (union_subset hA.vertexSet_mono hB'.vertexSet_mono).antisymm
      intro x hx
      by_cases h : x ∈ W
      · exact Or.inr (hBv.symm ▸ Or.inl h)
      · rcases (hAB.1.1.2.2.1.symm ▸ (hDG.symm ▸ ⟨hx, h⟩ : x ∈ V(D.G)) : x ∈ V(A) ∪ V(B)) with h | h
        · exact Or.inl h
        · exact Or.inr (hBv.symm ▸ Or.inr h)
    · refine (union_subset hA.edgeSet_mono hB'.edgeSet_mono).antisymm ?_
      intro e he
      rw [edgeSet_subgraphUnion hB hJ]
      obtain ⟨x, y, he⟩ := C.G.exists_isLink_of_mem_edgeSet he
      have incident {u w : V} (hu : u ∈ W) (h : C.G.IsLink e u w) : e ∈ E(J) := by
        have hw : w ∈ W ∪ V(B) :=
          by_cases Or.inl (fun hn => Or.inr (hAB.1.2 (hadj u hu w hn ⟨e,h⟩)))
        exact ⟨((induce_isLink _ _ _ _ _).mpr ⟨h, Or.inl hu, hw⟩).edge_mem, u, hu, h.inc_left⟩
      by_cases hx : x ∈ W
      · exact Or.inr (Or.inr (incident hx he))
      by_cases hy : y ∈ W
      · exact Or.inr (Or.inr (incident hy he.symm))
      have hDE : e ∈ E(D.G) := (hDG.symm ▸
        (deleteVertices_isLink _ _).mpr ⟨he, hx, hy⟩ : D.G.IsLink e x y).edge_mem
      rcases (hAB.1.1.2.2.2.1.symm ▸ hDE : e ∈ E(A) ∪ E(B)) with h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
    · rw [edgeSet_subgraphUnion hB hJ, disjoint_union_right]
      refine ⟨hAB.1.1.2.2.2.2, Set.disjoint_left.mpr ?_⟩
      intro e heA heJ
      obtain ⟨w, hw, u, hu⟩ := heJ.2
      exact Set.disjoint_left.mp hAW ((hA.isLink_iff heA).mpr hu).left_mem hw
  have hI : V(A) ∩ V(B') = V(A) ∩ V(B) := by
    rw [hBv, inter_union_distrib_left, hAW.inter_eq, empty_union]
  have hb' : C.Ω.bar ⊆ V(B') := by
    intro x hx
    rw [hBv]
    exact by_cases Or.inl (fun h => Or.inr (hAB.1.2 (hmarks ⟨hx, h⟩)))
  have hproper : V(B') ≠ V(C.G) := by
    intro he
    apply hAB.2.2
    rw [hDG]
    change V(B) = V(C.G) \ W
    have hBW : Disjoint V(B) W := Set.disjoint_left.mpr fun _ h =>
      (show _ ∈ V(deleteVertices C.G W) from hDG ▸ hAB.1.1.2.1.vertexSet_mono h).2
    rw [← he, hBv, union_sdiff_distrib, sdiff_self, empty_union, sdiff_eq_left.mpr hBW]
  exact hc j hj A B' ⟨⟨hnew, hb'⟩, hI ▸ hAB.2.1, hproper⟩

open Classical in
/-- A boundary vertex with at most one interior neighbour can be erased.
If it has an interior neighbour, move that vertex to its old boundary position. -/
theorem rural_boundary_vertex_peel {C : Society V E} {v : V}
    (hc : C.IsKConnected 4) (hnc : ¬ ∃ P Q, C.IsCross P Q) (hv : v ∈ C.Ω.bar)
    {X : Set V} (hX : ∀ x ∈ X, x ∉ C.Ω.bar ∧ C.G.Adj v x)
    (hcard : X.ncard ≤ 1)
    (hneighbour : ∀ x, C.G.Adj v x → x ∈ C.Ω.bar ∪ X) :
    let f := fun x : V => if x ∈ X then v else x
    ∃ D : Society V E, D.G = deleteVertices C.G {v} ∧ D.IsKConnected 4 ∧
      (¬ ∃ P Q, D.IsCross P Q) ∧ D.IsRuralSociety ∧ D.Ω.bar = (C.Ω.bar \ {v}) ∪ X ∧
      ∀ L, (∀ x ∈ L, x ∈ D.Ω.bar) →
        (D.Ω.IsClockwiseSeq L ↔ C.Ω.IsClockwiseSeq (L.map f)) := by
  classical
  intro f
  let Y := (C.Ω.bar \ {v}) ∪ X
  let G := deleteVertices C.G {v}
  have hG : G ≤ C.G := deleteVertices_le _ _
  have hY : Y ⊆ V(G) := by
    rintro x (⟨h, hne⟩ | h)
    · exact ⟨C.bar_subset h, hne⟩
    · obtain ⟨hx, he⟩ := hX x h
      exact ⟨he.right_mem, fun e => hx (mem_singleton_iff.mp e ▸ hv)⟩
  have f_at (x : V) (hx : x ∈ X) : f x = v := ite_eq_left hx
  have f_fixed {x : V} (hx : x ∈ C.Ω.bar) : f x = x :=
    ite_eq_right (fun h => (hX x h).1 hx)
  have hf (x : V) (hx : x ∈ Y) : f x ∈ C.Ω.bar := by
    rcases hx with h | h
    · exact (f_fixed h.1).symm ▸ h.1
    · exact (f_at x h).symm ▸ hv
  have hXfin : X.Finite := C.finite_V.subset (fun x hx => (hX x hx).2.right_mem)
  have hinj : InjOn f Y := by
    intro x hx y hy he
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · rwa [f_fixed hx.1, f_fixed hy.1] at he
    · rw [f_fixed hx.1, f_at y hy] at he
      exact (hx.2 he).elim
    · rw [f_at x hx, f_fixed hy.1] at he
      exact (hy.2 he.symm).elim
    · exact (ncard_le_one_iff hXfin).mp hcard hx hy
  obtain ⟨Ω, hΩ, ho⟩ := exists_boundary_pullback C.Ω (C.finite_V.subset (hY.trans hG.vertexSet_mono)) f hinj hf
  let D : Society V E := ⟨G, Ω, C.finite_V.subset hG.vertexSet_mono,
    C.finite_E.subset hG.edgeSet_mono, hΩ.symm ▸ hY⟩
  have hDbar : D.Ω.bar = Y := hΩ
  have hcD : D.IsKConnected 4 := connected_delete_with_neighbours_marked hc
    (singleton_subset_iff.mpr (C.bar_subset hv)) rfl
    (hDbar.symm ▸ subset_union_left)
    (fun u hu x hne hx => hDbar.symm ▸ (hneighbour x ((mem_singleton_iff.mp hu) ▸ hx)).elim
      (fun h => Or.inl ⟨h, hne⟩) Or.inr)
  have arms (x : V) (hx : x ∈ Y) : ∃ P : Graph V E,
      IsGraphPathWithEnds C.G P x (f x) ∧ V(P) = {x, f x} := by
    rcases hx with hx | hx
    · rw [f_fixed hx.1]
      let W := GraphWalk.nil (C.bar_subset hx.1)
      exact ⟨walkSubgraph W, isGraphPathWithEnds_walkSubgraph (List.nodup_singleton x),
        by simp [W, vertexSet_walkSubgraph, GraphWalk.support]⟩
    · obtain ⟨e, he⟩ := (hX x hx).2
      rw [f_at x hx]
      refine ⟨singleEdgeSubgraph C.G e,
        (isGraphPathWithEnds_singleEdgeSubgraph ?_ he.symm).mono (singleEdgeSubgraph_le _ _),
        vertexSet_singleEdgeSubgraph_eq_pair he.symm⟩
      exact fun h => (hX x hx).1 (h.symm ▸ hv)
  choose P hP hPV using arms
  let Q (x : V) := if hx : x ∈ Y then P x hx else C.G
  have allQ (x : V) (hx : x ∈ D.Ω.bar) :
      IsGraphPathWithEnds C.G (Q x) x (f x) ∧ V(Q x) = {x, f x} := by
    have h := hDbar ▸ hx
    simpa only [Q, dite_eq_left h] using ⟨hP x h, hPV x h⟩
  have meet (x : V) (hx : x ∈ D.Ω.bar) : V(Q x) ∩ V(D.G) ⊆ {x} := by
    intro a ha
    rcases (allQ x hx).2 ▸ ha.1 with h | h
    · exact h
    · rcases hDbar ▸ hx with h' | h'
      · exact (h.trans (f_fixed h'.1))
      · exact (ha.2.2 (h.trans (f_at x h'))).elim
  have dQ : D.Ω.bar.Pairwise fun x y => Disjoint V(Q x) V(Q y) := by
    intro x hx y hy hn
    rw [(allQ x hx).2, (allQ y hy).2]
    have hxf : f x = x ∨ f x = v := by
      rcases hDbar ▸ hx with h | h
      · exact Or.inl (f_fixed h.1)
      · exact Or.inr (f_at x h)
    have hyf : f y = y ∨ f y = v := by
      rcases hDbar ▸ hy with h | h
      · exact Or.inl (f_fixed h.1)
      · exact Or.inr (f_at y h)
    have hxv : x ≠ v := (hY (hDbar ▸ hx)).2
    have hyv : y ≠ v := (hY (hDbar ▸ hy)).2
    have hff : f x ≠ f y := fun h => hn (hinj (hDbar ▸ hx) (hDbar ▸ hy) h)
    refine Set.disjoint_left.mpr ?_
    intro a ha hb
    simp only [mem_insert_iff, mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with h | h
    · exact hn h
    · exact hyf.elim (fun h' => hn (h.trans h')) (fun h' => hxv (h.trans h'))
    · exact hxf.elim (fun h' => hn (h'.symm.trans h)) (fun h' => hyv (h.symm.trans h'))
    · exact hff h
  have ncD : ¬ ∃ P Q, D.IsCross P Q := by
    rintro ⟨P₀, Q₀, hPQ⟩
    apply hnc
    refine cross_lifts_along_disjoint_boundary_paths hG f Q (fun x hx => hf x (hDbar ▸ hx)) ?_
      (fun x hx => (allQ x hx).1) meet dQ hPQ
    intro a b c d h
    rcases h with h | h
    · exact Or.inl ((ho _ (fun w hw => hDbar ▸ h.2.1 w hw)).mp h)
    · exact Or.inr ((ho _ (fun w hw => hDbar ▸ h.2.1 w hw)).mp h)
  exact ⟨D, rfl, hcD, ncD, rural_of_no_cross hcD ncD, hDbar,
    fun L hL => ho L (fun x hx => hDbar ▸ hL x hx)⟩

/-- Discard ordinary boundary marks with no distinct neighbour off the exceptional
arc. The interior degrees and the ends of every strict bump are preserved. -/
theorem rural_cap_prune_inactive_roots {S C : Society V E} {B : Graph V E}
    (hc : S.IsKConnected 6)
    (hmin : ∀ W N, IsPlanarTruncation S W N → HasOrderedTruncationLinkage S W →
      V(S.G).ncard ≤ V(W.G).ncard)
    (hs : IsGraphSeparation S.G C.G B) (hcc : C.IsKConnected 4) (hr : C.IsRuralSociety)
    {L K : Set V} (hLK : Disjoint L K) (hbar : C.Ω.bar = L ∪ K)
    (hSbar : S.Ω.bar ∩ V(C.G) ⊆ C.Ω.bar) (hL : L ⊆ S.Ω.bar)
    (hB : V(C.G) ∩ V(B) ⊆ K)
    (hchord : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ C.G.Adj x y) :
    let F := {x ∈ L | ∃ y, y ≠ x ∧ y ∉ K ∧ C.G.Adj x y}
    ∃ D : Society V E, D.G = deleteVertices C.G (L \ F) ∧
      C.Ω.IsRestriction V(D.G) D.Ω ∧ D.IsRuralSociety ∧ D.Ω.bar = F ∪ K ∧
      D.IsKConnected 4 ∧ (¬ ∃ P Q, D.IsCross P Q) ∧
      (∀ x : V(D.G), x.val ∉ D.Ω.bar → 6 ≤ (D.G.toSimpleGraph.neighborSet x).ncard) ∧
      (∀ x : V(D.G), x.val ∈ F → 2 ≤ (D.G.toSimpleGraph.neighborSet x).ncard) := by
  classical
  intro F
  let G := deleteVertices C.G (L \ F)
  have hGC : G ≤ C.G := deleteVertices_le _ _
  let D : Society V E := ⟨G, C.Ω.restrict (C.Ω.bar ∩ V(G)) inter_subset_left,
    C.finite_V.subset hGC.vertexSet_mono, C.finite_E.subset hGC.edgeSet_mono,
    by rw [C.Ω.restrict_bar]; exact inter_subset_right⟩
  have hD : D.Ω.bar = C.Ω.bar ∩ V(D.G) :=
    C.Ω.restrict_bar (show C.Ω.bar ∩ V(G) ⊆ C.Ω.bar from inter_subset_left)
  have hΩ : C.Ω.IsRestriction V(D.G) D.Ω :=
    ⟨hD, (C.Ω.isRestriction_restrict (show C.Ω.bar ∩ V(G) ⊆ C.Ω.bar from inter_subset_left)).2⟩
  have hF : F ⊆ L := fun _ h => h.1
  have hDK : D.Ω.bar = F ∪ K := by
    rw [hD]
    ext x
    change x ∈ C.Ω.bar ∩ (V(C.G) \ (L \ F)) ↔ _
    constructor
    · rintro ⟨hxb, _, hxD⟩
      rcases hbar ▸ hxb with h | h
      · exact Or.inl (by by_contra hn; exact hxD ⟨h, hn⟩)
      · exact Or.inr h
    · rintro (hx | hx)
      · have hb : x ∈ C.Ω.bar := hbar.symm ▸ (show x ∈ L ∪ K from Or.inl (hF hx))
        exact ⟨hb, C.bar_subset hb, fun h => h.2 hx⟩
      · have hb : x ∈ C.Ω.bar := hbar.symm ▸ (show x ∈ L ∪ K from Or.inr hx)
        exact ⟨hb, C.bar_subset hb, fun h => Set.disjoint_left.mp hLK h.1 hx⟩
  have host_link {v w : V} {e : E} (hv : v ∈ V(C.G)) (hvK : v ∉ K) (he : S.G.IsLink e v w) :
      C.G.IsLink e v w := by
    have heB : e ∉ E(B) := fun h => hvK (hB ⟨hv, ((hs.2.1.isLink_iff h).mpr he).left_mem⟩)
    have heC : e ∈ E(C.G) :=
      (show e ∈ E(C.G) ∪ E(B) from hs.2.2.2.1.symm ▸ he.edge_mem).resolve_right heB
    exact (hs.1.isLink_iff heC).mpr he
  have degree_eq (v : V(D.G)) (hvK : v.val ∉ K) :
      (D.G.toSimpleGraph.neighborSet v).ncard = {w | S.G.Adj v w ∧ w ≠ v.val}.ncard := by
    have heq : Subtype.val '' D.G.toSimpleGraph.neighborSet v = {w | S.G.Adj v w ∧ w ≠ v.val} := by
      ext w
      constructor
      · rintro ⟨y, ⟨hn, e, he⟩, rfl⟩
        exact ⟨⟨e, he.mono (hGC.trans hs.1)⟩, fun h => hn (Subtype.ext h.symm)⟩
      · rintro ⟨⟨e, he⟩, hne⟩
        have heC := host_link (hGC.vertexSet_mono v.property) hvK he
        have hw : w ∉ L \ F := fun h => h.2 ⟨h.1, _, hne.symm, hvK, ⟨e, heC.symm⟩⟩
        let y : V(D.G) := ⟨w, heC.right_mem, hw⟩
        exact ⟨y, ⟨fun h => hne (congrArg Subtype.val h.symm),
          e, (deleteVertices_isLink _ _).mpr ⟨heC, v.property.2, hw⟩⟩, rfl⟩
    rw [← heq, ncard_image_of_injective _ Subtype.val_injective]
  have hDr := ruralSubgraph_of_rural hr hGC hΩ
  have hDc : D.IsKConnected 4 :=
    connected_delete_with_neighbours_marked hcc (fun x hx =>
      C.bar_subset (hbar.symm ▸ Or.inl hx.1)) rfl
      (fun x hx => hD.symm ▸ ⟨hx.1, C.bar_subset hx.1, hx.2⟩)
      (fun x hx y hy hadj => hDK.symm ▸ Or.inr (by
        by_contra! hn
        exact hx.2 ⟨hx.1, y, (fun h => hy (h.symm ▸ hx)), hn, hadj⟩))
  have hDnc : ¬ ∃ P Q, D.IsCross P Q := by
    rintro ⟨P,Q,hcross⟩
    obtain ⟨_,_,_,hR⟩ := hDr
    exact not_omegaPathsCross_of_isRural hR hcross
  refine ⟨D, rfl, hΩ, hDr, hDK, hDc, hDnc, ?_, ?_⟩
  · intro v hv
    rw [degree_eq v (fun h => hv (hDK.symm ▸ Or.inr h))]
    exact distinctNeighbour_ncard_ge_six hc (hs.1.vertexSet_mono (hGC.vertexSet_mono v.property))
      (fun h => hv (hD.symm ▸ ⟨hSbar ⟨h, hGC.vertexSet_mono v.property⟩, v.property⟩))
  · intro v hv
    rw [degree_eq v (fun h => Set.disjoint_left.mp hLK (hF hv) h)]
    obtain ⟨w, hne, hwK, hw⟩ := hv.2
    have hwb : w ∉ S.Ω.bar := by
      intro hb
      rcases hbar ▸ hSbar ⟨hb, hw.right_mem⟩ with h | h
      · exact hchord _ hv.1 _ h hne.symm hw
      · exact hwK h
    by_contra! hn
    have hfin : {w | S.G.Adj v w ∧ w ≠ v.val}.Finite :=
      S.finite_V.subset (fun _ h => h.1.right_mem)
    have hm : {w | S.G.Adj v w ∧ w ≠ v.val}.ncard ≤ 1 := by omega
    obtain ⟨W, N, hW, hlink, hlt⟩ :=
      exists_strict_linked_truncation_of_boundary_leaf (hL hv.1) hwb (hw.mono hs.1)
        (fun y hy hne' => (ncard_le_one_iff hfin).mp hm ⟨hy, hne'⟩ ⟨hw.mono hs.1, hne⟩)
    exact (not_lt_of_ge (hmin W N hW hlink)) hlt

/-- A chord cuts off the indicated boundary interval in a cross-free
society. Except at the two chord ends, every retained vertex keeps its
incident edges. -/
theorem rural_boundary_chord_sector {C : Society V E} (hc : C.IsKConnected 4)
    (hnc : ¬ ∃ P Q, C.IsCross P Q) {a b : V} {e : E} (ha : a ∈ C.Ω.bar)
    (hb : b ∈ C.Ω.bar) (hab : a ≠ b) (hEdge : C.G.IsLink e a b) :
    ∃ A : Society V E, A.G ≤ C.G ∧ C.Ω.IsRestriction V(A.G) A.Ω ∧
      A.Ω.bar = closedSocietyInterval C.Ω a b ∧ A.IsKConnected 4 ∧ (¬ ∃ P Q, A.IsCross P Q) ∧
      ∀ x ∈ V(A.G) \ {a,b}, ∀ e x', C.G.IsLink e x x' → A.G.IsLink e x x' := by
  classical
  let D := deleteVertices C.G ({a,b} : Set V)
  let J := C.Ω.interval a b
  have hpoint (w : J) : w.val ∈ V(D) := ⟨C.bar_subset w.property.1.1, w.property.1.2⟩
  let X : Set V := ⋃ w : J, V(reachableComponent D w.val)
  have hXD : X ⊆ V(D) := fun x hx => by
    obtain ⟨w, hw⟩ := mem_iUnion.mp hx
    exact (reachableComponent_le D w.val).vertexSet_mono hw
  have hJX : J ⊆ X := fun w hw => mem_iUnion.mpr ⟨⟨w, hw⟩, self_mem_reachableComponent (hpoint ⟨w, hw⟩)⟩
  have hic (w : V) (hw : w ∈ X) (hwc : w ∈ C.Ω.bar) : w ∈ J := by
    by_contra hwo
    have hwD := hXD hw
    obtain ⟨u, hwu⟩ := mem_iUnion.mp hw
    have hcomp := isGraphComponent_reachableComponent (hpoint u)
    obtain ⟨T⟩ := hcomp.2.1.2 _ (self_mem_reachableComponent (hpoint u)) _ hwu
    obtain ⟨P, hP, _, _⟩ := exists_isGraphPathWithEnds_of_walk T
    have hP' := hP.mono (hcomp.1.trans (deleteVertices_le _ _))
    have hnd : Disjoint V(P) ({a,b} : Set V) := Set.disjoint_left.mpr fun x hx hxab =>
      ((hcomp.1.vertexSet_mono (hP.le.vertexSet_mono hx) : x ∈ V(D))).2 hxab
    have huv : u.val ≠ w := fun he => hwo (he ▸ u.property)
    have hwne₁ : w ≠ a := fun he => hwD.2 (Or.inl he)
    have hwne₂ : w ≠ b := fun he => hwD.2 (Or.inr he)
    have hwside := (C.Ω.mem_interval_or_interval_swap ha hb hwc hab hwne₁ hwne₂).resolve_left
      hwo
    let Q := singleEdgeSubgraph C.G e
    have hQ := (isGraphPathWithEnds_singleEdgeSubgraph hab hEdge).mono (singleEdgeSubgraph_le _ _)
    have hvQ : V(Q) = ({a,b} : Set V) := vertexSet_singleEdgeSubgraph_eq_pair hEdge
    have hu : u.val ∈ C.Ω.interval a b := u.property
    have hcross := C.Ω.crosses_iff_interval.mpr (Or.inl ⟨hu, hwside⟩)
    exact hnc ⟨_, _, hvQ.symm ▸ hnd.symm, a, b, u.val, w,
      ⟨hQ, hab, ha, hb⟩, ⟨hP', huv, hu.1.1, hwc⟩, hcross⟩
  let W := X ∪ ({a,b} : Set V)
  have hWc : W ⊆ V(C.G) := union_subset (hXD.trans (deleteVertices_le _ _).vertexSet_mono)
    (pair_subset hEdge.left_mem hEdge.right_mem)
  let F := C.G.induce W
  let H := (deleteVertices C.G X).deleteEdges E(F)
  have hF : F ≤ C.G := induce_le hWc
  have hH : H ≤ C.G := deleteEdges_le.trans (deleteVertices_le _ _)
  have hXsep {e u v} (hu : u ∈ X) (hl : C.G.IsLink e u v) : F.IsLink e u v := by
    have hv : v ∈ W := by
      by_cases hvab : v ∈ ({a,b} : Set V)
      · exact Or.inr hvab
      · apply Or.inl
        obtain ⟨w, hw⟩ := mem_iUnion.mp hu
        have hlD : D.IsLink e u v := (deleteVertices_isLink _ _).mpr ⟨hl, (hXD hu).2, hvab⟩
        exact mem_iUnion.mpr ⟨w, (mem_graphComponent_iff_of_isLink (isGraphComponent_reachableComponent (hpoint w)) hlD).mp hw⟩
    exact (induce_isLink _ _ _ _ _).mpr ⟨hl, Or.inl hu, hv⟩
  have hsep : IsGraphSeparation C.G F H := by
    refine ⟨hF, hH, ?_, ?_, disjoint_sdiff_right⟩
    · change W ∪ (V(C.G) \ X) = V(C.G)
      apply (union_subset hWc sdiff_subset).antisymm
      exact fun v hv => by_cases (fun hvx : v ∈ X => Or.inl (Or.inl hvx)) (fun h => Or.inr ⟨hv,h⟩)
    · apply (union_subset hF.edgeSet_mono hH.edgeSet_mono).antisymm
      intro e he
      by_cases heF : e ∈ E(F)
      · exact Or.inl heF
      · obtain ⟨u,v,hl⟩ := C.G.exists_isLink_of_mem_edgeSet he
        exact Or.inr ⟨(deleteVertices_isLink _ _).mpr
          ⟨hl,fun h => heF (hXsep h hl).edge_mem,fun h => heF (hXsep h hl.symm).edge_mem⟩ |>.edge_mem,heF⟩
  let A : Society V E := ⟨F, C.Ω.restrict (C.Ω.bar ∩ V(F)) inter_subset_left,
    C.finite_V.subset hF.vertexSet_mono, C.finite_E.subset hF.edgeSet_mono,
    (C.Ω.restrict_bar inter_subset_left).symm ▸ inter_subset_right⟩
  have hAbar : A.Ω.bar = C.Ω.bar ∩ V(F) := C.Ω.restrict_bar inter_subset_left
  have hAΩ : C.Ω.IsRestriction V(A.G) A.Ω :=
    ⟨hAbar, (C.Ω.isRestriction_restrict (show C.Ω.bar ∩ V(F) ⊆ C.Ω.bar from inter_subset_left)).2⟩
  have hinterval : A.Ω.bar = closedSocietyInterval C.Ω a b := by
    rw [hAbar]
    ext x
    change x ∈ C.Ω.bar ∩ W ↔ x ∈ ({a,b} : Set V) ∪ J
    constructor
    · rintro ⟨hx,h | h⟩
      · exact Or.inr (hic x h hx)
      · exact Or.inl h
    · rintro ((rfl | rfl) | h)
      · exact ⟨ha,Or.inr (Or.inl rfl)⟩
      · exact ⟨hb,Or.inr (Or.inr rfl)⟩
      · exact ⟨h.1.1, Or.inl (hJX h)⟩
  have hemp : deleteVertices C.G ∅ = C.G := by
    apply le_antisymm (deleteVertices_le _ _)
    exact ⟨fun x hx => ⟨hx, notMem_empty _⟩, fun _ _ _ h =>
      (deleteVertices_isLink _ _).mpr ⟨h, notMem_empty _, notMem_empty _⟩⟩
  have hAc : A.IsKConnected 4 := by
    apply region_connected_of_few_attachments (S := C) (B := H) (Z := ∅) (a := 0)
      hc (empty_subset _) (by decide) (hemp.symm ▸ hsep)
    · rintro x ⟨hx,h | h⟩
      · rcases (show x ∈ W from hx) with hx' | hx'
        · exact (h.2 hx').elim
        · exact hinterval.symm ▸ Or.inl hx'
      · exact hAbar.symm ▸ ⟨h,hx⟩
    · simp [regionInteriorAttachments]
  refine ⟨A,hF,hAΩ,hinterval,hAc,?_,fun x hx e y he => hXsep ?_ he⟩
  · rintro ⟨P,Q,hdis,a,b,c,d,hp,hq,horder⟩
    exact hnc ⟨P,Q,hdis,a,b,c,d,
      ⟨hp.1.mono hF,hp.2.1,hAΩ.bar_subset hp.2.2.1,hAΩ.bar_subset hp.2.2.2⟩,
      ⟨hq.1.mono hF,hq.2.1,hAΩ.bar_subset hq.2.2.1,hAΩ.bar_subset hq.2.2.2⟩,
      (hAΩ.crosses_iff.mp horder).2.2.2.2⟩
  · exact (show x ∈ W from hx.1).resolve_right hx.2

/-- The distinct neighbour count is unchanged when all incident links survive. -/
private theorem distinctNeighbour_ncard_eq_of_links_preserved {F G : Graph V E} (h : F ≤ G)
    (x : V(F)) (hlinks : ∀ e y, G.IsLink e x.val y → F.IsLink e x.val y) :
    (F.toSimpleGraph.neighborSet x).ncard =
      (G.toSimpleGraph.neighborSet ⟨x.val, h.vertexSet_mono x.property⟩).ncard := by
  let y : V(G) := ⟨x.val, h.vertexSet_mono x.property⟩
  let f : V(F) → V(G) := fun z => ⟨z.val, h.vertexSet_mono z.property⟩
  have hinj : Function.Injective f := fun _ _ he => Subtype.ext (congrArg (fun z : V(G) => z.val) he)
  have hN : f '' F.toSimpleGraph.neighborSet x = G.toSimpleGraph.neighborSet y := by
    ext z
    constructor
    · rintro ⟨w, ⟨hne, e, he⟩, rfl⟩
      exact ⟨fun h => hne (hinj h), e, he.mono h⟩
    · rintro ⟨hne, e, he⟩
      have hf := hlinks e z.val he
      let w : V(F) := ⟨z.val, hf.right_mem⟩
      exact ⟨w, ⟨fun h => hne (congrArg f h), e, hf⟩, rfl⟩
  rw [← hN, ncard_image_of_injective _ hinj]

private theorem rural_boundary_arc_peel
    {C : Society V E} (hc : C.IsKConnected 4) (hnc : ¬ ∃ P Q, C.IsCross P Q)
    {a b v : V} {L K : List V}
    (horder : C.Ω.IsClockwiseSeq (a :: (L ++ (b :: K))))
    (hbar : {x | x ∈ a :: (L ++ (b :: K))} = C.Ω.bar)
    (hv : v ∈ K) (hn : ∀ x ∈ L, ¬ C.G.Adj v x)
    {X : Set V} (hX : ∀ x ∈ X, x ∉ C.Ω.bar ∧ C.G.Adj v x)
    (hcard : X.ncard ≤ 1) (hnb : ∀ x, C.G.Adj v x → x ∈ C.Ω.bar ∪ X)
    (hi : ∀ x : V(C.G), x.val ∉ C.Ω.bar → 6 ≤ (C.G.toSimpleGraph.neighborSet x).ncard)
    (hl : ∀ x : V(C.G), x.val ∈ L → 2 ≤ (C.G.toSimpleGraph.neighborSet x).ncard) :
    ∃ (D : Society V E) (K' : List V), K'.length + 1 = K.length + X.ncard ∧
      V(D.G).ncard < V(C.G).ncard ∧ D.G ≤ C.G ∧ D.IsKConnected 4 ∧ (¬ ∃ P Q, D.IsCross P Q) ∧
      D.Ω.IsClockwiseSeq (a :: (L ++ (b :: K'))) ∧
      {x | x ∈ a :: (L ++ (b :: K'))} = D.Ω.bar ∧
      (∀ x : V(D.G), x.val ∉ D.Ω.bar → 6 ≤ (D.G.toSimpleGraph.neighborSet x).ncard) ∧
      (∀ x : V(D.G), x.val ∈ L → 2 ≤ (D.G.toSimpleGraph.neighborSet x).ncard) := by
  classical
  have hvb := horder.2.1 v (by simp [hv])
  obtain ⟨D, hDG, hcD, hncD, _, hbD, ho⟩ := rural_boundary_vertex_peel hc hnc hvb hX hcard hnb
  have hD := hDG.symm ▸ deleteVertices_le C.G {v}
  have hDlt : V(D.G).ncard < V(C.G).ncard := by
    rw [hDG]
    exact ncard_lt_ncard ⟨sdiff_subset, fun h => (h (C.bar_subset hvb)).2 (mem_singleton _)⟩ C.finite_V
  have hXfin : X.Finite := C.finite_V.subset (fun x hx => (hX x hx).2.right_mem)
  obtain ⟨P, Q, hK⟩ := List.append_of_mem hv
  subst K
  let T := a :: (L ++ (b :: (P ++ Q)))
  have old (x : V) (hx : x ∈ T) : x ∈ C.Ω.bar \ {v} := by
    have hlist : a :: (L ++ (b :: (P ++ (v :: Q)))) =
        (a :: (L ++ (b :: P))) ++ (v :: Q) := by simp
    have hx' : x ∈ (a :: (L ++ (b :: P))) ∨ x ∈ Q := by
      simpa [T, List.mem_append, List.mem_cons, or_assoc] using hx
    have hnd := List.nodup_append.mp (hlist ▸ horder.1)
    refine ⟨?_, ?_⟩
    · exact horder.2.1 x (hlist.symm ▸ List.mem_append.mpr
        (hx'.imp id (List.mem_cons_of_mem _)))
    · intro e
      have he := mem_singleton_iff.mp e
      subst x
      rcases hx' with hv | hv
      · exact hnd.2.2 v hv v List.mem_cons_self rfl
      · exact (List.nodup_cons.mp hnd.2.1).1 hv
  have keep_degree {x : V(D.G)} (hne : ¬ C.G.Adj v x.val) :
      (D.G.toSimpleGraph.neighborSet x).ncard =
        (C.G.toSimpleGraph.neighborSet ⟨x.val,hD.vertexSet_mono x.property⟩).ncard := by
    apply distinctNeighbour_ncard_eq_of_links_preserved hD x
    intro e y h
    have hx : x.val ∈ V(deleteVertices C.G {v}) := hDG ▸ x.property
    exact (congrArg (fun G => G.IsLink e x.val y) hDG).mpr
      ((deleteVertices_isLink _ _).mpr ⟨h, hx.2, fun hy => hne ⟨e, ((mem_singleton_iff.mp hy) ▸ h).symm⟩⟩)
  have int (x : V(D.G)) (hx : x.val ∉ D.Ω.bar) :
      6 ≤ (D.G.toSimpleGraph.neighborSet x).ncard := by
    have hne : x.val ≠ v :=
      (show x.val ∈ V(deleteVertices C.G {v}) from hDG ▸ x.property).2
    have hb : x.val ∉ C.Ω.bar := fun h => hx (hbD.symm ▸ Or.inl ⟨h,hne⟩)
    have hadj : ¬ C.G.Adj v x.val := fun h => hx (hbD.symm ▸
      ((hnb _ h).elim (fun h => Or.inl ⟨h,hne⟩) Or.inr))
    rw [keep_degree hadj]
    exact hi _ hb
  have root (x : V(D.G)) (hx : x.val ∈ L) : 2 ≤ (D.G.toSimpleGraph.neighborSet x).ncard := by
    rw [keep_degree (hn _ hx)]
    exact hl _ hx
  have old_sub : T.Sublist (a :: (L ++ (b :: (P ++ (v :: Q))))) := by
    exact ((List.Sublist.refl P).append (List.Sublist.cons v (List.Sublist.refl Q))).cons_cons b
      |>.append_left L |>.cons_cons a
  by_cases hxne : X.Nonempty
  · obtain ⟨w, hw⟩ := hxne
    have hxw : X = {w} := subset_antisymm
      (fun x hx => (ncard_le_one_iff hXfin).mp hcard hx hw) (singleton_subset_iff.mpr hw)
    let K' := P ++ (w :: Q)
    have hnewbar : {x | x ∈ a :: (L ++ (b :: K'))} = D.Ω.bar := by
      rw [hbD, hxw]
      ext x
      have hwf : x ∈ a :: (L ++ (b :: K')) ↔ x = w ∨ x ∈ T := by
        simp only [K', T, List.mem_cons, List.mem_append]
        tauto
      change (x ∈ a :: (L ++ (b :: K'))) ↔ _
      rw [hwf]
      constructor
      · rintro (rfl | hx)
        · exact Or.inr (mem_singleton _)
        · exact Or.inl (old x hx)
      · rintro (⟨hx, hxv⟩ | hx)
        · right
          have hx' := hbar.symm ▸ hx
          change x ∈ a :: (L ++ (b :: (P ++ (v :: Q)))) at hx'
          have hxv' : x ≠ v := hxv
          simp only [T, List.mem_cons, List.mem_append] at hx' ⊢
          tauto
        · exact Or.inl hx
    have map_old {M : List V} (hM : ∀ x ∈ M, x ∈ C.Ω.bar) :
        (M.map fun x => if x ∈ X then v else x) = M := by
      exact (List.map_congr_left (fun x hx => ite_eq_right (fun h => (hX x h).1 (hM x hx)))).trans
        (List.map_id _)
    have hmap : ((a :: (L ++ (b :: K'))).map fun x => if x ∈ X then v else x) =
        a :: (L ++ (b :: (P ++ v :: Q))) := by
      have hbmap : (a :: (L ++ (b :: P))).map (fun x => if x ∈ X then v else x) =
          (a :: (L ++ (b :: P))) := map_old (fun x hx => (old x
            (by simpa [T, List.mem_cons, List.mem_append, or_assoc] using
              (Or.inl hx : x ∈ (a :: (L ++ (b :: P))) ∨ x ∈ Q)) ).1)
      have hqmap : Q.map (fun x => if x ∈ X then v else x) = Q := map_old (fun x hx => (old x
        (by simp [T,hx])).1)
      change ((a :: (L ++ (b :: (P ++ (w :: Q))))).map fun x => if x ∈ X then v else x) = _
      simpa only [List.cons_append, List.append_assoc, List.map_append, List.map_cons, ite_eq_left hw,
        hqmap] using congrArg (fun M => M ++ v :: Q) hbmap
    have hcw := (ho _ (fun x hx => hnewbar ▸ hx)).mpr (hmap.symm ▸ horder)
    refine ⟨D,K',by simp [K',hxw],hDlt,hD,hcD,hncD,hcw,hnewbar,int,root⟩
  · have hempty : X = ∅ := not_nonempty_iff_eq_empty.mp hxne
    have hnewbar : {x | x ∈ T} = D.Ω.bar := by
      rw [hbD, hempty, union_empty]
      ext x
      constructor
      · exact old x
      · rintro ⟨hx, hxv⟩
        have hx' := hbar.symm ▸ hx
        change x ∈ a :: (L ++ (b :: (P ++ (v :: Q)))) at hx'
        have hxv' : x ≠ v := hxv
        simp only [T,List.mem_cons,List.mem_append,mem_ofPred_eq] at hx' ⊢
        tauto
    have hmap : (T.map fun x => if x ∈ X then v else x) = T := by simp [hempty]
    have hcw := (ho T (fun x hx => hnewbar ▸ hx)).mpr (hmap.symm ▸ horder.sublist old_sub)
    exact ⟨D,P ++ Q,by simp [hempty]; omega,hDlt,hD,hcD,hncD,hcw,hnewbar,int,root⟩

private theorem boundary_interval_eq_marks_in_block {S : Society V E} {a b : V} {L M : List V}
    (horder : S.Ω.IsClockwiseSeq ([a] ++ (L ++ ([b] ++ M))))
    (hbar : {v | v ∈ [a] ++ (L ++ ([b] ++ M))} = S.Ω.bar) :
    {v | v ∈ L} = S.Ω.interval a b := by
  ext v
  have hh {x y v : V} (hc : S.Ω.IsClockwise3 x v y) : v ∈ S.Ω.interval x y := by
    have h := S.Ω.isClockwise3_iff.mp hc
    exact ⟨⟨h.2.2.2.2.1, fun e => e.elim h.1.symm h.2.2.1⟩,hc⟩
  constructor
  · intro hv
    apply hh
    apply horder.sublist
    exact (List.Sublist.refl [a]).append
      ((List.singleton_sublist.mpr hv).append (List.prefix_append [b] M).sublist)
  · intro hv
    have hvL : v ∈ {v | v ∈ [a] ++ (L ++ ([b] ++ M))} := hbar.symm ▸ hv.1.1
    simp only [mem_ofPred_eq,List.mem_append,List.mem_singleton] at hvL
    rcases hvL with rfl | h | rfl | h
    · exact (hv.1.2 (Or.inl rfl)).elim
    · exact h
    · exact (hv.1.2 (Or.inr rfl)).elim
    · have hv' : S.Ω.IsClockwiseSeq [a, b, v] := horder.sublist (by
        change ([a] ++ ([b] ++ [v])).Sublist _
        simpa only [List.nil_append] using (List.Sublist.refl [a]).append
          ((List.nil_sublist L).append ((List.Sublist.refl [b]).append (List.singleton_sublist.mpr h))))
      have hz : v ∈ S.Ω.interval b a := hh (CyclicPerm.isClockwise3_rotate hv')
      exact (Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _) hv hz).elim

private theorem clockwise_chord_sectors_of_split_cap {S : Society V E} {a b x v : V}
    {L₁ L₂ K₁ K₂ : List V}
    (ho : S.Ω.IsClockwiseSeq (a :: (L₁ ++ x :: (L₂ ++ b :: (K₁ ++ v :: K₂)))))
    (hbar : {w | w ∈ a :: (L₁ ++ x :: (L₂ ++ b :: (K₁ ++ v :: K₂)))} = S.Ω.bar) :
    S.Ω.IsClockwiseSeq (a :: (L₁ ++ x :: (v :: K₂))) ∧
    S.Ω.IsClockwiseSeq (x :: (L₂ ++ b :: (K₁ ++ [v]))) ∧
    {w | w ∈ K₂ ++ [a] ++ L₁} = S.Ω.interval v x ∧
    {w | w ∈ L₂ ++ (b :: K₁)} = S.Ω.interval x v := by
  have hx : S.Ω.IsClockwiseSeq ([x] ++ ((L₂ ++ b :: K₁) ++ ([v] ++ (K₂ ++ [a] ++ L₁)))) := by
    have h : S.Ω.IsClockwiseSeq
        (([a] ++ L₁) ++ ([x] ++ ((L₂ ++ b :: K₁) ++ ([v] ++ K₂)))) := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using ho
    simpa only [List.append_assoc] using h.append_comm
  have hv : S.Ω.IsClockwiseSeq
      ([v] ++ ((K₂ ++ [a] ++ L₁) ++ ([x] ++ (L₂ ++ b :: K₁)))) := by
    have h : S.Ω.IsClockwiseSeq
        (([a] ++ L₁ ++ [x] ++ (L₂ ++ b :: K₁)) ++ ([v] ++ K₂)) := by
      simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using ho
    simpa only [List.append_assoc] using h.append_comm
  refine ⟨?_, ?_, boundary_interval_eq_marks_in_block hv ?_, boundary_interval_eq_marks_in_block hx ?_⟩
  · apply ho.sublist
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      (List.Sublist.refl ([a] ++ L₁ ++ [x])).append
        (List.suffix_append (L₂ ++ b :: K₁) ([v] ++ K₂)).sublist
  · apply hx.sublist
    simpa only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] using
      (List.prefix_append ([x] ++ (L₂ ++ b :: K₁) ++ [v]) (K₂ ++ [a] ++ L₁)).sublist
  · rw [← hbar]
    ext w
    simp only [mem_ofPred_eq, List.mem_append, List.mem_cons]
    tauto
  · rw [← hbar]
    ext w
    simp only [mem_ofPred_eq, List.mem_append, List.mem_cons]
    tauto


set_option maxHeartbeats 500000 in
/-- Peeling or splitting at a low-degree complementary mark bounds a chordless
boundary arc by the length of its complement. -/
theorem rural_boundary_arc_length_le
    {C : Society V E} (hc : C.IsKConnected 4) (hnc : ¬ ∃ P Q, C.IsCross P Q)
    {a b : V} {L K : List V}
    (horder : C.Ω.IsClockwiseSeq (a :: (L ++ b :: K)))
    (hbar : {v | v ∈ a :: (L ++ b :: K)} = C.Ω.bar)
    (hi : ∀ x : V(C.G), x.val ∉ C.Ω.bar → 6 ≤ (C.G.toSimpleGraph.neighborSet x).ncard)
    (hl : ∀ x : V(C.G), x.val ∈ L → 2 ≤ (C.G.toSimpleGraph.neighborSet x).ncard)
    (hchord : ∀ x ∈ a :: (L ++ [b]), ∀ y ∈ a :: (L ++ [b]), x ≠ y → ¬ C.G.Adj x y) :
    L.length ≤ K.length := by
  classical
  generalize hm : V(C.G).ncard = m
  induction m using Nat.strong_induction_on generalizing C a b L K with
  | h m ih =>
    by_cases hnil : L = []
    · simp [hnil]
    have h3 : 3 ≤ C.Ω.bar.ncard := by
      let W := a :: (L ++ b :: K)
      have hw : C.Ω.bar = (W.toFinset : Set V) := by
        rw [← hbar]
        ext x
        exact List.mem_toFinset.symm
      rw [hw, ncard_coe_finset, List.toFinset_card_of_nodup horder.1]
      have hpos : 0 < L.length := by
        cases L with
        | nil => exact (hnil rfl).elim
        | cons => simp
      simp only [List.length_cons, List.length_append]
      omega
    obtain ⟨v,hv,Y,hY,hYG,hnear⟩ := exists_boundary_peel_vertex_of_chordless_arc
      (rural_of_no_cross hc hnc) h3 L K horder hbar hchord hl hi
    have hvbar : v ∈ C.Ω.bar := horder.2.1 v (by simp [hv])
    have hvL : v ∉ L := by
      intro h
      have hnd := List.nodup_append.mp (List.nodup_cons.mp horder.1).2
      exact hnd.2.2 v h v (List.mem_cons_of_mem _ hv) rfl
    have outside {x : V} (hx : x ∈ L) : x ∉ ({a,b} ∪ {z | z ∈ K} : Set V) := by
      have hn := List.nodup_cons.mp horder.1
      have nd := List.nodup_append.mp hn.2
      rintro ((rfl | rfl) | h)
      · exact hn.1 (List.mem_append_left _ hx)
      · exact nd.2.2 x hx x List.mem_cons_self rfl
      · exact nd.2.2 x hx x (List.mem_cons_of_mem _ h) rfl
    have hYfin := C.finite_V.subset hYG
    by_cases hhit : ∃ x ∈ L, C.G.Adj v x
    · obtain ⟨x,hx,e,he⟩ := hhit
      have hxv : x ≠ v := fun h => hvL (h ▸ hx)
      have hxY := (hnear x hxv ⟨e,he⟩).resolve_left (outside hx)
      have hYs : Y = {x} := subset_antisymm
        (fun y hy => (ncard_le_one_iff hYfin).mp hY hy hxY) (singleton_subset_iff.mpr hxY)
      have hxbar : x ∈ C.Ω.bar := horder.2.1 x (by simp [hx])
      have neighbour (y : V) (hy : C.G.Adj v y) : y ∈ C.Ω.bar := by
        by_cases h : y = v
        · exact h.symm ▸ hvbar
        rcases hnear y h hy with (hh | hh) | hh
        · rcases hh with rfl | rfl
          · exact horder.2.1 _ (by simp)
          · exact horder.2.1 _ (by simp)
        · exact horder.2.1 _ (by simp [show y ∈ K from hh])
        · exact (mem_singleton_iff.mp (hYs ▸ hh)).symm ▸ hxbar
      have no_other (y : V) (hy : y ∈ L) (hxy : y ≠ x) : ¬ C.G.Adj v y := fun hadj =>
        hxy (mem_singleton_iff.mp (hYs ▸ (hnear y (fun h => hvL (h ▸ hy)) hadj).resolve_left (outside hy)))
      obtain ⟨L₁,L₂,hLs⟩ := List.append_of_mem hx
      obtain ⟨K₁,K₂,hKs⟩ := List.append_of_mem hv
      have hord : C.Ω.IsClockwiseSeq
          (a :: (L₁ ++ x :: (L₂ ++ b :: (K₁ ++ v :: K₂)))) := by
        simpa [hLs,hKs,List.append_assoc] using horder
      have hfull : {w | w ∈ a :: (L₁ ++ x :: (L₂ ++ b :: (K₁ ++ v :: K₂)))} = C.Ω.bar := by
        simpa [hLs,hKs,List.append_assoc] using hbar
      obtain ⟨Aclock, Bclock, int₁, int₂⟩ := clockwise_chord_sectors_of_split_cap hord hfull
      obtain ⟨A,hAG,hAΩ,hAb,hAc,hAnc,hAlinks⟩ :=
        rural_boundary_chord_sector hc hnc hvbar hxbar hxv.symm he
      obtain ⟨B,hBG,hBΩ,hBb,hBc,hBnc,hBlinks⟩ :=
        rural_boundary_chord_sector hc hnc hxbar hvbar hxv he.symm
      have Ab : {w | w ∈ a :: (L₁ ++ x :: (v :: K₂))} = A.Ω.bar := by
        rw [hAb,closedSocietyInterval,← int₁]
        ext w
        simp only [mem_ofPred_eq,List.mem_cons,List.mem_append,mem_union,mem_insert_iff,mem_singleton_iff]
        tauto
      have Bb : {w | w ∈ x :: (L₂ ++ b :: (K₁ ++ [v]))} = B.Ω.bar := by
        rw [hBb,closedSocietyInterval,← int₂]
        ext w
        simp only [mem_ofPred_eq,List.mem_cons,List.mem_append,mem_union,mem_insert_iff,mem_singleton_iff]
        tauto
      have Aord : A.Ω.IsClockwiseSeq (a :: (L₁ ++ x :: (v :: K₂))) :=
        hAΩ.isClockwiseSeq_iff.mpr ⟨fun w hw => Ab ▸ hw,Aclock⟩
      have Bord : B.Ω.IsClockwiseSeq (x :: (L₂ ++ b :: (K₁ ++ [v]))) :=
        hBΩ.isClockwiseSeq_iff.mpr ⟨fun w hw => Bb ▸ hw,Bclock⟩
      have close (D : Society V E) (hDG : D.G ≤ C.G) (hDΩ : C.Ω.IsRestriction V(D.G) D.Ω)
          (hcD : D.IsKConnected 4) (hncD : ¬ ∃ P Q, D.IsCross P Q)
          (links : ∀ w ∈ V(D.G) \ ({v,x} : Set V), ∀ e t, C.G.IsLink e w t → D.G.IsLink e w t)
          {s t : V} {L' K' : List V}
          (hK' : v ∈ K') (hL' : L'.Sublist L)
          (hL'x : x ∉ L') (hord' : D.Ω.IsClockwiseSeq (s :: (L' ++ t :: K')))
          (hbar' : {w | w ∈ s :: (L' ++ t :: K')} = D.Ω.bar)
          (hsubset : (s :: (L' ++ [t])).Sublist (a :: (L ++ [b]))) :
          L'.length + 1 ≤ K'.length := by
        have hI' (w : V(D.G)) (hw : w.val ∉ D.Ω.bar) : 6 ≤ (D.G.toSimpleGraph.neighborSet w).ncard := by
          have hwb : w.val ∉ C.Ω.bar := fun h => hw (hDΩ.1.symm ▸ ⟨h,w.property⟩)
          have hwne : w.val ∉ ({v,x} : Set V) := fun h =>
            h.elim (fun h => hwb (h ▸ hvbar)) (fun h => hwb (h ▸ hxbar))
          rw [distinctNeighbour_ncard_eq_of_links_preserved hDG w (links w ⟨w.property,hwne⟩)]
          exact hi _ hwb
        have hR' (w : V(D.G)) (hw : w.val ∈ L') : 2 ≤ (D.G.toSimpleGraph.neighborSet w).ncard := by
          have hwL := hL'.subset hw
          have hwne : w.val ∉ ({v,x} : Set V) := fun h =>
            h.elim (fun h => hvL (h ▸ hwL)) (fun h => hL'x (h ▸ hw))
          rw [distinctNeighbour_ncard_eq_of_links_preserved hDG w (links w ⟨w.property,hwne⟩)]
          exact hl _ hwL
        have hnbD (w : V) (hw : D.G.Adj v w) : w ∈ D.Ω.bar ∪ (∅ : Set V) :=
          Or.inl (hDΩ.1.symm ▸ ⟨neighbour _ (hw.mono hDG),hw.right_mem⟩)
        obtain ⟨E, M, hlen, hlt, hED, hec, henc, heord, heb, hei, hel⟩ :=
          rural_boundary_arc_peel hcD hncD hord' hbar' hK'
            (fun w hw hadj => no_other w (hL'.subset hw) (fun h => hL'x (h ▸ hw)) (hadj.mono hDG))
            (fun _ h => (notMem_empty _ h).elim) (by simp) hnbD hI' hR'
        have hsmall : V(E.G).ncard < m := hlt.trans_le ((ncard_le_ncard hDG.vertexSet_mono C.finite_V).trans_eq hm)
        have hlen' := ih _ hsmall hec henc heord heb hei hel
          (fun u hu w hw hn hadj => hchord u (hsubset.subset hu) w (hsubset.subset hw)
            hn (hadj.mono (hED.trans hDG))) rfl
        simpa using (show L'.length + 1 ≤ K'.length + (∅ : Set V).ncard by omega)
      have hLnd : (L₁ ++ x :: L₂).Nodup :=
        hLs ▸ (List.nodup_append.mp (List.nodup_cons.mp horder.1).2).1
      have hxx₁ : x ∉ L₁ := fun h =>
        (List.nodup_append.mp hLnd).2.2 x h x List.mem_cons_self rfl
      have hxx₂ : x ∉ L₂ := (List.nodup_cons.mp (List.nodup_append.mp hLnd).2.1).1
      have hL₁ : L₁.Sublist L := hLs.symm ▸ (List.prefix_append L₁ (x :: L₂)).sublist
      have hL₂ : L₂.Sublist L := hLs.symm ▸
        (List.nil_sublist L₁).append ((List.Sublist.refl L₂).cons x)
      have hs₁ : (a :: (L₁ ++ [x])).Sublist (a :: (L ++ [b])) := by
        rw [hLs]
        exact (by
          simpa only [List.append_assoc,List.cons_append,List.nil_append] using
            (List.prefix_append (a :: (L₁ ++ [x])) (L₂ ++ [b])).sublist)
      have hs₂ : (x :: (L₂ ++ [b])).Sublist (a :: (L ++ [b])) := by
        rw [hLs]
        exact (by
          simpa only [List.append_assoc,List.cons_append] using
            (List.suffix_append (a :: L₁) (x :: (L₂ ++ [b]))).sublist)
      have hlen₁ := close A hAG hAΩ hAc hAnc hAlinks (by simp : v ∈ v :: K₂)
        hL₁ hxx₁ Aord Ab hs₁
      have hlen₂ := close B hBG hBΩ hBc hBnc (fun w hw => hBlinks w
        ⟨hw.1,by simpa only [pair_comm x v] using hw.2⟩)
        (by simp : v ∈ K₁ ++ [v]) hL₂ hxx₂ Bord Bb hs₂
      rw [hLs,hKs]
      simp only [List.length_append,List.length_cons,List.length_nil] at hlen₁ hlen₂ ⊢
      omega
    · let X := {x | x ∈ Y ∧ x ∉ C.Ω.bar ∧ C.G.Adj v x}
      have hX (x : V) (hx : x ∈ X) : x ∉ C.Ω.bar ∧ C.G.Adj v x := hx.2
      have hXu : X.ncard ≤ 1 := (ncard_le_ncard (show X ⊆ Y from fun _ h => h.1) hYfin).trans hY
      have hnb (x : V) (hx : C.G.Adj v x) : x ∈ C.Ω.bar ∪ X := by
        by_cases hb : x ∈ C.Ω.bar
        · exact Or.inl hb
        have hne : x ≠ v := fun h => hb (h.symm ▸ hvbar)
        have h := (hnear x hne hx).resolve_left (fun h => hb (horder.2.1 x (by
          rcases h with (rfl | rfl) | hk
          · simp
          · simp
          · simp [show x ∈ K from hk])))
        exact Or.inr ⟨h,hb,hx⟩
      obtain ⟨D,K',hlen,hsmall,hDG,hcD,hncD,hord,hb,hiD,hlD⟩ :=
        rural_boundary_arc_peel hc hnc horder hbar hv (by simpa using hhit) hX hXu hnb hi hl
      have hsmall' : V(D.G).ncard < m := hsmall.trans_eq hm
      have hlen' := ih _ hsmall' hcD hncD hord hb hiD hlD
        (fun u hu w hw hn hadj => hchord u hu w hw hn (hadj.mono hDG)) rfl
      omega

/-- Disjoint strict bumps in a chordless rural cap use at most half the
exceptional boundary size plus one. -/
theorem strict_bump_packing_le_of_chordless_rural_boundary_arc
    {S C : Society V E} {B : Graph V E}
    (hc : S.IsKConnected 6)
    (hmin : ∀ W N, IsPlanarTruncation S W N → HasOrderedTruncationLinkage S W →
      V(S.G).ncard ≤ V(W.G).ncard)
    (hs : IsGraphSeparation S.G C.G B) (hcc : C.IsKConnected 4) (hr : C.IsRuralSociety)
    {L K : List V} (horder : C.Ω.IsClockwiseSeq (L ++ K))
    (hbar : {x | x ∈ L ++ K} = C.Ω.bar)
    (hSbar : S.Ω.bar ∩ V(C.G) ⊆ C.Ω.bar) (hL : {x | x ∈ L} ⊆ S.Ω.bar)
    (hB : V(C.G) ∩ V(B) ⊆ {x | x ∈ K})
    (hchord : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ C.G.Adj x y)
    {m : ℕ} (P : Fin m → Graph V E) (a b : Fin m → V)
    (hbump : ∀ i, IsBump C (P i) (a i) (b i) ∧ Disjoint V(P i) {x | x ∈ K})
    (hdis : Pairwise fun i j => Disjoint V(P i) V(P j)) :
    2 * m ≤ K.length + 2 := by
  classical
  let F := {x ∈ {x | x ∈ L} | ∃ y, y ≠ x ∧ y ∉ {w | w ∈ K} ∧ C.G.Adj x y}
  have hLK : Disjoint ({x | x ∈ L} : Set V) {x | x ∈ K} :=
    Set.disjoint_left.mpr fun x hx hk => (List.nodup_append.mp horder.1).2.2 x hx x hk rfl
  have hCbar : C.Ω.bar = {x | x ∈ L} ∪ {x | x ∈ K} := by
    rw [← hbar]
    ext x
    exact List.mem_append
  obtain ⟨D, hDG, hDΩ, _, hDb, hDc, hDnc, hDi, hDL⟩ :=
    rural_cap_prune_inactive_roots hc hmin hs hcc hr hLK hCbar hSbar hL hB hchord
  change D.Ω.bar = F ∪ {x | x ∈ K} at hDb
  have active {x y : V} {T : Graph V E} (hp : IsBump C T x y)
      (hn : Disjoint V(T) {w | w ∈ K}) : x ∈ F := by
    have hx := (hCbar ▸ hp.1.2.2.1 : x ∈ {w | w ∈ L} ∪ {w | w ∈ K}).resolve_right
      (fun h => Set.disjoint_left.mp hn hp.1.1.left_mem h)
    obtain ⟨e, he, hw⟩ := hp.1.1.exists_inc_of_mem_of_ne hp.1.2.1 hp.1.1.left_mem
    obtain ⟨w, hw⟩ := hw
    have hne : w ≠ x := fun h => hp.1.1.not_isLoopAt he x ((show T.IsLink e x x from h ▸ hw).mono hp.1.1.le)
    exact ⟨hx,w,hne,fun h => Set.disjoint_left.mp hn hw.right_mem h,⟨e,hw.mono hp.1.1.le⟩⟩
  have aF (i : Fin m) : a i ∈ F := active (hbump i).1 (hbump i).2
  have bF (i : Fin m) : b i ∈ F := active
    ⟨(hbump i).1.1.symm C,(hbump i).1.2.trans (pair_comm _ _).subset⟩ (hbump i).2
  let f : Fin m ⊕ Fin m → V := Sum.elim a b
  have hf : Function.Injective f := by
    intro i j he
    rcases i with i | i <;> rcases j with j | j
    · have h : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hdis hn) (hbump i).1.1.1.left_mem
          ((show a i = a j from he).symm ▸ (hbump j).1.1.1.left_mem)
      exact congrArg Sum.inl h
    · by_cases h : i = j
      · subst j
        exact ((hbump i).1.1.2.1 he).elim
      · exact (Set.disjoint_left.mp (hdis h) (hbump i).1.1.1.left_mem
          ((show a i = b j from he).symm ▸ (hbump j).1.1.1.right_mem)).elim
    · by_cases h : i = j
      · subst j
        exact ((hbump i).1.1.2.1 he.symm).elim
      · exact (Set.disjoint_left.mp (hdis h) (hbump i).1.1.1.right_mem
          ((show b i = a j from he).symm ▸ (hbump j).1.1.1.left_mem)).elim
    · have h : i = j := by
        by_contra hn
        exact Set.disjoint_left.mp (hdis hn) (hbump i).1.1.1.right_mem
          ((show b i = b j from he).symm ▸ (hbump j).1.1.1.right_mem)
      exact congrArg Sum.inr h
  have hcount : 2 * m ≤ F.ncard := by
    have hfin : F.Finite := C.Ω.finite_bar.subset (fun w hw => hCbar.symm ▸ Or.inl hw.1)
    have hle := ncard_le_ncard (show range f ⊆ F by
      rintro _ ⟨i,rfl⟩
      rcases i with i | i
      · exact aF i
      · exact bF i) hfin
    rw [ncard_range_of_injective hf, Nat.card_eq_fintype_card, Fintype.card_sum, Fintype.card_fin] at hle
    omega
  let L' := L.filter fun w => decide (w ∈ F)
  have hsub : L'.Sublist L := List.filter_sublist
  have hLF : {x | x ∈ L'} = F := by
    ext x
    simp only [mem_ofPred_eq,L',List.mem_filter,decide_eq_true_eq]
    exact and_iff_right_of_imp (fun h => h.1)
  have hlen : L'.length = F.ncard := by
    have snd := hsub.nodup (List.nodup_append.mp horder.1).1
    rw [← hLF,show {x | x ∈ L'} = (L'.toFinset : Set V) by ext x; simp,
      ncard_coe_finset,List.toFinset_card_of_nodup snd]
  have hor' : D.Ω.IsClockwiseSeq (L' ++ K) := by
    refine hDΩ.isClockwiseSeq_iff.mpr ⟨?_,horder.sublist (hsub.append_right K)⟩
    intro x hx
    rw [hDb]
    exact (List.mem_append.mp hx).imp (fun h => hLF ▸ h) id
  have hb' : {x | x ∈ L' ++ K} = D.Ω.bar := by
    rw [hDb,← hLF]
    ext x
    exact List.mem_append
  by_cases hm : m = 0
  · simp [hm]
  have hn : 2 ≤ L'.length := by omega
  have hdecomp : ∃ u v I, L' = u :: (I ++ [v]) := by
    cases eq : L' with
    | nil => simp [eq] at hn
    | cons u T =>
      cases T using List.reverseRecOn with
      | nil => simp [eq] at hn
      | append_singleton I v => exact ⟨u,v,I,rfl⟩
  obtain ⟨u,v,I,hEq⟩ := hdecomp
  have hle := rural_boundary_arc_length_le hDc hDnc
    (by simpa only [hEq,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using hor')
    (by simpa only [hEq,List.cons_append,List.append_assoc,List.singleton_append,List.nil_append] using hb') hDi
    (fun x hx => hDL _ (show x.val ∈ F from
      (congrArg (fun D : Set V => x.val ∈ D) hLF).mp
        (show x.val ∈ L' from hEq.symm ▸ by simp [hx])))
    (fun x hx y hy hne hadj => hchord _ (hsub.subset (hEq.symm ▸ hx))
      _ (hsub.subset (hEq.symm ▸ hy)) hne (hadj.mono (hDG.symm ▸ deleteVertices_le C.G _)))
  rw [hEq] at hlen
  simp only [List.length_cons,List.length_append,List.length_nil] at hlen
  omega

end Paper2.ExtKNTW18
