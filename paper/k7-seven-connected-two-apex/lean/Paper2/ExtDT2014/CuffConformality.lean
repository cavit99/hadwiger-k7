module

public import Paper2.ExtDT2014.CellTangle
public import Paper2.ExtDT2014.CappedSkeleton
import Paper2.Basic
import GraphMinor.GM11.RadialChord
import GraphMinor.GM12.Induced
import GraphMinor.GM17.CellPartitionFace
import GraphMinor.GM17.Section6
import GraphMinor.GM17.Section8Proved
import GraphMinor.GM17.Section9bProved
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Hypergraph GraphMinor.Surface

variable {V E : Type} {G : Hypergraph V E}

/-- The host orientation is forced if the large side of the cell
separation has all its roots in the host's large side apart from a bounded
set. The attachment budget includes the cuff bags of the cell separator. -/
theorem host_orientation_of_cell_tangle_with_cuffs (π : Portrayal G)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ m p : ℕ}
    (hT : IsTangle G θ T) (hcentral : π.IsCentral T) (hw : π.warp ≤ p) (hθ : 2 ≤ θ)
    (hnode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    {C D : Hypergraph π.S (Set π.S)} (hCD : (C, D) ∈ portrayalCellTangle π T m)
    {A B : Hypergraph V E} (hsep : G.IsSeparation A B) (hord : separationOrder A B < θ)
    {W : Set V} (hW : W ⊆ G.vertexSet)
    (hbudget : separationOrder A B + separationOrder C D + separationOrder C D * p +
      W.ncard + 2 * p < θ)
    (hroot : ∀ n ∈ D.vertexSet, π.nodeVertex n ∈ B.vertexSet ∪ W) :
    (A, B) ∈ T := by
  rcases hT.axiom1 hsep hord with h | h
  · exact h
  exfalso
  let : T2Space π.S := π.isSurface.2.1
  let X := C.vertexSet ∩ D.vertexSet
  let Y := X ∩ bd π.S
  let I := π.cellsUnion C.edgeSet
  have hC (c : Set π.S) (hc : c ∈ C.edgeSet) : c ∈ π.Γ.C := hCD.1.left_le.edgeSet_subset hc
  have hD (c : Set π.S) (hc : c ∈ D.edgeSet) : c ∈ π.Γ.C := hCD.1.right_le.edgeSet_subset hc
  have hCe {c n} (hc : c ∈ C.edgeSet) (hn : n ∈ tilde c) : n ∈ C.vertexSet :=
    C.vertex_mem_of_inc ((inc_iff_of_le hCD.1.left_le hc).2 ⟨hC c hc, hn⟩)
  have hDe {c n} (hc : c ∈ D.edgeSet) (hn : n ∈ tilde c) : n ∈ D.vertexSet :=
    D.vertex_mem_of_inc ((inc_iff_of_le hCD.1.right_le hc).2 ⟨hD c hc, hn⟩)
  have hX : X ⊆ π.Γ.N := inter_subset_left.trans hCD.1.left_le.vertexSet_subset
  have hXf : X.Finite := C.vertexSet_finite.inter_of_left _
  have hcross (c : Set π.S) (hc : c ∈ C.edgeSet) (d : Set π.S) (hd : d ∈ D.edgeSet) :
      tilde c ∩ tilde d ⊆ X :=
    fun _ hn => ⟨hCe hc hn.1, hDe hd hn.2⟩
  obtain ⟨hIs, hIcard⟩ :=
    cellPartition_separation_order π hw hCD.1.edgeSet_union
      (disjoint_iff_inter_eq_empty.mpr hCD.1.edgeSet_inter_eq) hXf hcross
      (Y := Y) (inter_subset_inter_left _ hX) (fun c hc d hd hb _ n hn => by
        obtain ⟨a, b, _, he, _, _, ha, hb'⟩ := π.Γ.border_cell_exists_ends (hC c hc) hb
        exact ⟨hcross c hc d hd hn, pair_subset ha.2 hb'.2 (he ▸ hn.1)⟩)
  have hYcard : Y.ncard ≤ X.ncard := ncard_le_ncard inter_subset_left hXf
  have hIatt : (attachments G I).ncard ≤ separationOrder C D + separationOrder C D * p :=
    (ncard_attachments_le_separationOrder hIs).trans (hIcard.trans
      (Nat.add_le_add_left (Nat.mul_le_mul_right p hYcard) _))
  let U := B ∪ I
  have hUle : U ≤ G := union_le hsep.right_le (π.cellsUnion_le _)
  have hUB : (attachments G B).ncard ≤ separationOrder A B := by
    rw [separationOrder_comm]
    exact ncard_attachments_le_separationOrder hsep.symm
  have hUatt : (attachments G U).ncard ≤
      separationOrder A B + (separationOrder C D + separationOrder C D * p) := by
    exact (ncard_le_ncard attachments_union_subset
      (attachments_finite.union attachments_finite)).trans
      ((ncard_union_le _ _).trans (Nat.add_le_add hUB hIatt))
  obtain ⟨U', hU⟩ := IsSmallWrt.union hT ⟨A, h⟩ hCD.2.2 (hUatt.trans_lt (by omega))
  let P := addVertices G U W hW
  have hPle : P ≤ G := addVertices_le hUle hW
  have hfatt : attachments G P ⊆ attachments G U ∪ W := by
    rintro x ⟨hx | hx, e, he, hxe⟩
    · exact Or.inl ⟨hx, e, he, hxe⟩
    · exact Or.inr hx
  have hPatt : (attachments G P).ncard < θ - 2 * p := by
    have hPcard := (ncard_le_ncard hfatt (attachments_finite.union (G.vertexSet_finite.subset hW))).trans
      (ncard_union_le _ _)
    omega
  have hPA : IsSmallWrt T P := by
    refine ⟨complSubhypergraph G P, theorem_2_9_proof hT hU
      (isSeparation_complSubhypergraph hPle) ?_ (Or.inr (Or.inr ⟨hθ, subset_rfl⟩))⟩
    rw [separationOrder_complSubhypergraph]
    omega
  apply theorem_4_3_proof hT π hcentral hw
  refine ⟨P, hPA, hPatt, ?_⟩
  intro n hn
  by_cases hnD : n ∈ D.vertexSet
  · exact (hroot n hnD).elim (fun hx => Or.inl (Or.inl hx)) Or.inr
  · obtain ⟨c, hc, hnc⟩ := hnode n (π.domγ_subset hn)
    have hcC : c ∈ C.edgeSet :=
      ((hCD.1.edgeSet_union.symm ▸ hc : c ∈ C.edgeSet ∪ D.edgeSet)).resolve_right
        (fun h => hnD (hDe h hnc))
    exact Or.inl (Or.inr ((π.cellGraph_le_cellsUnion hcC hc).vertexSet_subset (π.p2 c hc n ⟨hnc, hn⟩)))

private theorem walk_support_subset_vertices {H : Hypergraph V E} {u v : V}
    (hu : u ∈ H.vertexSet) (P : H.skeleton.Walk u v) :
    {x | x ∈ P.support} ⊆ H.vertexSet := by
  induction P with
  | nil =>
    intro z hz
    simp only [SimpleGraph.Walk.support_nil, mem_ofPred_eq, List.mem_cons, List.not_mem_nil,
      or_false] at hz
    exact hz ▸ hu
  | @cons u w v hw P ih =>
    intro x hx
    change x ∈ u :: P.support at hx
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hu
    · obtain ⟨_, _, _, hw⟩ := hw
      exact ih (H.vertex_mem_of_inc hw) hx

private theorem disjoint_paths_end_range {K : SimpleGraph V} {X Y : Set V} {k : ℕ}
    (L : Fin k → PathFromTo K X Y)
    (hdis : Pairwise fun i j => Disjoint {x | x ∈ (L i).walk.support} {x | x ∈ (L j).walk.support})
    (f : Fin k → V) (hf : ∀ i, f i ∈ (L i).walk.support)
    {Z : Set V} (hZ : Z.Finite) (hcard : Z.ncard = k) (hEnd : ∀ i, f i ∈ Z) :
    range f = Z := by
  have hinj : Function.Injective f := by
    intro i j hij
    by_contra hne
    exact disjoint_left.mp (hdis hne) (hf i) (hij.symm ▸ hf j)
  apply eq_of_subset_of_ncard_le (range_subset_iff.mpr hEnd) _ hZ
  rw [hcard, ← image_univ, ncard_image_of_injective _ hinj, ncard_univ, Nat.card_fin]

/-- A border cell whose ends have no common internal cell has a root-to-root
path whose internal vertices belong to no other portrayal cell. -/
theorem exists_border_cell_path_avoiding_other_cells (π : Portrayal G)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p : ℕ}
    (hT : IsTangle G θ T) (htrue : π.IsTrue T)
    (hred : π.IsRedundant T θ (2 * p + 3)) (hw : π.warp ≤ p) (hθ : 4 * p + 5 < θ)
    {Θ c : Set π.S} (hΘ : Θ ∈ cuffs π.S) (hc : c ∈ π.Γ.C) (hcΘ : (c ∩ Θ).Nonempty)
    {u v : π.S} (hu : u ∈ tilde c) (hv : v ∈ tilde c) (huv : u ≠ v)
    (hno : ¬ ∃ q ∈ π.Γ.C, ¬ (q ∩ bd π.S).Nonempty ∧ tilde c ⊆ tilde q) :
    ∃ P : PathFromTo (π.cellGraph c).skeleton {π.nodeVertex u} {π.nodeVertex v},
      ∀ z ∈ P.walk.support, z ≠ π.nodeVertex u → z ≠ π.nodeVertex v → z ∉ π.otherVertices c := by
  let : T2Space π.S := π.isSurface.2.1
  have hdom := theorem_8_4_proof hT π htrue hred hw hθ
  have hcb := hcΘ.mono (inter_subset_inter_right _ (GM17.cuff_subset hΘ))
  have hLoc := π.Γ.border_cell_subset_cuff hc hΘ hcΘ
  have huBd : u ∈ π.Γ.N ∩ bd π.S :=
    ⟨(hLoc.2.2.2.1 hu).1, GM17.cuff_subset hΘ (hLoc.2.2.2.1 hu).2⟩
  have hvBd : v ∈ π.Γ.N ∩ bd π.S :=
    ⟨(hLoc.2.2.2.1 hv).1, GM17.cuff_subset hΘ (hLoc.2.2.2.1 hv).2⟩
  obtain ⟨hcu, hcv, _, _, L, hdis, _, hcases⟩ :=
    GM17.theorem_9_8_proof hT π htrue hred hw hθ hΘ hc hcΘ hu hv huv
  obtain ⟨P, hPL⟩ := hcases.resolve_right (fun ⟨q, hq, hqb, _, hsub⟩ =>
    hno ⟨q, hq, hqb, hsub⟩)
  have hrange₁ := disjoint_paths_end_range L hdis (fun i => (L i).first)
    (fun i => (L i).walk.start_mem_support) (π.borderSet_finite huBd) hcu (fun i => (L i).first_mem)
  have hrange₂ := disjoint_paths_end_range L hdis (fun i => (L i).last)
    (fun i => (L i).walk.end_mem_support) (π.borderSet_finite hvBd) hcv (fun i => (L i).last_mem)
  have hends : tilde c = {u, v} := (eq_of_subset_of_ncard_le (pair_subset hu hv)
    (by rw [(π.Γ.border_cell c hc hcb).1, ncard_pair huv]) (π.Γ.finite_tilde_cell hc)).symm
  have hfirst : P.first ∈ (π.cellGraph c).vertexSet :=
    (mem_singleton_iff.mp P.first_mem).symm ▸ π.p2 c hc u ⟨hu, hdom.symm ▸ huBd.1⟩
  refine ⟨P, fun z hz hzu hzv hother => ?_⟩
  obtain ⟨w, hw, hzW⟩ := π.p6_borderPlus hc hcb (walk_support_subset_vertices hfirst P.walk hz) hother
  rcases (hends ▸ hw : w ∈ ({u, v} : Set π.S)) with rfl | rfl
  · rcases hzW with hzu' | ⟨_, heq⟩
    · obtain ⟨i, rfl⟩ := hrange₁.symm ▸ hzu'
      exact disjoint_left.mp (hPL i) hz (L i).walk.start_mem_support
    · exact hzu heq
  · rcases hzW with hzv' | ⟨_, heq⟩
    · obtain ⟨i, rfl⟩ := hrange₂.symm ▸ hzv'
      exact disjoint_left.mp (hPL i) hz (L i).walk.end_mem_support
    · exact hzv heq

/-- The subhypergraph with the given vertex and edge sets and inherited
incidence. Every retained edge has all its ends in the vertex set. -/
def hypergraphPart {V E : Type} (G : Hypergraph V E)
    (U : Set V) (F : Set E) (hU : U ⊆ G.vertexSet) (hF : F ⊆ G.edgeSet)
    (hends : ∀ e ∈ F, G.ends e ⊆ U) : Hypergraph V E where
  vertexSet := U
  edgeSet := F
  Inc e v := e ∈ F ∧ G.Inc e v
  vertex_mem_of_inc e _ h := hends e h.1 h.2
  edge_mem_of_inc _ _ h := h.1
  vertexSet_finite := G.vertexSet_finite.subset hU
  edgeSet_finite := G.edgeSet_finite.subset hF

/-- The incidence inherited by the specified part agrees with the host. -/
theorem hypergraphPart_le {V E : Type} (G : Hypergraph V E)
    (U : Set V) (F : Set E) (hU : U ⊆ G.vertexSet) (hF : F ⊆ G.edgeSet)
    (hends : ∀ e ∈ F, G.ends e ⊆ U) : hypergraphPart G U F hU hF hends ≤ G :=
  ⟨hU, hF, fun e he => by ext v; exact ⟨fun h => ⟨he, h⟩, fun h => h.2⟩⟩

/-- Extend a separation across added edges by placing a set of vertices
in both sides. The old edge assignment is retained. -/
theorem extend_separation_with_shared_vertices {V E : Type} {J Q C D : Hypergraph V E}
    (hJQ : J ≤ Q) (hV : J.vertexSet = Q.vertexSet) (hCD : J.IsSeparation C D)
    {X : Set V} (hX : X ⊆ J.vertexSet)
    (hends : ∀ e ∈ Q.edgeSet \ J.edgeSet,
      Q.ends e ⊆ C.vertexSet ∪ X ∨ Q.ends e ⊆ D.vertexSet ∪ X) :
    ∃ C' D' : Hypergraph V E, Q.IsSeparation C' D' ∧
      C'.vertexSet = C.vertexSet ∪ X ∧ D'.vertexSet = D.vertexSet ∪ X ∧
      (C' ∩ J).edgeSet = C.edgeSet ∧ (D' ∩ J).edgeSet = D.edgeSet ∧
      separationOrder C' D' ≤ separationOrder C D + X.ncard := by
  let L := {e ∈ Q.edgeSet \ J.edgeSet | Q.ends e ⊆ C.vertexSet ∪ X}
  let R := (Q.edgeSet \ J.edgeSet) \ L
  let X₁ := C.vertexSet ∪ X
  let X₂ := D.vertexSet ∪ X
  have hX₁ : X₁ ⊆ Q.vertexSet := union_subset
    (hCD.left_le.trans hJQ).vertexSet_subset (hX.trans hJQ.vertexSet_subset)
  have hX₂ : X₂ ⊆ Q.vertexSet := union_subset
    (hCD.right_le.trans hJQ).vertexSet_subset (hX.trans hJQ.vertexSet_subset)
  have hL : C.edgeSet ∪ L ⊆ Q.edgeSet := union_subset
    (hCD.left_le.trans hJQ).edgeSet_subset (fun _ h => h.1.1)
  have hR : D.edgeSet ∪ R ⊆ Q.edgeSet := union_subset
    (hCD.right_le.trans hJQ).edgeSet_subset (fun _ h => h.1.1)
  have hCL (e : E) (he : e ∈ C.edgeSet ∪ L) : Q.ends e ⊆ X₁ := by
    rcases he with h | h
    · rw [(hCD.left_le.trans hJQ).ends_eq e h]
      exact fun _ hv => Or.inl (C.vertex_mem_of_inc hv)
    · exact h.2
  have hDR (e : E) (he : e ∈ D.edgeSet ∪ R) : Q.ends e ⊆ X₂ := by
    rcases he with h | h
    · rw [(hCD.right_le.trans hJQ).ends_eq e h]
      exact fun _ hv => Or.inl (D.vertex_mem_of_inc hv)
    · exact (hends e h.1).resolve_left fun hC => h.2 ⟨h.1, hC⟩
  let C' := hypergraphPart Q X₁ (C.edgeSet ∪ L) hX₁ hL hCL
  let D' := hypergraphPart Q X₂ (D.edgeSet ∪ R) hX₂ hR hDR
  refine ⟨C', D', ?_, rfl, rfl, ?_, ?_, ?_⟩
  · apply (isSeparation_iff_of_le (hypergraphPart_le Q _ _ hX₁ hL hCL)
      (hypergraphPart_le Q _ _ hX₂ hR hDR)).2
    refine ⟨?_, ?_, ?_⟩
    · change X₁ ∪ X₂ = Q.vertexSet
      refine subset_antisymm (union_subset hX₁ hX₂) fun x hx => ?_
      exact (hCD.vertexSet_union.symm ▸ hV.symm ▸ hx : x ∈ C.vertexSet ∪ D.vertexSet).elim
        (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
    · change (C.edgeSet ∪ L) ∪ (D.edgeSet ∪ R) = Q.edgeSet
      refine subset_antisymm (union_subset hL hR) fun e he => ?_
      by_cases heJ : e ∈ J.edgeSet
      · exact (hCD.edgeSet_union.symm ▸ heJ : e ∈ C.edgeSet ∪ D.edgeSet).elim
          (fun h => Or.inl (Or.inl h)) (fun h => Or.inr (Or.inl h))
      · by_cases heL : e ∈ L
        · exact Or.inl (Or.inr heL)
        · exact Or.inr (Or.inr ⟨⟨he, heJ⟩, heL⟩)
    · apply eq_empty_iff_forall_notMem.mpr
      rintro e ⟨hC | hCL, hD | hDR⟩
      · exact hCD.notMem_edgeSet_right hC hD
      · exact hDR.1.2 (hCD.left_le.edgeSet_subset hC)
      · exact hCL.1.2 (hCD.right_le.edgeSet_subset hD)
      · exact hDR.2 hCL
  · change (C.edgeSet ∪ L) ∩ J.edgeSet = C.edgeSet
    refine subset_antisymm ?_ (fun e he => ⟨Or.inl he, hCD.left_le.edgeSet_subset he⟩)
    rintro e ⟨he | he, heJ⟩
    · exact he
    · exact (he.1.2 heJ).elim
  · change (D.edgeSet ∪ R) ∩ J.edgeSet = D.edgeSet
    refine subset_antisymm ?_ (fun e he => ⟨Or.inl he, hCD.right_le.edgeSet_subset he⟩)
    rintro e ⟨he | he, heJ⟩
    · exact he
    · exact (he.1.2 heJ).elim
  · change (X₁ ∩ X₂).ncard ≤ (C.vertexSet ∩ D.vertexSet).ncard + X.ncard
    rw [← inter_union_distrib_right C.vertexSet D.vertexSet X]
    exact ncard_union_le _ _

/-- The separation orientation also transfers after clearing cuff edges
if the old edge signature has an extension through a small shared set.
The required order is that of the lifted separation. -/
theorem host_orientation_after_cuff_edge_deletions
    (π : Portrayal G) {T : Set (Hypergraph V E × Hypergraph V E)} {θ p m k cellOrder : ℕ}
    (hT : IsTangle G θ T) (hcentral : π.IsCentral T) (hw : π.warp ≤ p) (hθ : 2 ≤ θ)
    (hnode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    {Z F : Type} (ι : π.S ↪ Z) {J Q C D : Hypergraph Z F}
    (hJQ : J ≤ Q) (hV : J.vertexSet = Q.vertexSet)
    (hQ : IsTangle Q m (GM19.skeletonTangle ι Q (portrayalCellTangle π T cellOrder) m))
    {T' : Set (Hypergraph Z F × Hypergraph Z F)} (hT' : IsTangle J k T') (hk : 2 ≤ k)
    (hrest : ∀ L R, (L, R) ∈ GM19.skeletonTangle ι Q (portrayalCellTangle π T cellOrder) m →
      separationOrder L R < k → (L ∩ J, R ∩ J) ∈ T')
    (hCD : (C, D) ∈ T')
    {X : Set Z} (hX : X ⊆ J.vertexSet)
    (hends : ∀ e ∈ Q.edgeSet \ J.edgeSet,
      Q.ends e ⊆ C.vertexSet ∪ X ∨ Q.ends e ⊆ D.vertexSet ∪ X)
    (hLift : separationOrder C D + X.ncard < min m k)
    {A B : Hypergraph V E} (hAB : G.IsSeparation A B)
    {W : Set V} (hW : W ⊆ G.vertexSet)
    (hbudget : separationOrder A B + (separationOrder C D + X.ncard) +
      (separationOrder C D + X.ncard) * p + W.ncard + 2 * p < θ)
    (hroot : ∀ n, ι n ∈ D.vertexSet ∪ X → π.nodeVertex n ∈ B.vertexSet ∪ W) : (A, B) ∈ T := by
  have hsep := hT'.isSeparation hCD
  obtain ⟨C', D', hsep', hCV, hDV, hCE, hDE, horder⟩ :=
    extend_separation_with_shared_vertices hJQ hV hsep hX hends
  have hFine : (C', D') ∈ GM19.skeletonTangle ι Q (portrayalCellTangle π T cellOrder) m := by
    refine (hQ.axiom1 hsep' (horder.trans_lt (hLift.trans_le (min_le_left _ _)))).resolve_right ?_
    intro hWrong
    have hWrong' := hrest D' C' hWrong
      (by rw [separationOrder_comm]; exact horder.trans_lt (hLift.trans_le (min_le_right _ _)))
    have hWrong'' : (D, C) ∈ T' :=
      theorem_2_9_proof hT' hWrong' hsep.symm
        (by rw [separationOrder_comm]; exact hT'.order_lt hCD)
        (Or.inr (Or.inr ⟨hk, hDE.symm ▸ subset_rfl⟩))
    exact theorem_2_1_proof hT' hCD hWrong''
  obtain ⟨⟨L, R⟩, hLR, hLV, hRV⟩ := hFine.2.2
  have hEq : separationOrder L R = separationOrder C' D' := by
    change (L.vertexSet ∩ R.vertexSet).ncard = (C'.vertexSet ∩ D'.vertexSet).ncard
    rw [← hLV, ← hRV, ← image_inter ι.injective, ncard_image_of_injective _ ι.injective]
  have hbound := Nat.mul_le_mul_right p horder
  exact host_orientation_of_cell_tangle_with_cuffs π hT hcentral hw hθ hnode hLR hAB (by omega) hW
    (by rw [hEq]; omega) (fun n hn => hroot n (hDV ▸ hRV ▸ mem_image_of_mem _ hn))

/-- The extra shared vertices needed to assign the border-gap edges are
charged to the host separator. Each crossing border cell supplies a
private internal vertex of a root-to-root path in that separator. -/
theorem exists_shared_vertices_for_border_edges
    (π : Portrayal G) {T : Set (Hypergraph V E × Hypergraph V E)} {θ p : ℕ}
    (hT : IsTangle G θ T) (htrue : π.IsTrue T)
    (hred : π.IsRedundant T θ (2 * p + 3)) (hw : π.warp ≤ p) (hθ : 4 * p + 5 < θ)
    {Z F : Type} (ι : π.S ↪ Z) {J Q C D : Hypergraph Z F}
    (hJV : J.vertexSet = ι '' π.Γ.N) (hCD : J.IsSeparation C D)
    (hInternal : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty →
      ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
        ∃ e ∈ J.edgeSet, J.Inc e (ι u) ∧ J.Inc e (ι v))
    (hExtra : ∀ e ∈ Q.edgeSet \ J.edgeSet, ∃ c ∈ π.Γ.C, (c ∩ bd π.S).Nonempty ∧
      Q.ends e = ι '' tilde c)
    {A B : Hypergraph V E} (hAB : G.IsSeparation A B)
    (hLeft : ∀ u ∈ π.Γ.N, ι u ∈ C.vertexSet \ D.vertexSet →
      π.nodeVertex u ∈ A.vertexSet \ B.vertexSet)
    (hRight : ∀ u ∈ π.Γ.N, ι u ∈ D.vertexSet \ C.vertexSet →
      π.nodeVertex u ∈ B.vertexSet \ A.vertexSet) :
    ∃ X ⊆ J.vertexSet, X.ncard ≤ 2 * separationOrder A B ∧
      ∀ e ∈ Q.edgeSet \ J.edgeSet, Q.ends e ⊆ C.vertexSet ∪ X ∨ Q.ends e ⊆ D.vertexSet ∪ X := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let I := {c ∈ π.Γ.C | (c ∩ bd π.S).Nonempty ∧
    ∃ u ∈ tilde c, ∃ v ∈ tilde c, ι u ∈ C.vertexSet \ D.vertexSet ∧ ι v ∈ D.vertexSet \ C.vertexSet}
  have hI : I ⊆ π.Γ.C := sep_subset _ _
  have hIf := π.Γ.finite_cells.subset hI
  have hWitness (c : I) : ∃ z ∈ (A ∩ B).vertexSet,
      z ∈ (π.cellGraph c.val).vertexSet ∧ z ∉ π.otherVertices c.val := by
    obtain ⟨hc, hcB, u, hu, v, hv, huC, hvD⟩ := c.property
    have huv : u ≠ v := fun h => huC.2 (h.symm ▸ hvD.1)
    have hno : ¬ ∃ q ∈ π.Γ.C, ¬ (q ∩ bd π.S).Nonempty ∧ tilde c.val ⊆ tilde q := by
      rintro ⟨q, hq, hqb, hsub⟩
      obtain ⟨e, he, heu, hev⟩ := hInternal q hq hqb u (hsub hu) v (hsub hv) huv
      rcases (hCD.edgeSet_union.symm ▸ he : e ∈ C.edgeSet ∪ D.edgeSet) with heC | heD
      · exact hvD.2 (C.vertex_mem_of_inc ((inc_iff_of_le hCD.left_le heC).2 hev))
      · exact huC.2 (D.vertex_mem_of_inc ((inc_iff_of_le hCD.right_le heD).2 heu))
    obtain ⟨x, hxc, hxB⟩ := hcB
    let Θ := connectedComponentIn (bd π.S) x
    have hΘ : Θ ∈ cuffs π.S := ⟨x, hxB, rfl⟩
    obtain ⟨P, hP⟩ := exists_border_cell_path_avoiding_other_cells π hT htrue hred hw hθ
      hΘ hc ⟨x, hxc, mem_connectedComponentIn hxB⟩ hu hv huv hno
    have hgu := hLeft u (π.Γ.tilde_subset_N hc hu) huC
    have hgv := hRight v (π.Γ.tilde_subset_N hc hv) hvD
    have hp₁ := mem_singleton_iff.mp P.first_mem
    have hp₂ := mem_singleton_iff.mp P.last_mem
    let W := P.walk.map (SimpleGraph.Hom.ofLE (skeleton_le_of_le (π.cellGraph_le c.val hc)))
    obtain ⟨z, hz, hzAB⟩ := walk_meets_separation hAB W (hp₁.symm ▸ hgu.1) (hp₂.symm ▸ hgv.1)
    have hzP : z ∈ P.walk.support := by simpa [W] using hz
    have hdom := theorem_8_4_proof hT π htrue hred hw hθ
    have hfirst := π.p2 c.val hc u ⟨hu, hdom.symm ▸ π.Γ.tilde_subset_N hc hu⟩
    exact ⟨z, hzAB, walk_support_subset_vertices (hp₁.symm ▸ hfirst) P.walk hzP,
      hP z hzP (fun he => hgu.2 (he ▸ hzAB.2)) (fun he => hgv.2 (he ▸ hzAB.1))⟩
  choose w hw hwC hwOther using hWitness
  have hwi : Function.Injective w := by
    intro c d he
    by_contra hne
    have hdc : d.val ≠ c.val := fun h => hne (Subtype.ext h.symm)
    exact hwOther c ⟨d.val, hI d.property, hdc, he.symm ▸ hwC d⟩
  have hcardI : I.ncard ≤ separationOrder A B := by
    have h := ncard_le_ncard_of_injOn (s := (univ : Set I)) w (t := (A ∩ B).vertexSet)
      (fun c _ => hw c) hwi.injOn (A ∩ B).vertexSet_finite
    rwa [ncard_univ, Nat.card_coe_set_eq] at h
  let Y := ⋃ c ∈ I, tilde c
  let X := ι '' Y
  have hY : Y ⊆ π.Γ.N := by
    intro x hx
    obtain ⟨c, hc, hxc⟩ := mem_iUnion₂.mp hx
    exact π.Γ.tilde_subset_N (hI hc) hxc
  have hYcard : Y.ncard ≤ 2 * I.ncard := by
    let s := hIf.toFinset
    have hY' : Y = ⋃ c ∈ (s : Set (Set π.S)), tilde c := by
      change (⋃ c ∈ I, tilde c) = ⋃ c ∈ (hIf.toFinset : Set (Set π.S)), tilde c
      rw [hIf.coe_toFinset]
    rw [hY']
    refine (s.set_ncard_biUnion_le tilde).trans ?_
    calc
      ∑ c ∈ s, (tilde c).ncard ≤ ∑ _c ∈ s, 2 := by
        refine Finset.sum_le_sum fun c hc => ?_
        have hi := hIf.mem_toFinset.mp hc
        exact (π.Γ.border_cell c hi.1 hi.2.1).1.le
      _ = 2 * I.ncard := by
        have hsCard : s.card = I.ncard := (ncard_eq_toFinset_card I hIf).symm
        rw [Finset.sum_const_nat (fun _ _ => rfl), hsCard, Nat.mul_comm]
  refine ⟨X, hJV.symm ▸ image_mono hY, ?_, ?_⟩
  · exact (ncard_image_le (π.Γ.finite_N.subset hY)).trans (hYcard.trans (Nat.mul_le_mul_left _ hcardI))
  · intro e he
    obtain ⟨c, hc, hb, hec⟩ := hExtra e he
    by_contra! hn
    obtain ⟨x, hx, hxC⟩ := not_subset.mp hn.1
    obtain ⟨y, hy, hyD⟩ := not_subset.mp hn.2
    obtain ⟨u, hu, rfl⟩ := (hec ▸ hy : y ∈ ι '' tilde c)
    obtain ⟨v, hv, rfl⟩ := (hec ▸ hx : x ∈ ι '' tilde c)
    have huC : ι u ∈ C.vertexSet \ D.vertexSet := by
      have hMem : ι u ∈ J.vertexSet := hJV.symm ▸ mem_image_of_mem _ (π.Γ.tilde_subset_N hc hu)
      exact ⟨(hCD.vertexSet_union.symm ▸ hMem : ι u ∈ C.vertexSet ∪ D.vertexSet).resolve_right
        (fun h => hyD (Or.inl h)), fun h => hyD (Or.inl h)⟩
    have hvD : ι v ∈ D.vertexSet \ C.vertexSet := by
      have hMem : ι v ∈ J.vertexSet := hJV.symm ▸ mem_image_of_mem _ (π.Γ.tilde_subset_N hc hv)
      exact ⟨(hCD.vertexSet_union.symm ▸ hMem : ι v ∈ C.vertexSet ∪ D.vertexSet).resolve_left
        (fun h => hxC (Or.inl h)), fun h => hxC (Or.inl h)⟩
    exact hxC (Or.inr (mem_image_of_mem _ (mem_iUnion₂.mpr ⟨c, ⟨hc, hb, u, hu, v, hv, huC, hvD⟩, hv⟩)))

/-- A retained border gap has exactly the two nodes of its cell as ends. -/
theorem ends_of_border_gap_edge
    (π : Portrayal G) {Z : Type} [TopologicalSpace Z] (cap : GM19.IsCappedSurface π.S Z)
    {Q : Drawing Z} (hV : Q.V = cap.emb '' π.Γ.N)
    {e : Set Z} (he : e ∈ Q.E) (hb : e ∈ borderGapEdges π.Γ cap) :
    ∃ c ∈ π.Γ.C, (c ∩ bd π.S).Nonempty ∧ Q.toHypergraph.ends e = cap.emb '' tilde c := by
  let : T2Space π.S := π.isSurface.2.1
  obtain ⟨c, L, u, v, hL, hcB, rfl⟩ := hb
  have hdiff : L \ π.Γ.N = L \ {u, v} := by rw [← hL.2.2.2]; tauto_set
  have heq : closure (cap.emb '' (L \ π.Γ.N)) = cap.emb '' L := by
    rw [(cap.isClosedEmbedding π.isSurface).closure_image_eq, hdiff, GM11.closure_sdiff_pair hL.2.1]
  have hins : ({u, v} : Set π.S) ⊆ tilde c := by
    rw [← hL.2.2.2, ← π.Γ.closure_cell_inter_N hL.1]
    exact inter_subset_inter_left _ hL.subset_closure
  have hends : tilde c = {u, v} := (eq_of_subset_of_ncard_le hins
    (by rw [(π.Γ.border_cell c hL.1 hcB).1, ncard_pair hL.2.1.ne'])
    (π.Γ.finite_tilde_cell hL.1)).symm
  refine ⟨c, hL.1, hcB, ?_⟩
  ext x
  change ((cap.emb '' (L \ π.Γ.N)) ∈ Q.E ∧ x ∈ Q.V ∧
    x ∈ closure (cap.emb '' (L \ π.Γ.N))) ↔ x ∈ cap.emb '' tilde c
  rw [heq, hV, hends, ← hL.2.2.2, image_inter cap.isEmbedding.injective]
  simp only [he, true_and, mem_inter_iff]
  exact and_comm

end Paper2.ExtDT2014
