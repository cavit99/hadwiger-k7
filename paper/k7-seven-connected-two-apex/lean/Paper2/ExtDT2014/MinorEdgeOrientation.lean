module

public import Paper2.ExtDT2014.CuffConformality
public import Paper2.Basic
import GraphMinor.GM17.Section9
import GraphMinor.GM15.Section3
import GraphMinor.GM11.RadialChord
import GraphMinor.GM17.CellPartitionChord

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Hypergraph GraphMinor.Surface

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z]

/-- A host edge assigned to each drawn edge, meeting the branch set at
each of its ends. -/
structure DrawingEdgeRepresentatives (D : Drawing Z)
    (M : MinorModel D.toGraph.toSimpleGraph G.skeleton) where
  edge : D.E → E
  mem_edges : ∀ e, edge e ∈ G.edgeSet
  incidence : ∀ (e : D.E) (v : D.V), v.val ∈ closure e.val →
    ∃ x ∈ M.bag v, G.Inc (edge e) x

/-- Contact edges of a minor model can be chosen as edge representatives
when the drawing has no loops. -/
theorem exists_drawing_edge_representatives (D : Drawing Z)
    (M : MinorModel D.toGraph.toSimpleGraph G.skeleton)
    (hEnds : ∀ e ∈ D.E, ∃ u v, u ≠ v ∧ closure e ∩ D.V = {u, v}) :
    Nonempty (DrawingEdgeRepresentatives D M) := by
  have choose_edge (e : D.E) : ∃ f ∈ G.edgeSet,
      ∀ v : D.V, v.val ∈ closure e.val → ∃ x ∈ M.bag v, G.Inc f x := by
    obtain ⟨u, v, hne, hcap⟩ := hEnds e.val e.2
    have hu : u ∈ D.V := (show u ∈ closure e.val ∩ D.V from hcap.symm ▸ Or.inl rfl).2
    have hv : v ∈ D.V := (show v ∈ closure e.val ∩ D.V from hcap.symm ▸ Or.inr rfl).2
    let u₀ : D.V := ⟨u, hu⟩
    let v₀ : D.V := ⟨v, hv⟩
    have ha : D.toGraph.toSimpleGraph.Adj u₀ v₀ :=
      ⟨fun h => hne (congrArg (fun z : D.V => z.val) h), e.val, e.2, hu, hv, hcap⟩
    obtain ⟨x, hx, y, hy, _, f, hfx, hfy⟩ := M.contact ha
    refine ⟨f, G.edge_mem_of_inc hfx, ?_⟩
    intro w hw
    rcases (hcap ▸ ⟨hw, w.2⟩ : w.val ∈ ({u, v} : Set Z)) with h | h
    · exact ⟨x, (show w = u₀ from Subtype.ext h).symm ▸ hx, hfx⟩
    · exact ⟨y, (show w = v₀ from Subtype.ext h).symm ▸ hy, hfy⟩
  choose f hf hInc using choose_edge
  exact ⟨⟨f, hf, hInc⟩⟩

/-- The drawn vertices whose branch sets meet a chosen host side. -/
def drawingMinorBagSide {D : Drawing Z} (M : MinorModel D.toGraph.toSimpleGraph G.skeleton)
    (A : Hypergraph V E) : Set Z :=
  {v | ∃ hv : v ∈ D.V, (M.bag ⟨v, hv⟩ ∩ A.vertexSet).Nonempty}

/-- The edge signature of a host separation can be expressed on a drawing
using the vertices whose branch sets meet each side. The order cannot
increase, because each shared branch set meets the host separator. -/
theorem exists_separation_of_drawing_edge_signature {D : Drawing Z}
    (M : MinorModel D.toGraph.toSimpleGraph G.skeleton) (μ : DrawingEdgeRepresentatives D M)
    (hbag : ∀ v, (M.bag v ∩ G.vertexSet).Nonempty)
    {A B : Hypergraph V E} (hAB : G.IsSeparation A B) :
    ∃ C F : Hypergraph Z (Set Z), D.toHypergraph.IsSeparation C F ∧
      C.vertexSet = drawingMinorBagSide M A ∧ F.vertexSet = drawingMinorBagSide M B ∧
      (∀ e : D.E, e.val ∈ C.edgeSet ↔ μ.edge e ∈ A.edgeSet) ∧
      separationOrder C F ≤ separationOrder A B := by
  let XC := drawingMinorBagSide M A
  let XF := drawingMinorBagSide M B
  let EC := {e | ∃ h : e ∈ D.E, μ.edge ⟨e, h⟩ ∈ A.edgeSet}
  let EF := {e | ∃ h : e ∈ D.E, μ.edge ⟨e, h⟩ ∈ B.edgeSet}
  have hvC : XC ⊆ D.toHypergraph.vertexSet := fun _ h => h.1
  have hvF : XF ⊆ D.toHypergraph.vertexSet := fun _ h => h.1
  have heC : EC ⊆ D.toHypergraph.edgeSet := fun _ h => h.1
  have heF : EF ⊆ D.toHypergraph.edgeSet := fun _ h => h.1
  have hEC (e : Set Z) (he : e ∈ EC) : D.toHypergraph.ends e ⊆ XC := by
    obtain ⟨hm, hμ⟩ := he
    rintro v ⟨_, hv, hve⟩
    obtain ⟨x, hx, hi⟩ := μ.incidence ⟨e, hm⟩ ⟨v, hv⟩ hve
    exact ⟨hv, x, hx, A.vertex_mem_of_inc ((inc_iff_of_le hAB.left_le hμ).mpr hi)⟩
  have hEF (e : Set Z) (he : e ∈ EF) : D.toHypergraph.ends e ⊆ XF := by
    obtain ⟨hm, hμ⟩ := he
    rintro v ⟨_, hv, hve⟩
    obtain ⟨x, hx, hi⟩ := μ.incidence ⟨e, hm⟩ ⟨v, hv⟩ hve
    exact ⟨hv, x, hx, B.vertex_mem_of_inc ((inc_iff_of_le hAB.right_le hμ).mpr hi)⟩
  let C := hypergraphPart D.toHypergraph XC EC hvC heC hEC
  let F := hypergraphPart D.toHypergraph XF EF hvF heF hEF
  refine ⟨C, F, ?_, rfl, rfl, ?_, ?_⟩
  · apply (isSeparation_iff_of_le (hypergraphPart_le _ _ _ hvC heC hEC)
      (hypergraphPart_le _ _ _ hvF heF hEF)).mpr
    refine ⟨(union_subset hvC hvF).antisymm ?_, (union_subset heC heF).antisymm ?_, ?_⟩
    · intro v hv
      obtain ⟨x, hxM, hxG⟩ := hbag ⟨v, hv⟩
      exact (hAB.vertexSet_union.symm ▸ hxG : x ∈ A.vertexSet ∪ B.vertexSet).elim
        (fun h => Or.inl ⟨hv, x, hxM, h⟩) (fun h => Or.inr ⟨hv, x, hxM, h⟩)
    · intro e he
      have h := μ.mem_edges ⟨e, he⟩
      exact (hAB.edgeSet_union.symm ▸ h : μ.edge ⟨e, he⟩ ∈ A.edgeSet ∪ B.edgeSet).elim
        (fun h => Or.inl ⟨he, h⟩) (fun h => Or.inr ⟨he, h⟩)
    · apply disjoint_iff_inter_eq_empty.mp
      refine Set.disjoint_left.mpr ?_
      rintro e ⟨he, hA⟩ ⟨_, hB⟩
      exact Set.disjoint_left.mp (disjoint_iff_inter_eq_empty.mpr hAB.edgeSet_inter_eq) hA hB
  · intro e
    exact ⟨fun h => h.2, fun h => ⟨e.2, h⟩⟩
  · let S := C.vertexSet ∩ F.vertexSet
    change S.ncard ≤ (A ∩ B).vertexSet.ncard
    have hMeet (v : S) : ∃ x ∈ (A ∩ B).vertexSet, x ∈ M.bag ⟨v.val, hvC v.2.1⟩ := by
      obtain ⟨_, x, hxM, hxA⟩ := v.2.1
      obtain ⟨_, y, hyM, hyB⟩ := v.2.2
      let b := M.bag ⟨v.val, hvC v.2.1⟩
      obtain ⟨w⟩ := (M.connected _).preconnected (⟨x, hxM⟩ : b) ⟨y, hyM⟩
      let f : G.skeleton.induce b →g G.skeleton := ⟨Subtype.val, fun h => h⟩
      obtain ⟨z, hz, hzS⟩ := walk_meets_separation hAB (w.map f) hxA hyB
      rw [SimpleGraph.Walk.support_map] at hz
      obtain ⟨w', _, rfl⟩ := List.mem_map.mp hz
      exact ⟨w'.val, hzS, w'.2⟩
    choose f hf hfM using hMeet
    have hfInj : Function.Injective f := by
      intro a b hab
      apply Subtype.ext
      by_contra hne
      have hb : (⟨a.val, hvC a.2.1⟩ : D.V) ≠ ⟨b.val, hvC b.2.1⟩ :=
        fun h => hne (congrArg (fun z : D.V => z.val) h)
      exact Set.disjoint_left.mp (M.disjoint hb) (hfM a) (hab.symm ▸ hfM b)
    have hc := ncard_le_ncard_of_injOn (s := (univ : Set S)) f (fun v _ => hf v)
      hfInj.injOn (A ∩ B).vertexSet_finite
    rwa [ncard_univ, Nat.card_coe_set_eq] at hc

private theorem closure_gap_inter_vertices (π : Portrayal G)
    (cap : GM19.IsCappedSurface π.S Z) {D : Drawing Z} (hV : D.V = cap.emb '' π.Γ.N)
    {c L : Set π.S} {u v : π.S} (hL : π.Γ.IsGap c L u v) :
    closure (cap.emb '' (L \ π.Γ.N)) ∩ D.V = {cap.emb u, cap.emb v} := by
  let : T2Space π.S := π.isSurface.2.1
  have hdiff : L \ π.Γ.N = L \ {u, v} := by rw [← hL.2.2.2]; tauto_set
  rw [(cap.isClosedEmbedding π.isSurface).closure_image_eq, hdiff, closure_sdiff_pair hL.2.1,
    hV, ← image_inter cap.isEmbedding.injective, hL.2.2.2, image_pair]

/-- The edge-signature condition in Dvořák–Thomas's definition of
conformality, for a minor model of a drawing. -/
def DrawingMinorConformal {D : Drawing Z} {M : MinorModel D.toGraph.toSimpleGraph G.skeleton}
    (μ : DrawingEdgeRepresentatives D M) (k : ℕ)
    (T : Set (Hypergraph V E × Hypergraph V E))
    (T' : Set (Hypergraph Z (Set Z) × Hypergraph Z (Set Z))) : Prop :=
  ∀ A B : Hypergraph V E, G.IsSeparation A B → separationOrder A B < k →
    (∃ C F : Hypergraph Z (Set Z), (C, F) ∈ T' ∧
      ∀ e : D.E, μ.edge e ∈ A.edgeSet ↔ e.val ∈ C.edgeSet) → (A, B) ∈ T

/-- A rooted model of the capped skeleton is host-conformal after
truncating the cleared tangle to the order allowed by the separator
extension across the cuff seams. -/
theorem conformal_drawing_edge_representatives
    (π : Portrayal G) {T : Set (Hypergraph V E × Hypergraph V E)} {θ p r a m k s : ℕ}
    (hT : IsTangle G θ T) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hdom : π.domγ = π.Γ.N)
    (hnode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    (cap : GM19.IsCappedSurface π.S Z) {D Q : Drawing Z} (hDV : D.V = cap.emb '' π.Γ.N)
    (hDQ : D.IsSubdrawing Q) (hQV : Q.V = D.V) (hQE : Q.E = D.E ∪ borderGapEdges π.Γ cap)
    (hgap : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
      ∃ L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E)
    (hQ : IsTangle Q.toHypergraph m (GM19.skeletonTangle cap.emb Q.toHypergraph
      (portrayalCellTangle π T (2 * m)) m))
    {T' : Set (Hypergraph Z (Set Z) × Hypergraph Z (Set Z))} (hD : IsTangle D.toHypergraph s T')
    (hConf : ∀ A B : Hypergraph Z (Set Z),
      (A, B) ∈ GM19.skeletonTangle cap.emb Q.toHypergraph (portrayalCellTangle π T (2 * m)) m →
      separationOrder A B < s → (A ∩ D.toHypergraph, B ∩ D.toHypergraph) ∈ T')
    (M : MinorModel D.toGraph.toSimpleGraph G.skeleton) (μ : DrawingEdgeRepresentatives D M)
    (hRoot : ∀ (n : π.S) (hn : n ∈ π.Γ.N), π.nodeVertex n ∈
      M.bag ⟨cap.emb n, show cap.emb n ∈ D.V from hDV.symm ▸ mem_image_of_mem cap.emb hn⟩)
    (hk : 2 ≤ k) (hks : 3 * k ≤ min m s)
    (hbudget : 7 * k + (3 * k) * p + 2 * p < θ) :
    DrawingMinorConformal μ k T (truncation T' k) := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  intro A B hAB hord hcert
  obtain ⟨C₀, F₀, hCF, hsig⟩ := hcert
  have hbag (v : D.V) : (M.bag v ∩ G.vertexSet).Nonempty := by
    obtain ⟨n, hn, hnV⟩ : v.val ∈ cap.emb '' π.Γ.N := hDV ▸ v.2
    have hv : (⟨cap.emb n, show cap.emb n ∈ D.V from hDV.symm ▸ mem_image_of_mem cap.emb hn⟩ : D.V) = v :=
      Subtype.ext hnV
    exact ⟨π.nodeVertex n, hv ▸ hRoot n hn, π.nodeVertex_mem n (hdom.symm ▸ hn)⟩
  obtain ⟨C, F, hSep, hCV, hFV, hCE, horder⟩ :=
    exists_separation_of_drawing_edge_signature M μ hbag hAB
  have hC0E : C.edgeSet ⊆ C₀.edgeSet := by
    intro e he
    have heD := hSep.left_le.edgeSet_subset he
    exact (hsig ⟨e, heD⟩).mp ((hCE ⟨e, heD⟩).mp he)
  have hMemb : (C, F) ∈ T' := theorem_2_9_proof hD hCF.1 hSep (by omega)
    (Or.inr (Or.inr ⟨by omega, hC0E⟩))
  have hSmallRed := hred.mono (z₁ := 2 * p + 3) (by unfold portrayalRedundancy; omega)
  have hHostOrder : 4 * p + 5 < θ := by
    have hR := hred.1
    unfold portrayalRedundancy at hR
    omega
  have hInternal (c : Set π.S) (hc : c ∈ π.Γ.C) (hi : ¬ (c ∩ bd π.S).Nonempty)
      (u : π.S) (hu : u ∈ tilde c) (v : π.S) (hv : v ∈ tilde c) (hne : u ≠ v) :
      ∃ e ∈ D.toHypergraph.edgeSet, D.toHypergraph.Inc e (cap.emb u) ∧ D.toHypergraph.Inc e (cap.emb v) := by
    obtain ⟨L, hL, hE⟩ := hgap c hc hi u hu v hv hne
    have he := closure_gap_inter_vertices π cap hDV hL
    have hu' : cap.emb u ∈ closure (cap.emb '' (L \ π.Γ.N)) ∩ D.V := he.symm ▸ Or.inl rfl
    have hv' : cap.emb v ∈ closure (cap.emb '' (L \ π.Γ.N)) ∩ D.V := he.symm ▸ Or.inr rfl
    exact ⟨_, hE, ⟨hE, hu'.2, hu'.1⟩, ⟨hE, hv'.2, hv'.1⟩⟩
  have hExtra (e : Set Z) (he : e ∈ Q.toHypergraph.edgeSet \ D.toHypergraph.edgeSet) :
      ∃ c ∈ π.Γ.C, (c ∩ bd π.S).Nonempty ∧ Q.toHypergraph.ends e = cap.emb '' tilde c := by
    have he' : e ∈ D.E ∪ borderGapEdges π.Γ cap := hQE ▸ he.1
    exact ends_of_border_gap_edge π cap (hQV.trans hDV) he.1 (he'.resolve_left he.2)
  have hIn (n : π.S) (hn : n ∈ π.Γ.N) : π.nodeVertex n ∈ A.vertexSet ∪ B.vertexSet :=
    hAB.vertexSet_union.symm ▸ π.nodeVertex_mem n (hdom.symm ▸ hn)
  have hA (n : π.S) (hn : n ∈ π.Γ.N) (h : π.nodeVertex n ∈ A.vertexSet) : cap.emb n ∈ C.vertexSet :=
    hCV.symm ▸ ⟨_, π.nodeVertex n, hRoot n hn, h⟩
  have hB (n : π.S) (hn : n ∈ π.Γ.N) (h : π.nodeVertex n ∈ B.vertexSet) : cap.emb n ∈ F.vertexSet :=
    hFV.symm ▸ ⟨_, π.nodeVertex n, hRoot n hn, h⟩
  let ι : π.S ↪ Z := ⟨cap.emb, cap.isEmbedding.injective⟩
  obtain ⟨X, hX, hXcard, hCross⟩ :=
    exists_shared_vertices_for_border_edges π hT htrue hSmallRed hw hHostOrder ι hDV
      hSep hInternal hExtra hAB
      (fun n hn hn' => ⟨(hIn n hn).resolve_right (fun h => hn'.2 (hB n hn h)), fun h => hn'.2 (hB n hn h)⟩)
      (fun n hn hn' => ⟨(hIn n hn).resolve_left (fun h => hn'.2 (hA n hn h)), fun h => hn'.2 (hA n hn h)⟩)
  let Y := (C.vertexSet ∩ F.vertexSet) ∪ X
  let I := cap.emb ⁻¹' Y ∩ π.Γ.N
  let W := π.nodeVertex '' I
  have hI : I.Finite := π.Γ.finite_N.inter_of_right _
  have hW : W ⊆ G.vertexSet := by
    rintro _ ⟨n, hn, rfl⟩
    exact π.nodeVertex_mem n (hdom.symm ▸ hn.2)
  have hY : Y.ncard ≤ separationOrder C F + X.ncard := ncard_union_le _ _
  have hWcard : W.ncard ≤ 3 * k := by
    have hIf : I.ncard ≤ Y.ncard := ncard_le_ncard_of_injOn cap.emb
      (fun n hn => hn.1) cap.isEmbedding.injective.injOn
      ((C.vertexSet_finite.inter_of_left _).union (D.finite_V.subset hX))
    have hW' : W.ncard ≤ I.ncard := ncard_image_le hI
    omega
  refine host_orientation_after_cuff_edge_deletions π hT htrue.1 hw (by omega) hnode ι
    (GM15.toHypergraph_le_of_isSubdrawing hDQ) hQV.symm hQ hD (by omega)
    hConf hMemb hX hCross (by omega) hAB hW ?_ ?_
  · have hCost : separationOrder C F + X.ncard ≤ 3 * k := by omega
    have hProd := Nat.mul_le_mul_right p hCost
    omega
  · intro n hn
    have hnD : cap.emb n ∈ D.V := hn.elim (fun h => hSep.right_le.vertexSet_subset h) (fun h => hX h)
    have hnN := cap.isEmbedding.injective.mem_set_image.mp (hDV ▸ hnD)
    by_cases h : cap.emb n ∈ Y
    · exact Or.inr (mem_image_of_mem _ (show n ∈ I from ⟨h, hnN⟩))
    · have hnF := hn.resolve_right fun hx => h (Or.inr hx)
      exact Or.inl ((hIn n hnN).resolve_left fun hA' => h (Or.inl ⟨hA n hnN hA', hnF⟩))

/-- A rooted model of the capped skeleton is host-conformal after
truncating the cleared tangle to the order allowed by the separator
extension across the cuff seams. -/
theorem exists_conformal_drawing_edge_representatives
    (π : Portrayal G) {T : Set (Hypergraph V E × Hypergraph V E)} {θ p r a m k s : ℕ}
    (hT : IsTangle G θ T) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (hdom : π.domγ = π.Γ.N)
    (hnode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    (cap : GM19.IsCappedSurface π.S Z) {D Q : Drawing Z} (hDV : D.V = cap.emb '' π.Γ.N)
    (hDQ : D.IsSubdrawing Q) (hQV : Q.V = D.V) (hQE : Q.E = D.E ∪ borderGapEdges π.Γ cap)
    (hedge : ∀ e ∈ D.E, ∃ c L u v, π.Γ.IsGap c L u v ∧ e = cap.emb '' (L \ π.Γ.N))
    (hgap : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
      ∃ L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E)
    (hQ : IsTangle Q.toHypergraph m (GM19.skeletonTangle cap.emb Q.toHypergraph
      (portrayalCellTangle π T (2 * m)) m))
    {T' : Set (Hypergraph Z (Set Z) × Hypergraph Z (Set Z))} (hD : IsTangle D.toHypergraph s T')
    (hConf : ∀ A B : Hypergraph Z (Set Z),
      (A, B) ∈ GM19.skeletonTangle cap.emb Q.toHypergraph (portrayalCellTangle π T (2 * m)) m →
      separationOrder A B < s → (A ∩ D.toHypergraph, B ∩ D.toHypergraph) ∈ T')
    (M : MinorModel D.toGraph.toSimpleGraph G.skeleton)
    (hRoot : ∀ (n : π.S) (hn : n ∈ π.Γ.N), π.nodeVertex n ∈
      M.bag ⟨cap.emb n, show cap.emb n ∈ D.V from hDV.symm ▸ mem_image_of_mem cap.emb hn⟩)
    (hk : 2 ≤ k) (hks : 3 * k ≤ min m s)
    (hbudget : 7 * k + (3 * k) * p + 2 * p < θ) :
    ∃ μ : DrawingEdgeRepresentatives D M, DrawingMinorConformal μ k T (truncation T' k) := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  have hEnds : ∀ e ∈ D.E, ∃ u v, u ≠ v ∧ closure e ∩ D.V = {u, v} := by
    intro e he
    obtain ⟨c, L, u, v, hL, rfl⟩ := hedge e he
    exact ⟨cap.emb u, cap.emb v, cap.isEmbedding.injective.ne hL.2.1.ne',
      closure_gap_inter_vertices π cap hDV hL⟩
  obtain ⟨μ⟩ := exists_drawing_edge_representatives D M hEnds
  exact ⟨μ, conformal_drawing_edge_representatives π hT htrue hw hred hdom hnode
    cap hDV hDQ hQV hQE hgap hQ hD hConf M μ hRoot hk hks hbudget⟩

end Paper2.ExtDT2014
