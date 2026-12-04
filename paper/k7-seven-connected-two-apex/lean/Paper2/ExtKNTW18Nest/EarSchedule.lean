module

public import Paper2.ExtKNTW18Nest.BandSchedule
public import Paper2.ExtKNTW18Nest.CutGraph
public import Paper2.ExtKNTW18Nest.EarConvexity
import GraphMinor.GM09.Lawns

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18Leaps

variable {V E : Type} {G : Graph V E}

/-- A retained ear follows a genuine subpath of the ring between the
drawn endpoints of the ear. -/
theorem ring_subpath_of_bank (Γ : GraphDrawing G EuclideanPlane)
    {C : Graph V E} (hC : IsGraphCircuit G C) {R c : Set EuclideanPlane} (hR : IsClosedDisc R)
    (hRbd : discBd R = graphDrawingSubgraphU Γ C) (hc : c ⊆ discBd R)
    {x y : EuclideanPlane} (hxy : x ≠ y) (hline : IsLineWithEnds c x y)
    (hfeet : {x, y} ⊆ Γ.drawing.V) :
    ∃ a b : V, ∃ P ≤ C, IsGraphPathWithEnds G P a b ∧
      vertexPt Γ a = x ∧ vertexPt Γ b = y ∧ c = graphDrawingSubgraphU Γ P := by
  obtain ⟨a, ha, hax⟩ := exists_vertexPt_of_mem_V Γ (hfeet (mem_insert _ _))
  obtain ⟨b, hb, hby⟩ := exists_vertexPt_of_mem_V Γ (hfeet (mem_insert_of_mem _ rfl))
  have haC : a ∈ V(C) := mem_vertexSet_of_vertexPt_mem Γ hC.1 ha
    (hax ▸ hRbd ▸ hc hline.left_mem)
  have hbC : b ∈ V(C) := mem_vertexSet_of_vertexPt_mem Γ hC.1 hb
    (hby ▸ hRbd ▸ hc hline.right_mem)
  have hab : a ≠ b := fun h => hxy (hax.trans (h ▸ hby.symm))
  obtain ⟨P, Q, hPC, hQC, hP, hQ, _, _, _, hLP, hLQ, hmeet, hcover⟩ :=
    circuit_two_arcs_drawing Γ hC hR ((subBd_eq_discBd_plane hR).trans hRbd) haC hbC hab
  have hax' : (Γ.iso.vertexEquiv ⟨a, hC.1.vertexSet_mono haC⟩).val = x := by
    simpa only [vertexPt, ha, dite_eq_left] using hax.symm
  have hby' : (Γ.iso.vertexEquiv ⟨b, hC.1.vertexSet_mono hbC⟩).val = y := by
    simpa only [vertexPt, hb, dite_eq_left] using hby.symm
  rw [hax', hby'] at hLP hLQ hmeet
  rcases line_eq_or_eq_of_subset_union hline hLP hLQ hmeet (hcover ▸ hc) with he | he
  · exact ⟨a, b, P, hPC, hP, hax.symm, hby.symm, he⟩
  · exact ⟨a, b, Q, hQC, hQ, hax.symm, hby.symm, he⟩

private theorem graphInDisc_drawing (Γ : GraphDrawing G EuclideanPlane)
    {D : Set EuclideanPlane} (hD : IsClosed D) :
    graphDrawingSubgraphU Γ (graphInDisc Γ D) ⊆ D := by
  rintro p (h | h)
  · obtain ⟨v, hv, hp⟩ := mem_iUnion₂.mp h
    exact ((vertexSet_graphInDisc Γ D ▸ hv).2 hp)
  · obtain ⟨e, he, hp⟩ := mem_iUnion₂.mp h
    exact closure_minimal ((edgeSet_graphInDisc Γ hD ▸ he).2) hD hp

private theorem le_graphInDisc_of_drawing (Γ : GraphDrawing G EuclideanPlane)
    {D : Set EuclideanPlane} (hD : IsClosed D) {P : Graph V E} (hP : P ≤ G)
    (hPD : graphDrawingSubgraphU Γ P ⊆ D) : P ≤ graphInDisc Γ D := by
  refine (Compatible.of_le_le hP (graphInDisc_le Γ D)).le_iff.mpr ⟨?_, ?_⟩
  · intro v hv
    rw [vertexSet_graphInDisc]
    exact ⟨hP.vertexSet_mono hv, (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv).trans hPD⟩
  · intro e he
    rw [edgeSet_graphInDisc Γ hD]
    exact ⟨hP.edgeSet_mono he, (graphDrawingEdgeSet_subset_subgraphU_of_mem Γ he).trans hPD⟩

/-- Tightness of a ring supplies the chord exclusion for scheduling an
actual retained ear, including ears whose discs extend beyond the ring. -/
theorem schedule_retained_ear (Γ : GraphDrawing G EuclideanPlane)
    {ι : Type*} {D R : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hnD : IsNormal Γ D) (hRc : R ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd R)
    {i : ι} (hi : i ∈ I) {C P : Graph V E} (hC : C ≤ G) (hP : P ≤ G)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hcP : c i = graphDrawingSubgraphU Γ P)
    (hconv : ∀ {Q : Graph V E} {a b : V}, IsGraphPathWithEnds G Q a b → a ≠ b →
      V(Q) ∩ V(C) = {a, b} → Disjoint E(Q) E(C) → graphDrawingSubgraphU Γ Q ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ Q) → False)
    {T : Society V E} (hT : T.IsRuralSociety) (hTG : T.G = graphInDisc Γ (L i))
    (hTbar : T.Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier (L i)})
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r) (hbar : T.Ω.bar = range s ∪ range r)
    (hfirst : s 0 = r 0) (hlast : s (Fin.last p) = r (Fin.last q))
    (hcommon : ∀ j k, s j = r k → (j = 0 ∧ k = 0) ∨ (j = Fin.last p ∧ k = Fin.last q))
    (hcross₁ : ∀ {j k a b}, j < k → b < a →
      Disjoint ({r j, s a} : Set V) {r k, s b} → T.Ω.Crosses (r j) (s a) (r k) (s b))
    (hcross₂ : ∀ {j a b c}, a < b → b < c →
      Disjoint ({s a, s c} : Set V) {r j, s b} → T.Ω.Crosses (s a) (s c) (r j) (s b))
    (hRV : V(P) = range r) (hx : vertexPt Γ (r 0) = x i) (hy : vertexPt Γ (r (Fin.last q)) = y i)
    (hRE : ∀ e ∈ E(P), ∃ k : Fin (q + 1), ∀ v, T.G.Inc e v →
      ∃ j, r j = v ∧ (j = k ∨ j.val + 1 = k.val)) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (a : BoundaryArcs V q),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧ a.CoversEdges T.G ∧
      (∀ k, k ∈ a.slots (r k)) ∧
      (∀ j k, j ≤ b k → (∀ k' < k, b k' ≤ j) → k ∈ a.slots (s j)) ∧
      (∀ k, (a.traversers V(T.G) k).ncard ≤ 2) ∧
      a.traversers V(T.G) (Fin.last q) = ∅ := by
  have H := F.ear i hi
  have hTG' : T.G ≤ G := hTG ▸ graphInDisc_le Γ _
  have hPT : P ≤ T.G := hTG ▸ le_graphInDisc_of_drawing Γ H.disc.isCompact.isClosed hP
    (hcP ▸ H.c_subset_L)
  apply band_schedule_of_no_bank_chord hT s r hs hr hbar hfirst hlast hcommon hcross₁ hcross₂
    hPT hRV.subset hRE
  intro Q j k hj₀ hjlast hk₀ hklast hjk hQ hQV
  have hpoint (l : Fin (q + 1)) (hl₀ : l ≠ 0) (hlast : l ≠ Fin.last q) :
      vertexPt Γ (r l) ∈ c i \ {x i, y i} := by
    have hm : r l ∈ V(P) := hRV.symm ▸ mem_range_self l
    refine ⟨hcP ▸ vertexPt_mem_subgraphU Γ hm hP, ?_⟩
    rintro (h | h)
    · exact hl₀ (hr ((vertexPt_injOn Γ (hP.vertexSet_mono hm)
        (hP.vertexSet_mono (hRV.symm ▸ mem_range_self 0)) (h.trans hx.symm))))
    · exact hlast (hr ((vertexPt_injOn Γ (hP.vertexSet_mono hm)
        (hP.vertexSet_mono (hRV.symm ▸ mem_range_self (Fin.last q))) (h.trans hy.symm))))
  have hj := hpoint j hj₀ hjlast
  have hk := hpoint k hk₀ hklast
  have hQL : graphDrawingSubgraphU Γ Q ⊆ L i :=
    (graphDrawingSubgraphU_mono Γ hQ.le).trans (hTG ▸ graphInDisc_drawing Γ H.disc.isCompact.isClosed)
  apply no_chord_in_retained_ear Γ F hD hR hnD hRc hc hi hC hP hbd hcP hconv
    (hQ.mono hTG') (hr.ne hjk) hj hk.1 hQL
  intro v hv hvD
  have hvG := (hQ.le.trans hTG').vertexSet_mono hv
  have hvL := hQL (vertexPt_mem_subgraphU Γ hv (hQ.le.trans hTG'))
  have hvA : vertexPt Γ v ∈ A i := H.L_inter ▸ ⟨hvL, hvD⟩
  have hvF : vertexPt Γ v ∈ frontier (L i) :=
    (frontier_eq_discBd_plane H.disc).symm ▸ H.bdL ▸ Or.inl hvA
  have hvbar : v ∈ T.Ω.bar := by
    rw [hTbar]
    exact ⟨hvG, fun _ hz => (mem_vertexSet_iff Γ hvG).mp hz ▸ hvF⟩
  rcases hQV hv with h | (rfl | rfl)
  · exact h.2 hvbar
  · exact Set.disjoint_left.mp H.disjoint_open hj hvD
  · exact Set.disjoint_left.mp H.disjoint_open hk hvD

end Paper2.ExtKNTW18Nest
