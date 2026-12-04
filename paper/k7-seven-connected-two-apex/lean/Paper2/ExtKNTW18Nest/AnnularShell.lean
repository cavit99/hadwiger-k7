module

public import Paper2.ExtKNTW18Nest.AnnularTransfer
import Paper2.ExtKNTW18Nest.EarSchedule

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- The shell for a slit retains all its vertices and removes the
edges owned by the old core or the new ring. Its open edges avoid
both banks, and adjoining the removed edges recovers the full core. -/
theorem annular_shell_without_bank_edges (hcomp : S.IsComposition U N) (P : Presentation N)
    (hinner : IsClosedDisc P.Δ₀) {D R : Set EuclideanPlane} (hD : IsClosedDisc D)
    (hR : IsClosedDisc R) (hDR : D ⊆ R) (h₀D : P.Δ₀ ⊆ D) (hN : IsNormal P.Γ D)
    {C : Graph V E} (hC : C ≤ N.G) (hbd : discBd R = graphDrawingSubgraphU P.Γ C) :
    let A := coreInDisc S U P D
    let B₀ := graphInDisc P.Γ (R \ interior D)
    let B := B₀.restrict (E(B₀) \ (E(A) ∪ E(C)))
    let G := coreInDisc S U P R
    let K := subgraphUnion G A C
    B ≤ B₀ ∧ B ≤ N.G ∧ B ≤ G ∧ C ≤ B₀ ∧ A ≤ G ∧ C ≤ G ∧
      subgraphUnion G K B = G ∧ V(B) = V(B₀) ∧
      V(A) ∩ V(B) = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier D} ∧
      graphDrawingSubgraphU P.Γ B ⊆ R \ interior D ∧ Disjoint E(B) E(A) ∧
      Disjoint E(B) E(C) ∧ ∀ e ∈ E(B), Disjoint (graphDrawingEdgeSet P.Γ e) (frontier D ∪ frontier R) := by
  intro A B₀ B G K
  obtain ⟨hA, hB₀, hUnion, hinterface⟩ := annular_core_split hcomp P hinner hD
    hR.isCompact.isClosed hDR h₀D hN
  change subgraphUnion G A B₀ = G at hUnion
  have hB : B ≤ B₀ := restrict_le
  have hBN : B ≤ N.G := hB.trans (graphInDisc_le P.Γ _)
  have hBG : B ≤ G := hB.trans hB₀
  have hcl : IsClosed (R \ interior D) := hR.isCompact.isClosed.sdiff isOpen_interior
  have hCB : C ≤ B₀ := by
    apply le_graphInDisc_of_drawing P.Γ hcl hC
    rw [← hbd]
    intro z hz
    exact ⟨discBd_subset _ hz, fun h =>
      (interior_eq_discInt_plane hR ▸ interior_mono hDR h).2 hz⟩
  have hCG : C ≤ G := hCB.trans hB₀
  have hK : K ≤ G := subgraphUnion_le hA hCG
  have hV : V(B) = V(B₀) := rfl
  have hE : E(B) = E(B₀) \ (E(A) ∪ E(C)) := by
    rw [edgeSet_restrict, inter_eq_right.mpr sdiff_subset]
  refine ⟨hB, hBN, hBG, hCB, hA, hCG, ?_, hV, hV.symm ▸ hinterface,
    (graphDrawingSubgraphU_mono P.Γ hB).trans (graphInDisc_drawing P.Γ hcl),
    Set.disjoint_left.mpr (fun _ he heA => (hE ▸ he).2 (Or.inl heA)),
    Set.disjoint_left.mpr (fun _ he heC => (hE ▸ he).2 (Or.inr heC)), ?_⟩
  · have hA₀V : V(G) = V(A) ∪ V(B₀) := hUnion ▸ vertexSet_subgraphUnion G A B₀
    have hA₀E : E(G) = E(A) ∪ E(B₀) := hUnion ▸ edgeSet_subgraphUnion hA hB₀
    apply (Compatible.of_le_le (subgraphUnion_le hK hBG) le_rfl).ext
    · rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, hV, union_assoc,
        union_eq_right.mpr hCB.vertexSet_mono]
      exact hA₀V.symm
    · rw [edgeSet_subgraphUnion hK hBG, edgeSet_subgraphUnion hA hCG, hE]
      apply subset_antisymm
      · exact union_subset (union_subset hA.edgeSet_mono hCG.edgeSet_mono)
          (sdiff_subset.trans hB₀.edgeSet_mono)
      · intro e he
        by_cases h : e ∈ E(A) ∪ E(C)
        · exact Or.inl h
        · exact Or.inr ⟨(hA₀E ▸ he).resolve_left (fun heA => h (Or.inl heA)), h⟩
  · intro e he
    refine Set.disjoint_left.mpr fun z hz hzF => ?_
    have heN := hBN.edgeSet_mono he
    rcases hzF with hzD | hzR
    · have heD := hN e heN ⟨z, hz, hzD⟩
      have heA : e ∈ E(A) := by
        change e ∈ E(coreInDisc S U P D)
        rw [coreInDisc, edgeSet_subgraphUnion hcomp.1.1.1 ((graphInDisc_le P.Γ D).trans hcomp.1.1.2.1),
          edgeSet_graphInDisc P.Γ hD.isCompact.isClosed]
        exact Or.inr ⟨heN, heD.trans hD.isCompact.isClosed.frontier_subset⟩
      exact (hE ▸ he).2 (Or.inl heA)
    · have hzC := hbd ▸ frontier_eq_discBd_plane hR ▸ hzR
      rcases mem_subgraphU_cases P.Γ hC hzC with ⟨v, hv, rfl⟩ | ⟨f, hf, hzf, _⟩
      · exact edgeSet_disjoint_V P.Γ heN hz (vertexPt_mem_V P.Γ (hC.vertexSet_mono hv))
      · exact (hE ▸ he).2 (Or.inr ((eq_of_mem_edgeSet P.Γ heN (hC.edgeSet_mono hf) hz hzf).symm ▸ hf))

/-- Restore the non-wrapping ring edges after scheduling the stripped
shell. An edge of the ring goes in the slot of its later endpoint. -/
theorem extend_annular_edge_slots {G B P : Graph V E}
    (hB : B ≤ G) (hP : P ≤ G) (hG : subgraphUnion G B P = G)
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (b : Fin (q + 1) → Fin (p + 1)) (home : V → Fin (q + 1))
    (hslots : ∀ e ∈ E(B), ∃ i : Fin (q + 1), ∀ v, B.Inc e v →
      (∃ j, s j = v ∧ j ≤ b i ∧ ∀ k < i, b k ≤ j) ∨
      (∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val)) ∨
      (v ∉ range s ∧ v ∉ range r ∧ home v = i))
    (hring : ∀ e ∈ E(P), ∃ (j k : Fin (q + 1)), j.val + 1 = k.val ∧ P.IsLink e (r j) (r k)) :
    ∀ e ∈ E(G), ∃ i : Fin (q + 1), ∀ v, G.Inc e v →
      (∃ j, s j = v ∧ j ≤ b i ∧ ∀ k < i, b k ≤ j) ∨
      (∃ j, r j = v ∧ (j = i ∨ j.val + 1 = i.val)) ∨
      (v ∉ range s ∧ v ∉ range r ∧ home v = i) := by
  intro e he
  have hE : E(G) = E(B) ∪ E(P) := hG ▸ edgeSet_subgraphUnion hB hP
  rcases hE ▸ he with heB | heP
  · obtain ⟨i, hi⟩ := hslots e heB
    obtain ⟨u, w, h⟩ := B.exists_isLink_of_mem_edgeSet heB
    refine ⟨i, fun v hv => hi v ?_⟩
    rcases (isLink_iff_inc.mp (h.mono hB)).2.2 v hv with rfl | rfl
    · exact h.inc_left
    · exact h.inc_right
  · obtain ⟨j, k, hjk, he⟩ := hring e heP
    refine ⟨k, fun v hv => Or.inr (Or.inl ?_)⟩
    rcases (isLink_iff_inc.mp (he.mono hP)).2.2 v hv with rfl | rfl
    · exact ⟨j, rfl, Or.inr hjk⟩
    · exact ⟨k, rfl, Or.inl rfl⟩

/-- Injective labelling preserves occurrence slots and sends the
traversers of each gap to their labelled image. -/
theorem relabel_annular_arcs {X Y : Type} {q : ℕ} (a : BoundaryArcs X q)
    {D : Set X} (f : X → Y) (hf : InjOn f D) :
    ∃ b : BoundaryArcs Y q,
      (∀ x ∈ D, b.slots (f x) = a.slots x) ∧
      (∀ i, b.traversers (f '' D) i = f '' a.traversers D i) := by
  classical
  let preimage_of (y : Y) (hy : y ∈ f '' D) : X := Exists.choose hy
  have hpre (x : X) (hx : x ∈ D) :
      preimage_of (f x) (mem_image_of_mem f hx) = x :=
    hf (Exists.choose_spec (mem_image_of_mem f hx)).1 hx (Exists.choose_spec (mem_image_of_mem f hx)).2
  let b : BoundaryArcs Y q :=
    ⟨fun y => if hy : y ∈ f '' D then a.first (preimage_of y hy) else 0,
     fun y => if hy : y ∈ f '' D then a.last (preimage_of y hy) else 0⟩
  have hpoint (x : X) (hx : x ∈ D) : b.first (f x) = a.first x ∧ b.last (f x) = a.last x := by
    simp only [b, dite_eq_left (mem_image_of_mem f hx), hpre x hx, and_self]
  refine ⟨b, fun x hx => by simp only [BoundaryArcs.slots, (hpoint x hx).1, (hpoint x hx).2], ?_⟩
  intro i
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hi⟩
    exact ⟨x, ⟨hx, by simpa only [BoundaryArcs.gaps, (hpoint x hx).1, (hpoint x hx).2] using hi⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hi⟩, rfl⟩
    exact ⟨mem_image_of_mem f hx, by simpa only [BoundaryArcs.gaps, (hpoint x hx).1, (hpoint x hx).2] using hi⟩

end Paper2.ExtKNTW18Nest
