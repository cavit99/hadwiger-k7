module

public import GraphMinor.GM09.EarCompare
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.DiscDrawing

/-! Ring crossings and minimum linkages for returns to an inner boundary.
The arguments here come from `Paper2.ExtLinkages.ExcursionReturns` at
revision `1c321dc` and apply to the clean exterior of a TW rendition. -/

@[expose] public section

namespace Paper2.ExtTW2022

open Graph Set GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface
open Topology

/-- When an excursion leaves a ring surrounding the inner disc, the
interior of the disc cut off by the excursion meets that ring. -/
theorem ring_meets_ear_interior {D Δ₀ c L A B : Set EuclideanPlane}
    {a b : EuclideanPlane} (E : EarData Δ₀ c L A B a b)
    (hD : IsClosedDisc D) (hinner : Δ₀ ⊆ interior D) (hdeep : ¬ c ⊆ D) :
    (interior L ∩ discBd D).Nonempty := by
  by_contra hn
  have hdis : Disjoint (interior L) (discBd D) :=
    disjoint_left.mpr fun x hx hy => hn ⟨x, hx, hy⟩
  have hconn : IsPreconnected (interior L) := by
    rw [interior_eq_discInt_plane E.disc]
    exact E.disc.isPreconnected_discInt
  rcases subset_interior_or_compl hD hconn hdis with hin | hout
  · apply hdeep
    have hLD : L ⊆ D := by
      rw [← closure_interior_of_isClosedDisc E.disc]
      exact closure_minimal (hin.trans interior_subset) hD.isCompact.isClosed
    exact E.c_subset_L.trans hLD
  · have ha : a ∈ closure (interior L) := by
      rw [closure_interior_of_isClosedDisc E.disc]
      exact E.c_subset_L E.left_mem_c
    obtain ⟨x, hxD, hxL⟩ := mem_closure_iff.mp ha _ isOpen_interior
      (hinner (Surface.discBd_subset Δ₀ E.left_mem))
    exact hout hxL (interior_subset hxD)

private theorem ncard_edges_lt_of_split {V E : Type} {P Q R : Graph V E} {a b : V}
    (hP : E(P).Finite) (hQ : Q ≤ P) (hR : R ≤ P)
    (hr : IsGraphPathWithEnds P R a b) (hab : a ≠ b)
    (hd : Disjoint E(Q) E(R)) : E(Q).ncard < E(P).ncard := by
  obtain ⟨e, he, _⟩ := hr.exists_inc_left_of_ne hab
  refine Set.ncard_lt_ncard ⟨hQ.edgeSet_mono, fun h => ?_⟩ hP
  exact disjoint_left.mp hd (h (hR.edgeSet_mono he)) he

private theorem edge_disjoint_of_arc_inter {V E : Type} {G P Q : Graph V E}
    {x y : V} (hQ : IsGraphPathWithEnds G Q x y) (hne : x ≠ y) (hPG : P ≤ G)
    (hV : V(Q) ∩ V(P) = {x, y}) (hnot : ¬ Q ≤ P) : Disjoint E(Q) E(P) := by
  rw [disjoint_left]
  intro f hfQ hfP
  obtain ⟨a, b, hlink⟩ := Q.exists_isLink_of_mem_edgeSet hfQ
  have hlP := (hPG.isLink_iff hfP).mpr (hlink.mono hQ.le)
  have ha : a ∈ ({x, y} : Set V) := hV ▸ ⟨hlink.left_mem, hlP.left_mem⟩
  have hb : b ∈ ({x, y} : Set V) := hV ▸ ⟨hlink.right_mem, hlP.right_mem⟩
  have hab : a ≠ b := by
    intro h
    subst b
    exact hQ.not_isLoopAt hfQ a (hlink.mono hQ.le)
  have hf : Q.IsLink f x y := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
    · exact (hab rfl).elim
    · exact hlink
    · exact hlink.symm
    · exact (hab rfl).elim
  let W : GraphWalk Q x y := .cons hf (.nil hf.right_mem)
  have hS : W.IsSimple := by simp [W, GraphWalk.IsSimple, hne]
  have hW := (isGraphPathWithEnds_walkSubgraph hS).mono hQ.le
  have hWQ := walkSubgraph_le W
  have heq : walkSubgraph W = Q := eq_of_isGraphPathWithEnds_le hQ hW hWQ hQ le_rfl
  apply hnot
  rw [← heq, (Compatible.of_le_le hW.le hPG).le_iff, edgeSet_walkSubgraph, vertexSet_walkSubgraph]
  constructor
  · intro v hv
    have hv' : v ∈ ({x, y} : Set V) := by simpa [W] using hv
    exact ((hV.symm ▸ hv') : v ∈ V(Q) ∩ V(P)).2
  · intro e he
    have : e = f := by simpa [W] using he
    exact this.symm ▸ hfP

/-- A ring crossing the open pocket of a dive has an arc in the pocket
with its ends on the dive and its interior disjoint from the dive.
The hypothesis of two contact vertices is met when the dive reaches a
strictly outer ring and then returns to the inner interface. -/
theorem exists_ring_arc_in_ear {V E : Type} {G C P : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) {D Δ₀ L A B : Set EuclideanPlane}
    {a b : EuclideanPlane} (ear : EarData Δ₀ (graphDrawingSubgraphU Γ P) L A B a b)
    (hPG : P ≤ G) (hC : IsGraphCircuit G C) (hD : IsClosedDisc D)
    (hDbd : discBd D = graphDrawingSubgraphU Γ C) (hinner : Δ₀ ⊆ interior D)
    (hdeep : ¬ graphDrawingSubgraphU Γ P ⊆ D)
    {v w : V} (hv : v ∈ V(C) ∩ V(P)) (hw : w ∈ V(C) ∩ V(P)) (hvw : v ≠ w) :
    ∃ x y, x ≠ y ∧ ∃ Q : Graph V E, Q ≤ C ∧ IsGraphPathWithEnds G Q x y ∧
      V(Q) ∩ V(P) = {x, y} ∧ Disjoint E(Q) E(P) ∧ graphDrawingSubgraphU Γ Q ⊆ L := by
  classical
  obtain ⟨z, hzL, hzD⟩ := ring_meets_ear_interior ear hD hinner hdeep
  have hzP : z ∉ graphDrawingSubgraphU Γ P := by
    intro h
    have hb : z ∈ discBd L := ear.bdL ▸ Or.inr h
    rw [interior_eq_discInt_plane ear.disc] at hzL
    exact hzL.2 hb
  have hd₀ : Disjoint (discBd D) Δ₀ := by
    refine disjoint_left.mpr fun u hu hu₀ => ?_
    have huI := hinner hu₀
    rw [interior_eq_discInt_plane hD] at huI
    exact huI.2 hu
  have hex : ∃ n : ℕ, ∃ x y : V, x ≠ y ∧ x ∈ V(P) ∧ y ∈ V(P) ∧
      ∃ Q : Graph V E, Q ≤ C ∧ IsGraphPathWithEnds G Q x y ∧
        z ∈ graphDrawingSubgraphU Γ Q ∧ E(Q).ncard = n := by
    have hbd : subBd D = graphDrawingSubgraphU Γ C := (subBd_eq_discBd_plane hD).trans hDbd
    obtain ⟨Q₁, Q₂, h₁, h₂, h₁p, h₂p, _, _, _, _, _, hu⟩ :=
      circuit_two_arcs_drawing Γ hC hD hbd hv.1 hw.1 hvw
    rw [← hu.2] at hzD
    rcases hzD with hz | hz
    · exact ⟨_, v, w, hvw, hv.2, hw.2, Q₁, h₁, h₁p, hz, rfl⟩
    · exact ⟨_, v, w, hvw, hv.2, hw.2, Q₂, h₂, h₂p, hz, rfl⟩
  obtain ⟨x, y, hxy, hxP, hyP, Q, hQC, hQ, hzQ, hmin⟩ := Nat.find_spec hex
  have hQP : V(Q) ∩ V(P) = {x, y} := by
    refine subset_antisymm ?_ ?_
    · rintro u ⟨huQ, huP⟩
      by_contra hu
      have hux : u ≠ x := by
        rintro rfl
        exact hu (mem_insert _ _)
      have huy : u ≠ y := by
        rintro rfl
        exact hu (mem_insert_of_mem _ (mem_singleton _))
      obtain ⟨Q₁, Q₂, h₁, h₂, h₁p, h₂p, heq, _, hd⟩ := hQ.exists_split_at huQ
      have h₁G := h₁p.mono hQ.le
      have h₂G := h₂p.mono hQ.le
      have hUz : z ∈ graphDrawingSubgraphU Γ Q₁ ∪ graphDrawingSubgraphU Γ Q₂ := by
        rw [← graphDrawingSubgraphU_subgraphUnion Γ h₁G.le h₂G.le]
        have hu : subgraphUnion G Q₁ Q₂ = Q := by
          apply (Compatible.of_le_le (subgraphUnion_le h₁G.le h₂G.le) hQ.le).ext
          · rw [← heq, vertexSet_subgraphUnion, vertexSet_subgraphUnion]
          · rw [edgeSet_subgraphUnion h₁G.le h₂G.le, ← edgeSet_subgraphUnion h₁ h₂, heq]
        exact hu ▸ hzQ
      rcases hUz with hz | hz
      · have hlt := ncard_edges_lt_of_split hQ.edgeSet_finite h₁ h₂ h₂p huy hd
        exact (not_lt_of_ge (Nat.find_min' hex
          ⟨x, u, hux.symm, hxP, huP, Q₁, h₁.trans hQC, h₁G, hz, rfl⟩)) (hlt.trans_eq hmin)
      · have hlt := ncard_edges_lt_of_split hQ.edgeSet_finite h₂ h₁ h₁p hux.symm hd.symm
        exact (not_lt_of_ge (Nat.find_min' hex
          ⟨u, y, huy, huP, hyP, Q₂, h₂.trans hQC, h₂G, hz, rfl⟩)) (hlt.trans_eq hmin)
    · rintro u (rfl | rfl)
      · exact ⟨hQ.left_mem, hxP⟩
      · exact ⟨hQ.right_mem, hyP⟩
  have hd := edge_disjoint_of_arc_inter hQ hxy hPG hQP
    (fun h => hzP (graphDrawingSubgraphU_mono Γ h hzQ))
  let x' := (Γ.iso.vertexEquiv ⟨x, hQ.le.vertexSet_mono hQ.left_mem⟩).val
  let y' := (Γ.iso.vertexEquiv ⟨y, hQ.le.vertexSet_mono hQ.right_mem⟩).val
  have hinter : graphDrawingSubgraphU Γ Q ∩ graphDrawingSubgraphU Γ P = {x', y'} := by
    rw [graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hQ.le hPG hd, hQP,
      biUnion_insert, biUnion_singleton,
      graphDrawingVertexSet_eq_singleton Γ (hQ.le.vertexSet_mono hQ.left_mem),
      graphDrawingVertexSet_eq_singleton Γ (hQ.le.vertexSet_mono hQ.right_mem), singleton_union]
  have hline : IsLineWithEnds (graphDrawingSubgraphU Γ Q) x' y' :=
    (isLineWithEnds_graphDrawingSubgraphU Γ hQ hxy).1
  have hfree : Disjoint (graphDrawingSubgraphU Γ Q \ {x', y'}) (discBd L) := by
    rw [ear.bdL, disjoint_left]
    rintro u ⟨hu, hn⟩ (huA | huP)
    · have huD : u ∈ discBd D := hDbd ▸ graphDrawingSubgraphU_mono Γ hQC hu
      exact disjoint_left.mp hd₀ huD (Surface.discBd_subset _ (ear.A_subset huA))
    · exact hn (hinter ▸ ⟨hu, huP⟩)
  have hzOpen : z ∈ graphDrawingSubgraphU Γ Q \ {x', y'} :=
    ⟨hzQ, fun h => hzP ((hinter.symm ▸ h : z ∈ graphDrawingSubgraphU Γ Q ∩
      graphDrawingSubgraphU Γ P).2)⟩
  have hinside : graphDrawingSubgraphU Γ Q \ {x', y'} ⊆ interior L :=
    (subset_interior_or_compl ear.disc hline.isPreconnected_diff hfree).resolve_right
      (fun h => h hzOpen (interior_subset hzL))
  exact ⟨x, y, hxy, Q, hQC, hQ, hQP, hd, hline.subset_closure_diff.trans
    (closure_minimal (hinside.trans interior_subset) ear.disc.isCompact.isClosed)⟩

/-- A path between a vertex inside a disc and a vertex outside it meets
the circuit drawn on its boundary. -/
theorem contact_between_inside_and_outside {V E : Type} {G C P : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) {D : Set EuclideanPlane} (hD : IsClosedDisc D)
    (hCG : C ≤ G) (hbd : discBd D = graphDrawingSubgraphU Γ C)
    {a b : V} (hP : IsGraphPathWithEnds G P a b)
    (ha : graphDrawingVertexSet Γ a ⊆ D)
    (hb : ¬ graphDrawingVertexSet Γ b ⊆ D) : (V(P) ∩ V(C)).Nonempty := by
  apply nonempty_inter_vertexSet_of_nonempty_inter_subgraphU Γ hP.le hCG
  rw [← hbd]
  by_contra hn
  have hd := disjoint_left.mpr fun x hx hy => hn ⟨x, hx, hy⟩
  rcases subset_interior_or_compl hD (isPreconnected_graphDrawingSubgraphU Γ hP) hd with h | h
  · exact hb ((graphDrawingVertexSet_subset_subgraphU_of_mem Γ hP.right_mem).trans
      (h.trans interior_subset))
  · let x := (Γ.iso.vertexEquiv ⟨a, hP.le.vertexSet_mono hP.left_mem⟩).val
    have hx : x ∈ graphDrawingVertexSet Γ a := ⟨_, rfl⟩
    exact h (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hP.left_mem hx) (ha hx)

private theorem ring_arc_union_covers_ring {V E : Type} {G C Q T : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) {D : Set EuclideanPlane} (hD : IsClosedDisc D)
    (hC : IsGraphCircuit G C) (hbd : discBd D = graphDrawingSubgraphU Γ C)
    {x y : V} (hxy : x ≠ y) (hQC : Q ≤ C) (hTC : T ≤ C)
    (hQ : IsGraphPathWithEnds G Q x y) (hT : IsGraphPathWithEnds G T x y)
    (hV : V(Q) ∩ V(T) = {x, y}) (hE : Disjoint E(Q) E(T)) :
    graphDrawingSubgraphU Γ Q ∪ graphDrawingSubgraphU Γ T = discBd D := by
  obtain ⟨A, B, _, _, _, _, _, _, _, hA, hB, hAB, hu⟩ :=
    circuit_two_arcs_drawing Γ hC hD ((subBd_eq_discBd_plane hD).trans hbd)
      (hQC.vertexSet_mono hQ.left_mem) (hQC.vertexSet_mono hQ.right_mem) hxy
  have hQline := (isLineWithEnds_graphDrawingSubgraphU Γ hQ hxy).1
  have hTline := (isLineWithEnds_graphDrawingSubgraphU Γ hT hxy).1
  have hsQ : graphDrawingSubgraphU Γ Q ⊆ graphDrawingSubgraphU Γ A ∪ graphDrawingSubgraphU Γ B :=
    hu.symm ▸ hbd ▸ graphDrawingSubgraphU_mono Γ hQC
  have hsT : graphDrawingSubgraphU Γ T ⊆ graphDrawingSubgraphU Γ A ∪ graphDrawingSubgraphU Γ B :=
    hu.symm ▸ hbd ▸ graphDrawingSubgraphU_mono Γ hTC
  have hne : graphDrawingSubgraphU Γ Q ≠ graphDrawingSubgraphU Γ T := by
    intro he
    have hi := graphDrawingSubgraphU_inter_of_disjoint_edgeSet Γ hQ.le hT.le hE
    rw [hV, biUnion_insert, biUnion_singleton,
      graphDrawingVertexSet_eq_singleton Γ (hQ.le.vertexSet_mono hQ.left_mem),
      graphDrawingVertexSet_eq_singleton Γ (hQ.le.vertexSet_mono hQ.right_mem), singleton_union,
      ← he, inter_self] at hi
    have h := hQline.nonempty_sdiff
    rw [hi, sdiff_self] at h
    exact not_nonempty_empty h
  rcases line_eq_or_eq_of_subset_union hQline hA hB hAB hsQ with h | h <;>
    rcases line_eq_or_eq_of_subset_union hTline hA hB hAB hsT with h' | h'
  · exact (hne (h.trans h'.symm)).elim
  · rw [h, h', hu]
  · rw [h, h', union_comm, hu]
  · exact (hne (h.trans h'.symm)).elim

/-- If a dive reaches a vertex strictly beyond a ring, it offers an arc
inside its pocket that could replace an off-ring edge. The arc lies on
the ring, and its internal vertices are disjoint from the dive. -/
theorem exists_shortcut_for_deep_return {V E : Type} {G : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) {s : ℕ} {C : Fin s → Graph V E}
    (hC : ∀ i, IsGraphCircuit G (C i))
    (hdis : Pairwise fun i j => Disjoint V(C i) V(C j))
    {j : Fin s} {D Δ₀ L A B : Set EuclideanPlane} (hD : IsClosedDisc D)
    (hbd : discBd D = graphDrawingSubgraphU Γ (C j)) (hinner : Δ₀ ⊆ interior D)
    {P : Graph V E} {a b w : V} (hP : IsGraphPathWithEnds G P a b)
    (hw : w ∈ V(P)) (hwD : ¬ graphDrawingVertexSet Γ w ⊆ D)
    (ear : EarData Δ₀ (graphDrawingSubgraphU Γ P) L A B
      (Γ.iso.vertexEquiv ⟨a, hP.le.vertexSet_mono hP.left_mem⟩).val
      (Γ.iso.vertexEquiv ⟨b, hP.le.vertexSet_mono hP.right_mem⟩).val) :
    ∃ x y, x ≠ y ∧ ∃ Q T : Graph V E, Q ≤ C j ∧ T ≤ P ∧
      IsGraphPathWithEnds G Q x y ∧ IsGraphPathWithEnds G T x y ∧
      V(Q) ∩ V(P) = {x, y} ∧ graphDrawingSubgraphU Γ Q ⊆ L ∧
      ∃ e ∈ E(T), ∀ k, e ∉ E(C k) := by
  classical
  obtain ⟨P₁, P₂, h₁, h₂, h₁p, h₂p, _, h₁₂, _⟩ := hP.exists_split_at hw
  have haD : graphDrawingVertexSet Γ a ⊆ D := by
    rw [graphDrawingVertexSet_eq_singleton Γ (hP.le.vertexSet_mono hP.left_mem), singleton_subset_iff]
    exact interior_subset (hinner (Surface.discBd_subset _ ear.left_mem))
  have hbD : graphDrawingVertexSet Γ b ⊆ D := by
    rw [graphDrawingVertexSet_eq_singleton Γ (hP.le.vertexSet_mono hP.right_mem), singleton_subset_iff]
    exact interior_subset (hinner (Surface.discBd_subset _ ear.right_mem))
  have hwC : w ∉ V(C j) := by
    intro h
    apply hwD
    refine (graphDrawingVertexSet_subset_subgraphU_of_mem Γ h).trans ?_
    rw [← hbd]
    exact Surface.discBd_subset D
  obtain ⟨u, hu₁, huC⟩ := contact_between_inside_and_outside Γ hD (hC j).1 hbd
    (h₁p.mono hP.le) haD hwD
  obtain ⟨v, hv₂, hvC⟩ := contact_between_inside_and_outside Γ hD (hC j).1 hbd
    (h₂p.symm.mono hP.le) hbD hwD
  have huv : u ≠ v := by
    rintro rfl
    have : u ∈ V(P₁) ∩ V(P₂) := ⟨hu₁, hv₂⟩
    rw [h₁₂, mem_singleton_iff] at this
    exact hwC (this ▸ huC)
  have hdeep : ¬ graphDrawingSubgraphU Γ P ⊆ D := fun h =>
    hwD ((graphDrawingVertexSet_subset_subgraphU_of_mem Γ hw).trans h)
  obtain ⟨x, y, hxy, Q, hQC, hQ, hQP, hd, hQL⟩ :=
    exists_ring_arc_in_ear Γ ear hP.le (hC j) hD hbd hinner hdeep
      ⟨huC, h₁.vertexSet_mono hu₁⟩ ⟨hvC, h₂.vertexSet_mono hv₂⟩ huv
  have hx : x ∈ V(Q) ∩ V(P) := hQP ▸ mem_insert x _
  have hy : y ∈ V(Q) ∩ V(P) := hQP ▸ mem_insert_of_mem x (mem_singleton y)
  obtain ⟨T, hTP, _, hT⟩ := hP.exists_subpath hx.2 hy.2
  refine ⟨x, y, hxy, Q, T, hQC, hTP, hQ, hT, hQP, hQL, ?_⟩
  rcases path_inter_isPath_or_exists_shorter_subpath (hC j).1 hT
    (hQC.vertexSet_mono hx.1) with ⟨z, _, hI⟩ | ⟨l, hl, m, e, he, hlink, hn, _⟩
  · have hIT : subgraphInter G (C j) T ≤ T := subgraphInter_le_right (hC j).1 hT.le
    have hIC : subgraphInter G (C j) T ≤ C j := subgraphInter_le_left (hC j).1 hT.le
    have hyI : y ∈ V(subgraphInter G (C j) T) := by
      rw [vertexSet_subgraphInter]
      exact ⟨hQC.vertexSet_mono hy.1, hT.right_mem⟩
    obtain ⟨J, hJ, _, hJp⟩ := hI.exists_subpath hI.left_mem hyI
    have hTC : T ≤ C j := by
      rw [← eq_of_isGraphPathWithEnds_le hT hJp (hJ.trans hIT) hT le_rfl]
      exact hJ.trans hIC
    have hVT : V(Q) ∩ V(T) = {x, y} :=
      subset_antisymm ((inter_subset_inter_right _ hTP.vertexSet_mono).trans hQP.subset)
        (by rintro l (rfl | rfl)
            · exact ⟨hQ.left_mem, hT.left_mem⟩
            · exact ⟨hQ.right_mem, hT.right_mem⟩)
    have hcover := ring_arc_union_covers_ring Γ hD (hC j) hbd hxy hQC hTC hQ hT hVT
      (hd.mono_right hTP.edgeSet_mono)
    have hVT' : V(C j) ∩ V(P) ⊆ V(T) := by
      rintro l ⟨hlC, hlP⟩
      have hlG := (hC j).1.vertexSet_mono hlC
      let l' := (Γ.iso.vertexEquiv ⟨l, hlG⟩).val
      have hpos : l' ∈ graphDrawingVertexSet Γ l := ⟨hlG, rfl⟩
      have hlU := graphDrawingVertexSet_subset_subgraphU_of_mem Γ hlC hpos
      rw [← hbd, ← hcover] at hlU
      rcases hlU with h | h
      · have hin := mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU Γ hQ.le hlG
          (by rwa [graphDrawingVertexSet_eq_singleton Γ hlG, singleton_subset_iff])
        have hmem : l ∈ ({x, y} : Set V) := hQP ▸ ⟨hin, hlP⟩
        exact (hVT.symm ▸ hmem : l ∈ V(Q) ∩ V(T)).2
      · exact mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU Γ hT.le hlG
          (by rwa [graphDrawingVertexSet_eq_singleton Γ hlG, singleton_subset_iff])
    obtain ⟨U, hU, hUp, _⟩ := h₁p.exists_subpath hu₁ h₁p.right_mem
    obtain ⟨W, hW, hWp, _⟩ := h₂p.exists_subpath h₂p.left_mem hv₂
    have hUW : V(U) ∩ V(W) = {w} :=
      subset_antisymm ((inter_subset_inter hU.vertexSet_mono hW.vertexSet_mono).trans h₁₂.subset)
        (singleton_subset_iff.mpr ⟨hUp.right_mem, hWp.left_mem⟩)
    have hU' := hUp.mono h₁
    have hW' := hWp.mono h₂
    have hUWp := hU'.subgraphUnion hW' hUW
    obtain ⟨Z, hZT, _, hZp⟩ := hT.exists_subpath
      (hVT' ⟨huC, h₁.vertexSet_mono hu₁⟩) (hVT' ⟨hvC, h₂.vertexSet_mono hv₂⟩)
    have heq := eq_of_isGraphPathWithEnds_le hP hZp (hZT.trans hTP)
      (hUWp.mono hP.le) hUWp.le
    have hwZ : w ∈ V(Z) := by
      rw [heq, vertexSet_subgraphUnion]
      exact Or.inl hUp.right_mem
    exact (hwC (hTC.vertexSet_mono (hZT.vertexSet_mono hwZ))).elim
  · exact ⟨e, he, not_mem_edgeSet_of_endpoint_mem_disjoint_family
      (fun j => (hC j).1) hdis hlink hl hn⟩

theorem reroute_prescribed_ends {V E : Type} {G P T Q : Graph V E}
    {a b x y : V} (hP : IsGraphPathWithEnds G P a b)
    (hT : IsGraphPathWithEnds G T x y) (hTP : T ≤ P) (hQ : IsGraphPathWithEnds G Q x y) :
    ∃ P', IsGraphPathWithEnds G P' a b ∧ V(P') ⊆ V(P) ∪ V(Q) ∧
      E(P') ⊆ (E(P) \ E(T)) ∪ E(Q) := by
  rcases exists_decomp_of_isGraphPathWithEnds_le hP hT hTP with
    ⟨A, B, hA, hB, ha, hb, _, hAd, hBd⟩ | ⟨A, B, hA, hB, ha, hb, _, hAd, hBd⟩
  · exact reroute_path_along_arc hP hTP ⟨A, B, hA, hB, ha, hb, hAd, hBd⟩ hQ
  · exact reroute_path_along_arc hP hTP ⟨A, B, hA, hB, ha, hb, hAd, hBd⟩ hQ.symm

/-- A linkage minimising its union with fixed rings cannot shortcut an
off-ring edge along a ring arc unless another linkage path blocks the
arc. The minimisation keeps both the endpoint pairs and the absence of
extra boundary visits. -/
theorem exists_linkage_blocking_ring_returns {V E : Type} {G : Graph V E}
    {s r : ℕ} (C : Fin s → Graph V E) (hCG : ∀ j, C j ≤ G)
    (hfin : E(G).Finite) (B : Set V) (a b : Fin r → V)
    (hex : ∃ P : Fin r → Graph V E,
      (∀ i, IsGraphPathWithEnds G (P i) (a i) (b i) ∧ V(P i) ∩ B = {a i, b i}) ∧
      Pairwise (fun i j => Disjoint V(P i) V(P j))) :
    ∃ P : Fin r → Graph V E,
      (∀ i, IsGraphPathWithEnds G (P i) (a i) (b i) ∧ V(P i) ∩ B = {a i, b i}) ∧
      Pairwise (fun i j => Disjoint V(P i) V(P j)) ∧
      (∀ F : Fin r → Graph V E,
        (∀ i, IsGraphPathWithEnds G (F i) (a i) (b i) ∧ V(F i) ∩ B = {a i, b i}) →
        Pairwise (fun i j => Disjoint V(F i) V(F j)) → totalUnionEdges C P ≤ totalUnionEdges C F) ∧
      ∀ (i : Fin r) (j : Fin s) {T Q : Graph V E} {x y : V},
        T ≤ P i → IsGraphPathWithEnds G T x y → Q ≤ C j →
        IsGraphPathWithEnds G Q x y → Disjoint V(Q) B →
        (∃ e ∈ E(T), ∀ k, e ∉ E(C k)) →
        ∃ k ≠ i, (V(Q) ∩ V(P k)).Nonempty := by
  classical
  let valid (P : Fin r → Graph V E) : Prop :=
    (∀ i, IsGraphPathWithEnds G (P i) (a i) (b i) ∧ V(P i) ∩ B = {a i, b i}) ∧
    Pairwise (fun i j => Disjoint V(P i) V(P j))
  obtain ⟨D, P, hP, hmin⟩ :=
    exists_min_totalUnionEdges (fun D P => D = C ∧ valid P) (by
      obtain ⟨P, hP⟩ := hex
      exact ⟨C, P, rfl, hP⟩)
  obtain ⟨hDC, hpath, hdis⟩ := hP
  subst D
  refine ⟨P, hpath, hdis, fun F hF hFd => hmin C F ⟨rfl, hF, hFd⟩, ?_⟩
  intro i j T Q x y hTP hT hQC hQ hQB hedge
  by_contra hblocked
  have hfree (k : Fin r) (hk : k ≠ i) : Disjoint V(Q) V(P k) := by
    exact disjoint_left.mpr fun v hvQ hvP => hblocked ⟨k, hk, v, hvQ, hvP⟩
  obtain ⟨P', hP', hV', hE'⟩ := reroute_prescribed_ends (hpath i).1 hT hTP hQ
  obtain ⟨e, he, ho⟩ := hedge
  obtain ⟨hd', hlt⟩ := totalUnionEdges_lt_of_reroute_path hfin hCG
    (fun k => (hpath k).1.le) hdis hTP hQC hV' hE' hfree he ho
  apply (not_lt_of_ge (hmin C (Function.update P i P') ⟨rfl, ⟨?_, hd'⟩⟩)) hlt
  intro k
  by_cases hk : k = i
  · subst k
    rw [Function.update_self]
    refine ⟨hP', subset_antisymm ?_ ?_⟩
    · rintro v ⟨hv, hvB⟩
      rcases hV' hv with hp | hq
      · exact (hpath i).2 ▸ ⟨hp, hvB⟩
      · exact (disjoint_left.mp hQB hq hvB).elim
    · have haB : a i ∈ B := ((hpath i).2 ▸ mem_insert _ _ :
        a i ∈ V(P i) ∩ B).2
      have hbB : b i ∈ B := ((hpath i).2 ▸ mem_insert_of_mem _ (mem_singleton _) :
        b i ∈ V(P i) ∩ B).2
      rintro v (rfl | rfl)
      · exact ⟨hP'.left_mem, haB⟩
      · exact ⟨hP'.right_mem, hbB⟩
  · rw [Function.update_of_ne hk]
    exact hpath k

end Paper2.ExtTW2022
