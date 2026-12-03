module

public import GraphMinor.GM09.PlanarNests
import GraphMinor.GM12.Section1

/-! Splitting a drawn path at its first contact with a rim. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface GM09 GM09.PlanarNests GM11 GM14 Set Topology

private theorem simple_walk_no_loop {V E : Type*} {G : Graph V E} {a b x : V} {f : E}
    (W : GraphWalk G a b) (hW : W.IsSimple) (hf : f ∈ W.edges) (hl : G.IsLink f x x) :
    False := by
  induction W with
  | nil _ => simp at hf
  | @cons u v _ e he W ih =>
    rcases List.mem_cons.mp hf with rfl | hf
    · have hu : u = x := by rcases he.left_eq_or_eq hl with h | h <;> exact h
      have hv : v = x := by rcases he.symm.left_eq_or_eq hl with h | h <;> exact h
      exact (List.nodup_cons.mp hW).1 ((hu.trans hv.symm) ▸ W.start_mem_support)
    · exact ih (List.nodup_cons.mp hW).2 hf

/-- The prefix up to a first contact meets the rim in just that contact.
Both pieces retain their original vertices and edges. -/
theorem first_rim_contact {S : Type*} [TopologicalSpace S] [T2Space S]
    {H C P : Drawing S} {a b : S} (hC : C.IsSubdrawing H) (hP : P.IsSubdrawing H)
    (hp : P.IsPathBetween a b) (hHit : (P.V ∩ C.V).Nonempty) :
    ∃ v ∈ C.V, ∃ (W : GraphWalk H.toGraph a v) (W' : GraphWalk H.toGraph v b),
      (W.append W').IsSimple ∧ P = walkDrawing H (W.append W') ∧
      (walkDrawing H W).U ∩ C.U = {v} := by
  obtain ⟨L,hL,hV,hE⟩ := hp
  obtain ⟨M,hMV,hME⟩ := hP.exists_walk_up L
  have hM : M.IsSimple := by change M.support.Nodup; rw [hMV]; exact hL
  have hP_eq : P = walkDrawing H M := by
    apply Drawing.ext_of_V_E
    · rw [hV,walkDrawing_V,hMV]
    · rw [hE,walkDrawing_E,hME]
  obtain ⟨x,hxP,hxC⟩ := hHit
  have hxM : x ∈ M.support := by
    rw [hP_eq,walkDrawing_V] at hxP
    exact hxP
  obtain ⟨v,hv,W,W',hSplit,hFirst⟩ := exists_first_hit_split M ⟨x,hxM,hxC⟩
  have hS : (W.append W').IsSimple := hSplit ▸ hM
  have hW := (GM09.isSimple_of_append hS).1
  have hEdges : Disjoint (walkDrawing H W).E C.E := by
    rw [walkDrawing_E]
    refine disjoint_left.mpr fun e he heC => ?_
    obtain ⟨u,w,hl⟩ := (H.toGraph.edge_mem_iff_exists_isLink e).mp (hC.2 heC)
    have hlC := (hC.isLink_iff heC).mpr hl
    have hu := hFirst u (W.left_mem_support_of_mem_edges he hl) hlC.left_mem
    have hw := hFirst w (W.left_mem_support_of_mem_edges he hl.symm) hlC.right_mem
    rw [hu,hw] at hl
    exact simple_walk_no_loop W hW he hl
  refine ⟨v,hv,W,W',hS,hP_eq.trans (congrArg (walkDrawing H) hSplit),?_⟩
  rw [GM11.U_inter_of_disjoint (walkDrawing_isSubdrawing H W) hC hEdges,walkDrawing_V]
  ext x
  simp only [mem_inter_iff, mem_singleton_iff, mem_ofPred_eq]
  refine ⟨fun hx => hFirst x hx.1 hx.2,?_⟩
  rintro rfl
  exact ⟨W.end_mem_support,hv⟩

/-- A first-contact prefix starting strictly inside a closed disc stays
inside that disc, and reaches its frontier at the final vertex only. -/
theorem prefix_inside_rim {S : Type*} [TopologicalSpace S] [T2Space S]
    {H : Drawing S} {B : Set S} {a v : S} (W : GraphWalk H.toGraph a v)
    (hW : W.IsSimple) (hB : IsClosed B) (ha : a ∈ interior B)
    (hRim : (walkDrawing H W).U ∩ frontier B = {v}) :
    (walkDrawing H W).U \ {v} ⊆ interior B ∧ v ∈ frontier B := by
  have hv : v ∈ frontier B := (hRim.symm.subset (mem_singleton v)).2
  have hav : a ≠ v := fun he => (he.symm ▸ hv).2 ha
  have hLine := GM14.isLine_of_isPathBetween
    (Drawing.IsPathBetween.symm (walkDrawing_isPathBetween H hW)) hav.symm
  have hPre := IsLineWithEnds.isPreconnected_diff_left hLine hav.symm
  have hDisj : Disjoint ((walkDrawing H W).U \ {v}) (frontier B) := by
    refine disjoint_left.mpr fun p hp hpf => ?_
    exact hp.2 (hRim.subset ⟨hp.1,hpf⟩)
  have hSub := GM12.subset_of_disjoint_frontier hPre.1 hB hDisj hPre.2 (interior_subset ha)
  exact ⟨fun p hp => by
    by_contra h
    exact disjoint_left.mp hDisj hp ⟨subset_closure (hSub hp),h⟩,hv⟩

/-- If the intersection with a rim is itself a path, the suffix after
the first contact stays outside the open disc. -/
theorem suffix_outside_uncrossed_rim {S : Type*} [TopologicalSpace S] [T2Space S]
    {H C : Drawing S} {B : Set S} {a v b : S}
    (W : GraphWalk H.toGraph a v) (W' : GraphWalk H.toGraph v b)
    (hW : (W.append W').IsSimple) (hC : C.IsSubdrawing H)
    (hB : IsClosed B) (hRim : frontier B = C.U)
    (hExt : frontier (interior B)ᶜ = C.U) (hv : v ∈ C.V) (hb : b ∉ B)
    (hInf : IsDrawingPath (Drawing.inf H C (walkDrawing H (W.append W')))) :
    Disjoint (walkDrawing H W').U (interior B) := by
  have hbExt : b ∈ (interior B)ᶜ \ C.U :=
    ⟨fun h => hb (interior_subset h), fun h => hb (hB.frontier_subset (hRim.symm.subset h))⟩
  rcases walk_subset_disc_or_exists_outer_detour hC isOpen_interior.isClosed_compl hExt W'
      (GM09.isSimple_of_append hW).2 hv hbExt with hSub |
    ⟨u,huC,w,hwC,huw,W₁,W₂,W₃,hDecomp,hVC,hEC,_⟩
  · exact disjoint_left.mpr fun _ hp hi => hSub hp hi
  · exfalso
    let A := W.append W₁
    let T := walkDrawing H W₂
    let L := walkDrawing H A
    let R := walkDrawing H W₃
    let I := Drawing.inf H C (walkDrawing H (W.append W'))
    have hA : W.append W' = A.append (W₂.append W₃) := by
      rw [hDecomp,GraphWalk.append_assoc]
    have hTcontact : T.U ∩ C.U = {u,w} := by
      rw [GM11.U_inter_of_disjoint (walkDrawing_isSubdrawing H W₂) hC hEC]
      exact hVC
    have hCover : (walkDrawing H (W.append W')).U = L.U ∪ (T.U ∪ R.U) := by
      rw [hA,walkDrawing_append_U H A (W₂.append W₃),walkDrawing_append_U H W₂ W₃]
    have hUI : I.U = C.U ∩ (walkDrawing H (W.append W')).U :=
      Drawing.inf_U hC (walkDrawing_isSubdrawing H _)
    have huL : u ∈ L.U := L.V_subset_U (by rw [walkDrawing_V]; exact A.end_mem_support)
    have hwR : w ∈ R.U := R.V_subset_U (by rw [walkDrawing_V]; exact W₃.start_mem_support)
    have hSub : I.U ⊆ L.U ∪ R.U := by
      rw [hUI,hCover]
      rintro z ⟨hzC,hzL | hzT | hzR⟩
      · exact Or.inl hzL
      · have hz : z ∈ ({u,w} : Set S) := hTcontact.subset ⟨hzT,hzC⟩
        rcases mem_insert_iff.mp hz with rfl | hz
        · exact Or.inl huL
        · rcases mem_singleton_iff.mp hz with rfl
          exact Or.inr hwR
      · exact Or.inr hzR
    have huI : u ∈ I.U := by rw [hUI,hCover]; exact ⟨C.V_subset_U huC,Or.inl huL⟩
    have hwI : w ∈ I.U := by rw [hUI,hCover]; exact ⟨C.V_subset_U hwC,Or.inr (Or.inr hwR)⟩
    obtain ⟨p,_,hpL,hpR⟩ := isPreconnected_closed_iff.mp hInf.isPreconnected_U
      L.U R.U L.isClosed_U R.isClosed_U hSub ⟨u,huI,huL⟩ ⟨w,hwI,hwR⟩
    have hp₁ : p ∈ L.U ∩ (walkDrawing H (W₂.append W₃)).U := by
      rw [walkDrawing_append_U H W₂ W₃]; exact ⟨hpL,Or.inr hpR⟩
    have hp₂ : p ∈ (walkDrawing H (A.append W₂)).U ∩ R.U := by
      rw [walkDrawing_append_U H A W₂]; exact ⟨Or.inl hpL,hpR⟩
    have he₁ := walkDrawing_append_U_inter A (W₂.append W₃) (hA ▸ hW)
    have he₂ := walkDrawing_append_U_inter (A.append W₂) W₃
      (by rw [GraphWalk.append_assoc,← hA]; exact hW)
    exact huw ((mem_singleton_iff.mp (he₁.subset hp₁)).symm.trans
      (mem_singleton_iff.mp (he₂.subset hp₂)))

end Paper2.Surfaces
