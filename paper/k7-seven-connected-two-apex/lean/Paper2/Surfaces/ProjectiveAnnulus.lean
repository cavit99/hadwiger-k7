module

public import Paper2.Surfaces.AnnularPath
import GraphMinor.GM14.DiscSlope

/-! The Section 2 annular rerouting input and the closed-disc restriction
of the six projective linkage paths. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface GM09 GM09.PlanarNests GM11 GM14 Set Topology

/-- The case with six terminals and six output rings of Paper 2,
Lemma 2.2. This is an explicit Section 2 input. -/
def AnnulusRerouting : Prop :=
  ∀ (S : Type) [TopologicalSpace S] [T2Space S] [ConnectedSpace S],
    IsClosedSurface S →
    ∀ {H : Drawing S} {Δ Δ₀ : Set S}, IsClosedDisc Δ → H.U ⊆ Δ →
    ∀ (R : Fin 15 → Drawing S),
      IsDiscNest H Δ (R 0) (R 14) R →
      (∀ j, Disjoint (R j).U (discBd Δ)) →
      (∀ j, 2 ≤ (R j).V.ncard) →
      Δ₀ ⊆ discIns Δ (R 0) →
      ∀ (X Y : Fin 6 ↪ S), (∀ i, X i ∈ interior Δ₀) →
        H.U ∩ discBd Δ = range Y →
        ∀ (P₀ : Fin 6 → Drawing S),
          (∀ i, (P₀ i).IsSubdrawing H ∧ (P₀ i).IsPathBetween (X i) (Y i)) →
          (Pairwise fun i j => Disjoint (P₀ i).V (P₀ j).V) →
          ∃ (C : Fin 6 → Drawing S) (P : Fin 6 → Drawing S) (Y' : Fin 6 ↪ S),
            (∀ j, (C j).IsSubdrawing H ∧ (C j).IsCircuit ∧ (C j).U ⊆ Δ \ discBd Δ ∧
              Δ₀ ⊆ interior (discIns Δ (C j))) ∧
            (Pairwise fun i j => Disjoint (C i).V (C j).V) ∧
            (Monotone fun j => discIns Δ (C j)) ∧ range Y' = range Y ∧
            (∀ i, (P i).IsSubdrawing H ∧ (P i).IsPathBetween (X i) (Y' i)) ∧
            (Pairwise fun i j => Disjoint (P i).V (P j).V) ∧
            ∀ i j, IsDrawingPath (Drawing.inf H (C j) (P i))

theorem closed_sdiff_subBd_eq_interior {S : Type*} [TopologicalSpace S]
    {B : Set S} (hB : IsClosed B) : B \ subBd B = interior B := by
  rw [subBd_eq_frontier, frontier, hB.closure_eq]
  ext x
  exact ⟨fun hx => by_contra fun h => hx.2 ⟨hx.1,h⟩,
    fun hx => ⟨interior_subset hx,fun h => h.2 hx⟩⟩

private theorem union_of_subdrawings {S I : Type*} [TopologicalSpace S] [T1Space S]
    {H : Drawing S} (C : I → Drawing S) (hC : ∀ i, (C i).IsSubdrawing H) :
    ∃ D : Drawing S, D.IsSubdrawing H ∧ (∀ i, (C i).IsSubdrawing D) ∧
      D.U = ⋃ i, (C i).U := by
  let V := ⋃ i, (C i).V
  let E := ⋃ i, (C i).E
  let D := H.span V E
  have hV : V ⊆ H.V := iUnion_subset fun i => (hC i).1
  have hE : E ⊆ H.E := iUnion_subset fun i => (hC i).2
  have hDE : D.E = E := by rw [Drawing.span_E, inter_eq_left.mpr hE]
  have hDV : D.V = V := by
    rw [Drawing.span_V,Drawing.spanV,inter_eq_left.mpr hV,inter_eq_left.mpr hE]
    refine union_eq_left.mpr (iUnion₂_subset fun e he x hx => ?_)
    obtain ⟨i, hi⟩ := mem_iUnion.mp he
    have h := (hC i).closure_inter_V hi
    exact mem_iUnion.mpr ⟨i,(h.symm.subset hx).2⟩
  have hSub (i : I) : (C i).IsSubdrawing D :=
    ⟨(subset_iUnion (fun i => (C i).V) i).trans hDV.symm.subset,
      (subset_iUnion (fun i => (C i).E) i).trans hDE.symm.subset⟩
  refine ⟨D,H.span_isSubdrawing V E,hSub,subset_antisymm ?_
    (iUnion_subset fun i => (hSub i).U_subset)⟩
  rw [D.U_eq,hDV,hDE]
  rintro x (hx | hx)
  · obtain ⟨i,hi⟩ := mem_iUnion.mp hx
    exact mem_iUnion.mpr ⟨i,(C i).V_subset_U hi⟩
  · obtain ⟨e,he,hxe⟩ := mem_iUnion₂.mp hx
    obtain ⟨i,hi⟩ := mem_iUnion.mp he
    exact mem_iUnion.mpr ⟨i,(C i).U_eq ▸ Or.inr (mem_iUnion₂.mpr ⟨e,hi,hxe⟩)⟩

/-- Restrict the drawing to the fifteen rings and six first-contact
prefixes before applying Section 2. This ensures that the outer boundary
meets the restricted drawing at precisely the six terminal vertices. -/
theorem reroute_annular_paths (hAnnulus : AnnulusRerouting)
    {S : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {H : Drawing S} {Δ Δ₀ : Set S} (hΔ : IsClosedDisc Δ)
    {O : Drawing S} (hO : O.IsSubdrawing H) (hObd : frontier Δ = O.U)
    (R : Fin 15 → Drawing S) (hR : IsDiscNest H Δ (R 0) (R 14) R)
    (hRbd : ∀ j, Disjoint (R j).U (discBd Δ))
    (hRcard : ∀ j, 2 ≤ (R j).V.ncard) (hInner : Δ₀ ⊆ discIns Δ (R 0))
    (X : Fin 6 ↪ S) (hX : ∀ i, X i ∈ interior Δ₀)
    (hXΔ : ∀ i, X i ∈ interior Δ)
    (P : Fin 6 → Drawing S) (endAt : Fin 6 → S) (hEnd : ∀ i, endAt i ∈ O.V)
    (hP : ∀ i, (P i).IsSubdrawing H ∧ (P i).IsPathBetween (X i) (endAt i))
    (hPdis : Pairwise fun i j => Disjoint (P i).V (P j).V) :
    ∃ (C : Fin 6 → Drawing S) (Q : Fin 6 → Drawing S) (Y : Fin 6 ↪ S),
      (∀ j, (C j).IsSubdrawing H ∧ (C j).IsCircuit ∧ (C j).U ⊆ Δ \ discBd Δ ∧
        Δ₀ ⊆ interior (discIns Δ (C j))) ∧
      (Pairwise fun i j => Disjoint (C i).V (C j).V) ∧
      (Monotone fun j => discIns Δ (C j)) ∧
      (∀ i, (Q i).IsSubdrawing H ∧ (Q i).IsPathBetween (X i) (Y i) ∧ Y i ∈ O.V) ∧
      (Pairwise fun i j => Disjoint (Q i).V (Q j).V) ∧
      ∀ i j, IsDrawingPath (Drawing.inf H (C j) (Q i)) := by
  have hTrim (i : Fin 6) : ∃ v ∈ O.V, ∃ A : Drawing S,
      A.IsSubdrawing H ∧ A.IsPathBetween (X i) v ∧ A.V ⊆ (P i).V ∧
      A.U ⊆ Δ ∧ A.U ∩ discBd Δ = {v} := by
    obtain ⟨W₀,_,hV,_⟩ := (hP i).2
    have he : endAt i ∈ (P i).V := by rw [hV]; exact W₀.end_mem_support
    obtain ⟨v,hv,W,W',hW,hEq,hMeet⟩ := first_rim_contact hO (hP i).1 (hP i).2
      ⟨endAt i,he,hEnd i⟩
    let A := walkDrawing H W
    have hFront : A.U ∩ frontier Δ = {v} := hObd.symm ▸ hMeet
    have hClosed := hΔ.isCompact.isClosed
    obtain ⟨hInside,hvBd⟩ := prefix_inside_rim W (GM09.isSimple_of_append hW).1 hClosed
      (hXΔ i) hFront
    refine ⟨v,hv,A,walkDrawing_isSubdrawing H W,
      walkDrawing_isPathBetween H (GM09.isSimple_of_append hW).1,?_,?_,?_⟩
    · rw [hEq,walkDrawing_V,walkDrawing_V]
      exact fun _ hx => (GraphWalk.mem_support_append W W').mpr (Or.inl hx)
    · intro x hx
      by_cases hxv : x = v
      · exact hxv.symm ▸ hClosed.frontier_subset hvBd
      · exact interior_subset (hInside ⟨hx,hxv⟩)
    · rw [← GM14.IsClosedDisc.frontier_eq_discBd hS hΔ, hFront]
  choose y hy A hAs hAp hAV hAU hAinter using hTrim
  have hyV i : y i ∈ (A i).V := by
    obtain ⟨W,_,hV,_⟩ := hAp i
    rw [hV]
    exact W.end_mem_support
  have hADis : Pairwise fun i j => Disjoint (A i).V (A j).V :=
    fun i j hij => (hPdis hij).mono (hAV i) (hAV j)
  let Y : Fin 6 ↪ S := ⟨y,fun i j h => by
    by_contra hij
    exact disjoint_left.mp (hADis hij) (hyV i) (h.symm ▸ hyV j)⟩
  let families : Fin 15 ⊕ Fin 6 → Drawing S := Sum.elim R A
  obtain ⟨D,hDs,hD,hDU⟩ := union_of_subdrawings families
    (fun i => Sum.casesOn i (fun j => (hR.1 j).1) hAs)
  have hDR (j : Fin 15) : (R j).IsSubdrawing D := hD (.inl j)
  have hDA (i : Fin 6) : (A i).IsSubdrawing D := hD (.inr i)
  have hDΔ : D.U ⊆ Δ := by
    rw [hDU]
    exact iUnion_subset fun i => Sum.casesOn i (fun j => (hR.1 j).2.2) hAU
  have hTerm : D.U ∩ discBd Δ = range Y := by
    rw [hDU]
    ext x
    constructor
    · rintro ⟨hx,hbd⟩
      obtain ⟨i,hi⟩ := mem_iUnion.mp hx
      cases i with
      | inl j => exact (disjoint_left.mp (hRbd j) hi hbd).elim
      | inr j => exact ⟨j,mem_singleton_iff.mp ((hAinter j).subset ⟨hi,hbd⟩) |>.symm⟩
    · rintro ⟨i,rfl⟩
      have h := (hAinter i).symm.subset (mem_singleton (y i))
      exact ⟨mem_iUnion.mpr ⟨Sum.inr i,h.1⟩,h.2⟩
  have hNest : IsDiscNest D Δ (R 0) (R 14) R :=
    ⟨fun i => ⟨hDR i,(hR.1 i).2⟩,hR.2⟩
  obtain ⟨C,Q,Y',hC,hCD,hMon,hRange,hQ,hQD,hInf⟩ :=
    hAnnulus S hS hΔ hDΔ R hNest hRbd hRcard hInner X Y hX hTerm A
      (fun i => ⟨hDA i,hAp i⟩) hADis
  have hCS i := (hC i).1.trans hDs
  have hQS i := (hQ i).1.trans hDs
  refine ⟨C,Q,Y',fun j => ⟨hCS j,(hC j).2⟩,hCD,hMon,?_,hQD,?_⟩
  · intro i
    have hy' : Y' i ∈ range Y := hRange ▸ mem_range_self i
    obtain ⟨j,hj⟩ := hy'
    exact ⟨hQS i,(hQ i).2,hj ▸ hy j⟩
  · intro i j
    have hEq : Drawing.inf D (C j) (Q i) = Drawing.inf H (C j) (Q i) := by
      apply Drawing.ext_of_V_E
      · rw [Drawing.inf_V (hC j).1 (hQ i).1,Drawing.inf_V (hCS j) (hQS i)]
      · rw [Drawing.inf_E (hC j).1,Drawing.inf_E (hCS j)]
    exact hEq ▸ hInf i j

end Paper2.Surfaces
