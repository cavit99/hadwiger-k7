module

public import GraphMinor.GM09.Defs
public import GraphMinor.GM09.Lawns
import GraphMinor.GM09.Section10e
import GraphMinor.GM09.Section10g
import GraphMinor.GM09.DiscDrawing

/-! Split a presented annulus at a chosen circuit. This isolates the
geometric cut used in Graph Minors IX (10.4) and KNTW (10.2). -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11
open GraphMinor.Surface Topology

/-- A cut at ring `i` keeps that ring on the inside. All rings strictly
before or after the cut retain their original drawings on their own side. -/
structure NestCut {V E : Type} {N : Neighborhood V E} (P : Presentation N)
    {m : ℕ} (C : Fin m → Graph V E) (i : Fin m) where
  inner : Neighborhood V E
  outer : Neighborhood V E
  innerPresentation : Presentation inner
  outerPresentation : Presentation outer
  separation : IsGraphSeparation N.G inner.G outer.G
  interface : V(inner.G) ∩ V(outer.G) = V(C i)
  cut_le : C i ≤ inner.G
  cut_eq : inner.Ω.bar = V(C i)
  common_order : outer.Ω₀ = inner.Ω
  inner_order : inner.Ω₀ = N.Ω₀
  outer_order : outer.Ω = N.Ω
  inner_drawing : ∀ H ≤ inner.G, graphDrawingSubgraphU innerPresentation.Γ H =
    graphDrawingSubgraphU P.Γ H
  outer_drawing : ∀ H ≤ outer.G, graphDrawingSubgraphU outerPresentation.Γ H =
    graphDrawingSubgraphU P.Γ H
  cut_disc : IsClosedDisc outerPresentation.Δ₀ ∧
    discBd outerPresentation.Δ₀ = graphDrawingSubgraphU P.Γ (C i)
  outer_vertex : ∀ v ∈ V(N.G),
    v ∈ V(outer.G) ↔ vertexPt P.Γ v ∉ interior outerPresentation.Δ₀
  outer_clean : IsSimpleGraph outer.G → IsCleanPresentation outerPresentation
  inner_nest : inner.IsNest innerPresentation (fun j : Fin i.val => C ⟨j.val, j.isLt.trans i.isLt⟩)
  outer_nest : outer.IsNest outerPresentation
    (fun j : Fin (m - (i.val + 1)) => C ⟨i.val + 1 + j.val, by omega⟩)

private theorem presentation_rural {V E : Type} {N : Neighborhood V E} (P : Presentation N) :
    N.IsRural :=
  ⟨P.Γ, P.Δ, P.Δ₀, P.isClosedDisc_Δ, P.Δ₀_subset_Δ, P.U_subset,
    P.mem_bd_Δ_iff, P.mem_bd_Δ₀_iff, P.agrees_Δ, P.agrees_Δ₀⟩

private theorem drawing_eq_full_subgraph {V E : Type} {G : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) : Γ.drawing.U = graphDrawingSubgraphU Γ G := by
  refine subset_antisymm ?_ (graphDrawingSubgraphU_subset_U Γ G)
  rw [Drawing.U_eq]
  rintro z (hz | hz)
  · let v := Γ.iso.vertexEquiv.symm ⟨z, hz⟩
    have hv := congrArg Subtype.val (Γ.iso.vertexEquiv.apply_symm_apply ⟨z, hz⟩)
    exact Or.inl (mem_iUnion₂.mpr ⟨v.val, v.property, v.property, hv⟩)
  · obtain ⟨a, ha, hz⟩ := mem_iUnion₂.mp hz
    let e := Γ.iso.edgeEquiv.symm ⟨a, ha⟩
    have he := congrArg Subtype.val (Γ.iso.edgeEquiv.apply_symm_apply ⟨a, ha⟩)
    refine Or.inr (mem_iUnion₂.mpr ⟨e.val, e.property, ?_⟩)
    rw [graphDrawingEdgeSet_eq Γ e.property, he]
    exact hz

/-- Construct the cut in the given presentation. The two remaining
subnests consist of precisely the original rings on their respective sides. -/
theorem exists_cut_at_ring {V E : Type} {N : Neighborhood V E} (P : Presentation N)
    {m : ℕ} {C : Fin m → Graph V E} (hC : N.IsNest P C) (i : Fin m) :
    Nonempty (NestCut P C i) := by
  classical
  obtain ⟨hC, hd, D, hD, hDs, hDm⟩ := hC
  let K := C i
  have hKN : K ≤ N.G := (hC i).1
  have hbdK : subBd (D i) = graphDrawingSubgraphU P.Γ K := (hD i).2
  obtain ⟨A, B, hsep, hcut, hKA, hAint, hBout, hUA, hUB⟩ :=
    exists_separation_of_disc P.Γ P.isClosedDisc_Δ.isCompact.isClosed
      (P.U_subset.trans sdiff_subset) hKN (hD i).1 (hDs i).2 hbdK
  have hK_B : V(K) ⊆ V(B) := hcut ▸ inter_subset_right
  let pt (v : V) : EuclideanPlane :=
    if hv : v ∈ V(N.G) then (P.Γ.iso.vertexEquiv ⟨v, hv⟩).val else 0
  have hpt (v : V) (hv : v ∈ V(N.G)) :
      graphDrawingVertexSet P.Γ v = {pt v} := by
    rw [graphDrawingVertexSet_eq_singleton P.Γ hv]
    simp only [pt, hv, ↓reduceDIte]
  have hbd_iff (v : V) (hv : v ∈ V(N.G)) :
      graphDrawingVertexSet P.Γ v ⊆ subBd (D i) ↔ v ∈ V(K) := by
    rw [hbdK]
    exact ⟨mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU P.Γ hKN hv,
      graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ⟩
  have hbd_pt (v : V) (hv : v ∈ V(N.G)) : pt v ∈ subBd (D i) ↔ v ∈ V(K) := by
    simpa only [hpt v hv, singleton_subset_iff] using hbd_iff v hv
  have hΩB : N.Ω.bar ⊆ V(B) := by
    intro v hv
    by_cases hvK : v ∈ V(K)
    · exact hK_B hvK
    have hvN := N.bar_subset hv
    have hp : pt v ∈ subBd P.Δ := by
      have := (P.mem_bd_Δ_iff v hvN).mpr hv
      rwa [hpt v hvN, singleton_subset_iff] at this
    apply hBout v hvN
    rw [hpt v hvN, singleton_subset_iff]
    exact ⟨GM09.subBd_subset_of_isClosed P.isClosedDisc_Δ.isCompact.isClosed hp,
      fun h => hvK ((hbd_pt v hvN).mp (inter_subBd_subset_subBd (hDs i).2 ⟨h, hp⟩))⟩
  have hΩ₀A : N.Ω₀.bar ⊆ V(A) := by
    intro v hv
    by_cases hvK : v ∈ V(K)
    · exact hKA.vertexSet_mono hvK
    have hvN := N.bar₀_subset hv
    apply hAint v hvN
    rw [hpt v hvN, singleton_subset_iff]
    have hpin : pt v ∈ P.Δ₀ := by
      simpa only [pt, hvN, ↓reduceDIte] using (isClosedDisc_Δ₀_and_mem_of_mem_bar₀ P hv).2
    exact ⟨(hDs i).1 hpin, fun h => hvK ((hbd_pt v hvN).mp h)⟩
  have hring (j : Fin m) (v : V) (hv : v ∈ V(C j)) : pt v ∈ subBd (D j) := by
    rw [(hD j).2]
    have h : graphDrawingVertexSet P.Γ v ⊆ graphDrawingSubgraphU P.Γ (C j) :=
      graphDrawingVertexSet_subset_subgraphU_of_mem P.Γ hv
    rwa [hpt v ((hC j).1.vertexSet_mono hv), singleton_subset_iff] at h
  have hinner (j : Fin m) (hj : j < i) : C j ≤ A := by
    apply IsGraphSeparation.le_left_of_disjoint hsep (hC j).1
    rw [Set.disjoint_left]
    intro v hv hvB
    have hvN := (hC j).1.vertexSet_mono hv
    have hnK : v ∉ V(K) := fun h => Set.disjoint_left.mp (hd hj.ne) hv h
    have hvA : v ∈ V(A) := by
      apply hAint v hvN
      rw [hpt v hvN, singleton_subset_iff]
      exact ⟨hDm j i hj.le (GM09.subBd_subset_of_isClosed (hD j).1.isCompact.isClosed (hring j v hv)),
        fun h => hnK ((hbd_pt v hvN).mp h)⟩
    exact hnK (hcut ▸ ⟨hvA, hvB⟩)
  have houter (j : Fin m) (hj : i < j) : C j ≤ B := by
    apply IsGraphSeparation.le_left_of_disjoint (IsGraphSeparation.symm hsep) (hC j).1
    rw [Set.disjoint_left]
    intro v hv hvA
    have hvN := (hC j).1.vertexSet_mono hv
    have hnK : v ∉ V(K) := fun h => Set.disjoint_left.mp (hd hj.ne) h hv
    have hvB : v ∈ V(B) := by
      apply hBout v hvN
      rw [hpt v hvN, singleton_subset_iff]
      exact ⟨(hDs j).2 (GM09.subBd_subset_of_isClosed (hD j).1.isCompact.isClosed (hring j v hv)),
        fun h => hnK ((hbd_pt v hvN).mp (inter_subBd_subset_subBd (hDm i j hj.le) ⟨h, hring j v hv⟩))⟩
    exact hnK (hcut ▸ ⟨hvA, hvB⟩)
  have hne : V(K).Nonempty := by
    obtain ⟨e, he⟩ := (hC i).edgeSet_nonempty
    obtain ⟨x, y, hxy⟩ := K.exists_isLink_of_mem_edgeSet he
    exact ⟨x, hxy.left_mem⟩
  obtain ⟨φ, hφ⟩ := exists_isClockwiseDiscHomeo (hD i).1
  obtain ⟨Ω, hΩ, hΩag⟩ := exists_cyclicPerm_agrees_of_injOn φ pt
    (N.finite_V.subset hKN.vertexSet_mono) hne
    (fun u hu v hv huv => graphDrawingVertexSet_inj P.Γ (x := pt u)
      (by rw [hpt u (hKN.vertexSet_mono hu)]; rfl)
      (by rw [hpt v (hKN.vertexSet_mono hv), huv]; rfl))
    (fun v hv => (hbd_pt v (hKN.vertexSet_mono hv)).mpr hv)
  have hΩN (v : V) (hv : v ∈ Ω.bar) : v ∈ V(N.G) := hKN.vertexSet_mono (hΩ ▸ hv)
  have hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd (D i)) φ := by
    refine ⟨fun v hv => (hbd_iff v (hΩN v hv)).mpr (hΩ ▸ hv), ?_⟩
    intro u v w hc
    obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc'⟩ := hΩag.2 u v w hc
    have hv (z : V) (hz : z ∈ ([u, v, w] : List V)) : z ∈ V(N.G) := hΩN z (hc.2.1 z hz)
    refine ⟨a, b, c, hab, hbc, hca, ?_, ?_, ?_⟩
    · rw [hpt u (hv u (by simp)), ha]
      rfl
    · rw [hpt v (hv v (by simp)), hb]
      rfl
    · rw [hpt w (hv w (by simp)), hc']
      rfl
  let N₁ : Neighborhood V E := ⟨A, Ω, N.Ω₀, N.finite_V.subset hsep.1.vertexSet_mono,
    N.finite_E.subset hsep.1.edgeSet_mono, hΩ.subset.trans hKA.vertexSet_mono, hΩ₀A⟩
  let N₂ : Neighborhood V E := ⟨B, N.Ω, Ω, N.finite_V.subset hsep.2.1.vertexSet_mono,
    N.finite_E.subset hsep.2.1.edgeSet_mono, hΩB, hΩ.subset.trans hK_B⟩
  have hbd_cut {H : Graph V E} (hH : H ≤ N.G) (v : V) (hv : v ∈ V(H)) :
      graphDrawingVertexSet P.Γ v ⊆ subBd (D i) ↔ v ∈ Ω.bar := by
    rw [hΩ]
    exact hbd_iff v (hH.vertexSet_mono hv)
  obtain ⟨P₁, hΔ₁, hΔ₀₁, _, hdraw₁⟩ := P.exists_of_le (N' := N₁) hsep.1
    (hD i).1 (hDs i).1
    (fun z hz => ⟨hUA hz, (P.U_subset (graphDrawingSubgraphU_subset_U P.Γ _ hz)).2⟩)
    (hbd_cut hsep.1) (fun v hv => P.mem_bd_Δ₀_iff v (hsep.1.vertexSet_mono hv))
    ⟨φ, hφ, hag⟩ P.agrees_Δ₀
  obtain ⟨P₂, hΔ₂, hΔ₀₂, hver₂, hdraw₂⟩ := P.exists_of_le (N' := N₂) hsep.2.1
    P.isClosedDisc_Δ (hDs i).2 hUB
    (fun v hv => P.mem_bd_Δ_iff v (hsep.2.1.vertexSet_mono hv)) (hbd_cut hsep.2.1)
    P.agrees_Δ (Or.inr ⟨(hD i).1, φ, hφ, hag⟩)
  refine ⟨⟨N₁, N₂, P₁, P₂, hsep, hcut, hKA, hΩ, rfl, rfl, rfl, hdraw₁, hdraw₂,
    ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [hΔ₀₂, ← subBd_eq_discBd_plane (hD i).1]
    exact hD i
  · intro v hv
    change v ∈ V(B) ↔ vertexPt P.Γ v ∉ interior P₂.Δ₀
    have hpt_eq : pt v = vertexPt P.Γ v := by
      simpa only [pt, hv, ↓reduceDIte] using vertexEquiv_eq_vertexPt P.Γ ⟨v, hv⟩
    rw [hΔ₀₂, ← hpt_eq]
    refine ⟨fun hvB => (hUB ?_).2, ?_⟩
    · rw [hpt_eq]
      exact vertexPt_mem_subgraphU P.Γ hvB hsep.2.1
    · intro hout
      by_cases hvK : v ∈ V(K)
      · exact hK_B hvK
      apply hBout v hv
      rw [hpt v hv, singleton_subset_iff]
      refine ⟨?_, ?_⟩
      · rw [hpt_eq]
        exact (P.U_subset (P.Γ.drawing.V_subset_U (vertexPt_mem_V P.Γ hv))).1
      intro hmem
      apply hout
      rw [interior_eq_discInt_plane (hD i).1, discInt, ← subBd_eq_discBd_plane (hD i).1]
      exact ⟨hmem, fun h => hvK ((hbd_pt v hv).mp h)⟩
  · intro hs
    refine ⟨hΔ₀₂.symm ▸ (hD i).1, ?_, hs⟩
    rw [drawing_eq_full_subgraph, hdraw₂ _ le_rfl, hΔ₀₂, hbdK,
      graphDrawingSubgraphU_inter_of_disjoint_edgeSet P.Γ hsep.2.1 hKN
        (hsep.2.2.2.2.symm.mono_right hKA.edgeSet_mono),
      inter_eq_right.mpr hK_B]
    intro z hz
    obtain ⟨v, hvK, hv⟩ := mem_iUnion₂.mp hz
    exact mem_iUnion₂.mpr ⟨v, hΩ.symm ▸ hvK, (hver₂ v (hK_B hvK)).symm ▸ hv⟩
  · let ix (j : Fin i.val) : Fin m := ⟨j.val, j.isLt.trans i.isLt⟩
    have hi (j) : ix j < i := j.isLt
    refine ⟨fun j => ⟨hinner (ix j) (hi j), (hC (ix j)).2⟩,
      fun j k hjk => hd (fun e => hjk (Fin.ext (congrArg (fun x : Fin m => x.val) e))), fun j => D (ix j),
      fun j => ⟨(hD (ix j)).1, ?_⟩, fun j => ?_, fun j k hjk => hDm (ix j) (ix k) hjk⟩
    · rw [hdraw₁ _ (hinner (ix j) (hi j))]
      exact (hD (ix j)).2
    · rw [hΔ₁, hΔ₀₁]
      exact ⟨(hDs (ix j)).1, hDm (ix j) i (hi j).le⟩
  · let ix (j : Fin (m - (i.val + 1))) : Fin m := ⟨i.val + 1 + j.val, by omega⟩
    have hi (j) : i < ix j := show i.val < i.val + 1 + j.val by omega
    have mono₂ : Monotone ix := by
      intro a b hab
      change i.val + 1 + a.val ≤ i.val + 1 + b.val
      omega
    have hinj : Function.Injective ix := by
      intro a b he
      apply Fin.ext
      have h := congrArg Fin.val he
      dsimp [ix] at h
      omega
    refine ⟨fun j => ⟨houter (ix j) (hi j), (hC (ix j)).2⟩, fun _ _ hjk => hd (hinj.ne hjk),
      fun j => D (ix j), fun j => ⟨(hD (ix j)).1, ?_⟩, fun j => ?_,
      fun j k hjk => hDm (ix j) (ix k) (mono₂ hjk)⟩
    · rw [hdraw₂ _ (houter (ix j) (hi j))]
      exact (hD (ix j)).2
    · rw [hΔ₂, hΔ₀₂]
      exact ⟨hDm i (ix j) (hi j).le, (hDs (ix j)).2⟩

/-- Attach the inner side of a chosen ring cut to the original core. -/
theorem NestCut.compose {V E : Type} {S S₀ : Society V E} {N : Neighborhood V E}
    {P : Presentation N} {m : ℕ} {C : Fin m → Graph V E} {i : Fin m}
    (D : NestCut P C i) (hcomp : S.IsComposition S₀ N) :
    ∃ T : Society V E, S.IsComposition T D.outer ∧ T.IsComposition S₀ D.inner ∧
      T.Ω.bar = V(C i) ∧ C i ≤ T.G := by
  let A := D.inner.G
  let B := D.outer.G
  have h := hcomp.1.1
  have hA : A ≤ S.G := D.separation.1.trans h.2.1
  have hB : B ≤ S.G := D.separation.2.1.trans h.2.1
  have hΩ₀ : S₀.Ω.bar ⊆ V(A) := by
    rw [← hcomp.2.2.1, ← D.inner_order]
    exact D.inner.bar₀_subset
  have hS₀A : V(S₀.G) ∩ V(A) = S₀.Ω.bar := by
    refine subset_antisymm ?_ (subset_inter S₀.bar_subset hΩ₀)
    exact (inter_subset_inter_right _ D.separation.1.vertexSet_mono).trans hcomp.2.2.2.symm.subset
  let H := subgraphUnion S.G S₀.G A
  have hH : H ≤ S.G := subgraphUnion_le h.1 hA
  let T : Society V E := ⟨H, D.inner.Ω, S.finite_V.subset hH.vertexSet_mono,
    S.finite_E.subset hH.edgeSet_mono, D.inner.bar_subset.trans subset_union_right⟩
  have hI : T.IsComposition S₀ D.inner := by
    refine ⟨⟨⟨le_subgraphUnion_left h.1 hA, le_subgraphUnion_right h.1 hA,
      rfl, (edgeSet_subgraphUnion h.1 hA).symm, h.2.2.2.2.mono_right D.separation.1.edgeSet_mono⟩,
      D.inner.bar_subset⟩, rfl, D.inner_order.trans hcomp.2.2.1, hS₀A.symm⟩
  have hO : S.IsComposition T D.outer := by
    refine ⟨⟨⟨hH, hB, ?_, ?_, ?_⟩, ?_⟩, D.outer_order.trans hcomp.2.1, D.common_order, ?_⟩
    · rw [vertexSet_subgraphUnion, union_assoc, D.separation.2.2.1, h.2.2.1]
    · rw [edgeSet_subgraphUnion h.1 hA, union_assoc, D.separation.2.2.2.1, h.2.2.2.1]
    · rw [edgeSet_subgraphUnion h.1 hA, disjoint_union_left]
      exact ⟨h.2.2.2.2.mono_right D.separation.2.1.edgeSet_mono, D.separation.2.2.2.2⟩
    · have hΩ : D.outer.Ω = S.Ω := D.outer_order.trans hcomp.2.1
      exact hΩ ▸ D.outer.bar_subset
    · rw [vertexSet_subgraphUnion, union_inter_distrib_right, D.interface]
      refine D.cut_eq.trans (union_eq_right.mpr ?_).symm
      intro v hv
      have hv₀ : v ∈ S₀.Ω.bar := hcomp.2.2.2.symm ▸ ⟨hv.1, D.separation.2.1.vertexSet_mono hv.2⟩
      exact D.interface ▸ ⟨hΩ₀ hv₀, hv.2⟩
  exact ⟨T, hO, hI, D.cut_eq, D.cut_le.trans (le_subgraphUnion_right h.1 hA)⟩

/-- Moving the inner interface of a nested presentation to ring `i`
adds the inner part to the core and exposes a rural exterior. The core
itself keeps all the earlier rings, and the exterior keeps all the later rings. -/
theorem truncation_at_ring {V E : Type} {S S₀ : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition S₀ N) (P : Presentation N)
    {m : ℕ} {C : Fin m → Graph V E} (hC : N.IsNest P C) (i : Fin m) :
    ∃ (T : Society V E) (I O : Neighborhood V E),
      S.IsComposition T O ∧ T.IsComposition S₀ I ∧ I.IsRural ∧ O.IsRural ∧
      T.Ω.bar = V(C i) ∧ C i ≤ T.G ∧ I.HasBreadthGe i.val ∧ O.HasBreadthGe (m - (i.val + 1)) := by
  obtain ⟨D⟩ := exists_cut_at_ring P hC i
  obtain ⟨T, hO, hI, hbar, hle⟩ := D.compose hcomp
  exact ⟨T, D.inner, D.outer, hO, hI, presentation_rural D.innerPresentation,
    presentation_rural D.outerPresentation, hbar, hle, ⟨_, _, D.inner_nest⟩, ⟨_, _, D.outer_nest⟩⟩

/-- With three spare rings, moving the core interface to the first ring
leaves a clean exterior with strictly nested discs and no ring contacts
on the outer rim. The original outer cyclic order is preserved. -/
theorem exists_clean_strict_exterior_with_core {V E : Type} {S S₀ : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition S₀ N) (hsimple : IsSimpleGraph N.G) (P : Presentation N)
    {m d : ℕ} {C : Fin m → Graph V E} (hC : N.IsNest P C) (hd : d + 3 ≤ m) :
    ∃ (T : Society V E) (O : Neighborhood V E) (P' : Presentation O)
      (C' : Fin d → Graph V E) (K : Fin d → Set EuclideanPlane),
      S.IsComposition T O ∧ O.G ≤ N.G ∧ O.Ω = N.Ω ∧ IsCleanPresentation P' ∧
      O.IsNest P' C' ∧ (∀ j, IsClosedDisc (K j)) ∧
      (∀ j, discBd (K j) = graphDrawingSubgraphU P'.Γ (C' j)) ∧
      (∀ j, P'.Δ₀ ⊆ interior (K j)) ∧ (∀ j, Disjoint V(C' j) O.Ω.bar) ∧
      (∀ j k : Fin d, j < k → K j ⊆ interior (K k)) ∧ S₀.G ≤ T.G := by
  let z : Fin m := ⟨0, by omega⟩
  obtain ⟨D⟩ := exists_cut_at_ring P hC z
  obtain ⟨T, hcomp', hI, _, _⟩ := D.compose hcomp
  let ix (j : Fin (m - (z.val + 1))) : Fin m :=
    ⟨z.val + 1 + j.val, by omega⟩
  let R := C ∘ ix
  have hn : D.outer.IsNest D.outerPresentation R := D.outer_nest
  obtain ⟨hc, hdis, Δ, hΔ, hΔs, hΔmon⟩ := hn
  have hsep := D.separation.2.1
  have hclean := D.outer_clean
    ⟨fun e he v h => hsimple.1 e (hsep.edgeSet_mono he) v (h.mono hsep),
      fun e he f hf u v he' hf' => hsimple.2 e (hsep.edgeSet_mono he)
        f (hsep.edgeSet_mono hf) u v (he'.mono hsep) (hf'.mono hsep)⟩
  have hstrict (j k : Fin (m - (z.val + 1))) (h : j < k) : Δ j ⊆ interior (Δ k) := by
    intro x hx
    rw [interior_eq_discInt_plane (hΔ k).1]
    refine ⟨hΔmon j k h.le hx, fun hb => ?_⟩
    have hbdk : x ∈ subBd (Δ k) := (subBd_eq_discBd_plane (hΔ k).1).symm ▸ hb
    have hbdj := inter_subBd_subset_subBd (hΔmon j k h.le) ⟨hx, hbdk⟩
    exact disjoint_left.mp
      (disjoint_subgraphU_of_disjoint_vertexSet D.outerPresentation.Γ
        (hc j).1 (hc k).1 (hdis h.ne))
      ((hΔ j).2 ▸ hbdj) ((hΔ k).2 ▸ hbdk)
  let e (j : Fin d) : Fin (m - (z.val + 1)) := ⟨j.val + 1, by
    have := j.isLt
    have hz : z.val = 0 := rfl
    omega⟩
  have he : StrictMono e := by
    intro j k h
    exact Nat.add_lt_add_right h 1
  have hnest : D.outer.IsNest D.outerPresentation (R ∘ e) :=
    ⟨fun j => hc (e j), fun j k h => hdis (he.injective.ne h), Δ ∘ e,
      fun j => hΔ (e j), fun j => hΔs (e j), fun j k h => hΔmon _ _ (he.monotone h)⟩
  refine ⟨T, D.outer, D.outerPresentation, R ∘ e, Δ ∘ e, hcomp', hsep, D.outer_order,
    hclean, hnest, fun j => (hΔ (e j)).1,
    fun j => (subBd_eq_discBd_plane (hΔ (e j)).1).symm.trans (hΔ (e j)).2, ?_, ?_,
    fun j k h => hstrict _ _ (he h), hI.1.1.1⟩
  · intro j
    let v : Fin (m - (z.val + 1)) := ⟨0, by have hz : z.val = 0 := rfl; omega⟩
    exact (hΔs v).1.trans (hstrict v (e j) (Nat.zero_lt_succ _))
  · intro j
    let v : Fin (m - (z.val + 1)) := ⟨j.val + 2, by
      have := j.isLt
      have hz : z.val = 0 := rfl
      omega⟩
    exact disjoint_vertexSet_bar_of_isNest_lt D.outer_nest (j := e j) (k := v)
      (Nat.lt_succ_self _)

/-- Moving the first ring into the core yields a clean exterior whose
selected rings are strictly nested and miss both cuffs. -/
theorem exists_clean_strict_exterior {V E : Type} {S S₀ : Society V E} {N : Neighborhood V E}
    (hcomp : S.IsComposition S₀ N) (hsimple : IsSimpleGraph N.G) (P : Presentation N)
    {m d : ℕ} {C : Fin m → Graph V E} (hC : N.IsNest P C) (hd : d + 3 ≤ m) :
    ∃ (T : Society V E) (O : Neighborhood V E) (P' : Presentation O)
      (C' : Fin d → Graph V E) (K : Fin d → Set EuclideanPlane),
      S.IsComposition T O ∧ O.G ≤ N.G ∧ O.Ω = N.Ω ∧ IsCleanPresentation P' ∧
      O.IsNest P' C' ∧ (∀ j, IsClosedDisc (K j)) ∧
      (∀ j, discBd (K j) = graphDrawingSubgraphU P'.Γ (C' j)) ∧
      (∀ j, P'.Δ₀ ⊆ interior (K j)) ∧ (∀ j, Disjoint V(C' j) O.Ω.bar) ∧
      ∀ j k : Fin d, j < k → K j ⊆ interior (K k) := by
  obtain ⟨T, O, P', C', K, hcomp', hON, hΩ, hclean, hnest, hK, hbd, hinner, ho, hs, _⟩ :=
    exists_clean_strict_exterior_with_core hcomp hsimple P hC hd
  exact ⟨T, O, P', C', K, hcomp', hON, hΩ, hclean, hnest, hK, hbd, hinner, ho, hs⟩

end Paper2.ExtLinkages
