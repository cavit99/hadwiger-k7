module

public import Paper2.ExtDT2014.CappedSkeleton
import GraphMinor.GM11.GlueFaces
import GraphMinor.GM11.PaintingRegions
import GraphMinor.GM11.RadialTwoCell
import GraphMinor.GM17.CellPartitionFace

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

variable {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]

/-- The gap edges belonging to the border cells of a cuff. -/
def cuffGapEdges (Γ : GM17.Painting S) (cap : GM19.IsCappedSurface S Z) (Θ : Set S) :
    Set (Set Z) :=
  {e | ∃ c L u v, Γ.IsGap c L u v ∧ (c ∩ Θ).Nonempty ∧ e = cap.emb '' (L \ Γ.N)}

private theorem isPreconnected_of_spanning_twoCell [T2Space Z] [ConnectedSpace Z]
    (hZ : IsClosedSurface Z) {J D : Drawing Z} (hJc : J.IsTwoCell)
    (hJD : J.IsSubdrawing D) (hV : D.V = J.V) (hVne : J.V.Nonempty) :
    IsPreconnected D.U := by
  have hJ : IsPreconnected J.U := by
    apply isPreconnected_closed_iff.mpr
    intro A B hA hB hcover hneA hneB
    by_contra hn
    have hdis : Disjoint (J.U ∩ A) (J.U ∩ B) :=
      disjoint_left.mpr fun x hx hy => hn ⟨x, hx.1, hx.2, hy.2⟩
    have heq : (J.U ∩ A) ∪ (J.U ∩ B) = J.U := by
      refine subset_antisymm (union_subset inter_subset_left inter_subset_left) ?_
      intro x hx
      exact (hcover hx).elim (fun h => Or.inl ⟨hx, h⟩) (fun h => Or.inr ⟨hx, h⟩)
    exact hneB.ne_empty (GM11.eq_empty_of_split hZ hJc.2
      (J.isClosed_U.inter hA) (J.isClosed_U.inter hB) hdis heq hneA)
  let F : Option D.E → Set Z := fun
    | none => J.U
    | some e => J.U ∪ closure e.val
  have hf : ∀ i, IsPreconnected (F i) := by
    intro i
    cases i with
    | none => exact hJ
    | some e =>
      have hn : (closure e.val ∩ D.V).Nonempty := by
        rcases D.edge_cond _ e.2 with ⟨u, v, _, heq, _⟩ | ⟨u, heq, _⟩
        · rw [heq]
          exact ⟨u, mem_insert _ _⟩
        · rw [heq]
          exact ⟨u, rfl⟩
      obtain ⟨v, hve, hvD⟩ := hn
      exact hJ.union v (J.V_subset_U (hV ▸ hvD)) hve e.2.2.2.1.isConnected.isPreconnected.closure
  obtain ⟨z, hz⟩ := hVne
  have hmeet : (⋂ i, F i).Nonempty := ⟨z, mem_iInter.mpr fun i => by
    cases i with
    | none => exact J.V_subset_U hz
    | some _ => exact Or.inl (J.V_subset_U hz)⟩
  have hsurj : (⋃ i, F i) = D.U := by
    refine subset_antisymm ?_ ?_
    · intro x hx
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      cases i with
      | none => exact hJD.U_subset hi
      | some e => exact hi.elim (fun hx => hJD.U_subset hx) (fun hx => D.closure_subset_U e.2 hx)
    · intro x hx
      by_cases hxV : x ∈ D.V
      · exact mem_iUnion.mpr ⟨none, J.V_subset_U (hV ▸ hxV)⟩
      · obtain ⟨e, he, hxe⟩ := D.exists_edge_of_mem hx hxV
        exact mem_iUnion.mpr ⟨some ⟨e, he⟩, Or.inr (subset_closure hxe)⟩
  exact hsurj ▸ isPreconnected_iUnion hmeet hf

/-- Adding edges to a cellular drawing without adding vertices preserves
cellularity, including when the old face closures are pinched. -/
private theorem isTwoCell_of_spanning_extension [T2Space Z] [ConnectedSpace Z]
    (hZ : IsClosedSurface Z) {J D : Drawing Z} (hJc : J.IsTwoCell) (hJD : J.IsSubdrawing D)
    (hV : D.V = J.V) (hVne : J.V.Nonempty) : D.IsTwoCell := by
  let : LocallyConnectedSpace Z := IsClosedSurface.locallyConnectedSpace hZ
  have hpre := isPreconnected_of_spanning_twoCell hZ hJc hJD hV hVne
  obtain ⟨v, hv⟩ := hVne
  have hvJ := J.V_subset_U hv
  have hvD := hJD.U_subset hvJ
  refine ⟨inferInstance, fun q hq => ?_⟩
  obtain ⟨y, hy⟩ := region_nonempty hq
  obtain ⟨r, hr, hyr⟩ := exists_region_of_notMem (fun hyJ => region_subset hq hy (hJD.U_subset hyJ))
  have hqr : q ⊆ r := subset_region hr (region_isPreconnected hq)
    (disjoint_left.mpr fun _ hq' hJ' => region_subset hq hq' (hJD.U_subset hJ')) hy hyr
  have hne : q ≠ univ := fun h => region_subset hq (h ▸ mem_univ v) hvD
  refine isOpenDisc_of_bound hZ (region_isOpen hq) ⟨⟨y, hy⟩, region_isPreconnected hq⟩ hne
    (fun L hLq hL => ?_)
  obtain ⟨B, hBr, hB, hb⟩ := exists_disc_in_openDisc (hJc.2 r hr) hL (hLq.trans hqr)
  have hdis : Disjoint D.U (discBd B) := by
    rw [hb]
    exact disjoint_right.mpr fun _ hxL hxD => region_subset hq (hLq hxL) hxD
  have hvn : v ∉ B := fun hvB => region_subset hr (hBr hvB) hvJ
  have hDB : Disjoint B D.U :=
    (disjoint_disc_of_outside (fun x => (hZ.2.2 x).isManifoldPoint) hB hpre hdis hvD hvn).symm
  obtain ⟨f⟩ := hL
  have hxL := (f (1 : Circle)).2
  exact ⟨B, subset_region hq hB.isPathConnected.isConnected.isPreconnected hDB
    (Surface.discBd_subset _ (hb.symm ▸ hxL)) (hLq hxL), hB, hb⟩

private theorem left_end_in_cuff_of_border_gap [T2Space S]
    (Γ : GM17.Painting S) {Θ c L : Set S} {u v : S}
    (hΘ : Θ ∈ cuffs S) (hcΘ : (c ∩ Θ).Nonempty)
    (hL : Γ.IsGap c L u v) : u ∈ Θ := by
  obtain ⟨x, hx, hΘx⟩ := hcΘ
  have hxB := cuff_subset hΘ hΘx
  obtain ⟨a, b, _, hends, hab, _, _, _⟩ := Γ.border_cell_exists_ends hL.1 ⟨x, hx, hxB⟩
  have hpath : closure c ∩ bd S ⊆ connectedComponentIn (bd S) x :=
    (line_preconnected hab).subset_connectedComponentIn ⟨subset_closure hx, hxB⟩ inter_subset_right
  have heq := GM17.cuff_eq (show connectedComponentIn (bd S) x ∈ cuffs S from ⟨x, hxB, rfl⟩)
    hΘ (mem_connectedComponentIn hxB) hΘx
  have hu : u ∈ tilde c := (Γ.closure_cell_inter_N hL.1) ▸ ⟨hL.subset_closure hL.2.1.left_mem, hL.left_mem_N⟩
  exact heq ▸ hpath (pair_subset hab.left_mem hab.right_mem (hends ▸ hu))

/-- Keep the internal skeleton fixed, retain every border gap of the
unprocessed cuffs, and delete each cuff's gaps in a single step. The
initial drawing still has the original cap and border-cell regions. -/
theorem exists_cappedSkeleton_cuff_deletion_chain
    (hS : IsSurface S) (Γ : GM17.Painting S) (cap : GM19.IsCappedSurface S Z)
    {D J : Drawing Z} (hDV : D.V = cap.emb '' Γ.N) (hJV : J.V = D.V)
    (hJN : J.V.Nonempty) (hJ : J.IsSubdrawing D) (hJc : J.IsTwoCell)
    (hE : ∀ c L u v, Γ.IsGap c L u v → cap.emb '' (L \ Γ.N) ∈ D.E)
    (hCap : ∀ Θ ∈ cuffs S, cap.cuffDisc Θ ∈ D.R)
    (hBorder : ∀ c ∈ Γ.C, (c ∩ bd S).Nonempty → cap.emb '' discInt (closure c) ∈ D.R)
    {n : ℕ} (index : Fin n ≃ cuffs S) :
    ∃ H : ℕ → Drawing Z, H n = J ∧ (∀ i, (H i).V = D.V) ∧
      (∀ i, (H i).IsSubdrawing D ∧ (H i).IsTwoCell) ∧
      (∀ i, (H (i + 1)).IsSubdrawing (H i)) ∧
      (H 0).E = J.E ∪ borderGapEdges Γ cap ∧
      (∀ Θ ∈ cuffs S, cap.cuffDisc Θ ∈ (H 0).R) ∧
      (∀ c ∈ Γ.C, (c ∩ bd S).Nonempty → cap.emb '' discInt (closure c) ∈ (H 0).R) ∧
      (∀ (i : Fin n) e, e ∈ (H i.val).E \ (H (i.val + 1)).E →
        ∃ v ∈ (H 0).V, v ∈ closure (cap.cuffDisc (index i).val) ∧ v ∈ closure e) := by
  classical
  let : T2Space Z := cap.isSurface.2.1
  let : T2Space S := hS.2.1
  let : ConnectedSpace Z := cap.connected
  let F (i : ℕ) := J.E ∪ ⋃ j : {j : Fin n // i ≤ j.val}, cuffGapEdges Γ cap (index j.val).val
  let H (i : ℕ) := D.span D.V (F i)
  have hF (i : ℕ) : F i ⊆ D.E := by
    rintro e (he | he)
    · exact hJ.2 he
    · obtain ⟨j, c, L, u, v, hL, _, rfl⟩ := mem_iUnion.mp he
      exact hE _ _ _ _ hL
  have hHV (i : ℕ) : (H i).V = D.V := by
    apply subset_antisymm (D.spanV_subset _ _)
    intro x hx
    exact Or.inl ⟨hx, hx⟩
  have hHE (i : ℕ) : (H i).E = F i := by
    change (D.span D.V (F i)).E = F i
    rw [D.span_E, inter_eq_left.mpr (hF i)]
  have hHsub (i : ℕ) : (H i).IsSubdrawing D := D.span_isSubdrawing _ _
  have hJH (i : ℕ) : J.IsSubdrawing (H i) :=
    ⟨by rw [hHV, hJV], by rw [hHE]; exact subset_union_left⟩
  have hHcell (i : ℕ) : (H i).IsTwoCell :=
    isTwoCell_of_spanning_extension cap.isClosedSurface hJc (hJH i) ((hHV i).trans hJV.symm) hJN
  have hH0 : (H 0).E = J.E ∪ ⋃ j : Fin n, cuffGapEdges Γ cap (index j).val := by
    rw [hHE]
    ext x
    constructor
    · rintro (hx | hx)
      · exact Or.inl hx
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨j.val, hj⟩)
    · rintro (hx | hx)
      · exact Or.inl hx
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact Or.inr (mem_iUnion.mpr ⟨⟨j, Nat.zero_le _⟩, hj⟩)
  have hGroups : (⋃ j : Fin n, cuffGapEdges Γ cap (index j).val) = borderGapEdges Γ cap := by
    ext e
    constructor
    · intro he
      obtain ⟨j, c, L, u, v, hL, ⟨x, hxc, hxΘ⟩, rfl⟩ := mem_iUnion.mp he
      exact ⟨c, L, u, v, hL, ⟨x, hxc, cuff_subset (index j).property hxΘ⟩, rfl⟩
    · rintro ⟨c, L, u, v, hL, ⟨x, hxc, hxB⟩, rfl⟩
      let Θ : cuffs S := ⟨connectedComponentIn (bd S) x, x, hxB, rfl⟩
      let j := index.symm Θ
      have hΘ : (index j).val = Θ.val := congrArg Subtype.val (index.apply_symm_apply Θ)
      exact mem_iUnion.mpr ⟨j, c, L, u, v, hL, ⟨x, hxc, hΘ.symm ▸ mem_connectedComponentIn hxB⟩, rfl⟩
  have hGap (Θ : Set S) (hΘ : Θ ∈ cuffs S) {c L u v} (hL : Γ.IsGap c L u v)
      (hcΘ : (c ∩ Θ).Nonempty) : cap.emb '' L ⊆ (H 0).U := by
    rintro _ ⟨x, hx, rfl⟩
    by_cases hxN : x ∈ Γ.N
    · exact (H 0).V_subset_U ((hHV 0).trans hDV ▸ mem_image_of_mem _ hxN)
    · let j := index.symm ⟨Θ, hΘ⟩
      have hEq : (index j).val = Θ := congrArg Subtype.val (index.apply_symm_apply ⟨Θ, hΘ⟩)
      have he : cap.emb '' (L \ Γ.N) ∈ (H 0).E :=
        hH0.symm ▸ Or.inr (mem_iUnion.mpr ⟨j, c, L, u, v, hL, hEq.symm ▸ hcΘ, rfl⟩)
      exact (he.2.1 (mem_image_of_mem _ ⟨hx, hxN⟩)).1
  have hCuff (Θ : Set S) (hΘ : Θ ∈ cuffs S) : cap.cuffDisc Θ ∈ (H 0).R := by
    rw [cap.cuffDisc_eq_discInt hS hΘ]
    refine discInterior_mem_regions cap.isClosedSurface (cap.cuffDisc_closedDisc Θ hΘ) ?_ ?_
    · rw [cap.cuffDisc_bd Θ hΘ]
      rintro _ ⟨x, hx, rfl⟩
      have hxb := cuff_subset hΘ hx
      have hxU := Γ.U_eq_N_union_cells ▸ Γ.bd_subset hxb
      rcases hxU with hxN | hxCell
      · exact (H 0).V_subset_U ((hHV 0).trans hDV ▸ mem_image_of_mem _ hxN)
      · obtain ⟨c, hc, hxc⟩ := mem_sUnion.mp hxCell
        obtain ⟨a, b, hg⟩ := border_gap hS hc ⟨x, hxc, hxb⟩
        exact hGap Θ hΘ hg ⟨x, hxc, hx⟩ (mem_image_of_mem _ ⟨subset_closure hxc, hxb⟩)
    · rw [← cap.cuffDisc_eq_discInt hS hΘ]
      exact disjoint_left.mpr fun _ hx hU => region_subset (hCap Θ hΘ) hx ((hHsub 0).U_subset hU)
  have hBorder' (c : Set S) (hc : c ∈ Γ.C) (hcb : (c ∩ bd S).Nonempty) :
      cap.emb '' discInt (closure c) ∈ (H 0).R := by
    have hB := image_emb_disc cap.isEmbedding (Γ.isClosedDisc_closure_cell hc)
    have hb := discBd_image cap.isEmbedding (closure c)
    have hi : discInt (cap.emb '' closure c) = cap.emb '' discInt (closure c) := by
      change (cap.emb '' closure c) \ discBd (cap.emb '' closure c) =
        cap.emb '' (closure c \ discBd (closure c))
      rw [hb, image_sdiff cap.isEmbedding.injective]
    rw [← hi]
    refine discInterior_mem_regions cap.isClosedSurface hB ?_ ?_
    · rw [hb]
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxN : x ∈ Γ.N
      · exact (H 0).V_subset_U ((hHV 0).trans hDV ▸ mem_image_of_mem _ hxN)
      obtain ⟨y, hyc, hybd⟩ := hcb
      let Θ := connectedComponentIn (bd S) y
      have hΘ : Θ ∈ cuffs S := ⟨y, hybd, rfl⟩
      have hxU := gaps_cover_cellBoundary Γ hc (by rw [(Γ.border_cell c hc ⟨y, hyc, hybd⟩).1]) hx
      obtain ⟨L, ⟨c', a, b, hg⟩, hxL⟩ := mem_sUnion.mp hxU
      have hcc : c' = c := by
        by_contra hne
        have := Γ.closure_cell_inter_closure_cell hg.1 hc hne ▸
          (show x ∈ closure c' ∩ closure c from ⟨hg.subset_closure hxL, Surface.discBd_subset _ hx⟩)
        exact hxN (Γ.tilde_subset_N hc this.2)
      exact hGap Θ hΘ (hcc ▸ hg) ⟨y, hyc, mem_connectedComponentIn hybd⟩ (mem_image_of_mem _ hxL)
    · rw [hi]
      exact disjoint_left.mpr fun _ hx hU => region_subset (hBorder c hc hcb) hx ((hHsub 0).U_subset hU)
  refine ⟨H, ?_, hHV, fun i => ⟨hHsub i, hHcell i⟩, ?_, hGroups ▸ hH0, hCuff, hBorder', ?_⟩
  · apply Drawing.ext_of_V_E ((hHV n).trans hJV.symm)
    apply subset_antisymm ?_ (hJH n).2
    rw [hHE]
    rintro e (he | he)
    · exact he
    · obtain ⟨j, _⟩ := mem_iUnion.mp he
      exact (not_le_of_gt j.val.isLt j.property).elim
  · intro i
    refine ⟨by rw [hHV, hHV], ?_⟩
    rw [hHE, hHE]
    rintro e (he | he)
    · exact Or.inl he
    · obtain ⟨j, hj⟩ := mem_iUnion.mp he
      exact Or.inr (mem_iUnion.mpr ⟨⟨j.val, by omega⟩, hj⟩)
  · intro i e he
    have heF := hHE i.val ▸ he.1
    rcases heF with heJ | heF
    · exact (he.2 (hHE (i.val + 1) ▸ Or.inl heJ)).elim
    obtain ⟨j, hj⟩ := mem_iUnion.mp heF
    have hij : j.val = i := by
      apply Fin.ext
      by_contra hne
      have hle : i.val + 1 ≤ j.val.val := by have := j.property; omega
      exact he.2 (hHE (i.val + 1) ▸ Or.inr (mem_iUnion.mpr ⟨⟨j.val, hle⟩, hj⟩))
    obtain ⟨c, L, a, b, hg, hc, rfl⟩ := hj
    let Θ := (index j.val).val
    have hΘ : Θ ∈ cuffs S := (index j.val).property
    have haΘ := left_end_in_cuff_of_border_gap Γ hΘ hc hg
    have haD : cap.emb a ∈ closure (cap.cuffDisc Θ) :=
      Surface.discBd_subset _ (cap.cuffDisc_bd Θ hΘ ▸ mem_image_of_mem _ haΘ)
    have hdiff : L \ Γ.N = L \ {a, b} := by rw [← hg.2.2.2]; tauto_set
    refine ⟨cap.emb a, (hHV 0).trans hDV ▸ mem_image_of_mem _ hg.left_mem_N, hij ▸ haD, ?_⟩
    rw [(cap.isClosedEmbedding hS).closure_image_eq, hdiff, closure_sdiff_pair hg.2.1]
    exact mem_image_of_mem _ hg.2.1.left_mem

end Paper2.ExtDT2014
