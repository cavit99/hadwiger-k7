module

public import Paper2.ExtDT2014.CappedCellularity
public import Paper2.ExtDT2014.CellularDeletion
public import Paper2.ExtDT2014.CuffRegion
import GraphMinor.GM11.Walks
import GraphMinor.GM12.Section74EdgeDeletion
import GraphMinor.GM17.CellPartitionFace
import GraphMinor.GM19.Sides

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.Surface GraphMinor.GM17 GraphMinor.GM11

variable {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]
variable {Γ : GM17.Painting S} (cap : GM19.IsCappedSurface S Z)

private def capGap (L : Set S) : Set Z := cap.emb '' (L \ Γ.N)

private theorem capGap_inj (hS : IsSurface S) {L M : Set S}
    (hL : L ∈ portrayalGaps Γ) (hM : M ∈ portrayalGaps Γ)
    (heq : capGap (Γ := Γ) cap L = capGap (Γ := Γ) cap M) : L = M := by
  let : T2Space S := hS.2.1
  obtain ⟨c, a, b, hc⟩ := hL
  obtain ⟨d, u, v, hd⟩ := hM
  obtain ⟨x, hx, hxa, hxb, hxN⟩ := GM17.Painting.exists_inner hc.2.1 Γ.finite_N
  have hmem : cap.emb x ∈ capGap (Γ := Γ) cap M :=
    heq ▸ mem_image_of_mem cap.emb ⟨hx, hxN⟩
  obtain ⟨y, hy, he⟩ := hmem
  have hyx := cap.isEmbedding.injective he
  exact (hc.unique hd hx (hyx ▸ hy.1) hxN).2

private theorem capGap_subset_cell_closure (hS : IsSurface S) [ConnectedSpace S]
    {c L : Set S} {a b : S} (hL : Γ.IsGap c L a b) :
    capGap (Γ := Γ) cap L ⊆ closure (cap.emb '' discInt (closure c)) := by
  let : T2Space S := hS.2.1
  rw [(cap.isClosedEmbedding hS).closure_image_eq, GM19.closure_discInt
    (Γ.isClosedDisc_closure_cell hL.1)]
  exact image_mono (sdiff_subset.trans hL.subset_closure)

private theorem capGap_other_region (hS : IsSurface S) [ConnectedSpace S]
    {D : Drawing Z}
    (hC : ∀ c ∈ Γ.C, cap.emb '' discInt (closure c) ∈ D.R)
    (hR : ∀ r ∈ Γ.regions, cap.emb '' r ∈ D.R)
    (hB : ∀ Θ ∈ cuffs S, cap.cuffDisc Θ ∈ D.R)
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r)
    {c L : Set S} {a b : S} (hL : Γ.IsGap c L a b) :
    ∃ q ∈ D.R, (∀ d ∈ Γ.C, q ≠ cap.emb '' discInt (closure d)) ∧
      cap.emb '' L ⊆ closure q := by
  let : T2Space S := hS.2.1
  let : CompactSpace S := hS.1
  rcases GM17.gap_or_border hS hL with hs | rfl
  · obtain ⟨_, _, r, _, _, _, _, _, _, _, hr, _, hLr, _⟩ :=
      GM17.Painting.side_strip hS (fun r hr => (hreg r hr).1) hs (A := ∅) isClosed_empty (by simp)
    refine ⟨cap.emb '' r, hR r hr, ?_, ?_⟩
    · intro d hd he
      obtain ⟨x, hx⟩ := arcComponentsIn_nonempty hr
      obtain ⟨y, hy, hxy⟩ := (he ▸ mem_image_of_mem cap.emb hx :
        cap.emb x ∈ cap.emb '' discInt (closure d))
      exact disjoint_left.mp (Γ.region_disjoint_closure hr hd) hx
        (cap.isEmbedding.injective hxy ▸ hy.1)
    · rw [(cap.isClosedEmbedding hS).closure_image_eq]
      exact image_mono hLr
  · let Θ := connectedComponentIn (bd S) a
    have hΘ : Θ ∈ cuffs S := ⟨a, hL.2.1.left_mem.2, rfl⟩
    have hseam := (line_preconnected hL.2.1).subset_connectedComponentIn
      hL.2.1.left_mem inter_subset_right
    refine ⟨cap.cuffDisc Θ, hB Θ hΘ, ?_, ?_⟩
    · intro d hd he
      obtain ⟨x, hx⟩ := region_nonempty (hC d hd)
      exact cap.notMem_range hΘ (he.symm ▸ hx) (image_subset_range _ _ hx)
    · have hb := cap.cuffDisc_bd Θ hΘ
      exact (image_mono hseam).trans (hb ▸ Surface.discBd_subset _)

private theorem cell_region_ne (hS : IsSurface S)
    {c r : Set S} (hc : c ∈ Γ.C) (hr : r ∈ Γ.regions) :
    cap.emb '' r ≠ cap.emb '' discInt (closure c) := by
  let : T2Space S := hS.2.1
  intro heq
  obtain ⟨x, hx⟩ := arcComponentsIn_nonempty hr
  obtain ⟨y, hy, he⟩ := (heq ▸ mem_image_of_mem cap.emb hx :
    cap.emb x ∈ cap.emb '' discInt (closure c))
  exact disjoint_left.mp (Γ.region_disjoint_closure hr hc) hx
    (cap.isEmbedding.injective he ▸ hy.1)

/-- A first pass deletes at most one chosen gap per cell. On border cells the
chosen gap is the cuff seam, so each border-cell interior joins its cap.
Original regions and caps remain in distinct regions. -/
private theorem cut_capped_cell_gaps (hS : IsSurface S) [ConnectedSpace S]
    {D : Drawing Z} (hD : (PaintingOrDrawing.drawing D).IsTwoCell)
    (hDV : D.V = cap.emb '' Γ.N)
    (hE : D.E = capGap (Γ := Γ) cap '' portrayalGaps Γ)
    (hC : ∀ c ∈ Γ.C, cap.emb '' discInt (closure c) ∈ D.R)
    (hR : ∀ r ∈ Γ.regions, cap.emb '' r ∈ D.R)
    (hB : ∀ Θ ∈ cuffs S, cap.cuffDisc Θ ∈ D.R)
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r)
    (F : Set (Set S)) (hF : F ⊆ portrayalGaps Γ)
    (hsize : ∀ L ∈ F, ∀ c a b, Γ.IsGap c L a b → (tilde c).ncard = 2)
    (hunique : ∀ L ∈ F, ∀ M ∈ F, ∀ c a b u v,
      Γ.IsGap c L a b → Γ.IsGap c M u v → L = M) :
    ∃ K : Drawing Z, K.IsSubdrawing D ∧ (PaintingOrDrawing.drawing K).IsTwoCell ∧
      K.V = D.V ∧ K.E = D.E \ capGap (Γ := Γ) cap '' F ∧
      (∀ s ∈ D.R, ∀ t ∈ D.R,
        (∀ c ∈ Γ.C, s ≠ cap.emb '' discInt (closure c) ∧
          t ≠ cap.emb '' discInt (closure c)) →
        ∀ r ∈ K.R, s ⊆ r → t ⊆ r → s = t) ∧
      ∀ r ∈ K.R, ∃ s ∈ D.R, s ⊆ r ∧ closure r ∩ D.V = closure s ∩ D.V ∧
        (∀ c L a b, Γ.IsGap c L a b → s = cap.emb '' discInt (closure c) → L ∉ F) ∧
        ∀ t ∈ D.R, t ⊆ r → (∀ c ∈ Γ.C, t ≠ cap.emb '' discInt (closure c)) → t = s := by
  classical
  let : T2Space S := hS.2.1
  let : T2Space Z := cap.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  let e := capGap (Γ := Γ) cap
  let I := ((GM17.Painting.finite_gaps (Γ := Γ)).subset hF |>.image e).toFinset
  have hI : ∀ f, f ∈ I ↔ ∃ L ∈ F, e L = f := fun f => by simp [I]
  have hdata (f : Set Z) (hf : f ∈ I) :
      ∃ L c a b, L ∈ F ∧ Γ.IsGap c L a b ∧ e L = f := by
    obtain ⟨L, hL, rfl⟩ := (hI f).mp hf
    obtain ⟨c, a, b, hc⟩ := hF hL
    exact ⟨L, c, a, b, hL, hc, rfl⟩
  choose! L c a b hL hgap he using hdata
  let p (f : Set Z) := cap.emb '' discInt (closure (c f))
  have hq (f : Set Z) (hf : f ∈ I) :
      ∃ q ∈ D.R, p f ≠ q ∧ cap.emb '' L f ⊆ closure q := by
    obtain ⟨q, hq, hne, hsub⟩ := capGap_other_region cap hS hC hR hB hreg (hgap f hf)
    exact ⟨q, hq, (hne _ (hgap f hf).1).symm, hsub⟩
  choose! q hqR hqne hqcl using hq
  have hfaces (f : Set Z) (hf : f ∈ I) :
      f ∈ D.E ∧ p f ∈ D.R ∧ q f ∈ D.R ∧ p f ≠ q f ∧
        f ⊆ closure (p f) ∧ f ⊆ closure (q f) := by
    refine ⟨hE.symm ▸ ⟨L f, hF (hL f hf), he f hf⟩,
      hC _ (hgap f hf).1, hqR f hf, hqne f hf, ?_,
      Eq.subst (motive := fun edge => edge ⊆ closure (q f)) (he f hf)
        ((image_mono sdiff_subset).trans (hqcl f hf))⟩
    have hsub := capGap_subset_cell_closure cap hS (hgap f hf)
    exact Eq.subst (motive := fun edge => edge ⊆ closure (p f)) (he f hf) hsub
  have hprivate (f : Set Z) (hf : f ∈ I) (g : Set Z) (hg : g ∈ I) (hne : f ≠ g) :
      Disjoint g (closure (p f)) := by
    have hcd : c f ≠ c g := by
      intro hc
      exact hne ((he f hf).symm.trans (congrArg e
        (hunique _ (hL f hf) _ (hL g hg) _ _ _ _ _ (hgap f hf)
          (hc.symm ▸ hgap g hg)) |>.trans (he g hg)))
    change Disjoint g (closure (cap.emb '' discInt (closure (c f))))
    rw [(cap.isClosedEmbedding hS).closure_image_eq,
      GM19.closure_discInt (Γ.isClosedDisc_closure_cell (hgap f hf).1), ← he g hg]
    refine disjoint_image_of_injective cap.isEmbedding.injective (disjoint_left.mpr ?_)
    intro x hx hxc
    have hxI : x ∈ tilde (c f) ∩ tilde (c g) :=
      Γ.closure_cell_inter_closure_cell (hgap f hf).1 (hgap g hg).1 hcd ▸
        ⟨hxc, (hgap g hg).subset_closure hx.1⟩
    exact hx.2 (Γ.tilde_subset_N (hgap f hf).1 hxI.1)
  obtain ⟨K, hKD, hK, hV, hKE, _, hsep, hregions⟩ :=
    exists_twoCell_delete_leaf_edges_with_regions cap.isClosedSurface I D hD p q hfaces hprivate
  refine ⟨K, hKD, hK, hV, ?_, ?_, ?_⟩
  · rw [hKE, show (I : Set (Set Z)) = e '' F from Set.ext hI]
  · intro s hs t ht hst r hr hsr htr
    exact hsep s hs t ht (fun f hf => hst _ (hgap f hf).1) r hr hsr htr
  · intro r hr
    obtain ⟨s, hs, hsp, hregion⟩ := hregions r hr
    have hsr : s ⊆ r := hregion ▸ subset_union_left
    refine ⟨s, hs, hsr, ?_, ?_, ?_⟩
    · refine subset_antisymm ?_ (inter_subset_inter_left _ (closure_mono hsr))
      rintro z ⟨hz, hVz⟩
      rw [closure_leaf_region I p q hregion (fun f hf => (hfaces f hf).2.2.2.2.2)] at hz
      refine ⟨?_, hVz⟩
      rcases hz with hz | h
      · exact hz
      obtain ⟨f, ⟨hf, hfs⟩, hz⟩ := mem_iUnion₂.mp h
      have hg := hgap f hf
      have hnodes : tilde (c f) = {a f, b f} := by
        have hinc : ({a f, b f} : Set S) ⊆ tilde (c f) := by
          rw [← Γ.closure_cell_inter_N hg.1, ← hg.2.2.2]
          exact inter_subset_inter_left _ hg.subset_closure
        exact (eq_of_subset_of_ncard_le hinc (by rw [ncard_pair hg.2.1.ne', hsize _ (hL f hf) _ _ _ hg])
          (Γ.finite_tilde_cell hg.1)).symm
      have hzl : z ∈ cap.emb '' L f := by
        change z ∈ closure (cap.emb '' discInt (closure (c f))) at hz
        rw [(cap.isClosedEmbedding hS).closure_image_eq,
          GM19.closure_discInt (Γ.isClosedDisc_closure_cell hg.1)] at hz
        have hh : z ∈ cap.emb '' tilde (c f) := by
          rw [← Γ.closure_cell_inter_N hg.1, image_inter cap.isEmbedding.injective, ← hDV]
          exact ⟨hz, hVz⟩
        rw [hnodes] at hh
        exact image_mono (pair_subset hg.2.1.left_mem hg.2.1.right_mem) hh
      exact hfs ▸ hqcl f hf hzl
    · intro d P a b hg heq hPF
      let f := e P
      have hfI : f ∈ I := (hI f).2 ⟨_, hPF, rfl⟩
      have hLf : L f = P := capGap_inj cap hS (hF (hL f hfI)) ⟨d, a, b, hg⟩ (he f hfI)
      obtain ⟨x, hx, _, _, hxN⟩ := GM17.Painting.exists_inner hg.2.1 Γ.finite_N
      have hcd := (hg.unique (hgap f hfI) hx (hLf.symm ▸ hx) hxN).1
      exact hsp f hfI (heq.trans (congrArg (fun c => cap.emb '' discInt (closure c)) hcd))
    · intro t ht htr htcell
      exact hsep t ht s hs (fun f hf => ⟨htcell _ (hgap f hf).1, hsp f hf⟩) r hr htr hsr

private def outerGaps (Γ : GM17.Painting S) : Set (Set S) :=
  {L | ∃ c a b, Γ.IsSide c L a b ∧ (c ∩ bd S).Nonempty}

/-- All side and seam edges of the border cells. -/
def borderGapEdges (Γ : GM17.Painting S) (cap : GM19.IsCappedSurface S Z) : Set (Set Z) :=
  {e | ∃ c L u v, Γ.IsGap c L u v ∧ (c ∩ bd S).Nonempty ∧ e = cap.emb '' (L \ Γ.N)}

private theorem outerGaps_subset : outerGaps Γ ⊆ portrayalGaps Γ := by
  rintro L ⟨c, a, b, hg, _⟩
  exact ⟨c, a, b, hg.1⟩

private theorem outerGap_unique (hS : IsSurface S)
    {c L M : Set S} {a b u v : S} (hc : (c ∩ bd S).Nonempty)
    (hL : Γ.IsSide c L a b) (hM : Γ.IsSide c M u v) : L = M := by
  let : T2Space S := hS.2.1
  obtain ⟨_, _, N, _, _, hN, hu, _, _, _, _⟩ := Γ.border_side hS hL.1.1 hc
  have heq {L' : Set S} {a' b' : S} (hL' : Γ.IsSide c L' a' b') : L' = N := by
    obtain ⟨x, hx⟩ := line_inner_nonempty hL'.1.2.1
    have hxN := hL'.1.not_mem_N hx.1 (fun h => hx.2 (Or.inl h)) (fun h => hx.2 (Or.inr h))
    have hxb := GM17.side_off_bd hL' hx.1 hxN
    have hmem : x ∈ N := (hu ▸ hL'.1.2.2.1 hx.1 : x ∈ (closure c ∩ bd S) ∪ N).resolve_left
      (fun h => hxb h.2)
    exact (hL'.1.unique hN.1 hx.1 hmem hxN).2
  exact (heq hL).trans (heq hM).symm

/-- A region of the capped skeleton either inherits the nodes of a single
original region or cell, or has access to the nodes of a single cuff.
In the latter case, each incident node is on the cuff or shares an
original region with a cuff node. -/
inductive CappedFaceAccess (Γ : GM17.Painting S) (cap : GM19.IsCappedSurface S Z) (r : Set Z) : Prop
  | region (R : Set S) (hR : R ∈ Γ.regions)
      (hnoCap : ∀ Θ ∈ cuffs S, ¬ cap.cuffDisc Θ ⊆ r)
      (hnode : ∀ x ∈ Γ.N, cap.emb x ∈ closure r → x ∈ closure R)
  | cell (c : Set S) (hc : c ∈ Γ.C) (hi : ¬ (c ∩ bd S).Nonempty)
      (hnoCap : ∀ Θ ∈ cuffs S, ¬ cap.cuffDisc Θ ⊆ r)
      (hnode : ∀ x ∈ Γ.N, cap.emb x ∈ closure r → x ∈ tilde c)
  | cuff (Θ : Set S) (hΘ : Θ ∈ cuffs S) (hcap : cap.cuffDisc Θ ⊆ r)
      (hnode : ∀ x ∈ Γ.N, cap.emb x ∈ closure r →
        ∃ y ∈ Γ.N ∩ Θ, x = y ∨ ∃ R ∈ Γ.regions, x ∈ closure R ∧ y ∈ closure R)

private theorem cappedFaceAccess_before_cuff_deletions (hS : IsSurface S) [ConnectedSpace S]
    {D : Drawing Z} (hDV : D.V = cap.emb '' Γ.N)
    (hB : ∀ Θ ∈ cuffs S, cap.cuffDisc Θ ∈ D.R)
    (hclass : ∀ s ∈ D.R, (∃ c ∈ Γ.C, s = cap.emb '' discInt (closure c)) ∨
      (∃ R ∈ Γ.regions, s = cap.emb '' R) ∨ ∃ Θ ∈ cuffs S, s = cap.cuffDisc Θ)
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r)
    {r s : Set Z} (hs : s ∈ D.R) (hsr : s ⊆ r) (hclose : closure r ∩ D.V = closure s ∩ D.V)
    (hanchor : ∀ t ∈ D.R, t ⊆ r → (∀ c ∈ Γ.C, t ≠ cap.emb '' discInt (closure c)) → t = s) :
    CappedFaceAccess Γ cap r := by
  let : T2Space S := hS.2.1
  let : T2Space Z := cap.isSurface.2.1
  let : CompactSpace S := hS.1
  have hcap_ne (Θ : Set S) (hΘ : Θ ∈ cuffs S) (Y : Set S) :
      cap.cuffDisc Θ ≠ cap.emb '' Y := by
    intro h
    obtain ⟨x, hx⟩ := region_nonempty (hB Θ hΘ)
    exact cap.notMem_range hΘ hx (image_subset_range _ _ (h ▸ hx))
  have hnoCap (hs' : ∀ Θ ∈ cuffs S, cap.cuffDisc Θ ≠ s) :
      ∀ Θ ∈ cuffs S, ¬ cap.cuffDisc Θ ⊆ r := fun Θ hΘ h =>
    hs' Θ hΘ (hanchor _ (hB Θ hΘ) h (fun c _ => hcap_ne Θ hΘ (discInt (closure c))))
  have hnode (x : S) (hx : x ∈ Γ.N) (hxr : cap.emb x ∈ closure r) :
      cap.emb x ∈ closure s :=
    (show cap.emb x ∈ closure s ∩ D.V from hclose ▸ ⟨hxr, hDV.symm ▸ mem_image_of_mem _ hx⟩).1
  have hnodeImage {X : Set S} (he : s = cap.emb '' X) (x : S)
      (hx : x ∈ Γ.N) (hxr : cap.emb x ∈ closure r) : x ∈ closure X := by
    have h := hnode x hx hxr
    rw [he, (cap.isClosedEmbedding hS).closure_image_eq] at h
    exact cap.isEmbedding.injective.mem_set_image.mp h
  rcases hclass s hs with ⟨c, hc, hsc⟩ | ⟨R, hR, hsR⟩ | ⟨Θ, hΘ, hsΘ⟩
  · have hnc : ∀ Θ ∈ cuffs S, ¬ cap.cuffDisc Θ ⊆ r :=
      hnoCap (fun Θ hΘ h => hcap_ne Θ hΘ _ (h.trans hsc))
    have hcn (x : S) (hx : x ∈ Γ.N) (hxr : cap.emb x ∈ closure r) : x ∈ tilde c := by
      have h := hnodeImage hsc x hx hxr
      rw [GM19.closure_discInt (Γ.isClosedDisc_closure_cell hc)] at h
      exact Γ.closure_cell_inter_N hc ▸ ⟨h, hx⟩
    by_cases hborder : (c ∩ bd S).Nonempty
    · obtain ⟨u, v, L, ht, _, hL, _, _, _, _, _⟩ := GM17.Painting.border_side hS hc hborder
      obtain ⟨_, _, R, _, _, _, _, _, _, _, hR, _, hLR, _⟩ :=
        GM17.Painting.side_strip hS (fun q hq => (hreg q hq).1) hL (A := ∅) isClosed_empty (by simp)
      exact .region R hR hnc fun x hx hxr =>
        hLR (pair_subset hL.1.2.1.left_mem hL.1.2.1.right_mem (ht ▸ hcn x hx hxr))
    · exact .cell c hc hborder hnc hcn
  · exact .region R hR (hnoCap (fun Θ hΘ h => hcap_ne Θ hΘ _ (h.trans hsR))) (hnodeImage hsR)
  · refine .cuff Θ hΘ (hsΘ ▸ hsr) fun x hx hxr => ⟨x, ⟨hx, ?_⟩, Or.inl rfl⟩
    have hm : cap.emb x ∈ closure (cap.cuffDisc Θ) ∩ range cap.emb :=
      ⟨hsΘ ▸ hnode x hx hxr, mem_range_self x⟩
    exact cap.isEmbedding.injective.mem_set_image.mp (cuffClosure_inter_range hS cap hΘ ▸ hm)

private theorem cut_capped_outer_gaps (hS : IsSurface S) [ConnectedSpace S]
    {D K : Drawing Z} (hD : (PaintingOrDrawing.drawing D).IsTwoCell)
    (hK : (PaintingOrDrawing.drawing K).IsTwoCell) (hKD : K.IsSubdrawing D)
    (hDV : D.V = cap.emb '' Γ.N)
    (hE : D.E = capGap (Γ := Γ) cap '' portrayalGaps Γ)
    (hC : ∀ c ∈ Γ.C, cap.emb '' discInt (closure c) ∈ D.R)
    (hR : ∀ r ∈ Γ.regions, cap.emb '' r ∈ D.R)
    (hB : ∀ Θ ∈ cuffs S, cap.cuffDisc Θ ∈ D.R)
    (hclass : ∀ s ∈ D.R, (∃ c ∈ Γ.C, s = cap.emb '' discInt (closure c)) ∨
      (∃ R ∈ Γ.regions, s = cap.emb '' R) ∨ ∃ Θ ∈ cuffs S, s = cap.cuffDisc Θ)
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r)
    (hunique : ∀ {r c d L M a b u v}, r ∈ Γ.regions →
      (c ∩ bd S).Nonempty → (d ∩ bd S).Nonempty →
      Γ.IsSide c L a b → Γ.IsSide d M u v →
      L ⊆ closure r → M ⊆ closure r → c = d)
    (F : Set (Set S)) (hF : F ⊆ portrayalGaps Γ)
    (hseam : ∀ c ∈ Γ.C, (c ∩ bd S).Nonempty → closure c ∩ bd S ∈ F)
    (hkeep : Disjoint (outerGaps Γ) F)
    (hKE : K.E = D.E \ capGap (Γ := Γ) cap '' F)
    (hsep : ∀ s ∈ D.R, ∀ t ∈ D.R,
      (∀ c ∈ Γ.C, s ≠ cap.emb '' discInt (closure c) ∧
        t ≠ cap.emb '' discInt (closure c)) →
      ∀ r ∈ K.R, s ⊆ r → t ⊆ r → s = t)
    (hKregions : ∀ r ∈ K.R, ∃ s ∈ D.R, s ⊆ r ∧ closure r ∩ D.V = closure s ∩ D.V ∧
      (∀ c ∈ Γ.C, s = cap.emb '' discInt (closure c) → ¬ (c ∩ bd S).Nonempty) ∧
      ∀ t ∈ D.R, t ⊆ r → (∀ c ∈ Γ.C, t ≠ cap.emb '' discInt (closure c)) → t = s) :
    ∃ J : Drawing Z, (PaintingOrDrawing.drawing J).IsTwoCell ∧ J.V = K.V ∧
      J.E = K.E \ capGap (Γ := Γ) cap '' outerGaps Γ ∧
      (∀ Θ Θ', Θ ∈ cuffs S → Θ' ∈ cuffs S → Θ ≠ Θ' →
        ∀ r ∈ J.R, ¬ (cap.cuffDisc Θ ⊆ r ∧ cap.cuffDisc Θ' ⊆ r)) ∧
      ∀ r ∈ J.R, CappedFaceAccess Γ cap r := by
  classical
  let : T2Space S := hS.2.1
  let : T2Space Z := cap.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  let : CompactSpace S := hS.1
  let e := capGap (Γ := Γ) cap
  let I := ((GM17.Painting.finite_gaps (Γ := Γ)).subset outerGaps_subset |>.image e).toFinset
  have hI : ∀ f, f ∈ I ↔ ∃ L ∈ outerGaps Γ, e L = f := fun f => by simp [I]
  have hcap_ne (Θ : Set S) (hΘ : Θ ∈ cuffs S) (c : Set S) (hc : c ∈ Γ.C) :
      cap.cuffDisc Θ ≠ cap.emb '' discInt (closure c) := by
    intro heq
    obtain ⟨x, hx⟩ := region_nonempty (hB Θ hΘ)
    exact cap.notMem_range hΘ hx (image_subset_range _ _ (heq ▸ hx))
  have hcap_reg_ne (Θ : Set S) (hΘ : Θ ∈ cuffs S) (r : Set S) (hr : r ∈ Γ.regions) :
      cap.emb '' r ≠ cap.cuffDisc Θ := by
    intro heq
    obtain ⟨x, hx⟩ := region_nonempty (hR r hr)
    exact cap.notMem_range hΘ (heq ▸ hx) (image_subset_range _ _ hx)
  have hedge (f : Set Z) (hf : f ∈ I) : f ∈ K.E := by
    obtain ⟨L, hL, rfl⟩ := (hI f).mp hf
    rw [hKE, hE]
    refine ⟨⟨L, outerGaps_subset hL, rfl⟩, ?_⟩
    rintro ⟨M, hM, he⟩
    have heq := capGap_inj cap hS (hF hM) (outerGaps_subset hL) he
    exact disjoint_left.mp hkeep hL (heq ▸ hM)
  have hdata (f : Set Z) (hf : f ∈ I) :
      ∃ L c a b r Θ, Γ.IsSide c L a b ∧ (c ∩ bd S).Nonempty ∧ e L = f ∧
        r ∈ Γ.regions ∧ L ⊆ closure r ∧ Θ ∈ cuffs S ∧ a ∈ Θ ∧
        ∃ p q, p ∈ K.R ∧ q ∈ K.R ∧ cap.emb '' r ⊆ p ∧
          cap.cuffDisc Θ ⊆ q ∧ f ⊆ closure p ∧ f ⊆ closure q ∧ p ≠ q := by
    obtain ⟨L, ⟨c, a, b, hL, hc⟩, rfl⟩ := (hI f).mp hf
    obtain ⟨_, _, r, _, _, _, _, _, _, _, hr, _, hLr, _⟩ :=
      GM17.Painting.side_strip hS (fun r hr => (hreg r hr).1) hL (A := ∅) isClosed_empty (by simp)
    obtain ⟨u, v, hseamGap⟩ := GM17.border_gap hS hL.1.1 hc
    let Θ := connectedComponentIn (bd S) u
    have hΘ : Θ ∈ cuffs S := ⟨u, hseamGap.2.1.left_mem.2, rfl⟩
    have hseamΘ := (line_preconnected hseamGap.2.1).subset_connectedComponentIn
      hseamGap.2.1.left_mem inter_subset_right
    have haΘ : a ∈ Θ := hseamΘ (borderSide_data hS hc hL).2.1.left_mem
    let g := e (closure c ∩ bd S)
    have hg : g ∈ D.E := hE.symm ▸ ⟨_, ⟨c, u, v, hseamGap⟩, rfl⟩
    have hnK : g ∉ K.E := by
      rw [hKE]
      exact fun h => h.2 ⟨_, hseam c hL.1.1 hc, rfl⟩
    have hKdel : K.IsSubdrawing (D.deleteEdge g) :=
      ⟨by simpa only [deleteEdge_V] using hKD.1, by
        rw [deleteEdge_E]
        exact fun x hx => ⟨hKD.2 hx, fun he => hnK ((show x = g from he) ▸ hx)⟩⟩
    have hgcap : g ⊆ closure (cap.cuffDisc Θ) :=
      (image_mono (sdiff_subset.trans hseamΘ)).trans (cap.cuffDisc_bd Θ hΘ ▸ Surface.discBd_subset _)
    have hcell := hC c hL.1.1
    have hcap := hB Θ hΘ
    have hm := (GM12.merged_region_deleteEdge cap.isClosedSurface hg hcell hcap
      (hcap_ne Θ hΘ c hL.1.1).symm (hD.2 _ hcell) (hD.2 _ hcap)
      (capGap_subset_cell_closure cap hS hseamGap) hgcap).1
    obtain ⟨q, hq, hmerge⟩ := region_containing_old_region hKdel hm
    have hqc : cap.emb '' discInt (closure c) ⊆ q := subset_union_left.trans (subset_union_left.trans hmerge)
    have hqcap : cap.cuffDisc Θ ⊆ q := subset_union_right.trans (subset_union_left.trans hmerge)
    obtain ⟨p, hp, hpr⟩ := region_containing_old_region hKD (hR r hr)
    have hfr : e L ⊆ closure (cap.emb '' r) := by
      rw [(cap.isClosedEmbedding hS).closure_image_eq]
      exact image_mono (sdiff_subset.trans hLr)
    refine ⟨L, c, a, b, r, Θ, hL, hc, rfl, hr, hLr, hΘ, haΘ,
      p, q, hp, hq, hpr, hqcap, hfr.trans (closure_mono hpr),
      (capGap_subset_cell_closure cap hS hL.1).trans (closure_mono hqc), ?_⟩
    intro h
    exact hcap_reg_ne Θ hΘ r hr (hsep _ (hR r hr) _ hcap
      (fun d hd => ⟨cell_region_ne cap hS hd hr, hcap_ne Θ hΘ d hd⟩) p hp hpr (h.symm ▸ hqcap))
  choose! L c a b r Θ hL hc he hr hLr hΘ haΘ p q hp hq hpr hqcap hfp hfq hpq using hdata
  have hfaces (f : Set Z) (hf : f ∈ I) :
      f ∈ K.E ∧ p f ∈ K.R ∧ q f ∈ K.R ∧ p f ≠ q f ∧
        f ⊆ closure (p f) ∧ f ⊆ closure (q f) :=
    ⟨hedge f hf, hp f hf, hq f hf, hpq f hf, hfp f hf, hfq f hf⟩
  have hprivate (f : Set Z) (hf : f ∈ I) (g : Set Z) (hg : g ∈ I) (hne : f ≠ g) :
      Disjoint g (closure (p f)) := by
    have hpne : p g ≠ p f := by
      intro h
      have hrr := cap.isEmbedding.injective.image_injective
        (hsep _ (hR _ (hr f hf)) _ (hR _ (hr g hg))
          (fun d hd => ⟨cell_region_ne cap hS hd (hr f hf), cell_region_ne cap hS hd (hr g hg)⟩)
          _ (hp f hf) (hpr f hf) (h ▸ hpr g hg))
      have hcc := hunique (hr f hf) (hc f hf) (hc g hg) (hL f hf) (hL g hg)
        (hLr f hf) (hrr.symm ▸ hLr g hg)
      have hLL := outerGap_unique hS (hc f hf) (hL f hf) (hcc.symm ▸ hL g hg)
      exact hne ((he f hf).symm.trans ((congrArg e hLL).trans (he g hg)))
    have hqne : q g ≠ p f := by
      intro h
      exact hcap_reg_ne _ (hΘ g hg) _ (hr f hf) (hsep _ (hR _ (hr f hf))
        _ (hB _ (hΘ g hg)) (fun d hd => ⟨cell_region_ne cap hS hd (hr f hf),
          hcap_ne _ (hΘ g hg) d hd⟩) _ (hp f hf) (hpr f hf) (h ▸ hqcap g hg))
    by_contra h
    have hsub := edge_subset_closure_of_incident cap.isClosedSurface (hedge g hg) (hp f hf)
      (not_disjoint_iff_nonempty_inter.mp h)
    rcases region_incident_two cap.isClosedSurface (hedge g hg) (hp g hg) (hq g hg)
      (hp f hf) (hfp g hg) (hfq g hg) hsub with h | h | h
    · exact hpq g hg h
    · exact hpne h
    · exact hqne h
  obtain ⟨J, hJK, hJ, hJV, hJE, _, hsep', hJregions⟩ :=
    exists_twoCell_delete_leaf_edges_with_regions cap.isClosedSurface I K hK p q hfaces hprivate
  refine ⟨J, hJ, hJV, ?_, ?_, ?_⟩
  · rw [hJE, show (I : Set (Set Z)) = e '' outerGaps Γ from Set.ext hI]
  · intro Θ₁ Θ₂ h₁ h₂ hne t ht hsub
    obtain ⟨q₁, hq₁, hqsub₁⟩ := region_containing_old_region hKD (hB Θ₁ h₁)
    obtain ⟨q₂, hq₂, hqsub₂⟩ := region_containing_old_region hKD (hB Θ₂ h₂)
    have hnot_p {Θ₀ : Set S} (hΘ₀ : Θ₀ ∈ cuffs S) {q₀ : Set Z}
        (hqsub₀ : cap.cuffDisc Θ₀ ⊆ q₀) (f : Set Z) (hf : f ∈ I) : q₀ ≠ p f := by
      intro h
      exact hcap_reg_ne Θ₀ hΘ₀ _ (hr f hf) (hsep _ (hR _ (hr f hf)) _ (hB Θ₀ hΘ₀)
        (fun d hd => ⟨cell_region_ne cap hS hd (hr f hf), hcap_ne Θ₀ hΘ₀ d hd⟩)
        _ (hp f hf) (hpr f hf) (h ▸ hqsub₀))
    have hfollow {Θ₀ : Set S} (hΘ₀ : Θ₀ ∈ cuffs S) {q₀ : Set Z}
        (hq₀ : q₀ ∈ K.R) (hqsub₀ : cap.cuffDisc Θ₀ ⊆ q₀) (htsub : cap.cuffDisc Θ₀ ⊆ t) :
        q₀ ⊆ t := by
      obtain ⟨t', ht', hqt'⟩ := region_containing_old_region hJK hq₀
      obtain ⟨x, hx⟩ := region_nonempty (hB Θ₀ hΘ₀)
      exact (region_eq_of_mem ht' ht (hqt' (hqsub₀ hx)) (htsub hx)) ▸ hqt'
    have heq := hsep' _ hq₁ _ hq₂
      (fun f hf => ⟨hnot_p h₁ hqsub₁ f hf, hnot_p h₂ hqsub₂ f hf⟩) _ ht
      (hfollow h₁ hq₁ hqsub₁ hsub.1) (hfollow h₂ hq₂ hqsub₂ hsub.2)
    have heq' := hsep _ (hB Θ₁ h₁) _ (hB Θ₂ h₂)
      (fun d hd => ⟨hcap_ne Θ₁ h₁ d hd, hcap_ne Θ₂ h₂ d hd⟩) _ hq₁ hqsub₁ (heq.symm ▸ hqsub₂)
    obtain ⟨x, hx⟩ := region_nonempty (hB Θ₁ h₁)
    exact (disjoint_left.mp (cap.cuffDisc_disjoint Θ₁ h₁ Θ₂ h₂ hne) (subset_closure hx) (subset_closure (heq' ▸ hx)))
  · intro t ht
    obtain ⟨k, hk, _, hregion⟩ := hJregions t ht
    have hkt : k ⊆ t := hregion ▸ subset_union_left
    obtain ⟨s, hs, hsk, hclose, hint, hanchor⟩ := hKregions k hk
    have hlabel {f : Set Z} (hf : f ∈ I) (hfq : q f = k) : cap.cuffDisc (Θ f) = s :=
      hanchor _ (hB _ (hΘ f hf)) (hfq ▸ hqcap f hf) (hcap_ne _ (hΘ f hf))
    have hattach {x : Z} (hx : x ∈ D.V) (htx : x ∈ closure t) :
        x ∈ closure s ∨ ∃ f ∈ I, q f = k ∧ x ∈ closure (cap.emb '' r f) := by
      rw [closure_leaf_region I p q hregion hfq] at htx
      rcases htx with h | h
      · exact Or.inl (show x ∈ closure s ∩ D.V from hclose ▸ ⟨h, hx⟩).1
      · obtain ⟨f, ⟨hf, hqf⟩, hxf⟩ := mem_iUnion₂.mp h
        obtain ⟨u, _, _, hclose, _, ha⟩ := hKregions (p f) (hp f hf)
        have heq := ha _ (hR _ (hr f hf)) (hpr f hf)
          (fun c hc => cell_region_ne cap hS hc (hr f hf))
        have hx' : x ∈ closure u ∩ D.V := hclose ▸ ⟨hxf, hx⟩
        exact Or.inr ⟨f, hf, hqf, (heq.symm ▸ hx').1⟩
    have hcapRange (Θ : Set S) (hΘ : Θ ∈ cuffs S) {x : S}
        (hx : cap.emb x ∈ closure (cap.cuffDisc Θ)) : x ∈ Θ := by
      have he := cuffClosure_inter_range hS cap hΘ
      exact cap.isEmbedding.injective.mem_set_image.mp (he ▸
        (show cap.emb x ∈ closure (cap.cuffDisc Θ) ∩ range cap.emb from ⟨hx, mem_range_self x⟩))
    have hfront {R : Set S} {x : S} (hx : cap.emb x ∈ closure (cap.emb '' R)) : x ∈ closure R := by
      rw [(cap.isClosedEmbedding hS).closure_image_eq] at hx
      exact cap.isEmbedding.injective.mem_set_image.mp hx
    have hnoCap (hsne : ∀ Θ ∈ cuffs S, cap.cuffDisc Θ ≠ s) (Θ₁ : Set S)
        (hΘ₁ : Θ₁ ∈ cuffs S) : ¬ cap.cuffDisc Θ₁ ⊆ t := by
      have hnone : {f ∈ (I : Set (Set Z)) | q f = k} = ∅ := by
        exact eq_empty_iff_forall_notMem.mpr fun f hf => hsne _ (hΘ f hf.1) (hlabel hf.1 hf.2)
      have he : t = k := by rw [hregion, hnone]; simp
      intro ht'
      exact hsne _ hΘ₁ (hanchor _ (hB _ hΘ₁) (he ▸ ht') (hcap_ne _ hΘ₁))
    rcases hclass s hs with ⟨c, hc, heqs⟩ | ⟨R, hR', heqs⟩ | ⟨Θ₀, hΘ₀, heqs⟩
    · refine .cell c hc (hint c hc heqs)
        (hnoCap (fun Θ hΘ h => hcap_ne Θ hΘ c hc (h.trans heqs))) (fun x hx hxt => ?_)
      rcases hattach (hDV.symm ▸ mem_image_of_mem _ hx) hxt with h | ⟨f, hf, hqf, _⟩
      · have hxe : cap.emb x ∈ closure (cap.emb '' discInt (closure c)) := heqs ▸ h
        have hc' := hfront hxe
        rw [GM19.closure_discInt (Γ.isClosedDisc_closure_cell hc)] at hc'
        exact Γ.closure_cell_inter_N hc ▸ ⟨hc', hx⟩
      · exact (hcap_ne _ (hΘ f hf) c hc ((hlabel hf hqf).trans heqs)).elim
    · refine .region R hR'
        (hnoCap (fun Θ hΘ h => hcap_reg_ne Θ hΘ R hR' (h.trans heqs).symm)) (fun x hx hxt => ?_)
      rcases hattach (hDV.symm ▸ mem_image_of_mem _ hx) hxt with h | ⟨f, hf, hqf, _⟩
      · exact hfront (heqs ▸ h)
      · exact (hcap_reg_ne _ (hΘ f hf) R hR' ((hlabel hf hqf).trans heqs).symm).elim
    · refine .cuff Θ₀ hΘ₀ (heqs ▸ hsk.trans hkt) (fun x hx hxt => ?_)
      rcases hattach (hDV.symm ▸ mem_image_of_mem _ hx) hxt with h | ⟨f, hf, hqf, hxf⟩
      · exact ⟨x, ⟨hx, hcapRange Θ₀ hΘ₀ (heqs ▸ h)⟩, Or.inl rfl⟩
      · have hθeq : Θ f = Θ₀ := by
          by_contra hn
          have hd := cap.cuffDisc_disjoint _ (hΘ f hf) _ hΘ₀ hn
          obtain ⟨z, hz⟩ := region_nonempty (hB _ (hΘ f hf))
          exact disjoint_left.mp hd (subset_closure hz)
            (subset_closure (((hlabel hf hqf).trans heqs) ▸ hz))
        exact ⟨a f, ⟨(hL f hf).1.left_mem_N, hθeq ▸ haΘ f hf⟩,
          Or.inr ⟨r f, hr f hf, hfront hxf, hLr f hf (hL f hf).1.2.1.left_mem⟩⟩

/-- Construct both the capped skeleton and the finer cellular drawing
that retains the border gaps. Cofacial nodes of the finer drawing are
accessible from an original region, a cell or a cuff. -/
theorem exists_cellular_cappedSkeleton_with_borderGaps (hS : IsSurface S) [ConnectedSpace S]
    (Γ : GM17.Painting S)
    (hcell : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r ∧ IsOArc (closure r \ r))
    (hunique : ∀ {r c d L M a b u v}, r ∈ Γ.regions →
      (c ∩ bd S).Nonempty → (d ∩ bd S).Nonempty →
      Γ.IsSide c L a b → Γ.IsSide d M u v →
      L ⊆ closure r → M ⊆ closure r → c = d) :
    ∃ J : Drawing Z, J.V = cap.emb '' Γ.N ∧ (PaintingOrDrawing.drawing J).IsTwoCell ∧
      (∀ f ∈ J.E, ∃ c L a b, Γ.IsGap c L a b ∧ ¬ (c ∩ bd S).Nonempty ∧
        f = cap.emb '' (L \ Γ.N)) ∧
      (∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → ∀ a ∈ tilde c, ∀ b ∈ tilde c, a ≠ b →
        ∃! L, Γ.IsGap c L a b ∧ cap.emb '' (L \ Γ.N) ∈ J.E) ∧
      (∀ Θ Θ', Θ ∈ cuffs S → Θ' ∈ cuffs S → Θ ≠ Θ' →
        ∀ r ∈ J.R, ¬ (cap.cuffDisc Θ ⊆ r ∧ cap.cuffDisc Θ' ⊆ r)) ∧
      (∀ r ∈ J.R, CappedFaceAccess Γ cap r) ∧
      (∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → 3 ≤ (tilde c).ncard →
        cap.emb '' discInt (closure c) ∈ J.R) ∧
      ∃ Q : Drawing Z, Q.V = J.V ∧ Q.IsTwoCell ∧ Q.E = J.E ∪ borderGapEdges Γ cap ∧
        ∀ r ∈ Q.R, CappedFaceAccess Γ cap r := by
  classical
  let : T2Space S := hS.2.1
  let : T2Space Z := cap.isSurface.2.1
  let I := {c ∈ Γ.C | (tilde c).ncard = 2}
  have hchoose (c : I) : ∃ L a b, Γ.IsGap c.val L a b ∧
      ((c.val ∩ bd S).Nonempty → L = closure c.val ∩ bd S) := by
    by_cases hb : (c.val ∩ bd S).Nonempty
    · obtain ⟨a, b, h⟩ := GM17.border_gap hS c.2.1 hb
      exact ⟨_, a, b, h, fun _ => rfl⟩
    · obtain ⟨a, b, hab, ht⟩ := Set.ncard_eq_two.mp c.2.2
      obtain ⟨L, M, hL, hM, hu, hi⟩ := (Γ.isClosedDisc_closure_cell c.2.1).isOArc_discBd.lines
        (Γ.tilde_subset_discBd c.2.1 (ht.symm ▸ mem_insert _ _))
        (Γ.tilde_subset_discBd c.2.1 (ht.symm ▸ mem_insert_of_mem _ rfl)) hab
      have hsub : L ⊆ discBd (closure c.val) := hu ▸ subset_union_left
      have hN : L ∩ Γ.N = {a, b} := by
        refine subset_antisymm ?_ (pair_subset ⟨hL.left_mem, Γ.tilde_subset_N c.2.1 (ht.symm ▸ mem_insert _ _)⟩
          ⟨hL.right_mem, Γ.tilde_subset_N c.2.1 (ht.symm ▸ mem_insert_of_mem _ rfl)⟩)
        exact (inter_subset_inter_left Γ.N (hsub.trans (Surface.discBd_subset _))).trans
          (Γ.closure_cell_inter_N c.2.1 ▸ ht.subset)
      exact ⟨L, a, b, ⟨c.2.1, hL, hsub, hN⟩, fun h => (hb h).elim⟩
  choose L u v hL hborder using hchoose
  let F := range L
  have hF : F ⊆ portrayalGaps Γ := by
    rintro M ⟨c, rfl⟩
    exact ⟨c.val, u c, v c, hL c⟩
  have hbelongs {c L' : Set S} {a b : S} (hg : Γ.IsGap c L' a b) (hf : L' ∈ F) :
      ∃ i : I, i.val = c ∧ L i = L' := by
    obtain ⟨i, rfl⟩ := hf
    obtain ⟨x, hx, _, _, hxN⟩ := GM17.Painting.exists_inner (hL i).2.1 Γ.finite_N
    exact ⟨i, ((hL i).unique hg hx hx hxN).1, rfl⟩
  have hone : ∀ P ∈ F, ∀ Q ∈ F, ∀ c a b u v,
      Γ.IsGap c P a b → Γ.IsGap c Q u v → P = Q := by
    intro P hP Q hQ c a b x y hPg hQg
    obtain ⟨i, hi, hPi⟩ := hbelongs hPg hP
    obtain ⟨j, hj, hQj⟩ := hbelongs hQg hQ
    exact hPi.symm.trans (congrArg L (Subtype.ext (hi.trans hj.symm)) |>.trans hQj)
  have hseam (c : Set S) (hc : c ∈ Γ.C) (hb : (c ∩ bd S).Nonempty) :
      closure c ∩ bd S ∈ F :=
    ⟨⟨c, hc, (Γ.border_cell c hc hb).1⟩, hborder _ hb⟩
  have hkeep : Disjoint (outerGaps Γ) F := by
    apply disjoint_left.mpr
    rintro P ⟨c, a, b, hP, hc⟩ hPF
    obtain ⟨i, hi, hPi⟩ := hbelongs hP.1 hPF
    have he : P = closure c ∩ bd S := hPi.symm.trans ((hborder i (hi.symm ▸ hc)).trans
      (congrArg (fun x => closure x ∩ bd S) hi))
    obtain ⟨x, hx⟩ := line_inner_nonempty hP.1.2.1
    exact disjoint_left.mp hP.2 hx (he ▸ hx.1 : x ∈ closure c ∩ bd S).2
  obtain ⟨D, hDV, _, hDE, hD, ⟨hC, hR, hB⟩, hclass⟩ :=
    exists_cappedBoundaryDrawing hS cap Γ hcell hreg
  have hsize (P : Set S) (hP : P ∈ F) (c : Set S) (a b : S) (hPg : Γ.IsGap c P a b) :
      (tilde c).ncard = 2 := by
    obtain ⟨i, hi, _⟩ := hbelongs hPg hP
    exact hi ▸ i.2.2
  obtain ⟨K, hKD, hK, hKV, hKE, hsep, hKregions⟩ := cut_capped_cell_gaps cap hS hD hDV hDE
    hC hR hB (fun r hr => (hreg r hr).1) F hF hsize hone
  obtain ⟨J, hJ, hJV, hJE, hcaps, haccess⟩ :=
    cut_capped_outer_gaps cap hS hD hK hKD hDV hDE hC hR hB hclass
      (fun r hr => (hreg r hr).1) hunique F hF hseam hkeep hKE hsep (by
        intro r hr
        obtain ⟨s, hs, hsr, hnodes, hkeep, hanchor⟩ := hKregions r hr
        refine ⟨s, hs, hsr, hnodes, ?_, hanchor⟩
        intro c hc heq hcb
        obtain ⟨a, b, hg⟩ := GM17.border_gap hS hc hcb
        exact hkeep c _ a b hg heq (hseam c hc hcb))
  have hgapJ {P : Set S} (hP : P ∈ portrayalGaps Γ) :
      capGap (Γ := Γ) cap P ∈ J.E ↔ P ∉ F ∧ P ∉ outerGaps Γ := by
    rw [hJE, hKE, hDE]
    have hmem (A : Set (Set S)) (hA : A ⊆ portrayalGaps Γ) :
        capGap (Γ := Γ) cap P ∈ capGap (Γ := Γ) cap '' A ↔ P ∈ A := by
      constructor
      · rintro ⟨Q, hQ, he⟩
        exact capGap_inj cap hS (hA hQ) hP he ▸ hQ
      · exact mem_image_of_mem _
    have hfull : capGap (Γ := Γ) cap P ∈ (fun L => cap.emb '' (L \ Γ.N)) '' portrayalGaps Γ :=
      mem_image_of_mem _ hP
    simp only [mem_sdiff, hmem F hF, hmem _ outerGaps_subset, hfull, true_and]
  have hside_not_outer {c P : Set S} {a b : S} (hg : Γ.IsGap c P a b)
      (hc : ¬ (c ∩ bd S).Nonempty) : P ∉ outerGaps Γ := by
    rintro ⟨d, x, y, hd, hbd⟩
    obtain ⟨z, hz, _, _, hzN⟩ := GM17.Painting.exists_inner hg.2.1 Γ.finite_N
    exact hc ((hg.unique hd.1 hz hz hzN).1.symm ▸ hbd)
  have hJV' := hJV.trans (hKV.trans hDV)
  have hFine : ∃ Q : Drawing Z, Q.V = J.V ∧ Q.IsTwoCell ∧ Q.E = J.E ∪ borderGapEdges Γ cap ∧
      ∀ r ∈ Q.R, CappedFaceAccess Γ cap r := by
    let F' := {L ∈ F | ∃ c a b, Γ.IsGap c L a b ∧ ¬ (c ∩ bd S).Nonempty}
    have hF' : F' ⊆ portrayalGaps Γ := (sep_subset F _).trans hF
    obtain ⟨Q, _, hQc, hQV, hQE, _, hQreg⟩ := cut_capped_cell_gaps cap hS hD hDV hDE
      hC hR hB (fun r hr => (hreg r hr).1) F' hF' (fun P hP => hsize P hP.1)
      (fun P hP R hR => hone P hP.1 R hR.1)
    refine ⟨Q, hQV.trans (hJV.trans hKV).symm, hQc, ?_, ?_⟩
    · rw [hQE, hJE, hKE]
      refine subset_antisymm ?_ ?_
      · intro e he
        by_cases hkeep : e ∈ (D.E \ capGap (Γ := Γ) cap '' F) \ capGap (Γ := Γ) cap '' outerGaps Γ
        · exact Or.inl hkeep
        · have hcases : e ∈ capGap (Γ := Γ) cap '' F ∨ e ∈ capGap (Γ := Γ) cap '' outerGaps Γ := by
            by_contra h
            push Not at h
            exact hkeep ⟨⟨he.1, h.1⟩, h.2⟩
          rcases hcases with ⟨P, hP, rfl⟩ | ⟨P, ⟨c, a, b, hg, hcb⟩, rfl⟩
          · obtain ⟨c, a, b, hg⟩ := hF hP
            refine Or.inr ⟨c, P, a, b, hg, ?_, rfl⟩
            by_contra hcb
            exact he.2 ⟨P, ⟨hP, c, a, b, hg, hcb⟩, rfl⟩
          · exact Or.inr ⟨c, P, a, b, hg.1, hcb, rfl⟩
      · rintro e (he | ⟨c, P, a, b, hg, hcb, rfl⟩)
        · exact ⟨he.1.1, fun ⟨P, hP, hPe⟩ => he.1.2 ⟨P, hP.1, hPe⟩⟩
        · refine ⟨hDE.symm ▸ ⟨P, ⟨c, a, b, hg⟩, rfl⟩, ?_⟩
          rintro ⟨R, ⟨_, d, u, v, hd, hdb⟩, hRP⟩
          have heq := capGap_inj cap hS ⟨d, u, v, hd⟩ ⟨c, a, b, hg⟩ hRP
          obtain ⟨x, hx, _, _, hxN⟩ := GM17.Painting.exists_inner hg.2.1 Γ.finite_N
          exact hdb ((hg.unique hd hx (heq.symm ▸ hx) hxN).1 ▸ hcb)
    · intro r hr
      obtain ⟨s, hs, hsr, hclose, _, hanchor⟩ := hQreg r hr
      exact cappedFaceAccess_before_cuff_deletions cap hS hDV hB hclass
        (fun r hr => (hreg r hr).1) hs hsr hclose hanchor
  refine ⟨J, hJV', hJ, ?_, ?_, hcaps, haccess, ?_, hFine⟩
  · intro f hf
    have hf' : f ∈ D.E := by rw [hJE, hKE] at hf; exact hf.1.1
    obtain ⟨P, hP, rfl⟩ : f ∈ capGap (Γ := Γ) cap '' portrayalGaps Γ := hDE ▸ hf'
    obtain ⟨c, a, b, hg⟩ := hP
    refine ⟨c, P, a, b, hg, ?_, rfl⟩
    intro hb
    have hn := (hgapJ ⟨c, a, b, hg⟩).mp hf
    rcases GM17.gap_or_border hS hg with h | rfl
    · exact hn.2 ⟨c, a, b, h, hb⟩
    · exact hn.1 (hseam c hg.1 hb)
  · intro c hc hb a ha b hbn hab
    have hO := (Γ.isClosedDisc_closure_cell hc).isOArc_discBd
    obtain ⟨P, Q, hP, hQ, hu, hi⟩ :=
      hO.lines (Γ.tilde_subset_discBd hc ha) (Γ.tilde_subset_discBd hc hbn) hab
    have hN : ({a, b} : Set S) ⊆ Γ.N := pair_subset (Γ.tilde_subset_N hc ha) (Γ.tilde_subset_N hc hbn)
    have hPc : P ⊆ discBd (closure c) := hu ▸ subset_union_left
    have hQc : Q ⊆ discBd (closure c) := hu ▸ subset_union_right
    have hcover {R : Set S} (hR : Γ.IsGap c R a b) : R = P ∨ R = Q := by
      have h(R' : Set S) (hR' : IsLineWithEnds R' a b) (hs : R \ {a, b} ⊆ R') : R = R' :=
        hR'.eq_of_subset (line_preconnected hR.2.1) (fun x hx => by
          by_cases h : x ∈ ({a, b} : Set S)
          · exact h.elim (fun he => he ▸ hR'.left_mem) (fun he => he ▸ hR'.right_mem)
          · exact hs ⟨hx, h⟩) hR.2.1.left_mem hR.2.1.right_mem
      have hs : R \ {a, b} ⊆ P ∪ Q := sdiff_subset.trans (hR.2.2.1.trans hu.symm.subset)
      by_cases h₁ : (R \ {a, b} ∩ P).Nonempty
      · have h₂ : ¬ (R \ {a, b} ∩ Q).Nonempty := by
          intro h₂
          obtain ⟨z, hz, hz'⟩ := isPreconnected_closed_iff.mp hR.2.1.isPreconnected_diff
            P Q hP.isCompact.isClosed hQ.isCompact.isClosed hs h₁ h₂
          exact hz.2 (hi ▸ hz')
        exact Or.inl (h P hP fun z hz => (hs hz).resolve_right fun hq => h₂ ⟨z, hz, hq⟩)
      · exact Or.inr (h Q hQ fun z hz => (hs hz).resolve_left fun hp => h₁ ⟨z, hz, hp⟩)
    have hpair (R : Set S) (hR : IsLineWithEnds R a b) :
        ({a, b} : Set S) ⊆ R ∩ Γ.N := subset_inter (pair_subset hR.left_mem hR.right_mem) hN
    have hG (R : Set S) (hR : IsLineWithEnds R a b) (hsub : R ⊆ discBd (closure c))
        (he : R ∩ Γ.N ⊆ {a, b}) : Γ.IsGap c R a b :=
      ⟨hc, hR, hsub, he.antisymm (hpair R hR)⟩
    have hdistinct : P ≠ Q := by
      intro he
      obtain ⟨z, hz⟩ := line_inner_nonempty hP
      exact hz.2 (hi ▸ ⟨hz.1, he ▸ hz.1⟩)
    by_cases h2 : (tilde c).ncard = 2
    · have ht : tilde c = {a, b} := (eq_of_subset_of_ncard_le (pair_subset ha hbn)
        (by rw [h2, ncard_pair hab]) (Γ.finite_tilde_cell hc)).symm
      have hsub (R : Set S) (hR : R ⊆ discBd (closure c)) :
          R ∩ Γ.N ⊆ {a, b} := (inter_subset_inter_left Γ.N (hR.trans (Surface.discBd_subset _))).trans
          (Γ.closure_cell_inter_N hc ▸ ht.subset)
      have hPg := hG P hP hPc (hsub P hPc)
      have hQg := hG Q hQ hQc (hsub Q hQc)
      let i : I := ⟨c, hc, h2⟩
      have he : ({u i, v i} : Set S) = {a, b} := by
        refine subset_antisymm ?_ ?_
        · rw [← (hL i).2.2.2]
          exact hsub _ (hL i).2.2.1
        · apply eq_of_subset_of_ncard_le
            (by rw [← (hL i).2.2.2]; exact hsub _ (hL i).2.2.1)
            (by rw [ncard_pair hab, ncard_pair (hL i).2.1.ne']) ((finite_singleton b).insert a) |>.symm.subset
      have hLi : Γ.IsGap c (L i) a b := by
        rcases pair_eq_pair_iff.mp he with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact hu ▸ hv ▸ hL i
        · exact hv ▸ hu ▸ (hL i).symm
      have hh (R : Set S) (hR : Γ.IsGap c R a b) (hneq : R ≠ L i) :
          capGap (Γ := Γ) cap R ∈ J.E := (hgapJ ⟨c, a, b, hR⟩).mpr
        ⟨fun h => by
            obtain ⟨j, hj, he⟩ := hbelongs hR h
            exact hneq (he.symm.trans (congrArg L (Subtype.ext hj))),
          hside_not_outer hR hb⟩
      rcases hcover hLi with hp | hq
      · refine ⟨Q, ⟨hQg, hh Q hQg (hp.symm ▸ hdistinct.symm)⟩, ?_⟩
        intro R hR
        rcases hcover hR.1 with rfl | he
        · exact (((hgapJ ⟨c, a, b, hPg⟩).mp hR.2).1 ⟨i, hp⟩).elim
        · exact he
      · refine ⟨P, ⟨hPg, hh P hPg (hq.symm ▸ hdistinct)⟩, ?_⟩
        intro R hR
        rcases hcover hR.1 with he | rfl
        · exact he
        · exact (((hgapJ ⟨c, a, b, hQg⟩).mp hR.2).1 ⟨i, hq⟩).elim
    · have hn : ∃ x ∈ tilde c, x ∉ ({a, b} : Set S) := by
        by_contra! hh
        have he := Subset.antisymm hh (pair_subset ha hbn)
        exact h2 (by rw [he, ncard_pair hab])
      obtain ⟨x, hx, hxne⟩ := hn
      have hxN := Γ.tilde_subset_N hc hx
      have hxpq : x ∈ P ∪ Q := hu.symm ▸ Γ.tilde_subset_discBd hc hx
      have hF' (R : Set S) (hR : Γ.IsGap c R a b) : R ∉ F := fun h => by
        obtain ⟨i, hi, _⟩ := hbelongs hR h
        exact h2 (hi ▸ i.2.2)
      have hcert (R : Set S) (hR : Γ.IsGap c R a b) :
          capGap (Γ := Γ) cap R ∈ J.E :=
        (hgapJ ⟨c, a, b, hR⟩).mpr ⟨hF' R hR, hside_not_outer hR hb⟩
      let : Finite ↥(tilde c \ {a, b}) := ((Γ.finite_tilde_cell hc).subset sdiff_subset).to_subtype
      have hsingle : (tilde c \ {a, b}).Subsingleton := by
        rw [← Set.ncard_le_one_iff_subsingleton]
        have he := ncard_sdiff_add_ncard_of_subset (pair_subset ha hbn) (Γ.finite_tilde_cell hc)
        rw [ncard_pair hab] at he
        have hmax := Γ.ncard_tilde_cell_le hc
        omega
      rcases hxpq with hxP | hxQ
      · have hQg := hG Q hQ hQc (fun z hz => by
          by_contra hzne
          have hztilde : z ∈ tilde c :=
            Γ.closure_cell_inter_N hc ▸ ⟨Surface.discBd_subset _ (hQc hz.1), hz.2⟩
          have hzex := hsingle ⟨hztilde, hzne⟩ ⟨hx, hxne⟩
          exact hxne (hi ▸ ⟨hxP, hzex ▸ hz.1⟩))
        refine ⟨Q, ⟨hQg, hcert Q hQg⟩, ?_⟩
        intro R hR
        rcases hcover hR.1 with rfl | h
        · exact (hxne (hR.1.2.2.2 ▸ ⟨hxP, hxN⟩)).elim
        · exact h
      · have hPg := hG P hP hPc (fun z hz => by
          by_contra hzne
          have hztilde : z ∈ tilde c :=
            Γ.closure_cell_inter_N hc ▸ ⟨Surface.discBd_subset _ (hPc hz.1), hz.2⟩
          have hzex := hsingle ⟨hztilde, hzne⟩ ⟨hx, hxne⟩
          exact hxne (hi ▸ ⟨hzex ▸ hz.1, hxQ⟩))
        refine ⟨P, ⟨hPg, hcert P hPg⟩, ?_⟩
        intro R hR
        rcases hcover hR.1 with h | rfl
        · exact h
        · exact (hxne (hR.1.2.2.2 ▸ ⟨hxQ, hxN⟩)).elim
  · intro c hc hb hthree
    have hJD : J.IsSubdrawing D := ⟨(hJV'.trans hDV.symm).subset, by
      rw [hJE, hKE]
      exact sdiff_subset.trans sdiff_subset⟩
    let A := cap.emb '' closure c
    have hA := image_emb_disc cap.isEmbedding (Γ.isClosedDisc_closure_cell hc)
    have hbA := discBd_image cap.isEmbedding (closure c)
    have hiA : discInt A = cap.emb '' discInt (closure c) := by
      rw [discInt, hbA, ← image_sdiff cap.isEmbedding.injective]
      rfl
    have hboundary : discBd A ⊆ J.U := by
      rw [hbA]
      rintro _ ⟨x, hx, rfl⟩
      by_cases hxN : x ∈ Γ.N
      · exact J.V_subset_U (hJV'.symm ▸ mem_image_of_mem _ hxN)
      obtain ⟨P, ⟨d, u, v, hP⟩, hxP⟩ := mem_sUnion.mp (gaps_cover_cellBoundary Γ hc (hcell c hc) hx)
      have hxc : x ∈ c := Γ.closure_cell_diff_N hc ▸ ⟨Surface.discBd_subset _ hx, hxN⟩
      have hxd : x ∈ d := Γ.closure_cell_diff_N hP.1 ▸ ⟨hP.subset_closure hxP, hxN⟩
      have he := Γ.cell_eq_of_mem hP.1 hc hxd hxc
      have hg : Γ.IsGap c P u v := he ▸ hP
      have hPe : capGap (Γ := Γ) cap P ∈ J.E := (hgapJ ⟨c, u, v, hg⟩).mpr
        ⟨fun h => by
          obtain ⟨k, hk, _⟩ := hbelongs hg h
          have ht : (tilde c).ncard = 2 := hk ▸ k.2.2
          omega,
          hside_not_outer hg hb⟩
      exact J.closure_subset_U hPe (subset_closure (mem_image_of_mem _ ⟨hxP, hxN⟩))
    have hdis : Disjoint (discInt A) J.U := disjoint_left.mpr fun x hx hU =>
      region_subset (hC c hc) (hiA ▸ hx) (hJD.U_subset hU)
    exact hiA ▸ discInterior_mem_regions cap.isClosedSurface hA hboundary hdis

/-- On the capped surface, discard the border-cell edges and one side of
each two-node internal cell. The resulting drawing is cellular, with a
different region for each cuff cap. -/
theorem exists_cellular_cappedSkeleton (hS : IsSurface S) [ConnectedSpace S]
    (Γ : GM17.Painting S)
    (hcell : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r ∧ IsOArc (closure r \ r))
    (hunique : ∀ {r c d L M a b u v}, r ∈ Γ.regions →
      (c ∩ bd S).Nonempty → (d ∩ bd S).Nonempty →
      Γ.IsSide c L a b → Γ.IsSide d M u v →
      L ⊆ closure r → M ⊆ closure r → c = d) :
    ∃ J : Drawing Z, J.V = cap.emb '' Γ.N ∧ (PaintingOrDrawing.drawing J).IsTwoCell ∧
      (∀ f ∈ J.E, ∃ c L a b, Γ.IsGap c L a b ∧ ¬ (c ∩ bd S).Nonempty ∧
        f = cap.emb '' (L \ Γ.N)) ∧
      (∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → ∀ a ∈ tilde c, ∀ b ∈ tilde c, a ≠ b →
        ∃! L, Γ.IsGap c L a b ∧ cap.emb '' (L \ Γ.N) ∈ J.E) ∧
      (∀ Θ Θ', Θ ∈ cuffs S → Θ' ∈ cuffs S → Θ ≠ Θ' →
        ∀ r ∈ J.R, ¬ (cap.cuffDisc Θ ⊆ r ∧ cap.cuffDisc Θ' ⊆ r)) ∧
      (∀ r ∈ J.R, CappedFaceAccess Γ cap r) ∧
      ∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → 3 ≤ (tilde c).ncard →
        cap.emb '' discInt (closure c) ∈ J.R := by
  obtain ⟨J, hV, hJ, hE, hgaps, hcuff, haccess, htri, _⟩ :=
    exists_cellular_cappedSkeleton_with_borderGaps cap hS Γ hcell hreg hunique
  exact ⟨J, hV, hJ, hE, hgaps, hcuff, haccess, htri⟩

end Paper2.ExtDT2014
