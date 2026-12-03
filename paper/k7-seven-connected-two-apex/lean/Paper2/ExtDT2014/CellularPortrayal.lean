module

public import Paper2.ExtDT2014.CappedSkeleton
public import Paper2.ExtDT2014.InternalCellLinks
public import Paper2.ExtDT2014.PortrayalArrangement
import GraphMinor.GM11.Regions
import GraphMinor.GM17.Section8Proved
import GraphMinor.GM19.CapModel
import GraphMinor.GM20.Draw8

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

variable {V E : Type} {G : Hypergraph V E}

/-- The closed capped surface can be chosen with Euler genus bounded in
terms of the excluded graph. -/
theorem cappedPortrayal_genus_bound (π : Portrayal G) {W F Z : Type} [TopologicalSpace Z]
    (cap : GM19.IsCappedSurface π.S Z) {H : Hypergraph W F}
    (hH : H.IsGraph) (hno : ¬ CanBeDrawn Z H) :
    ∃ a b : ℕ, Nonempty (Z ≃ₜ SurfaceModel a b 0) ∧
      2 * a + b < 3 * GM20.Draw.drawBound H.edgeSet.ncard := by
  obtain ⟨a, b, c, ⟨e⟩⟩ := classification π.S π.isSurface π.connected
  obtain ⟨g⟩ := GM19.capModel a b c Z (cap.ofHomeo e.symm)
  let : T2Space (SurfaceModel a b 0) := (presents_ew a b 0).1
  have hlt : ¬ (GM20.Draw.drawBound H.edgeSet.ncard ≤ a ∨ GM20.Draw.drawBound H.edgeSet.ncard ≤ b) := by
    intro h
    exact hno (GM20.Draw.CanBeDrawn.map g.symm (GM20.Draw.canBeDrawn_of_drawBound H hH le_rfl a b 0 h))
  exact ⟨a, b, ⟨g⟩, by omega⟩

/-- The skeleton of the linked internal cells of a true redundant portrayal
is a cellular drawn minor on the capped surface. The interior of each cuff
vortex lies in a region. The finer cellular drawing retains its border gaps. -/
theorem exists_cellular_drawnMinor_with_borderGaps
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    {Z : Type} [TopologicalSpace Z] (cap : GM19.IsCappedSurface π.S Z) :
    ∃ (D : Drawing Z) (hV : D.V = cap.emb '' π.Γ.N),
      (PaintingOrDrawing.drawing D).IsTwoCell ∧
      (∃ M : MinorModel D.toGraph.toSimpleGraph G.skeleton,
        ∀ (n : π.S) (hn : n ∈ π.Γ.N),
          π.nodeVertex n ∈ M.bag ⟨cap.emb n, show cap.emb n ∈ D.V from hV.symm ▸ mem_image_of_mem cap.emb hn⟩) ∧
      (∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ x ∈ tilde c, ∀ y ∈ tilde c, x ≠ y →
        ∃! L, π.Γ.IsGap c L x y ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E) ∧
      (∀ r ∈ D.R, CappedFaceAccess π.Γ cap r) ∧
      (∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → 3 ≤ (tilde c).ncard →
        cap.emb '' discInt (closure c) ∈ D.R) ∧
      (∃ f : cuffs π.S → D.R, Function.Injective f ∧
        ∀ Θ, discInt (portrayalPartDisc π cap (.inr Θ)) ⊆ (f Θ).val) ∧
      (∀ e ∈ D.E, ∃ c L u v, π.Γ.IsGap c L u v ∧ ¬ (c ∩ bd π.S).Nonempty ∧
        e = cap.emb '' (L \ π.Γ.N)) ∧
      (∀ R ∈ π.Γ.regions, IsOpenDisc R ∧ IsOArc (closure R \ R)) ∧
      (∀ c ∈ π.Γ.C, 2 ≤ (tilde c).ncard) ∧
      ∃ Q : Drawing Z, Q.V = D.V ∧ Q.IsTwoCell ∧ Q.E = D.E ∪ borderGapEdges π.Γ cap ∧
        ∀ R ∈ Q.R, CappedFaceAccess π.Γ cap R := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace π.S := π.connected
  let : T2Space Z := cap.isSurface.2.1
  have hred' := hred.mono (z₁ := 2 * p + 3) (by unfold portrayalRedundancy; omega)
  have hbudget := hred.1
  unfold portrayalRedundancy at hbudget
  have hord : 4 * p + 5 < θ := by omega
  have hsix : 6 ≤ π.Γ.N.ncard := by
    have h := (π.sub_two_mul_warp_le_ncard_domγ hT htrue.1 hw).2
    omega
  obtain ⟨hfrontier, hcell, hnode⟩ := GM17.theorem_8_2_proof hT π htrue hred' hw hord
  have hreg : ∀ r ∈ π.Γ.regions, IsOpenDisc r ∧ IsOArc (closure r \ r) := fun r hr => ⟨GM17.theorem_8_1_proof hT π htrue hred' hw hord hr, hfrontier r hr⟩
  have h83 := fun (F : Set π.S) => GM17.theorem_8_3_proof hT π htrue hred' hw hord (F := F)
  have h88 := fun (c d : Set π.S) (hc : c ∈ π.Γ.C) (hd : d ∈ π.Γ.C) hne hsub => (GM17.theorem_8_8_proof hT π htrue hred' hw hord hc hd hne hsub).2
  have hdom := GM17.theorem_8_4_proof hT π htrue hred' hw hord
  obtain ⟨D, hDV, hD, hedge, hall, hcaps, haccess, htri, hFine⟩ :=
    exists_cellular_cappedSkeleton_with_borderGaps cap π.isSurface π.Γ
    hcell hreg (fun hr hc hd hL hM hLr hMr =>
      region_borderCell_unique π.isSurface hreg hsix hcell h83 h88 hr hc hd hL hM hLr hMr)
  let f (n : π.Γ.N) : D.V := ⟨cap.emb n.val, hDV.symm ▸ mem_image_of_mem cap.emb n.2⟩
  have hfinj : Function.Injective f := fun a b h =>
    Subtype.ext (cap.isEmbedding.injective (congrArg Subtype.val h))
  have hfsurj : Function.Surjective f := by
    intro n
    obtain ⟨x, hx, he⟩ : n.val ∈ cap.emb '' π.Γ.N := hDV ▸ n.2
    exact ⟨⟨x, hx⟩, Subtype.ext he⟩
  let e := Equiv.ofBijective f ⟨hfinj, hfsurj⟩
  let ν : D.V ↪ π.S := e.symm.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  have hνval (n : D.V) : cap.emb (ν n) = n.val :=
    congrArg Subtype.val (e.apply_symm_apply n)
  have hν : range ν = π.Γ.N := by
    refine subset_antisymm ?_ ?_
    · rintro _ ⟨n, rfl⟩
      exact (e.symm n).2
    · intro x hx
      exact ⟨e ⟨x, hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x, hx⟩)⟩
  have hK : ∀ ⦃n m⦄, D.toGraph.toSimpleGraph.Adj n m →
      ∃ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty ∧ ν n ∈ tilde c ∧ ν m ∈ tilde c := by
    rintro n m ⟨_, edge, hlink⟩
    obtain ⟨c, L, x, y, hg, hi, rfl⟩ := hedge edge hlink.edge_mem
    have hnc (n : D.V) (hn : n.val ∈ closure (cap.emb '' (L \ π.Γ.N))) : ν n ∈ tilde c := by
      have he : cap.emb (ν n) ∈ closure (cap.emb '' (L \ π.Γ.N)) := hνval n ▸ hn
      rw [(cap.isClosedEmbedding π.isSurface).closure_image_eq] at he
      have hnL := cap.isEmbedding.injective.mem_set_image.mp he
      have hclosed := hg.2.1.isCompact.isClosed
      exact π.Γ.closure_cell_inter_N hg.1 ▸ ⟨hg.subset_closure
        (closure_minimal sdiff_subset hclosed hnL), (e.symm n).2⟩
    exact ⟨c, hg.1, hi, hnc n (hlink.2.2.2.symm ▸ mem_insert _ _ : n.val ∈ _ ∩ D.V).1,
      hnc m (hlink.2.2.2.symm ▸ mem_insert_of_mem _ rfl : m.val ∈ _ ∩ D.V).1⟩
  obtain ⟨M, hM⟩ := exists_rooted_minor_of_linked_portrayal π hdom hnode
    (fun _ hc hi => linkedModels_of_redundant_portrayal hT π htrue hw hred hc hi) _ ν hν hK
  have hminorRoot (n : π.S) (hn : n ∈ π.Γ.N) :
      π.nodeVertex n ∈ M.bag ⟨cap.emb n, show cap.emb n ∈ D.V from hDV.symm ▸ mem_image_of_mem cap.emb hn⟩ := by
    have he : ν (f ⟨n, hn⟩) = n := congrArg Subtype.val (e.symm_apply_apply ⟨n, hn⟩)
    change π.nodeVertex n ∈ M.bag (f ⟨n, hn⟩)
    have hr := hM (f ⟨n, hn⟩)
    rwa [he] at hr
  refine ⟨D, hDV, hD, ⟨M, hminorRoot⟩, hall, haccess, htri, ?_, hedge, hreg, hcell, hFine⟩
  have hregion (Θ : cuffs π.S) :
      ∃ q ∈ D.R, discInt (portrayalPartDisc π cap (.inr Θ)) ⊆ q := by
    let P := portrayalPartDisc π cap (.inr Θ)
    obtain ⟨hP, hmeet, hbd⟩ := portrayalPartDisc_isClosedDisc π cap (.inr Θ)
    have hnodes : Disjoint (discInt P) D.V := by
      refine disjoint_left.mpr fun x hx hV => hx.2 (hbd ?_)
      exact hmeet ▸ ⟨hx.1, hDV ▸ hV⟩
    have hdis : Disjoint (discInt P) D.U := by
      refine disjoint_left.mpr fun x hx hxD => ?_
      by_cases hV : x ∈ D.V
      · exact disjoint_left.mp hnodes hx hV
      obtain ⟨edge, he, hxe⟩ := D.exists_edge_of_mem hxD hV
      obtain ⟨c, L, u, v, hg, hi, rfl⟩ := hedge edge he
      let j : PortrayalPart π := .inl ⟨c, hg.1, hi⟩
      have hj : x ∈ portrayalPartDisc π cap j := Or.inr (mem_iUnion₂.mpr
        ⟨c, by simp [portrayalPartCells, j], image_mono (sdiff_subset.trans hg.subset_closure) hxe⟩)
      have hmem := portrayalPartDisc_inter π cap (i := .inr Θ) (j := j)
        (by simp [j]) ▸ (show x ∈ P ∩ portrayalPartDisc π cap j from ⟨hx.1, hj⟩)
      exact hx.2 (hbd (image_mono inter_subset_left hmem))
    have hO := GM11.isOpenDisc_interior cap.isClosedSurface hP
    obtain ⟨x, hx⟩ := hO.isPathConnected.nonempty
    obtain ⟨q, hq, hxq⟩ := GM11.exists_region_of_notMem (disjoint_left.mp hdis hx)
    exact ⟨q, hq, GM11.subset_region hq hO.isPathConnected.isConnected.isPreconnected hdis hx hxq⟩
  choose Q hQ hsub using hregion
  have hcapInt (Θ : cuffs π.S) : cap.cuffDisc Θ.val ⊆ discInt (portrayalPartDisc π cap (.inr Θ)) := by
    have hP := (portrayalPartDisc_isClosedDisc π cap (.inr Θ)).1
    have hO := GM11.isOpenDisc_interior cap.isClosedSurface (cap.cuffDisc_closedDisc Θ.val Θ.2)
    change IsOpenDisc (discInt (closure (cap.cuffDisc Θ.val))) at hO
    rw [← cap.cuffDisc_eq_discInt π.isSurface Θ.2] at hO
    refine fun x hx => ⟨Or.inl (subset_closure hx), ?_⟩
    intro hbd
    have hInt : x ∈ interior (portrayalPartDisc π cap (.inr Θ)) :=
      (interior_maximal (fun y hy => Or.inl (subset_closure hy)) hO.1) hx
    exact ((IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hP).symm ▸ hbd).2 hInt
  refine ⟨fun Θ => ⟨Q Θ, hQ Θ⟩, ?_, hsub⟩
  intro Θ Ψ he
  by_contra hne
  have hneq : Θ.val ≠ Ψ.val := fun h => hne (Subtype.ext h)
  have heq : Q Θ = Q Ψ := congrArg Subtype.val he
  exact hcaps Θ.val Ψ.val Θ.2 Ψ.2 hneq (Q Θ) (hQ Θ)
    ⟨(hcapInt Θ).trans (hsub Θ), (hcapInt Ψ).trans (heq.symm ▸ hsub Ψ)⟩

/-- The skeleton of the linked internal cells of a true redundant portrayal
is a cellular drawn minor on the capped surface. The interior of each cuff
vortex lies in a region, and different cuffs have different regions. -/
theorem exists_cellular_drawnMinor_of_redundant_portrayal
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    {Z : Type} [TopologicalSpace Z] (cap : GM19.IsCappedSurface π.S Z) :
    ∃ (D : Drawing Z) (hV : D.V = cap.emb '' π.Γ.N),
      (PaintingOrDrawing.drawing D).IsTwoCell ∧
      (∃ M : MinorModel D.toGraph.toSimpleGraph G.skeleton,
        ∀ (n : π.S) (hn : n ∈ π.Γ.N),
          π.nodeVertex n ∈ M.bag ⟨cap.emb n, show cap.emb n ∈ D.V from hV.symm ▸ mem_image_of_mem cap.emb hn⟩) ∧
      (∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ x ∈ tilde c, ∀ y ∈ tilde c, x ≠ y →
        ∃! L, π.Γ.IsGap c L x y ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E) ∧
      (∀ r ∈ D.R, CappedFaceAccess π.Γ cap r) ∧
      (∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → 3 ≤ (tilde c).ncard →
        cap.emb '' discInt (closure c) ∈ D.R) ∧
      ∃ f : cuffs π.S → D.R, Function.Injective f ∧
        ∀ Θ, discInt (portrayalPartDisc π cap (.inr Θ)) ⊆ (f Θ).val := by
  obtain ⟨D, hDV, hD, hM, hall, haccess, htri, hf, _, _, _, _⟩ :=
    exists_cellular_drawnMinor_with_borderGaps hT π htrue hw hred cap
  exact ⟨D, hDV, hD, hM, hall, haccess, htri, hf⟩

end Paper2.ExtDT2014
