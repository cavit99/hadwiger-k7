module

public import Paper2.ExtDT2014.CuffedDiscs
public import Paper2.ExtDT2014.PortrayalDiscs
public import GraphMinor.GM11.Defs
public import GraphMinor.GM17.Sides
import GraphMinor.GM11.PaintingCells
import GraphMinor.GM11.Regions
import GraphMinor.GM16.FiniteLineDrawing
import GraphMinor.GM17.IndentRegion
import GraphMinor.GM17.RegionTools
import GraphMinor.GM17.Section8Proved
import GraphMinor.Surface.EdgeLens

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.Surface GraphMinor.GM17

variable {S Z : Type} [TopologicalSpace S] [TopologicalSpace Z]

/-- The closed sides between consecutive nodes of portrayal cells, including
the sides on cuffs. -/
def portrayalGaps (Γ : GM17.Painting S) : Set (Set S) :=
  {L | ∃ c a b, Γ.IsGap c L a b}

private theorem gaps_cover_cellBoundary [T2Space S] (Γ : GM17.Painting S)
    {c : Set S} (hc : c ∈ Γ.C) (hcard : 2 ≤ (tilde c).ncard) :
    discBd (closure c) ⊆ ⋃₀ portrayalGaps Γ := by
  obtain ⟨a, ha, b, hb, hne⟩ :=
    (one_lt_ncard (Γ.finite_tilde_cell hc)).mp (show 1 < (tilde c).ncard by omega)
  obtain ⟨F, _, hs, hcov⟩ := exists_gaps_oarc
    (Γ.isClosedDisc_closure_cell hc).isOArc_discBd (Γ.finite_tilde_cell hc)
    (Γ.tilde_subset_discBd hc) ha hb hne
  rw [← hcov]
  refine sUnion_mono ?_
  intro L hL
  obtain ⟨x, _, y, _, hxy, hbd, hends⟩ := hs L hL
  refine ⟨c, x, y, hc, hxy, hbd, ?_⟩
  rw [← hends, ← Γ.closure_cell_inter_N hc, ← inter_assoc,
    inter_eq_left.mpr (hbd.trans (discBd_subset _))]

private theorem discInterior_mem_regions [T2Space Z] (hZ : IsClosedSurface Z)
    {D : Drawing Z} {C : Set Z} (hC : IsClosedDisc C) (hb : discBd C ⊆ D.U)
    (hi : Disjoint (discInt C) D.U) : discInt C ∈ D.R := by
  have hO := GM11.isOpenDisc_interior hZ hC
  obtain ⟨x, hx⟩ := hO.isPathConnected.nonempty
  obtain ⟨r, hr, hxr⟩ := GM11.exists_region_of_notMem (disjoint_left.mp hi hx)
  have hsub := GM11.subset_region hr hO.isPathConnected.isConnected.isPreconnected hi hx hxr
  have hsup : r ⊆ discInt C := by
    refine (GM11.region_isPreconnected hr).subset_left_of_subset_union hO.1
      hC.isClosed.isOpen_compl ?_ ?_ ⟨x, hxr, hx⟩
    · exact disjoint_left.mpr fun y hy hn => hn hy.1
    · intro y hy
      by_cases h : y ∈ C
      · exact Or.inl ⟨h, fun hbd => GM11.region_subset hr hy (hb hbd)⟩
      · exact Or.inr h
  change C \ discBd C ∈ D.R
  rwa [hsub.antisymm hsup]

/-- Keeping every cell side gives a cellular drawing in the capped surface.
Its regions are exactly the interiors of the caps, the portrayal cells and
the original portrayal regions. -/
theorem exists_cappedBoundaryDrawing (hS : IsSurface S) [ConnectedSpace S]
    (cap : GM19.IsCappedSurface S Z) (Γ : GM17.Painting S)
    (hcell : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (hreg : ∀ r ∈ Γ.regions, IsOpenDisc r ∧ IsOArc (closure r \ r)) :
    ∃ D : Drawing Z, D.V = cap.emb '' Γ.N ∧
      D.U = cap.emb '' (Γ.N ∪ ⋃ c ∈ Γ.C, discBd (closure c)) ∧
      D.E = (fun L => cap.emb '' (L \ Γ.N)) '' portrayalGaps Γ ∧
      (GM11.PaintingOrDrawing.drawing D).IsTwoCell ∧
      ((∀ c ∈ Γ.C, cap.emb '' discInt (closure c) ∈ D.R) ∧
        (∀ r ∈ Γ.regions, cap.emb '' r ∈ D.R) ∧
        (∀ Θ ∈ cuffs S, cap.cuffDisc Θ ∈ D.R)) ∧
      ∀ r ∈ D.R, (∃ c ∈ Γ.C, r = cap.emb '' discInt (closure c)) ∨
        (∃ R ∈ Γ.regions, r = cap.emb '' R) ∨ ∃ Θ ∈ cuffs S, r = cap.cuffDisc Θ := by
  classical
  let : T2Space S := hS.2.1
  let : CompactSpace S := hS.1
  let : T2Space Z := cap.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  let ⟨a, b, hc⟩ := (show ∃ a b : portrayalGaps Γ → S,
      ∀ L : portrayalGaps Γ, ∃ c, Γ.IsGap c L.val (a L) (b L) by
    have h (L : portrayalGaps Γ) : ∃ a b c, Γ.IsGap c L.val a b := by
      obtain ⟨c, a, b, h⟩ := L.2
      exact ⟨a, b, c, h⟩
    choose a b c hg using h
    exact ⟨a, b, fun L => ⟨c L, hg L⟩⟩)
  let I := portrayalGaps Γ
  let : Finite I := (GM17.Painting.finite_gaps (Γ := Γ)).to_subtype
  let L (i : I) := cap.emb '' i.val
  obtain ⟨D, hU, hV, hE⟩ := GM16.exists_drawing_of_finite_lines
    (Set.finite_univ : (univ : Set I).Finite) (Γ.finite_N.image cap.emb)
    (fun i => cap.emb (a i)) (fun i => cap.emb (b i)) L
    (fun i _ => (hc i).choose_spec.2.1.map_of_embedding cap.isEmbedding)
    (fun i _ => cap.isEmbedding.injective.ne (ne_of_isLineWithEnds (hc i).choose_spec.2.1))
    (fun i _ => by
      rw [show L i = cap.emb '' i.val from rfl, ← image_inter cap.isEmbedding.injective,
        (hc i).choose_spec.2.2.2, image_pair])
    (fun i _ j _ hij => by
      rintro x ⟨⟨y, hy, rfl⟩, z, hz, he⟩
      have hyj : y ∈ j.val := cap.isEmbedding.injective he ▸ hz
      by_cases hn : y ∈ Γ.N
      · exact mem_image_of_mem _ hn
      · exact (hij (Subtype.ext ((hc i).choose_spec.unique
          (hc j).choose_spec hy hyj hn).2)).elim)
  let B : Set S := Γ.N ∪ ⋃ c ∈ Γ.C, discBd (closure c)
  have hgapUnion : ⋃₀ portrayalGaps Γ = ⋃ c ∈ Γ.C, discBd (closure c) := by
    apply subset_antisymm
    · rintro x ⟨L, ⟨c, a, b, h⟩, hx⟩
      exact mem_iUnion₂.mpr ⟨c, h.1, h.2.2.1 hx⟩
    · exact iUnion₂_subset fun c hc => gaps_cover_cellBoundary Γ hc (hcell c hc)
  have hDU : D.U = cap.emb '' B := by
    rw [hU, image_union, ← hgapUnion]
    ext x
    simp only [mem_union, mem_iUnion, mem_univ, iUnion_true, mem_image, mem_sUnion, L]
    constructor
    · rintro (hx | ⟨i, hx⟩)
      · exact Or.inl hx
      · obtain ⟨y, hy, rfl⟩ := hx
        exact Or.inr ⟨y, ⟨i.val, i.2, hy⟩, rfl⟩
    · rintro (hx | ⟨y, ⟨i, hi, hy⟩, rfl⟩)
      · exact Or.inl hx
      · exact Or.inr ⟨⟨i, hi⟩, y, hy, rfl⟩
  have hDE : D.E = (fun L => cap.emb '' (L \ Γ.N)) '' portrayalGaps Γ := by
    have heq (i : I) : L i \ {cap.emb (a i), cap.emb (b i)} = cap.emb '' (i.val \ Γ.N) := by
      change (cap.emb '' i.val) \ {cap.emb (a i), cap.emb (b i)} = _
      rw [← image_pair, ← image_sdiff cap.isEmbedding.injective,
        ← (hc i).choose_spec.2.2.2]
      have he : i.val \ (i.val ∩ Γ.N) = i.val \ Γ.N := by
        ext x
        exact ⟨fun hx => ⟨hx.1, fun hn => hx.2 ⟨hx.1, hn⟩⟩, fun hx => ⟨hx.1, fun hn => hx.2 hn.2⟩⟩
      rw [he]
    rw [hE]
    ext x
    constructor
    · rintro ⟨i, _, hi⟩
      exact ⟨i.val, i.2, (heq i).symm.trans hi⟩
    · rintro ⟨i, hi, he⟩
      exact ⟨⟨i, hi⟩, mem_univ _, (heq ⟨i, hi⟩).trans he⟩
  have hclosedZ := cap.isClosedSurface
  have hBU : B ⊆ Γ.U := by
    refine union_subset Γ.N_subset (iUnion₂_subset fun c hc => ?_)
    exact (discBd_subset _).trans (closure_minimal (Γ.cell_subset_U hc) Γ.isClosed_U)
  have hC (c : Set S) (hc : c ∈ Γ.C) :
      cap.emb '' discInt (closure c) ∈ D.R ∧ IsOpenDisc (cap.emb '' discInt (closure c)) := by
    obtain ⟨hdisc, hbd⟩ := (Γ.isClosedDisc_closure_cell hc).image_injOn
      cap.isEmbedding.continuous.continuousOn cap.isEmbedding.injective.injOn
    have hint : discInt (cap.emb '' closure c) = cap.emb '' discInt (closure c) := by
      rw [discInt, hbd, ← image_sdiff cap.isEmbedding.injective]
      rfl
    have hbD : discBd (cap.emb '' closure c) ⊆ D.U := by
      rw [hbd, hDU]
      exact image_mono (fun x hx => Or.inr (mem_iUnion₂.mpr ⟨c, hc, hx⟩))
    have hdis : Disjoint (discInt (closure c)) B := by
      refine disjoint_left.mpr fun x hx hB => ?_
      have hN : x ∉ Γ.N := fun hn =>
        hx.2 (Γ.tilde_subset_discBd hc (Γ.closure_cell_inter_N hc ▸ ⟨hx.1, hn⟩))
      rcases hB with hN' | hgap
      · exact hN hN'
      · obtain ⟨d, hd, hxD⟩ := mem_iUnion₂.mp hgap
        by_cases he : c = d
        · exact hx.2 (he.symm ▸ hxD)
        · have hxI : x ∈ tilde c ∩ tilde d :=
            Γ.closure_cell_inter_closure_cell hc hd he ▸ ⟨hx.1, discBd_subset _ hxD⟩
          exact hN (Γ.tilde_subset_N hc hxI.1)
    refine ⟨hint ▸ discInterior_mem_regions hclosedZ hdisc hbD ?_, hint ▸ GM11.isOpenDisc_interior hclosedZ hdisc⟩
    rw [hint, hDU]
    exact disjoint_image_of_injective cap.isEmbedding.injective hdis
  have hR (r : Set S) (hr : r ∈ Γ.regions) :
      cap.emb '' r ∈ D.R ∧ IsOpenDisc (cap.emb '' r) := by
    obtain ⟨hdisc, hbd⟩ := region_disc hS (fun s hs => (hreg s hs).1) hr (hreg r hr).2
    obtain ⟨hd, hb⟩ := hdisc.image_injOn cap.isEmbedding.continuous.continuousOn cap.isEmbedding.injective.injOn
    have hint : discInt (cap.emb '' closure r) = cap.emb '' r := by
      rw [discInt, hb, hbd, ← image_sdiff cap.isEmbedding.injective, Set.sdiff_sdiff_right_self,
        inter_eq_right.mpr subset_closure]
    have hbD : discBd (cap.emb '' closure r) ⊆ D.U := by
      rw [hb, hbd, hDU]
      apply image_mono
      rintro x ⟨hx, hxr⟩
      by_cases hxN : x ∈ Γ.N
      · exact Or.inl hxN
      · have h2 (c : Set S) (hc : c ∈ Γ.C) : ∃ a ∈ tilde c, ∃ b ∈ tilde c, a ≠ b := by
          exact (one_lt_ncard (Γ.finite_tilde_cell hc)).mp (show 1 < (tilde c).ncard from hcell c hc)
        obtain ⟨s, ⟨c, a, b, hs, _⟩, hxs⟩ :=
          Γ.frontier_region hS (fun s hs => (hreg s hs).1.1) h2 hr hx hxr hxN
        exact Or.inr (mem_iUnion₂.mpr ⟨c, hs.1.1, hs.1.2.2.1 hxs⟩)
    refine ⟨hint ▸ discInterior_mem_regions hclosedZ hd hbD ?_, hint ▸ GM11.isOpenDisc_interior hclosedZ hd⟩
    rw [hint, hDU]
    exact disjoint_image_of_injective cap.isEmbedding.injective
      (disjoint_left.mpr fun x hx hb => Γ.region_subset hr hx (hBU hb))
  have hCap (Θ : Set S) (hΘ : Θ ∈ cuffs S) : cap.cuffDisc Θ ∈ D.R ∧ IsOpenDisc (cap.cuffDisc Θ) := by
    have hΘB : Θ ⊆ B := by
      have hΘbd : Θ ⊆ bd S := by
        obtain ⟨x, _, rfl⟩ := hΘ
        exact connectedComponentIn_subset _ _
      intro x hx
      rcases Γ.mem_U_iff.mp (Γ.bd_subset (hΘbd hx)) with hn | ⟨c, hc, hxc⟩
      · exact Or.inl hn
      · have hb : x ∈ discBd (closure c) := by
          by_contra he
          exact hΘbd hx (isInteriorPoint_of_mem_discInt hS.2.2
            (Γ.isClosedDisc_closure_cell hc) ⟨hxc, he⟩)
        exact Or.inr (mem_iUnion₂.mpr ⟨c, hc, hb⟩)
    have hbD : discBd (closure (cap.cuffDisc Θ)) ⊆ D.U := by
      rw [cap.cuffDisc_bd Θ hΘ, hDU]
      exact image_mono hΘB
    have hd := cap.cuffDisc_closedDisc Θ hΘ
    have hi := cap.cuffDisc_eq_discInt hS hΘ
    refine ⟨hi.symm ▸ discInterior_mem_regions hclosedZ hd hbD ?_,
      hi.symm ▸ GM11.isOpenDisc_interior hclosedZ hd⟩
    rw [← hi, hDU]
    exact disjoint_left.mpr fun x hx hm => cap.notMem_range hΘ hx (image_subset_range _ _ hm)
  have hclass (r : Set Z) (hr : r ∈ D.R) :
      (∃ c ∈ Γ.C, r = cap.emb '' discInt (closure c)) ∨
        (∃ R ∈ Γ.regions, r = cap.emb '' R) ∨ ∃ Θ ∈ cuffs S, r = cap.cuffDisc Θ := by
    obtain ⟨x, hx⟩ := GM11.region_nonempty hr
    by_cases h : x ∈ range cap.emb
    · obtain ⟨z, rfl⟩ := h
      have hzB : z ∉ B := fun hz => GM11.region_subset hr hx (hDU ▸ mem_image_of_mem _ hz)
      by_cases hz : z ∈ Γ.U
      · obtain ⟨c, hc, hzc⟩ := (Γ.mem_U_iff.mp hz).resolve_left (fun h => hzB (Or.inl h))
        have hzi : z ∈ discInt (closure c) :=
          ⟨hzc, fun h => hzB (Or.inr (mem_iUnion₂.mpr ⟨c, hc, h⟩))⟩
        exact Or.inl ⟨c, hc, GM11.region_eq_of_mem hr (hC c hc).1 hx (mem_image_of_mem _ hzi)⟩
      · obtain ⟨R, hR', hzR⟩ := Γ.exists_region hz
        exact Or.inr (Or.inl ⟨R, hR', GM11.region_eq_of_mem hr (hR R hR').1 hx (mem_image_of_mem _ hzR)⟩)
    · obtain ⟨Θ, hΘ, hxΘ⟩ := mem_iUnion₂.mp (cap.compl_eq ▸ (show x ∈ (range cap.emb)ᶜ from h))
      exact Or.inr (Or.inr ⟨Θ, hΘ, GM11.region_eq_of_mem hr (hCap Θ hΘ).1 hx hxΘ⟩)
  refine ⟨D, hV, hDU, hDE, ⟨cap.connected, ?_⟩, ⟨fun c hc => (hC c hc).1,
    fun R hR' => (hR R hR').1, fun Θ hΘ => (hCap Θ hΘ).1⟩, hclass⟩
  intro r hr
  rcases hclass r hr with ⟨c, hc, rfl⟩ | ⟨R, hR', rfl⟩ | ⟨Θ, hΘ, rfl⟩
  · exact (hC c hc).2
  · exact (hR R hR').2
  · exact (hCap Θ hΘ).2

end Paper2.ExtDT2014
