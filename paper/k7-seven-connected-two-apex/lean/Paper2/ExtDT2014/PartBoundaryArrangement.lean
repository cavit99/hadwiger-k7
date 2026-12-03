module

public import Paper2.ExtDT2014.PortrayalArrangement
import GraphMinor.GM09.Section10f
public import GraphMinor.GM14.Defs
import GraphMinor.GM11.Section7
import GraphMinor.GM17.BorderArc
import GraphMinor.GM17.BorderCells
import GraphMinor.GM17.PasteCuff
public import GraphMinor.GM17.Sides
import GraphMinor.GM17.CellPartitionFace
import GraphMinor.Surface.DrawCarry

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM09 GraphMinor.GM11 GraphMinor.GM14
  GraphMinor.GM17 GraphMinor.Surface

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z]

/-- Boundary vertices have a common point map in the caps, and each
part's finite boundary has a natural cyclic order on its disc. -/
theorem exists_portrayal_part_arrangement (π : Portrayal G)
    (cap : GM19.IsCappedSurface π.S Z) (hdom : π.domγ = π.Γ.N)
    (hNonempty : ∀ i, (portrayalPartNodes π i).Nonempty) :
    ∃ (point : V → Z) (Ω : PortrayalPart π → CyclicPerm V),
      (∀ n ∈ π.Γ.N, point (π.nodeVertex n) = cap.emb n) ∧
      InjOn point (π.nodeVertex '' π.Γ.N) ∧
      (∀ i, (Ω i).bar = portrayalPartBoundary π i ∧
        IsClosedDisc (portrayalPartDisc π cap i) ∧
        IsNaturalOrderFrom point (Ω i) (subBd (portrayalPartDisc π cap i))) ∧
      ∀ i j, i ≠ j → portrayalPartDisc π cap i ∩ portrayalPartDisc π cap j =
        point '' (portrayalPartBoundary π i ∩ portrayalPartBoundary π j) := by
  classical
  let : T2Space Z := cap.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  let : T2Space π.S := π.isSurface.2.1
  let point (v : V) := if h : v ∈ π.nodeVertex '' π.Γ.N then cap.emb h.choose else Classical.arbitrary Z
  have hν : InjOn π.nodeVertex π.Γ.N := hdom ▸ π.nodeVertex_injOn
  have hp (n : π.S) (hn : n ∈ π.Γ.N) : point (π.nodeVertex n) = cap.emb n := by
    have h : π.nodeVertex n ∈ π.nodeVertex '' π.Γ.N := mem_image_of_mem _ hn
    change (if h : π.nodeVertex n ∈ π.nodeVertex '' π.Γ.N then cap.emb h.choose else Classical.arbitrary Z) = cap.emb n
    rw [dite_eq_left h]
    exact congrArg cap.emb (hν h.choose_spec.1 hn h.choose_spec.2)
  have hinj : InjOn point (π.nodeVertex '' π.Γ.N) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ h
    rw [hp u hu, hp v hv] at h
    exact congrArg π.nodeVertex (cap.isEmbedding.injective h)
  have hBoundary (i : PortrayalPart π) :
      portrayalPartBoundary π i = π.nodeVertex '' portrayalPartNodes π i := by
    ext x
    constructor
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, hn.1, rfl⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨n, ⟨hn, hdom.symm ▸ portrayalPartNodes_subset π i hn⟩, rfl⟩
  have hMap (i : PortrayalPart π) : point '' portrayalPartBoundary π i = cap.emb '' portrayalPartNodes π i := by
    rw [hBoundary, ← image_comp]
    exact image_congr (fun n h => hp n (portrayalPartNodes_subset π i h))
  have hDisc (i : PortrayalPart π) := (portrayalPartDisc_isClosedDisc π cap i).1
  have hSub (i : PortrayalPart π) :
      point '' portrayalPartBoundary π i ⊆ subBd (portrayalPartDisc π cap i) := by
    rw [hMap, subBd_eq_frontier, GM11.IsClosedDisc.frontier_eq_discBd cap.isClosedSurface (hDisc i)]
    exact (portrayalPartDisc_isClosedDisc π cap i).2.2
  have hOrder (i : PortrayalPart π) :
      ∃ Ω : CyclicPerm V, Ω.bar = portrayalPartBoundary π i ∧
        IsNaturalOrderFrom point Ω (subBd (portrayalPartDisc π cap i)) := by
    have hArc : IsOArc (subBd (portrayalPartDisc π cap i)) := by
      rw [subBd_eq_frontier, GM11.IsClosedDisc.frontier_eq_discBd cap.isClosedSurface (hDisc i)]
      exact (hDisc i).isOArc_discBd
    obtain ⟨e⟩ := hArc
    obtain ⟨Ω, hΩ, hAgree⟩ := exists_cyclicPerm_agrees_of_injOn e point
      (hBoundary i ▸ ((π.Γ.finite_N.subset (portrayalPartNodes_subset π i)).image _))
      ((hBoundary i).symm ▸ (hNonempty i).image _)
      ((hBoundary i).symm ▸ hinj.mono (image_mono (portrayalPartNodes_subset π i)))
      (fun _ hx => hSub i (mem_image_of_mem _ hx))
    exact ⟨Ω, hΩ, ⟨e⟩, e, hAgree⟩
  choose Ω hΩ hNatural using hOrder
  refine ⟨point, Ω, hp, hinj, fun i => ⟨hΩ i, hDisc i, hNatural i⟩, ?_⟩
  intro i j hne
  rw [portrayalPartDisc_inter π cap hne, hBoundary, hBoundary,
    ← hν.image_inter (portrayalPartNodes_subset π i) (portrayalPartNodes_subset π j),
    ← image_comp]
  exact image_congr (fun n hn => (hp n (portrayalPartNodes_subset π i hn.1)).symm)

/-- Every outer side of a cuff cell survives on the boundary of the
enlarged cap disc. Its interior contains no other boundary vertices. -/
theorem cuff_side_on_part_boundary (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    {Θ : cuffs π.S} {c L : Set π.S} {u v : π.S}
    (hc : c ∈ portrayalPartCells π (.inr Θ))
    (hL : π.Γ.IsSide c L u v) :
    cap.emb '' L ⊆ discBd (portrayalPartDisc π cap (.inr Θ)) := by
  let : T2Space π.S := π.isSurface.2.1
  let : T2Space Z := cap.isSurface.2.1
  let B := portrayalPartDisc π cap (.inr Θ)
  let E₀ := cap.emb '' closure c
  let K := closure (cap.cuffDisc Θ.val)
  let I := portrayalPartCells π (.inr Θ) \ {c}
  let R := K ∪ ⋃ d ∈ I, cap.emb '' closure d
  have hc' := portrayalPartCells_subset π (.inr Θ) hc
  have hLoc := π.Γ.border_cell_subset_cuff hc' Θ.2 hc.2
  have hB : IsClosedDisc B := (portrayalPartDisc_isClosedDisc π cap (.inr Θ)).1
  have hE : IsClosedDisc E₀ := image_emb_disc cap.isEmbedding (π.Γ.isClosedDisc_closure_cell hc')
  have hR : IsClosed R := isClosed_closure.union
    ((π.Γ.finite_cells.subset (sdiff_subset.trans (portrayalPartCells_subset π _))).isClosed_biUnion
      fun d hd => (image_emb_disc cap.isEmbedding (π.Γ.isClosedDisc_closure_cell
        (portrayalPartCells_subset π _ hd.1))).isClosed)
  have hEq : B = E₀ ∪ R := by
    ext x
    constructor
    · rintro (hx | hx)
      · exact Or.inr (Or.inl hx)
      · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hx
        by_cases h : d = c
        · subst d
          exact Or.inl hxd
        · exact Or.inr (Or.inr (mem_iUnion₂.mpr ⟨d, ⟨hd, h⟩, hxd⟩))
    · rintro (hx | hx | hx)
      · exact Or.inr (mem_iUnion₂.mpr ⟨c, hc, hx⟩)
      · exact Or.inl hx
      · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hx
        exact Or.inr (mem_iUnion₂.mpr ⟨d, hd.1, hxd⟩)
  rintro _ ⟨x, hx, rfl⟩
  by_cases hxN : x ∈ π.Γ.N
  · have hxT : x ∈ tilde c := π.Γ.closure_cell_inter_N hc' ▸ ⟨hL.1.subset_closure hx, hxN⟩
    exact (portrayalPartDisc_isClosedDisc π cap (.inr Θ)).2.2
      (mem_image_of_mem _ (hLoc.2.2.2.1 hxT))
  · have hxR : cap.emb x ∉ R := by
      intro h
      rcases h with h | h
      · have hxΘ : x ∈ Θ.val := cap.isEmbedding.injective.mem_set_image.mp
          (cuffClosure_inter_range π.isSurface cap Θ.2 ▸
            (show cap.emb x ∈ K ∩ range cap.emb from ⟨h, mem_range_self _⟩))
        exact disjoint_left.mp hL.2 ⟨hx, fun h' => hxN (hL.1.2.2.2.symm ▸ h' : x ∈ L ∩ π.Γ.N).2⟩
          (GM17.cuff_subset Θ.2 hxΘ)
      · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp h
        have hxD := cap.isEmbedding.injective.mem_set_image.mp hxd
        exact hxN (π.Γ.tilde_subset_N hc' ((π.Γ.closure_cell_inter_closure_cell hc'
          (portrayalPartCells_subset π _ hd.1) (fun he => hd.2 he.symm) ▸
          (show x ∈ closure c ∩ closure d from ⟨hL.1.subset_closure hx, hxD⟩)).1))
    have hxE : cap.emb x ∈ discBd E₀ := (discBd_image cap.isEmbedding (closure c)).symm ▸
      mem_image_of_mem _ (hL.1.2.2.1 hx)
    have hxF := (GM11.IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hE).symm ▸ hxE
    change cap.emb x ∈ discBd B
    rw [← GM11.IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hB, hEq]
    refine ⟨subset_closure (Or.inl (Surface.discBd_subset _ hxE)), fun hi => hxF.2 ?_⟩
    have hOpen : IsOpen (interior (E₀ ∪ R) ∩ Rᶜ) := isOpen_interior.inter hR.isOpen_compl
    exact interior_maximal (fun _ h => (interior_subset h.1).resolve_right h.2) hOpen ⟨hi, hxR⟩

/-- Successive cuff nodes in the portrayal remain consecutive on the
boundary of the enlarged cap disc. The arcs between these nodes are the
outer sides of the border cells. -/
theorem exists_cuff_arcs_on_part_boundary (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    (Θ : cuffs π.S) {n : ℕ} (C : π.Γ.CuffEnumeration Θ.val n) :
    ∃ L : Fin n → Set Z,
      (∀ i, IsLineWithEnds (L i) (cap.emb (C.node i))
        (cap.emb (C.node (cyclicSucc (by have := C.two_le; omega) i))) ∧
        L i ⊆ discBd (portrayalPartDisc π cap (.inr Θ)) ∧
        L i ∩ (cap.emb '' (π.Γ.N ∩ Θ.val)) =
          {cap.emb (C.node i), cap.emb (C.node (cyclicSucc (by have := C.two_le; omega) i))}) ∧
      ∀ i j, i ≠ j → L i ∩ L j ⊆ cap.emb '' (π.Γ.N ∩ Θ.val) := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : T2Space Z := cap.isSurface.2.1
  let nxt := cyclicSucc (k := n) (by have := C.two_le; omega)
  have hcell (i : Fin n) : C.cell i ∈ portrayalPartCells π (.inr Θ) := by
    change C.cell i ∈ {c ∈ π.Γ.C | (c ∩ Θ.val).Nonempty}
    exact C.range_cell ▸ mem_range_self i
  have hSide (i : Fin n) : ∃ L, π.Γ.IsSide (C.cell i) L (C.node i) (C.node (nxt i)) := by
    have hc := hcell i
    have hb : (C.cell i ∩ bd π.S).Nonempty :=
      hc.2.mono (inter_subset_inter_right _ (GM17.cuff_subset Θ.2))
    obtain ⟨u, v, L, he, _, hL, _⟩ := π.Γ.border_side π.isSurface hc.1 hb
    have hEnds : ({u, v} : Set π.S) = {C.node i, C.node (nxt i)} :=
      he.symm.trans (C.cell_tilde i)
    rcases pair_eq_pair_iff.mp hEnds with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
    · exact ⟨L, h₁ ▸ h₂ ▸ hL⟩
    · exact ⟨L, h₁ ▸ h₂ ▸ hL.symm⟩
  choose L hL using hSide
  refine ⟨fun i => cap.emb '' L i, fun i => ⟨(hL i).1.2.1.map_of_embedding cap.isEmbedding,
    cuff_side_on_part_boundary π cap (hcell i) (hL i), ?_⟩, ?_⟩
  · rw [← image_inter cap.isEmbedding.injective, ← inter_assoc, (hL i).1.2.2.2]
    have h (j : Fin n) : C.node j ∈ Θ.val :=
      (C.range_node ▸ mem_range_self j : C.node j ∈ π.Γ.N ∩ Θ.val).2
    rw [inter_eq_left.mpr (pair_subset (h i) (h (nxt i))), image_pair]
  · intro i j hne
    rw [← image_inter cap.isEmbedding.injective]
    apply image_mono
    intro x hx
    have h := π.Γ.closure_cell_inter_closure_cell (hcell i).1 (hcell j).1 (C.injective_cell.ne hne)
    have hxT : x ∈ tilde (C.cell i) := (h ▸
      (show x ∈ closure (C.cell i) ∩ closure (C.cell j) from
        ⟨(hL i).1.subset_closure hx.1, (hL j).1.subset_closure hx.2⟩)).1
    exact (π.Γ.border_cell_subset_cuff (hcell i).1 Θ.2 (hcell i).2).2.2.2.1 hxT

/-- A cuff-free arrangement has room for one extra disc with no boundary
vertices. It can receive the components detached from the linked cells. -/
theorem exists_disc_for_extra_part (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    (hNo : cuffs π.S = ∅) (hC : π.Γ.C.Nonempty)
    (hTwo : ∀ c ∈ π.Γ.C, 2 ≤ (tilde c).ncard)
    (hReg : ∀ R ∈ π.Γ.regions, IsOpenDisc R) :
    ∃ B : Set Z, IsClosedDisc B ∧ ∀ i, Disjoint B (portrayalPartDisc π cap i) := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : T2Space Z := cap.isSurface.2.1
  let : ConnectedSpace π.S := π.connected
  let : CompactSpace π.S := π.isSurface.1
  have hBd : bd π.S = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro x hx
    have h : connectedComponentIn (bd π.S) x ∈ cuffs π.S := ⟨x, hx, rfl⟩
    exact (hNo ▸ h : connectedComponentIn (bd π.S) x ∈ (∅ : Set (Set π.S))).elim
  obtain ⟨c, hc⟩ := hC
  have ht := hTwo c hc
  obtain ⟨u, hu⟩ := (ncard_pos (π.Γ.finite_tilde_cell hc)).mp (by omega)
  obtain ⟨v, hv, hne⟩ := exists_ne_of_one_lt_ncard (s := tilde c) (by omega) u
  obtain ⟨L, hL⟩ := π.Γ.exists_gap_pair hc hu hv hne.symm
  have hi : ¬ (c ∩ bd π.S).Nonempty := by rw [hBd, inter_empty]; simp
  obtain ⟨_, _, R, _, _, _, _, _, _, _, hR, _, _, _⟩ :=
    π.Γ.side_strip π.isSurface (fun R hR => (hReg R hR).1)
      (GM17.Painting.isSide_of_internal hL hi) (A := ∅) isClosed_empty (by simp)
  obtain ⟨x, hx⟩ := (hReg R hR).isPathConnected.nonempty
  let : Finite {c : Set π.S // c ∈ π.Γ.C ∧ ¬ (c ∩ bd π.S).Nonempty} :=
    (π.Γ.finite_cells.subset (sep_subset _ _)).to_subtype
  let : Finite (cuffs π.S) := (cuff_statement π.S π.isSurface).2.1.to_subtype
  let W := (⋃ i : PortrayalPart π, portrayalPartDisc π cap i)ᶜ
  have hW : IsOpen W := (isClosed_iUnion_of_finite
    fun i => (portrayalPartDisc_isClosedDisc π cap i).1.isClosed).isOpen_compl
  have hxW : cap.emb x ∈ W := by
    intro hx'
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx'
    cases i with
    | inr Θ => exact (hNo ▸ Θ.2 : Θ.val ∈ (∅ : Set (Set π.S))).elim
    | inl d =>
      have h := (show portrayalPartDisc π cap (.inl d) = cap.emb '' closure d.val from
        by simp [portrayalPartDisc, portrayalPartCap, portrayalPartCells]) ▸ hi
      have hxC := cap.isEmbedding.injective.mem_set_image.mp h
      have hxU := (π.Γ.closure_cell_subset_U d.2.1) hxC
      exact π.Γ.region_subset hR hx hxU
  obtain ⟨B, hB, hBW⟩ := Surface.exists_disc_in (cap.isClosedSurface.2.2 _) hW hxW
  exact ⟨B, hB, fun i => disjoint_left.mpr fun y hy hyi => hBW hy (mem_iUnion.mpr ⟨i, hyi⟩)⟩

end Paper2.ExtDT2014
