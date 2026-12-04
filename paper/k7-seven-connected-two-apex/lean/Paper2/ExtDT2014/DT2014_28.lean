module

public import Paper2.ExtDT2014.K7RespectfulMinor
public import Paper2.ExtDT2014.LinkedPortrayalParts
public import Paper2.ExtDT2014.PartBoundaryArrangement

import GraphMinor.GM09.Section11d
import GraphMinor.GM14.Section9a
import GraphMinor.GM15.Section5
import GraphMinor.GM17.Section8Proved

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM09 GraphMinor.GM10 GraphMinor.GM11
  GraphMinor.GM14 GraphMinor.GM17 GraphMinor.Surface

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z]

/-- Indices of the exceptional societies. The extra empty-boundary society
is available precisely when there are no cuffs. -/
def exceptionalPortrayalParts (π : Portrayal G) : Set (Option (PortrayalPart π)) :=
  range (fun Θ : cuffs π.S => some (Sum.inr Θ : PortrayalPart π)) ∪
    {i | i = none ∧ cuffs π.S = ∅}

theorem ncard_exceptionalPortrayalParts (π : Portrayal G) :
    (exceptionalPortrayalParts π).ncard = max (cuffs π.S).ncard 1 := by
  classical
  let : Finite (cuffs π.S) := (cuff_statement π.S π.isSurface).2.1.to_subtype
  by_cases hNo : cuffs π.S = ∅
  · have hRange : range (fun Θ : cuffs π.S => some (Sum.inr Θ : PortrayalPart π)) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro _ ⟨Θ, _⟩
      exact (hNo ▸ Θ.2 : Θ.val ∈ (∅ : Set (Set π.S))).elim
    simp [exceptionalPortrayalParts, hNo, hRange]
  · have hRange := Set.ncard_range_of_injective
      (show Function.Injective (fun Θ : cuffs π.S => some (Sum.inr Θ : PortrayalPart π)) from
        fun _ _ he => Sum.inr.inj (Option.some.inj he))
    have hPos := Set.ncard_pos (cuff_statement π.S π.isSurface).2.1 |>.mpr
      (nonempty_iff_ne_empty.mpr hNo)
    simpa [exceptionalPortrayalParts, hNo, max_eq_left (show 1 ≤ (cuffs π.S).ncard from hPos), Nat.card_coe_set_eq] using hRange

/-- A finite indexed segregation in the capped surface. Ordinary societies
are linked cells. The boundary of a cuff society is ordered by its cuff
enumeration, with successive points joined by consecutive disc-boundary arcs. -/
structure CappedLinkedSegregation (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    (T : Set (Hypergraph V E × Hypergraph V E)) (p : ℕ) where
  graph : Option (PortrayalPart π) → Hypergraph V E
  disc : Option (PortrayalPart π) → Set Z
  point : V → Z
  finite_parts : Finite (Option (PortrayalPart π))
  graph_le : ∀ i, graph i ≤ G
  covers_vertices : ∀ x ∈ G.vertexSet, ∃ i, x ∈ (graph i).vertexSet
  covers_edges : ∀ e ∈ G.edgeSet, ∃ i, e ∈ (graph i).edgeSet
  edges_disjoint : Pairwise (fun i j => Disjoint (graph i).edgeSet (graph j).edgeSet)
  shared_vertices : ∀ i j, i ≠ j → ((graph i) ∩ (graph j)).vertexSet ⊆
    linkedPartBoundary π i ∩ linkedPartBoundary π j
  boundary_subset : ∀ i, linkedPartBoundary π i ⊆ (graph i).vertexSet
  central : ∀ i A B, (A, B) ∈ T → ¬ B ≤ graph i
  inactive_empty : cuffs π.S ≠ ∅ → graph none = ⊥
  point_eq : ∀ n ∈ π.Γ.N, point (π.nodeVertex n) = cap.emb n
  point_injective : InjOn point (π.nodeVertex '' π.Γ.N)
  disc_eq : ∀ i, disc (some i) = portrayalPartDisc π cap i
  disc_closed : ∀ i, (∃ j, i = some j) ∨ cuffs π.S = ∅ → IsClosedDisc (disc i)
  disc_inter : ∀ i j, i ≠ j → disc i ∩ disc j =
    point '' (linkedPartBoundary π i ∩ linkedPartBoundary π j)
  disc_inactive : cuffs π.S ≠ ∅ → disc none = ∅
  extra_order : cuffs π.S = ∅ →
    ∃ Ω : CyclicPerm V, Ω.bar = ∅ ∧ IsNaturalOrderFrom point Ω (subBd (disc none))
  ordinary : ∀ c : InternalPortrayalCell π,
    let B := portrayalPartBoundary π (.inl c)
    let H := graph (some (.inl c))
    B.Nonempty ∧ B.ncard ≤ 3 ∧ (H.skeleton.induce H.vertexSet).Connected ∧
    (∃ M : MinorModel (⊤ : SimpleGraph B) H.skeleton, ∀ x : B, x.val ∈ M.bag x) ∧
    ∃ Ω : CyclicPerm V, Ω.bar = B ∧ IsNaturalOrderFrom point Ω (subBd (disc (some (.inl c))))
  vortex : ∀ Θ : cuffs π.S, ∃ (n : ℕ) (C : π.Γ.CuffEnumeration Θ.val n) (L : Fin n → Set Z),
    let B := portrayalPartBoundary π (.inr Θ)
    let H := graph (some (.inr Θ))
    range (π.nodeVertex ∘ C.node) = B ∧
    (∀ i, IsLineWithEnds (L i) (point (π.nodeVertex (C.node i)))
        (point (π.nodeVertex (C.node (cyclicSucc (by have := C.two_le; omega) i)))) ∧
      L i ⊆ discBd (disc (some (.inr Θ))) ∧
      L i ∩ (point '' B) =
        {point (π.nodeVertex (C.node i)),
          point (π.nodeVertex (C.node (cyclicSucc (by have := C.two_le; omega) i)))}) ∧
    (∀ i j, i ≠ j → L i ∩ L j ⊆ point '' B) ∧
    ∀ b e : ℕ, e ≤ n →
      ¬ HasDisjointPaths H.skeleton
        ((π.nodeVertex ∘ C.node) '' {i : Fin n | b ≤ i.val ∧ i.val < e})
        ((π.nodeVertex ∘ C.node) '' {i : Fin n | i.val < b ∨ e ≤ i.val}) (2 * p + 3)

private theorem partBoundary_eq_image (π : Portrayal G) (hdom : π.domγ = π.Γ.N)
    (i : PortrayalPart π) :
    portrayalPartBoundary π i = π.nodeVertex '' portrayalPartNodes π i := by
  change π.nodeVertex '' (portrayalPartNodes π i ∩ π.domγ) = _
  rw [hdom, inter_eq_left.mpr (portrayalPartNodes_subset π i)]

/-- Regrouping the detached components preserves the arrangement, centrality,
and cuff width, and leaves all internal societies linked. -/
theorem exists_capped_linked_segregation (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (htrue : π.IsTrue T) (hw : π.warp ≤ p)
    (hred : π.IsRedundant T θ (portrayalRedundancy p a r)) (hdom : π.domγ = π.Γ.N)
    (hCells : ∀ c ∈ π.Γ.C, 2 ≤ (tilde c).ncard)
    (hNode : ∀ n ∈ π.Γ.N, ∃ c ∈ π.Γ.C, n ∈ tilde c)
    (hθ : 4 * (2 * p + 2) ≤ θ) :
    Nonempty (CappedLinkedSegregation π cap T p) := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace π.S := π.connected
  let : T2Space Z := cap.isSurface.2.1
  have hRed := hred.mono (z₁ := 2 * p + 3) (by unfold portrayalRedundancy; omega)
  have hOrd : 4 * p + 5 < θ := by omega
  have hReg (R : Set π.S) (hR : R ∈ π.Γ.regions) :=
    GM17.theorem_8_1_proof hT π htrue hRed hw hOrd hR
  have hC : π.Γ.C.Nonempty := by
    have hn := (π.sub_two_mul_warp_le_ncard_domγ hT htrue.1 hw).2
    obtain ⟨x, hx⟩ := (ncard_pos π.Γ.finite_N).mp (by omega)
    obtain ⟨c, hc, _⟩ := hNode x hx
    exact ⟨c, hc⟩
  have hExtra : ∃ B : Set Z, (cuffs π.S = ∅ → IsClosedDisc B) ∧
      (cuffs π.S ≠ ∅ → B = ∅) ∧ ∀ i, Disjoint B (portrayalPartDisc π cap i) := by
    by_cases hNo : cuffs π.S = ∅
    · obtain ⟨B, hB, h⟩ := exists_disc_for_extra_part π cap hNo hC hCells hReg
      exact ⟨B, fun _ => hB, fun h' => (h' hNo).elim, h⟩
    · exact ⟨∅, fun h => (hNo h).elim, fun _ => rfl, fun i => (disjoint_empty (portrayalPartDisc π cap i)).symm⟩
  obtain ⟨B, hB, hBEmpty, hBDis⟩ := hExtra
  let i₀ : Option (PortrayalPart π) := if h : cuffs π.S = ∅ then none else
    some (.inr ⟨(nonempty_iff_ne_empty.mpr h).some, (nonempty_iff_ne_empty.mpr h).some_mem⟩)
  have hi₀ (h : cuffs π.S ≠ ∅) : i₀ ≠ none := by
    simp [i₀, h]
  have hi₀c (c : InternalPortrayalCell π) : some (Sum.inl c) ≠ i₀ := by
    by_cases h : cuffs π.S = ∅ <;> simp [i₀, h]
  obtain ⟨P, U, hPG, hUG, hVCover, hECover, hDisj, hInter, hBoundary, _hBoundarySame,
    hCentral, hNone, hCuff, hLinked⟩ := exists_linked_portrayal_parts π hT htrue hw hred i₀
  have hEnum (Θ : cuffs π.S) : ∃ n, Nonempty (π.Γ.CuffEnumeration Θ.val n) := by
    refine ⟨_, π.Γ.exists_cuffEnumeration Θ.2 ((cuff_statement π.S π.isSurface).2.2 Θ.val Θ.2)⟩
  have hNonempty (i : PortrayalPart π) : (portrayalPartNodes π i).Nonempty := by
    cases i with
    | inl c =>
      have hn := hCells c.val c.2.1
      exact (ncard_pos (π.Γ.finite_tilde_cell c.2.1)).mp (by omega)
    | inr Θ =>
      obtain ⟨n, ⟨C⟩⟩ := hEnum Θ
      change (π.Γ.N ∩ Θ.val).Nonempty
      rw [← C.range_node]
      have := C.two_le
      exact ⟨C.node ⟨0, by omega⟩, mem_range_self _⟩
  obtain ⟨point, Ω, hp, hpInj, hArrangement, hMeet⟩ :=
    exists_portrayal_part_arrangement π cap hdom hNonempty
  let disc (i : Option (PortrayalPart π)) := i.elim B (portrayalPartDisc π cap)
  have hDisc (i : Option (PortrayalPart π)) :
      (∃ j, i = some j) ∨ cuffs π.S = ∅ → IsClosedDisc (disc i) := by
    rintro (⟨j, rfl⟩ | h)
    · exact (hArrangement j).2.1
    · cases i with
      | none => exact hB h
      | some j => exact (hArrangement j).2.1
  have hDiscMeet (i j : Option (PortrayalPart π)) (hne : i ≠ j) :
      disc i ∩ disc j = point '' (linkedPartBoundary π i ∩ linkedPartBoundary π j) := by
    cases i with
    | none =>
      cases j with
      | none => exact (hne rfl).elim
      | some j =>
        simpa [disc, linkedPartBoundary] using disjoint_iff_inter_eq_empty.mp (hBDis j)
    | some i =>
      cases j with
      | none =>
        simpa [disc, linkedPartBoundary] using disjoint_iff_inter_eq_empty.mp (hBDis i).symm
      | some j => exact hMeet i j (fun h => hne (congrArg some h))
  let : Finite (InternalPortrayalCell π) :=
    (π.Γ.finite_cells.subset (sep_subset π.Γ.C _)).to_subtype
  let : Finite (cuffs π.S) := (cuff_statement π.S π.isSurface).2.1.to_subtype
  refine ⟨⟨P, disc, point, inferInstance, hPG, hVCover, hECover, hDisj, hInter, hBoundary,
    hCentral, fun h => hNone (hi₀ h), hp, hpInj, fun _ => rfl, hDisc, hDiscMeet,
    hBEmpty, ?_, ?_, ?_⟩⟩
  · intro hNo
    have hO : IsOArc (subBd (disc none)) := by
      change IsOArc (subBd B)
      rw [subBd_eq_frontier, GM11.IsClosedDisc.frontier_eq_discBd cap.isClosedSurface (hB hNo)]
      exact (hB hNo).isOArc_discBd
    obtain ⟨e⟩ := hO
    refine ⟨emptyCyclicPerm, rfl, ⟨e⟩, e, fun _ hx => hx.elim, ?_⟩
    intro x y z hxyz
    exact (hxyz.2.1 x (by simp)).elim
  · intro c
    obtain ⟨_, hConn, M, hM⟩ := hLinked c (hi₀c c)
    refine ⟨?_, ?_, hConn, ⟨M, hM⟩, Ω (.inl c), (hArrangement (.inl c)).1,
      (hArrangement (.inl c)).2.2⟩
    · rw [partBoundary_eq_image π hdom]
      exact (hNonempty (.inl c)).image _
    · rw [partBoundary_eq_image π hdom]
      exact (ncard_image_le (π.Γ.finite_tilde_cell c.2.1)).trans (π.Γ.ncard_tilde_cell_le c.2.1)
  · intro Θ
    obtain ⟨n, ⟨C⟩⟩ := hEnum Θ
    obtain ⟨L, hL, hLL⟩ := exists_cuff_arcs_on_part_boundary π cap Θ C
    have hRange : range (π.nodeVertex ∘ C.node) = portrayalPartBoundary π (.inr Θ) := by
      rw [partBoundary_eq_image π hdom, range_comp, C.range_node]
      rfl
    have hNodeMem (i : Fin n) : C.node i ∈ π.Γ.N :=
      (C.range_node ▸ mem_range_self i : C.node i ∈ π.Γ.N ∩ Θ.val).1
    have hImage : point '' portrayalPartBoundary π (.inr Θ) = cap.emb '' (π.Γ.N ∩ Θ.val) := by
      rw [partBoundary_eq_image π hdom, ← image_comp]
      exact image_congr (fun _ hn => hp _ hn.1)
    refine ⟨n, C, L, hRange, ?_, fun i j h => hImage.symm ▸ hLL i j h, ?_⟩
    · intro i
      rw [hp _ (hNodeMem i), hp _ (hNodeMem _), hImage]
      exact hL i
    · intro b e he
      obtain ⟨hPC, hUV, hUE⟩ := hCuff Θ
      rw [hPC]
      split
      · exact cuff_vortex_with_detached (m := b) π C he hw hdom hUG hUV hUE
      · exact cuffCyclicInterval_vortex (m := b) π C he hw hdom


private theorem retained_vertices (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    {D : Drawing Z} (hV : D.V = cap.emb '' π.Γ.N)
    (hCell : (PaintingOrDrawing.drawing D).IsTwoCell) (hE : D.E.Nonempty)
    (hEdges : ∀ e ∈ D.E, ∃ c L u v, π.Γ.IsGap c L u v ∧
      ¬ (c ∩ bd π.S).Nonempty ∧ e = cap.emb '' (L \ π.Γ.N))
    (hdom : π.domγ = π.Γ.N) (point : V → Z)
    (hp : ∀ n ∈ π.Γ.N, point (π.nodeVertex n) = cap.emb n) :
    D.V = ⋃ c : InternalPortrayalCell π, point '' portrayalPartBoundary π (.inl c) := by
  let : T2Space π.S := π.isSurface.2.1
  let : T2Space Z := cap.isSurface.2.1
  let : ConnectedSpace Z := cap.connected
  apply subset_antisymm
  · intro x hx
    obtain ⟨e, he, hxe⟩ := GM15.exists_edge_closure_mem_of_twoCell cap.isClosedSurface hCell hE hx
    obtain ⟨c, L, u, v, hL, hc, rfl⟩ := hEdges e he
    have hmem := closure_gap_inter_vertices π cap hV hL ▸
      (show x ∈ closure (cap.emb '' (L \ π.Γ.N)) ∩ D.V from ⟨hxe, hx⟩)
    let C : InternalPortrayalCell π := ⟨c, hL.1, hc⟩
    apply mem_iUnion.mpr
    refine ⟨C, ?_⟩
    rw [partBoundary_eq_image π hdom, ← image_comp]
    have hin (n : π.S) (hn : n ∈ ({u, v} : Set π.S)) : n ∈ tilde c :=
      π.Γ.closure_cell_inter_N hL.1 ▸
        (show n ∈ closure c ∩ π.Γ.N from
          ⟨hL.subset_closure (hL.2.2.2.symm ▸ hn : n ∈ L ∩ π.Γ.N).1,
            (hL.2.2.2.symm ▸ hn : n ∈ L ∩ π.Γ.N).2⟩)
    rcases hmem with rfl | h
    · exact ⟨u, hin u (by simp), hp u (π.Γ.tilde_subset_N hL.1 (hin u (by simp)))⟩
    · have heq : x = cap.emb v := mem_singleton_iff.mp h
      exact ⟨v, hin v (by simp), (hp v (π.Γ.tilde_subset_N hL.1 (hin v (by simp)))).trans heq.symm⟩
  · intro x hx
    obtain ⟨c, hx⟩ := mem_iUnion.mp hx
    rw [partBoundary_eq_image π hdom, ← image_comp] at hx
    obtain ⟨n, hn, rfl⟩ := hx
    have hnN := portrayalPartNodes_subset π (.inl c) hn
    rw [Function.comp_apply, hp n hnN, hV]
    exact mem_image_of_mem _ hnN

private theorem extra_disc_in_face (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    {T : Set (Hypergraph V E × Hypergraph V E)} {p : ℕ}
    (S : CappedLinkedSegregation π cap T p) (hNo : cuffs π.S = ∅)
    {D : Drawing Z} (hV : D.V = ⋃ c : InternalPortrayalCell π,
      S.point '' portrayalPartBoundary π (.inl c))
    (hEdges : ∀ e ∈ D.E, ∃ c L u v, π.Γ.IsGap c L u v ∧
      ¬ (c ∩ bd π.S).Nonempty ∧ e = cap.emb '' (L \ π.Γ.N)) :
    ∃ R : D.R, discInt (S.disc none) ⊆ R.val := by
  let : T2Space Z := cap.isSurface.2.1
  let : T2Space π.S := π.isSurface.2.1
  have hDis (c : InternalPortrayalCell π) : Disjoint (S.disc none) (S.disc (some (.inl c))) := by
    apply disjoint_iff_inter_eq_empty.mpr
    simpa [linkedPartBoundary] using S.disc_inter none (some (.inl c)) (by simp)
  have hCover : D.U ⊆ ⋃ c : InternalPortrayalCell π, S.disc (some (.inl c)) := by
    rw [D.U_eq]
    intro x hx
    rcases hx with hx | hx
    · rw [hV] at hx
      obtain ⟨c, hx⟩ := mem_iUnion.mp hx
      obtain ⟨v, ⟨n, hn, rfl⟩, rfl⟩ := hx
      exact mem_iUnion.mpr ⟨c, by
        rw [S.disc_eq, S.point_eq n (portrayalPartNodes_subset π (.inl c) hn.1)]
        exact Or.inr (mem_iUnion₂.mpr ⟨c.val, by simp [portrayalPartCells],
          mem_image_of_mem _ ((π.Γ.closure_cell_inter_N c.2.1).symm ▸
            (show n ∈ tilde c.val from hn.1) : n ∈ closure c.val ∩ π.Γ.N).1⟩)⟩
    · obtain ⟨e, he, hx⟩ := mem_iUnion₂.mp hx
      obtain ⟨c, L, u, v, hL, hc, rfl⟩ := hEdges e he
      rw [(cap.isClosedEmbedding π.isSurface).closure_image_eq] at hx
      have hx' : x ∈ cap.emb '' closure c :=
        image_mono (closure_minimal (sdiff_subset.trans hL.subset_closure) isClosed_closure) hx
      let C : InternalPortrayalCell π := ⟨c, hL.1, hc⟩
      exact mem_iUnion.mpr ⟨C, by
        rw [S.disc_eq]
        exact Or.inr (mem_iUnion₂.mpr ⟨c, by simp [portrayalPartCells, C], hx'⟩)⟩
  have hDisU : Disjoint (discInt (S.disc none)) D.U := by
    refine disjoint_left.mpr fun x hx hxU => ?_
    obtain ⟨c, hc⟩ := mem_iUnion.mp (hCover hxU)
    exact disjoint_left.mp (hDis c) (discInt_subset _ hx) hc
  have hD := S.disc_closed none (Or.inr hNo)
  obtain ⟨x, hx⟩ := hD.nonempty_discInt
  obtain ⟨R, hR, hxR⟩ := GM11.exists_region_of_notMem (Γ := D)
    (fun hxU => disjoint_left.mp hDisU hx hxU)
  exact ⟨⟨R, hR⟩, GM11.subset_region (Γ := D) hR
    hD.isPreconnected_discInt hDisU hx hxR⟩

/-- Dvořák–Thomas (28) for exclusion of the seven-clique. Societies are
indexed by the internal cells, the cuffs and the optional empty-boundary
society. The drawing retains one edge for each pair in each linked cell,
including parallel edges from different cells. -/
theorem DT2014_28 :
    ∃ p k : ℕ, ∀ φ : ℕ → ℕ, ∃ α θ : ℕ, α < θ ∧
      ∀ {V : Type} [Finite V] (G : SimpleGraph V) (η : ℕ)
        (T : Set (Hypergraph V (Sym2 V) × Hypergraph V (Sym2 V))),
        IsTangle (asHypergraph G) η T → θ ≤ η →
        ¬ IsMinor (⊤ : SimpleGraph (Fin 7)) G →
        ∃ A : Set V, A.ncard ≤ α ∧
          ∃ π : Portrayal ((asHypergraph G).deleteVertices A),
            (exceptionalPortrayalParts π).ncard ≤ k ∧
            ∃ (Z : Type) (_ : TopologicalSpace Z) (_ : T2Space Z) (cap : GM19.IsCappedSurface π.S Z),
              (∃ b ≤ 2, Nonempty (Z ≃ₜ SurfaceModel 0 b 0)) ∧
              (¬ CanBeDrawn Z (asHypergraph (⊤ : SimpleGraph (Fin 7)))) ∧
              ∃ S : CappedLinkedSegregation π cap (deleteVerticesTangle (asHypergraph G) A T η) p,
                ∃ (D : Drawing Z) (hV : D.V = cap.emb '' π.Γ.N) (m : ℕ),
                  φ A.ncard ≤ m ∧
                  D.V = (⋃ c : InternalPortrayalCell π, S.point '' portrayalPartBoundary π (.inl c)) ∧
                  (∀ e ∈ D.E, ∃ (c : InternalPortrayalCell π) (L : Set π.S) (u v : π.S), π.Γ.IsGap c.val L u v ∧
                    e = cap.emb '' (L \ π.Γ.N) ∧
                    closure e ∩ D.V = {S.point (π.nodeVertex u), S.point (π.nodeVertex v)} ∧
                    e ⊆ S.disc (some (.inl c))) ∧
                  (∀ (c : InternalPortrayalCell π) u, u ∈ tilde c.val →
                    ∀ v ∈ tilde c.val, u ≠ v →
                    ∃! L, π.Γ.IsGap c.val L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E) ∧
                  ∃ (T' : Set (Hypergraph Z (Set Z) × Hypergraph Z (Set Z))) (d : Set Z → Set Z → ℕ),
                    GM14.HasTangleMetric D m T' d ∧
                    (∃ M : MinorModel D.toGraph.toSimpleGraph ((asHypergraph G).deleteVertices A).skeleton,
                      (∀ (n : π.S) (hn : n ∈ π.Γ.N), π.nodeVertex n ∈
                        M.bag ⟨cap.emb n, show cap.emb n ∈ D.V from hV.symm ▸ mem_image_of_mem cap.emb hn⟩) ∧
                      ∃ μ : DrawingEdgeRepresentatives D M, Function.Injective μ.edge ∧
                        DrawingMinorConformal μ m (deleteVerticesTangle (asHypergraph G) A T η) T') ∧
                    ∃ f : exceptionalPortrayalParts π → D.R, Function.Injective f ∧
                      (∀ i, discInt (S.disc i.val) ⊆ (f i).val) ∧
                      ∀ i j, i ≠ j → m ≤ d (f i).val (f j).val := by
  obtain ⟨p, q, hInput⟩ := DT2014_28_metric
  refine ⟨p, max q 1, fun φ => ?_⟩
  obtain ⟨α, θ, hαθ, hInput⟩ := hInput (fun a => max 2 (φ a))
  refine ⟨α, θ, hαθ, ?_⟩
  intro V _ G η T hT hη hNo
  obtain ⟨A, hA, π, hw, hq, hTrue, hDel, hDom, hCell, hNode, hθ, ⟨r, hRed⟩,
    Z, _, _, cap, hSurface, hNoZ, D, hV, m, hm, hEdges, hGap, T', d, hMetric, hModel,
    f, hf, hPart, hDist⟩ := hInput G η T hT hη hNo
  let : T2Space π.S := π.isSurface.2.1
  obtain ⟨S⟩ := exists_capped_linked_segregation π cap hDel hTrue hw hRed hDom hCell hNode hθ
  have hm₂ : 2 ≤ m := (le_max_left _ _).trans hm
  have hV' := retained_vertices π cap hV hMetric.1.1
    (GM14.edgeSet_nonempty_of_isTangle hMetric.1.2.1 hm₂) hEdges hDom S.point S.point_eq
  refine ⟨A, hA, π, by rw [ncard_exceptionalPortrayalParts]; exact max_le_max hq le_rfl,
    Z, inferInstance, inferInstance, cap, hSurface, hNoZ, S, D, hV, m,
    (le_max_right _ _).trans hm, hV', ?_, ?_, T', d, hMetric, hModel, ?_⟩
  · intro e he
    obtain ⟨c, L, u, v, hL, hc, heq⟩ := hEdges e he
    let C : InternalPortrayalCell π := ⟨c, hL.1, hc⟩
    have hN (n : π.S) (hn : n ∈ ({u, v} : Set π.S)) : n ∈ π.Γ.N :=
      (hL.2.2.2.symm ▸ hn : n ∈ L ∩ π.Γ.N).2
    refine ⟨C, L, u, v, hL, heq, ?_, ?_⟩
    · rw [heq, closure_gap_inter_vertices π cap hV hL,
        S.point_eq u (hN u (by simp)), S.point_eq v (hN v (by simp))]
    · rw [heq, S.disc_eq]
      intro x hx
      exact Or.inr (mem_iUnion₂.mpr ⟨c, by simp [portrayalPartCells, C],
        image_mono (sdiff_subset.trans hL.subset_closure) hx⟩)
  · exact fun c u hu v hv huv => hGap c.val c.2.1 c.2.2 u hu v hv huv
  · classical
    by_cases hEmpty : cuffs π.S = ∅
    · obtain ⟨R, hR⟩ := extra_disc_in_face π cap S hEmpty hV' hEdges
      have hNone (i : exceptionalPortrayalParts π) : i.val = none := by
        rcases i.2 with ⟨Θ, _⟩ | h
        · exact (hEmpty ▸ Θ.2 : Θ.val ∈ (∅ : Set (Set π.S))).elim
        · exact h.1
      refine ⟨fun _ => R, fun i j _ => Subtype.ext ((hNone i).trans (hNone j).symm),
        fun i => (hNone i).symm ▸ hR, fun i j h => (h (Subtype.ext ((hNone i).trans (hNone j).symm))).elim⟩
    · have hC (i : exceptionalPortrayalParts π) :
          ∃ Θ : cuffs π.S, some (Sum.inr Θ : PortrayalPart π) = i.val :=
        i.2.resolve_right (fun h => hEmpty h.2)
      choose g hg using hC
      have hgInj : Function.Injective g := by
        intro i j he
        exact Subtype.ext ((hg i).symm.trans (he ▸ hg j))
      refine ⟨f ∘ g, hf.comp hgInj, ?_, fun i j h => hDist _ _ (hgInj.ne h)⟩
      intro i
      rw [← hg i, S.disc_eq]
      exact hPart (g i)

end Paper2.ExtDT2014
