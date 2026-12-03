module

public import Paper2.Surfaces.TWRendition
public import GraphMinor.GM07.Section11b
import GraphMinor.GM07.Section2Base
import GraphMinor.GM07.Section3
import GraphMinor.GM07.Section5b
import GraphMinor.GM07.Section11a
import GraphMinor.GM07.Section11c
import GraphMinor.GM11.RadialChord
import GraphMinor.GM12.Section2CyclicEmbedding
import GraphMinor.Surface.DiscGrow
import Mathlib.Data.List.FinRange
import GraphMinor.Surface.Disc
import GraphMinor.Surface.DiscArcs

/-! Replacing the arcs of a collar trace preserves the side of each
node avoided by the replacement homotopies. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Function Topology
open GraphMinor.GM07 (concatLoop finNext)

variable {S : Type} [TopologicalSpace S]

private theorem not_mem_disc_of_null_homotopic [T2Space S] (hS : IsClosedSurface S)
    {K D : Set S} (hK : IsClosedDisc K) (hD : IsClosedDisc D) (hDK : D ⊆ K)
    {f : C(Circle, S)} (hf : Injective f) (hRange : range f = discBd D) {x : S}
    (hNull : ClosedCurveIsNullHomotopicIn (K \ {x}) f) : x ∉ D := by
  let φ : Circle ≃ₜ range f := (f.continuous.isClosedEmbedding hf).isEmbedding.toHomeomorph
  have hF : IsOArc (range f) := ⟨φ⟩
  have hFZ : range f ⊆ K \ {x} := by
    obtain ⟨_, _, H, hH, h0, _⟩ := hNull
    rintro _ ⟨u, rfl⟩
    exact h0 u ▸ hH (u, 0)
  have hArc : IsNullHomotopicOArcIn (K \ {x}) (range f) := ⟨φ, hNull⟩
  obtain ⟨E, hEZ, hE, hBd⟩ := GM07.nullHomotopicOArcIn_bounds_disc hS.isSurface hF hFZ hArc
  obtain ⟨_, _, hUnique⟩ := disc_oArc K (range f) hK (hFZ.trans sdiff_subset) hF
  have hEq : D = E :=
    (hUnique D hDK hD hRange.symm).trans (hUnique E (hEZ.trans sdiff_subset) hE hBd).symm
  exact fun hx => (hEZ (hEq ▸ hx)).2 (mem_singleton x)

/-- In a fixed closed disc, a homotopy of simple rims avoiding a point
preserves whether that point lies in the bounded disc. -/
theorem mem_disc_iff_of_homotopic_rims [T2Space S] (hS : IsClosedSurface S)
    {K D E : Set S} (hK : IsClosedDisc K) (hD : IsClosedDisc D) (hE : IsClosedDisc E)
    (hDK : D ⊆ K) (hEK : E ⊆ K) {f g : C(Circle, S)}
    (hf : Injective f) (hg : Injective g) (hF : range f = discBd D) (hG : range g = discBd E)
    {x : S} (hHom : ClosedCurvesHomotopicIn (K \ {x}) f g) : x ∈ D ↔ x ∈ E := by
  have hNull {B : Set S} (hB : IsClosedDisc B) (hBK : B ⊆ K)
      {c : C(Circle, S)} (hRange : range c = discBd B) (hx : x ∉ B) :
      ClosedCurveIsNullHomotopicIn (K \ {x}) c := by
    have hSub : B ⊆ K \ {x} := fun y hy =>
      ⟨hBK hy, fun he => hx ((mem_singleton_iff.mp he) ▸ hy)⟩
    obtain ⟨z, hz, H, hHZ, h0, h1⟩ :=
      hB.isSimplyConnectedSet.2 c (hRange.symm ▸ discBd_subset B)
    exact ⟨z, hSub hz, H, fun p => hSub (hHZ p), h0, h1⟩
  constructor
  · intro hx
    by_contra hy
    exact not_mem_disc_of_null_homotopic hS hK hD hDK hf hF
      (GM07.closedCurveIsNullHomotopicIn_of_homotopic hHom (hNull hE hEK hG hy)) hx
  · intro hx
    by_contra hy
    exact not_mem_disc_of_null_homotopic hS hK hE hEK hg hG
      (GM07.closedCurveIsNullHomotopicIn_of_homotopic (GM07.ClosedCurvesHomotopicIn.symm hHom) (hNull hD hDK hF hy)) hx

/-- Arcs meeting only at the appropriate ends of a cyclic sequence of
distinct vertices concatenate to a simple rim. -/
theorem concatLoop_injective_of_cyclic_arcs {n : ℕ} (hn : 0 < n)
    {point : Fin n → S} (hPoint : Injective point)
    (arcs : Fin n → Curve S) (hArc : ∀ i, Injective (arcs i))
    (hEnds : ∀ i, arcs i 0 = point i ∧ arcs i 1 = point (finNext hn i))
    (hMeet : Pairwise fun i j => range (arcs i) ∩ range (arcs j) ⊆
      {point i, point (finNext hn i)} ∩ {point j, point (finNext hn j)}) :
    Injective (concatLoop hn arcs fun i => (hEnds i).2.trans (hEnds (finNext hn i)).1.symm) := by
  apply GM12.concatLoop_injective_of_halfopen_pieces
  intro i j s t hs ht he
  by_cases hij : i = j
  · subst j
    exact ⟨rfl, hArc i he⟩
  have hFirst (k : Fin n) (u : unitInterval) (hu : u.val < 1)
      (h : arcs k u ∈ ({point k, point (finNext hn k)} : Set S)) :
      arcs k u = point k := by
    rcases h with h | h
    · exact h
    · have hu' : u = 1 := hArc k (h.trans (hEnds k).2.symm)
      exact False.elim ((not_lt_of_ge (show (1 : ℝ) ≤ u.val by simp [hu'])) hu)
  have h := hMeet hij ⟨⟨s, rfl⟩, ⟨t, he.symm⟩⟩
  exact (hij (hPoint ((hFirst i s hs h.1).symm.trans
    (he.trans (hFirst j t ht (he ▸ h.2)))))).elim

/-- Arcwise replacement in the punctured collar gives the same
disc-membership invariant using the concatenated traces. -/
theorem mem_disc_iff_of_arcwise_homotopic [T2Space S] (hS : IsClosedSurface S)
    {K D E : Set S} (hK : IsClosedDisc K) (hD : IsClosedDisc D) (hE : IsClosedDisc E)
    (hDK : D ⊆ K) (hEK : E ⊆ K) {n : ℕ} (hn : 0 < n) {f g : Fin n → Curve S}
    (hf : ∀ i, f i 1 = f (finNext hn i) 0) (hg : ∀ i, g i 1 = g (finNext hn i) 0)
    (hSimpleF : Injective (concatLoop hn f hf)) (hSimpleG : Injective (concatLoop hn g hg))
    (hF : (⋃ i, range (f i)) = discBd D) (hG : (⋃ i, range (g i)) = discBd E)
    {x : S} (hHom : ∀ i, CurvesHomotopicIn (K \ {x}) (f i) (g i)) :
    x ∈ D ↔ x ∈ E := by
  refine mem_disc_iff_of_homotopic_rims hS hK hD hE hDK hEK hSimpleF hSimpleG
    ((GM07.range_concatLoop hn f hf).trans hF) ((GM07.range_concatLoop hn g hg).trans hG) ?_
  choose H hHZ h0 h1 h00 _unused₀ h11 _unused₁ using hHom
  exact GM07.concatLoop_homotopic hn f g hf hg H hHZ h0 h1
    (fun i s => (h11 i s).trans ((hf i).trans (h00 (finNext hn i) s).symm))

private theorem curves_homotopic_in_of_disc {D W : Set S} (hD : IsClosedDisc D)
    (hDW : D ⊆ W) {f g : Curve S} (hf : range f ⊆ D) (hg : range g ⊆ D)
    (h0 : f 0 = g 0) (h1 : f 1 = g 1) : CurvesHomotopicIn W f g := by
  obtain ⟨H, hHZ, h₀, h₁, ha, hb, hc, hd⟩ := hD.curvesHomotopicIn hf hg h0 h1
  exact ⟨H, fun p => hDW (hHZ p), h₀, h₁, ha, hb, hc, hd⟩

private theorem closure_oArc_component_is_line [T2Space S] {L : Set S}
    (hL : IsOArc L) {u v p : S} (hu : u ∈ L) (hv : v ∈ L) (huv : u ≠ v)
    (hp : p ∈ L \ ({u, v} : Set S)) :
    IsLineWithEnds (closure (connectedComponentIn (L \ ({u, v} : Set S)) p)) u v := by
  obtain ⟨A, B, hComp, _, hSplit, hA, hB⟩ := GM07.Net.oArc_components_diff_pair hL hu hv huv
  have hP : connectedComponentIn (L \ ({u, v} : Set S)) p ∈ componentsIn (L \ ({u, v} : Set S)) :=
    ⟨p, hp, rfl⟩
  have restore {C : Set S} (hC : C ⊆ L \ ({u, v} : Set S)) (hLine : IsLineWithEnds (C ∪ {u, v}) u v) :
      IsLineWithEnds (closure C) u v := by
    have hEq : (C ∪ ({u, v} : Set S)) \ {u, v} = C := by
      ext y
      exact ⟨fun hy => hy.1.resolve_right hy.2, fun hy => ⟨Or.inl hy, (hC hy).2⟩⟩
    rw [← hEq, GM11.closure_sdiff_pair hLine]
    exact hLine
  rw [hComp] at hP
  rcases hP with h | h
  · rw [h]
    exact restore (hSplit.symm ▸ subset_union_left) hA
  · rw [mem_singleton_iff.mp h]
    exact restore (hSplit.symm ▸ subset_union_right) hB

namespace TWCylindricalRendition.GroundedCycle

open GraphMinor.GM09 (CyclicPerm)

variable {V : Type} {G : SimpleGraph V} {Ω : CyclicPerm V}
  {R : TWCylindricalRendition (S := S) G Ω}

private theorem junction_injective_of_single_edges (C : R.GroundedCycle)
    (hOne : ∀ i, (C.path i).length = 1) : Injective C.junction := by
  have hDarts (i : Fin C.blocks) :
      ∃ d : G.Dart, (C.path i).darts = [d] ∧ d.fst = C.junction i := by
    let h := Walk.adj_of_length_eq_one (hOne i)
    have he : C.path i = h.toWalk := Walk.eq_of_length_le_one (hOne i).le (by simp)
    rw [he]
    exact ⟨⟨(C.junction i, C.junction (C.next i)), h⟩, rfl, rfl⟩
  choose d hd hd' using hDarts
  have hSupport : C.cycle.support.dropLast = List.ofFn C.junction := by
    rw [← Walk.map_fst_darts, C.cycle_blocks]
    simp only [hd, List.map_flatten, List.map_ofFn, Function.comp_def, List.map_singleton, hd']
    have hFlatten (l : List V) : (l.map fun v => [v]).flatten = l := by
      induction l with
      | nil => rfl
      | cons u l ih => simp [ih]
    simpa only [List.map_ofFn, Function.comp_def] using hFlatten (List.ofFn C.junction)
  exact List.nodup_ofFn.mp (hSupport ▸ C.isCycle.nodup_dropLast_support)

/-- Replacing a grounded trace by its literal collar-edge arcs preserves
membership of every noncycle node and of every point in the vortex
avoided by the reserved regions. Each region contains the block's
cell and its original literal arc. -/
theorem mem_disc_iff_of_literal_arcs [T2Space S] (hS : IsClosedSurface S)
    (C : R.GroundedCycle) (hOne : ∀ i, (C.path i).length = 1)
    {D E : Set S} (hD : IsClosedDisc D) (hE : IsClosedDisc E)
    (hDR : D ⊆ R.rendition.disk) (hER : E ⊆ R.rendition.disk)
    (hTrace : discBd D = C.trace)
    (L M : Fin C.blocks → Set S)
    (hL : ∀ i, IsLineWithEnds (L i) (R.point (C.junction i)) (R.point (C.junction (C.next i))))
    (hLMeet : Pairwise fun i j => L i ∩ L j ⊆
      {R.point (C.junction i), R.point (C.junction (C.next i))} ∩
      {R.point (C.junction j), R.point (C.junction (C.next j))})
    (hLTrace : discBd E = ⋃ i, L i)
    (hM : ∀ i, IsClosedDisc (M i))
    (hMR : ∀ i, M i ⊆ R.rendition.disk)
    (hCell : ∀ i, C.cell i ⊆ M i) (hLM : ∀ i, L i ⊆ M i)
    {x : S} (hx : x ∈ range R.point ∪ R.vortex)
    (hxJ : ∀ i, x ≠ R.point (C.junction i)) (hxM : ∀ i, x ∉ M i) :
    x ∈ D ↔ x ∈ E := by
  have hn : 0 < C.blocks := (by decide : 0 < 2).trans_le C.uses_multiple_cells
  have hSucc (i) : C.next i = finNext hn i := Fin.ext (C.next_eq i)
  have hPoints : Injective (R.point ∘ C.junction) :=
    R.point.injective.comp (junction_injective_of_single_edges C hOne)
  choose f hf hfRange hf0 hf1 using fun i => (C.arc_ends i).exists_arc
  choose g hg hgRange hg0 hg1 using fun i => (hL i).exists_arc
  let F (i : Fin C.blocks) : Curve S := ⟨f i, (hf i).1⟩
  let G' (i : Fin C.blocks) : Curve S := ⟨g i, (hg i).1⟩
  have hFE i : F i 0 = (R.point ∘ C.junction) i ∧
      F i 1 = (R.point ∘ C.junction) (finNext hn i) :=
    ⟨hf0 i, hSucc i ▸ hf1 i⟩
  have hGE i : G' i 0 = (R.point ∘ C.junction) i ∧
      G' i 1 = (R.point ∘ C.junction) (finNext hn i) :=
    ⟨hg0 i, hSucc i ▸ hg1 i⟩
  have hFR (i) : range (F i) = C.arc i := hfRange i
  have hGR (i) : range (G' i) = L i := hgRange i
  refine mem_disc_iff_of_arcwise_homotopic hS R.rendition.isDisc hD hE hDR hER hn
    (fun i => (hFE i).2.trans (hFE (finNext hn i)).1.symm)
    (fun i => (hGE i).2.trans (hGE (finNext hn i)).1.symm)
    (concatLoop_injective_of_cyclic_arcs hn hPoints F (fun i => (hf i).2) hFE ?_)
    (concatLoop_injective_of_cyclic_arcs hn hPoints G' (fun i => (hg i).2) hGE ?_) ?_ ?_ ?_
  · intro i j hij
    simpa only [hFR, comp_apply, ← hSucc] using C.arc_intersections hij
  · intro i j hij
    simpa only [hGR, comp_apply, ← hSucc] using hLMeet hij
  · simp only [hFR, hTrace, TWCylindricalRendition.GroundedCycle.trace]
  · simp only [hGR, hLTrace]
  · intro i
    let u := C.junction i
    let v := C.junction (C.next i)
    have huv : G.Adj u v := Walk.adj_of_length_eq_one (hOne i)
    let e : G.edgeSet := ⟨s(u, v), huv⟩
    have he : e.val ∈ (C.path i).edges := by
      rw [Walk.eq_of_length_le_one (hOne i).le (by simp : huv.toWalk.length ≤ 1)]
      change s(u, v) ∈ [s(u, v)]
      exact List.mem_cons_self
    have hLine := C.path_in_cell i e he
    have hEnds : IsLineWithEnds (R.rendition.dec.drawing.line e) (R.point u) (R.point v) :=
      R.rendition.dec.drawing.ends e rfl
    have hu : R.point u ∈ discBd (C.cell i) := by
      by_contra hu
      exact C.junction_nodes i _ (C.cell_mem i) ⟨hLine hEnds.left_mem, hu⟩
    have hv : R.point v ∈ discBd (C.cell i) := by
      by_contra hv
      exact C.junction_nodes (C.next i) _ (C.cell_mem i) ⟨hLine hEnds.right_mem, hv⟩
    have hCellD := R.rendition.dec.closedDisc _ (C.cell_mem i)
    obtain ⟨p, hp, hSide⟩ := C.side_component i
    have hSideLine : IsLineWithEnds (closure (C.side i)) (R.point u) (R.point v) :=
      hSide.symm ▸ closure_oArc_component_is_line hCellD.isOArc_discBd hu hv
        (R.point.injective.ne huv.ne) hp
    obtain ⟨c, hc, hcRange, hc0, hc1⟩ := hSideLine.exists_arc
    let B : Curve S := ⟨c, hc.1⟩
    have hB : range B = closure (C.side i) := hcRange
    have hSideCell : closure (C.side i) ⊆ C.cell i := by
      apply closure_minimal _ hCellD.isClosed
      rw [hSide]
      exact (connectedComponentIn_subset _ _).trans (sdiff_subset.trans (discBd_subset _))
    obtain ⟨T, hT, hTR, hTBd, hTCells, hTPoints⟩ := C.shift i
    have hxT : x ∉ T := by
      intro h
      by_cases hx' : x ∈ range R.point
      · rcases hTPoints ⟨h, hx'⟩ with h | h
        · exact hxJ _ h
        · exact hxJ _ h
      · have hXC := hSideCell (hTCells R.vortex R.vortex_mem ⟨h, hx.resolve_left hx'⟩)
        have hNe : C.cell i ≠ R.vortex := fun heq => C.cell_small i (heq.symm ▸ R.isVortex)
        exact hx' (R.rendition.dec.meet_vertices (C.cell_mem i) R.vortex_mem hNe
          ⟨hXC, hx.resolve_left hx'⟩)
    have hTavoid : T ⊆ R.rendition.disk \ {x} :=
      fun y hy => ⟨hTR hy, fun heq => hxT ((mem_singleton_iff.mp heq) ▸ hy)⟩
    have hMavoid : M i ⊆ R.rendition.disk \ {x} :=
      fun y hy => ⟨hMR i hy, fun heq => hxM i ((mem_singleton_iff.mp heq) ▸ hy)⟩
    have hFT : range (F i) ⊆ T := by
      rw [hFR i]
      exact ((show C.arc i ⊆ discBd T from hTBd.symm ▸ subset_union_right)).trans (discBd_subset T)
    have hBT : range B ⊆ T := by
      rw [hB]
      exact ((show closure (C.side i) ⊆ discBd T from hTBd.symm ▸ subset_union_left)).trans
        (discBd_subset T)
    exact GM07.CurvesHomotopicIn.trans
      (curves_homotopic_in_of_disc hT hTavoid hFT hBT ((hf0 i).trans hc0.symm) ((hf1 i).trans hc1.symm))
      (curves_homotopic_in_of_disc (hM i) hMavoid (hB.symm ▸ hSideCell.trans (hCell i))
        ((hGR i).symm ▸ hLM i) (hc0.trans (hg0 i).symm) (hc1.trans (hg1 i).symm))

/-- A grounded cycle in a single-edge collar has a literal enclosed
disc with the same vertex set inside it. The entire vortex is still
inside if it lay inside the grounded trace. -/
theorem exists_literal_disc [T2Space S] (hS : IsClosedSurface S)
    (C : R.GroundedCycle) (hOne : ∀ i, (C.path i).length = 1)
    {D : Set S} (hD : IsClosedDisc D) (hDR : D ⊆ R.rendition.disk)
    (hTrace : discBd D = C.trace) (hVortex : R.vortex ⊆ D)
    (L M : Fin C.blocks → Set S)
    (hL : ∀ i, IsLineWithEnds (L i) (R.point (C.junction i)) (R.point (C.junction (C.next i))))
    (hLMeet : Pairwise fun i j => L i ∩ L j ⊆
      {R.point (C.junction i), R.point (C.junction (C.next i))} ∩
      {R.point (C.junction j), R.point (C.junction (C.next j))})
    (hM : ∀ i, IsClosedDisc (M i))
    (hMR : ∀ i, M i ⊆ R.rendition.disk)
    (hCell : ∀ i, C.cell i ⊆ M i) (hLM : ∀ i, L i ⊆ M i)
    (hAvoid : ∀ i, M i ∩ (range R.point ∪ R.vortex) ⊆
      {R.point (C.junction i), R.point (C.junction (C.next i))}) :
    ∃ E : Set S, IsClosedDisc E ∧ E ⊆ R.rendition.disk ∧ discBd E = (⋃ i, L i) ∧
      R.vortex ⊆ E ∧ R.rendition.dec.discVertices E = R.rendition.dec.discVertices D := by
  have hn : 0 < C.blocks := (by decide : 0 < 2).trans_le C.uses_multiple_cells
  have hSucc (i) : C.next i = finNext hn i := Fin.ext (C.next_eq i)
  have hPoints : Injective (R.point ∘ C.junction) :=
    R.point.injective.comp (junction_injective_of_single_edges C hOne)
  choose g hg hgRange hg0 hg1 using fun i => (hL i).exists_arc
  let G' (i : Fin C.blocks) : Curve S := ⟨g i, (hg i).1⟩
  have hGE i : G' i 0 = (R.point ∘ C.junction) i ∧
      G' i 1 = (R.point ∘ C.junction) (finNext hn i) :=
    ⟨hg0 i, hSucc i ▸ hg1 i⟩
  have hGR (i) : range (G' i) = L i := hgRange i
  have hLabel i : G' i 1 = G' (finNext hn i) 0 := (hGE i).2.trans (hGE _).1.symm
  let γ := concatLoop hn G' hLabel
  have hγ : Injective γ :=
    concatLoop_injective_of_cyclic_arcs hn hPoints G' (fun i => (hg i).2) hGE (by
      intro i j hij
      simpa only [hGR, comp_apply, ← hSucc] using hLMeet hij)
  have hRange : range γ = ⋃ i, L i := by
    change range (concatLoop hn G' hLabel) = ⋃ i, L i
    rw [GM07.range_concatLoop]
    simp only [hGR]
  have hO : IsOArc (⋃ i, L i) := hRange ▸
    (show IsOArc (range γ) from ⟨(γ.continuous.isClosedEmbedding hγ).isEmbedding.toHomeomorph⟩)
  have hU : (⋃ i, L i) ⊆ R.rendition.disk :=
    iUnion_subset fun i => (hLM i).trans (hMR i)
  obtain ⟨E, ⟨hER, hE, hEBd, _⟩, _⟩ := disc_oArc _ _ R.rendition.isDisc hU hO
  have hSame {x : S} (hx : x ∈ range R.point ∪ R.vortex) : x ∈ D ↔ x ∈ E := by
    by_cases h : ∃ i, x = R.point (C.junction i)
    · obtain ⟨i, rfl⟩ := h
      have hInD : R.point (C.junction i) ∈ D := discBd_subset D
        (hTrace.symm ▸ mem_iUnion.mpr ⟨i, (C.arc_ends i).left_mem⟩)
      have hInE : R.point (C.junction i) ∈ E := discBd_subset E
        (hEBd.symm ▸ mem_iUnion.mpr ⟨i, (hL i).left_mem⟩)
      exact ⟨fun _ => hInE, fun _ => hInD⟩
    · have hxEnd i : x ≠ R.point (C.junction i) := fun he => h ⟨i, he⟩
      have hxM (i) : x ∉ M i := by
        intro hm
        rcases hAvoid i ⟨hm, hx⟩ with h | h
        · exact hxEnd _ h
        · exact hxEnd _ h
      exact C.mem_disc_iff_of_literal_arcs hS hOne hD hE hDR hER hTrace
        L M hL hLMeet hEBd hM hMR hCell hLM hx hxEnd hxM
  refine ⟨E, hE, hER, hEBd, fun x hx => (hSame (Or.inr hx)).mp (hVortex hx), ?_⟩
  ext v
  exact (hSame (Or.inl (mem_range_self v))).symm

end TWCylindricalRendition.GroundedCycle

namespace TWCylindricalRendition.Nest

open GraphMinor.GM09 (CyclicPerm)

variable {V : Type} {G : SimpleGraph V} {Ω : CyclicPerm V}
  {R : TWCylindricalRendition (S := S) G Ω}

/-- Replacing every trace by its original graph cycle preserves the
nest. A junction of each inner cycle still lies in the larger disc,
and disjointness of the literal rims forces the same nesting order. -/
theorem exists_literal_discs [T2Space S] (hS : IsClosedSurface S) {n : ℕ}
    (N : R.Nest n) (hOne : ∀ i j, ((N.cycle i).path j).length = 1)
    (L M : ∀ i : Fin n, Fin (N.cycle i).blocks → Set S)
    (hL : ∀ i j, IsLineWithEnds (L i j) (R.point ((N.cycle i).junction j))
      (R.point ((N.cycle i).junction ((N.cycle i).next j))))
    (hLMeet : ∀ i, Pairwise fun j k => L i j ∩ L i k ⊆
      {R.point ((N.cycle i).junction j), R.point ((N.cycle i).junction ((N.cycle i).next j))} ∩
      {R.point ((N.cycle i).junction k), R.point ((N.cycle i).junction ((N.cycle i).next k))})
    (hDisj : Pairwise fun i j => Disjoint (⋃ k, L i k) (⋃ k, L j k))
    (hM : ∀ i j, IsClosedDisc (M i j)) (hMR : ∀ i j, M i j ⊆ R.rendition.disk)
    (hCell : ∀ i j, (N.cycle i).cell j ⊆ M i j) (hLM : ∀ i j, L i j ⊆ M i j)
    (hAvoid : ∀ i j, M i j ∩ (range R.point ∪ R.vortex) ⊆
      {R.point ((N.cycle i).junction j), R.point ((N.cycle i).junction ((N.cycle i).next j))}) :
    ∃ E : Fin n → Set S, StrictMono E ∧
      ∀ i, IsClosedDisc (E i) ∧ E i ⊆ R.rendition.disk ∧ discBd (E i) = (⋃ j, L i j) ∧
        R.vortex ⊆ E i ∧ R.rendition.dec.discVertices (E i) = R.rendition.dec.discVertices (N.disk i) := by
  choose E hE hER hBd hVortex hVertices using fun i =>
    (N.cycle i).exists_literal_disc hS (hOne i) (N.disk_closed i) (N.disk_le i) (N.trace i)
      (N.surrounds i) (L i) (M i) (hL i) (hLMeet i) (hM i) (hMR i) (hCell i) (hLM i) (hAvoid i)
  refine ⟨E, ?_, fun i => ⟨hE i, hER i, hBd i, hVortex i, hVertices i⟩⟩
  intro i j hij
  have hDisBd : Disjoint (discBd (E i)) (discBd (E j)) := by
    rw [hBd i, hBd j]
    exact hDisj hij.ne
  let k : Fin (N.cycle i).blocks := ⟨0, (by decide : 0 < 2).trans_le (N.cycle i).uses_multiple_cells⟩
  let v := (N.cycle i).junction k
  have hvOld : R.point v ∈ discBd (N.disk i) :=
    (N.trace i).symm ▸ mem_iUnion.mpr ⟨k, ((N.cycle i).arc_ends k).left_mem⟩
  have hvNew : R.point v ∈ discBd (E i) :=
    (hBd i).symm ▸ mem_iUnion.mpr ⟨k, (hL i k).left_mem⟩
  have hvjOld : v ∈ R.rendition.dec.discVertices (N.disk j) :=
    N.nested.monotone hij.le (discBd_subset _ hvOld)
  have hvjNew : R.point v ∈ E j := by
    change v ∈ R.rendition.dec.discVertices (E j)
    rwa [hVertices j]
  have hRimIn : discBd (E i) ⊆ discInt (E j) :=
    ((hE j).side (fun x => (hS.2.2 x).isManifoldPoint)
      (GM07.isConnected_of_isOArc (hE i).isOArc_discBd).isPreconnected hDisBd).resolve_right
      (fun h => Set.disjoint_left.mp h hvNew hvjNew)
  obtain ⟨F, ⟨hFj, hF, hFBd, _⟩, _⟩ := disc_oArc (E j) (discBd (E i)) (hE j)
    (hRimIn.trans (discInt_subset _)) (hE i).isOArc_discBd
  obtain ⟨_, _, hUnique⟩ := disc_oArc R.rendition.disk (discBd (E i)) R.rendition.isDisc
    ((discBd_subset _).trans (hER i)) (hE i).isOArc_discBd
  have hEq : E i = F :=
    (hUnique _ (hER i) (hE i) rfl).trans (hUnique F (hFj.trans (hER j)) hF hFBd).symm
  exact lt_of_le_of_ne (hEq.symm ▸ hFj)
    (fun heq => Set.disjoint_left.mp hDisBd hvNew (heq ▸ hvNew))

end TWCylindricalRendition.Nest

end Paper2.Surfaces
