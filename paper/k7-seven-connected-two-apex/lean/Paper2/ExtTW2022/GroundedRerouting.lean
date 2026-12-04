module

public import Paper2.ExtTW2022.RimCycleDrawing
import Paper2.ExtTW2022.GroundedBlockPaths
import Paper2.ExtTW2022.BoundaryOrderTransfer
import Paper2.ExtTW2022.RimCross
import GraphMinor.Compute.Bridge13
import GraphMinor.GM07.CuffLayers
import GraphMinor.GM07.Section2Base
import GraphMinor.GM07.Section5b
import GraphMinor.GM07.StarDisc
import GraphMinor.GM11.Nice73
import GraphMinor.GM11.OArcCircuit
import GraphMinor.GM11.Section6
import GraphMinor.GM12.Section3DiscUniqueness
import GraphMinor.GM17.Strip
import GraphMinor.GM19.RadialExists
import GraphMinor.Surface.Crossing
import GraphMinor.Surface.Epstein
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Finset.Sort

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- An internally rim-disjoint path meets the ambient disc boundary
exactly at its two ends. -/
theorem walkDrawing_inter_rim_of_transaction {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (R : TWCylindricalRendition (S := S) G Ω)
    {a b : V} (p : G.Walk a b) (ha : a ∈ Ω.bar) (hb : b ∈ Ω.bar)
    (hTouch : twWalkVertices p ∩ Ω.bar ⊆ {a, b}) :
    walkDrawing R.rendition.dec.drawing p ∩ discBd R.rendition.disk = {R.point a, R.point b} := by
  let D := R.rendition.dec.drawing
  obtain ⟨hStart, hEnd, _, _, hSupport⟩ := walkDrawing_properties D p
  refine Subset.antisymm ?_ ?_
  · rintro z ⟨hz, hBd⟩
    obtain ⟨v, hv, rfl⟩ := R.rendition.rim_drawing ⟨hBd, hSupport hz⟩
    have hvP : v ∈ twWalkVertices p := by
      rcases mem_walkDrawing D p hz with ⟨w, hw, h⟩ | ⟨e, he, h⟩
      · exact D.point.injective h ▸ hw
      · exact Walk.mem_support_of_mem_edges he ((D.line_vertices e v).mp h)
    rcases hTouch ⟨hvP, hv⟩ with he | he
    · exact Or.inl (congrArg R.point he)
    · exact Or.inr (congrArg R.point he)
  · rintro _ (rfl | rfl)
    · exact ⟨hStart, (show a ∈ R.rendition.dec.boundary R.rendition.disk from R.rendition.rim ▸ ha)⟩
    · exact ⟨hEnd, (show b ∈ R.rendition.dec.boundary R.rendition.disk from R.rendition.rim ▸ hb)⟩

private theorem cycle_neighbor_positions {V : Type} {G : SimpleGraph V} {x a : V}
    {w : G.Walk x x} (hW : w.IsCycle) (hEdge : s(x, a) ∈ w.edges) :
    w.getVert 1 = a ∨ w.getVert (w.length - 1) = a := by
  obtain ⟨i, hi, h⟩ := w.mk_mem_edges_iff_exists.mp hEdge
  rcases (Sym2.mk_eq_mk_iff (p := (w.getVert i, w.getVert (i + 1))) (q := (x, a))).mp h with h | h
  · have he : w.getVert i = w.getVert 0 := (congrArg Prod.fst h).trans w.getVert_zero.symm
    have hi0 : i = 0 := hW.getVert_injOn' (by change i ≤ w.length - 1; omega)
      (by change 0 ≤ w.length - 1; omega) he
    exact Or.inl (by simpa only [hi0, Nat.zero_add] using congrArg Prod.snd h)
  · have he : w.getVert (i + 1) = w.getVert w.length :=
      (congrArg Prod.snd h).trans w.getVert_length.symm
    have hiL : i + 1 = w.length := hW.getVert_injOn
      (by change 1 ≤ i + 1 ∧ i + 1 ≤ w.length; omega)
      (by change 1 ≤ w.length ∧ w.length ≤ w.length; omega) he
    have hi' : i = w.length - 1 := by omega
    have ha : w.getVert i = a := congrArg Prod.fst h
    exact Or.inr (hi' ▸ ha)

private theorem rim_cycle_edge_not_crossed {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (hRim : C.vertices = Ω.bar) {x a b d : V}
    (hEdge : s(x, a) ∈ C.cycle.edges) : ¬ Ω.Crosses x a b d := by
  classical
  intro h
  have ⟨hx, _, hb, hd, _, _⟩ := Compute.crosses_mem_and_ne h
  have hNe : b ≠ x ∧ b ≠ a ∧ d ≠ x ∧ d ≠ a := by
    rcases h with h | h
    · obtain ⟨hxb, _, hxd, hba, _, had, _⟩ := Ω.isClockwise4_iff.mp h
      exact ⟨hxb.symm, hba, hxd.symm, had.symm⟩
    · obtain ⟨hda, _, hdx, hab, _, hbx, _⟩ := Ω.isClockwise4_iff.mp h
      exact ⟨hbx, hab.symm, hdx, hda⟩
  have hxC : x ∈ C.cycle.support := by
    change x ∈ C.vertices
    rwa [hRim]
  let w := C.cycle.rotate x hxC
  have hW : w.IsCycle := C.isCycle.rotate _
  have hSame : ∀ e, e ∈ w.edges ↔ e ∈ C.cycle.edges :=
    fun _ => (C.cycle.rotate_edges x _).perm.mem_iff
  have hPos := cycle_neighbor_positions hW ((hSame _).mpr hEdge)
  have hLocate {v : V} (hv : v ∈ Ω.bar) (hxv : v ≠ x) :
      ∃ i, 0 < i ∧ i < w.length ∧ w.getVert i = v := by
    have hS : v ∈ w.support := by
      apply (C.cycle.mem_support_rotate_iff x _).mpr
      change v ∈ C.vertices
      rwa [hRim]
    obtain ⟨i, hi, hEq⟩ := Walk.mem_support_iff_exists_getVert.mp hS
    refine ⟨i, ?_, ?_, hi⟩
    · by_contra! hn
      rw [show i = 0 by omega, w.getVert_zero] at hi
      exact hxv hi.symm
    · by_contra! hn
      rw [show i = w.length by omega, w.getVert_length] at hi
      exact hxv hi.symm
  obtain ⟨l, hl, hlW, hlb⟩ := hLocate hb hNe.1
  obtain ⟨r, hr, hrW, hrd⟩ := hLocate hd hNe.2.2.1
  have hExclude {i : ℕ} (hil : min l r ≤ i) (hir : i ≤ max l r) :
      w.getVert i ≠ x ∧ w.getVert i ≠ a := by
    have hi : 0 < i ∧ i < w.length := by
      simp only [min_def, max_def] at hil hir
      split_ifs at hil hir <;> omega
    refine ⟨fun he => ?_, fun he => ?_⟩
    · have he' : i = 0 := hW.getVert_injOn' (by change i ≤ w.length - 1; omega)
        (by change 0 ≤ w.length - 1; omega) (he.trans w.getVert_zero.symm)
      omega
    · have hno (j : ℕ) (hj : j < w.length) (hja : w.getVert j = a) (hij : i = j) : False := by
        have hlj : l ≠ j := fun he => hNe.2.1 (hlb.symm.trans ((congrArg w.getVert he).trans hja))
        have hrj : r ≠ j := fun he => hNe.2.2.2 (hrd.symm.trans ((congrArg w.getVert he).trans hja))
        rcases hPos with h₁ | h₂
        · have hj1 := hW.getVert_injOn' (by change j ≤ w.length - 1; omega)
            (by change 1 ≤ w.length - 1; have := hW.three_le_length; omega) (hja.trans h₁.symm)
          simp only [min_def] at hil
          split_ifs at hil <;> omega
        · have hj1 := hW.getVert_injOn' (by change j ≤ w.length - 1; omega)
            (by change w.length - 1 ≤ w.length - 1; omega) (hja.trans h₂.symm)
          simp only [max_def] at hir
          split_ifs at hir <;> omega
      exact hno i hi.2 he rfl
  have hAdj : G.Adj x a := G.mem_edgeSet.mp (C.cycle.edges_subset_edgeSet hEdge)
  have hCut {i j : ℕ} (hij : i ≤ j) (hj : j < w.length)
      (hi : min l r ≤ i) (hLast : j ≤ max l r) :
      ¬ Ω.Crosses x a (w.getVert i) (w.getVert j) := by
    obtain ⟨q, hq, hs⟩ := exists_walk_section w hij hj.le
    apply rim_cycle_walks_do_not_cross C hRim.le hAdj.toWalk q
    · intro e he
      have he' : e = s(x, a) := by simpa [Adj.toWalk] using he
      exact he'.symm ▸ hEdge
    · exact fun e he => (hSame e).mp (hq e he)
    · refine Set.disjoint_left.mpr fun v hv hvq => ?_
      obtain ⟨k, hk, hk', rfl⟩ := (hs v).mp hvq
      have hn := hExclude (hi.trans hk) (hk'.trans hLast)
      have hp : w.getVert k = x ∨ w.getVert k = a := by simpa [twWalkVertices, Adj.toWalk] using hv
      exact hp.elim hn.1 hn.2
  rcases le_total l r with hlr | hrl
  · apply hCut hlr hrW (min_le_left _ _) (le_max_right _ _)
    simpa only [hlb, hrd] using h
  · apply hCut hrl hlW (min_le_right _ _) (le_max_left _ _)
    simpa only [hlb, hrd] using CyclicPerm.Crosses.swap_right Ω h

private theorem rim_vertex_off_trace_has_junction_neighbors {S V : Type}
    [TopologicalSpace S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) (hRim : C.vertices = Ω.bar)
    {x : V} (hx : x ∈ Ω.bar) (hxOff : R.point x ∉ C.trace) :
    ∃ a b : V, R.point a ∈ C.trace ∧ R.point b ∈ C.trace ∧ a ≠ b ∧
      s(x, a) ∈ C.cycle.edges ∧ s(x, b) ∈ C.cycle.edges := by
  have hxC : x ∈ C.cycle.support := by
    change x ∈ C.vertices
    rwa [hRim]
  obtain ⟨e, he, heX⟩ := (C.cycle.mem_support_iff_exists_mem_edges_of_not_nil C.isCycle.not_nil).mp hxC
  obtain ⟨i, hi⟩ := (C.mem_edges_iff e).mp he
  let p := C.path i
  let a := C.junction i
  let b := C.junction (C.next i)
  have hp := (grounded_block_path_properties C).1 i
  have hNonempty : ¬ p.Nil := fun h => (C.path_nonempty i).ne' h.length_eq_zero
  have ha : R.point a ∈ C.trace := mem_iUnion.mpr ⟨i, (C.arc_ends i).left_mem⟩
  have hb : R.point b ∈ C.trace := mem_iUnion.mpr ⟨i, (C.arc_ends i).right_mem⟩
  have hAll : twWalkVertices p ⊆ R.rendition.dec.boundary (C.cell i) := by
    intro v hv
    obtain ⟨f, hf, hfv⟩ := (p.mem_support_iff_exists_mem_edges_of_not_nil hNonempty).mp hv
    let f' : G.edgeSet := ⟨f, p.edges_subset_edgeSet hf⟩
    have hDraw := C.path_in_cell i f' hf ((R.rendition.dec.drawing.line_vertices f' v).mpr hfv)
    have hvR : v ∈ Ω.bar := by
      rw [← hRim]
      exact Walk.mem_support_of_mem_edges ((C.mem_edges_iff f).mpr ⟨i, hf⟩) hfv
    by_contra hNot
    exact R.rendition.rim_nodes hvR (C.cell i) (C.cell_mem i) ⟨hDraw, hNot⟩
  classical
  have hLength : p.length ≤ 2 := by
    have hSub : (↑p.support.toFinset : Set V) ⊆ R.rendition.dec.boundary (C.cell i) :=
      fun v hv => hAll (List.mem_toFinset.mp hv)
    have hCard := ncard_le_ncard hSub
    rw [Set.ncard_coe_finset, List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support] at hCard
    change p.length + 1 ≤ (R.rendition.dec.boundary (C.cell i)).ncard at hCard
    have hSmall := C.cell_small i
    change ¬ 4 ≤ (R.rendition.dec.boundary (C.cell i)).ncard at hSmall
    omega
  have hxP : x ∈ p.support := Walk.mem_support_of_mem_edges hi heX
  obtain ⟨j, hj, hjL⟩ := Walk.mem_support_iff_exists_getVert.mp hxP
  have hjZero : j ≠ 0 := by
    intro h
    rw [h, p.getVert_zero] at hj
    exact hxOff (hj ▸ ha)
  have hjEnd : j ≠ p.length := by
    intro h
    rw [h, p.getVert_length] at hj
    exact hxOff (hj ▸ hb)
  have hp2 : p.length = 2 := by omega
  have hx1 : p.getVert 1 = x := (show j = 1 by omega) ▸ hj
  have hab : a ≠ b := fun h => (Nat.ne_of_lt (show 0 < p.length by omega))
    (hp.getVert_injOn (by change 0 ≤ p.length; omega)
      (by change p.length ≤ p.length; omega) (p.getVert_zero.trans (h.trans p.getVert_length.symm)))
  refine ⟨a, b, ha, hb, hab, (C.mem_edges_iff _).mpr ⟨i, ?_⟩, (C.mem_edges_iff _).mpr ⟨i, ?_⟩⟩
  · refine p.mk_mem_edges_iff_exists.mpr ⟨0, by omega, ?_⟩
    change s(p.getVert 0, p.getVert 1) = s(x, a)
    rw [p.getVert_zero, hx1]
    exact Sym2.eq_swap
  · have hx2 : p.getVert 2 = b := hp2 ▸ p.getVert_length
    exact p.mk_mem_edges_iff_exists.mpr ⟨1, by omega, by simp only [Nat.reduceAdd, hx1, hx2]⟩

/-- A path between two distinct rim vertices meets the virtual trace of a
grounded cycle containing the whole rim, even when either end is internal
to a three-contact block. -/
theorem rim_walk_meets_grounded_rim_trace {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (hRim : C.vertices = Ω.bar) {D : Set S} (hD : IsClosedDisc D)
    (hSub : D ⊆ R.rendition.disk) (hTrace : discBd D = C.trace)
    {x y : V} (hx : x ∈ Ω.bar) (hy : y ∈ Ω.bar) (hxy : x ≠ y) (p : G.Walk x y) :
    (walkDrawing R.rendition.dec.drawing p ∩ C.trace).Nonempty := by
  obtain ⟨hStart, hEnd, hCompact, hConnected, hDraw⟩ := walkDrawing_properties R.rendition.dec.drawing p
  by_cases hX : R.point x ∈ C.trace
  · exact ⟨_, hStart, hX⟩
  by_cases hY : R.point y ∈ C.trace
  · exact ⟨_, hEnd, hY⟩
  obtain ⟨a, b, hA, hB, hab, hxa, hxb⟩ := rim_vertex_off_trace_has_junction_neighbors C hRim hx hX
  have ha : a ∈ Ω.bar := by
    rw [← hRim]
    exact Walk.mem_support_of_mem_edges hxa (Sym2.mem_iff.mpr (Or.inr rfl))
  have hb : b ∈ Ω.bar := by
    rw [← hRim]
    exact Walk.mem_support_of_mem_edges hxb (Sym2.mem_iff.mpr (Or.inr rfl))
  obtain hc | hc | hc := cyclic_crossing_pairing hx hy ha hb hxy hab
    (fun h => hX (h.symm ▸ hA)) (fun h => hX (h.symm ▸ hB))
    (fun h => hY (h.symm ▸ hA)) (fun h => hY (h.symm ▸ hB))
  · have hPairs := (crosses_iff_pairs_cross_on R.rendition.order hx hy ha hb).mp hc
    have hArc : IsOArc C.trace := hTrace ▸ hD.isOArc_discBd
    obtain ⟨z, hz, hz'⟩ := disc_crossing R.rendition.disk (walkDrawing R.rendition.dec.drawing p)
      C.trace _ _ _ _ R.rendition.isDisc (hDraw.trans R.rendition.drawing_le)
      (hTrace ▸ (discBd_subset D).trans hSub) hCompact hArc.isCompact hConnected
      (GM07.isConnected_of_isOArc hArc)
      hStart hEnd hA hB hPairs
    exact ⟨z, hz, hz'⟩
  · exact (rim_cycle_edge_not_crossed C hRim hxa hc).elim
  · exact (rim_cycle_edge_not_crossed C hRim hxb (CyclicPerm.Crosses.swap_right Ω hc)).elim

/-- With more than two paths per level on average, three ordered paths
have the same first contact level. -/
theorem exists_three_paths_with_common_first_level {m n : ℕ} (hSize : 2 * n < m)
    (touch : Fin m → Fin n → Prop) (hTouch : ∀ i, ∃ k, touch i k) :
    ∃ a b c : Fin m, ∃ k : Fin n, a < b ∧ b < c ∧
      (∀ i ∈ ({a, b, c} : Set (Fin m)), touch i k ∧ ∀ l < k, ¬ touch i l) := by
  classical
  have hMin (i : Fin m) : ∃ k, touch i k ∧ ∀ l < k, ¬ touch i l := by
    obtain ⟨k, hk, hMin⟩ := wellFounded_lt.has_min {k | touch i k} (hTouch i)
    exact ⟨k, hk, fun l hl ht => hMin l ht hl⟩
  choose f hf hFirst using hMin
  obtain ⟨k, hk⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := 2) (by
    simpa [Nat.mul_comm] using hSize)
  let fiber := Finset.univ.filter (fun i => f i = k)
  have hCard : 3 ≤ fiber.card := hk
  let e := fiber.orderEmbOfCardLe hCard
  have hEq (i : Fin 3) : f (e i) = k :=
    (Finset.mem_filter.mp (fiber.orderEmbOfCardLe_mem hCard i)).2
  refine ⟨e 0, e 1, e 2, k, e.strictMono (by decide), e.strictMono (by decide), ?_⟩
  rintro i (rfl | rfl | rfl)
  · exact ⟨hEq 0 ▸ hf _, hEq 0 ▸ hFirst _⟩
  · exact ⟨hEq 1 ▸ hf _, hEq 1 ▸ hFirst _⟩
  · exact ⟨hEq 2 ▸ hf _, hEq 2 ▸ hFirst _⟩

/-- If two flanking paths start on opposite sides of a proper chord,
one of their chosen contacts is on the side opposite the inner point. -/
theorem exists_flank_contact_separated_by_chord {S : Type} [TopologicalSpace S] [T2Space S]
    {E W A B : Set S} (hE : IsClosedDisc E) {x y u w : S}
    (hW : IsLineWithEnds W x y) (hWE : W ⊆ E) (hWB : W ∩ discBd E = {x, y})
    (hCross : PairsCrossOn (discBd E) x y u w)
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAE : A ⊆ E \ W) (hBE : B ⊆ E \ W)
    (hu : u ∈ A) (hw : w ∈ B) {a b v : S} (ha : a ∈ A) (hb : b ∈ B) (hv : v ∈ E \ W) :
    ∃ z ∈ ({a, b} : Set S), z ∉ W ∧
      ∀ X : Set S, IsPreconnected X → X ⊆ E \ W → v ∈ X → z ∉ X := by
  obtain ⟨_, huBd, _, hwBd, hxy, _, hxu, hxw, hyu, hyw, hOpp⟩ := hCross
  obtain ⟨C₁, C₂, D₁, D₂, _, hC, _, _, hU, hI, hB₁, hB₂, hD⟩ :=
    disc_iArc E W x y hE hWE hxy hW hWB
  have hStay {X : Set S} (hX : IsPreconnected X) (hXE : X ⊆ E \ W)
      {s : S} (hs : s ∈ X) : X ⊆ D₁ ∨ X ⊆ D₂ := by
    have hh : connectedComponentIn (E \ W) s ∈ componentsIn (E \ W) := ⟨s, hXE hs, rfl⟩
    have hSub := hX.subset_connectedComponentIn hs hXE
    rw [hD] at hh
    rcases hh with he | he
    · exact Or.inl ((he ▸ hSub).trans sdiff_subset)
    · exact Or.inr ((he ▸ hSub).trans sdiff_subset)
  have hU' : u ∈ discBd E \ {x, y} := ⟨huBd, fun h => h.elim hxu.symm hyu.symm⟩
  have hW' : w ∈ discBd E \ {x, y} := ⟨hwBd, fun h => h.elim hxw.symm hyw.symm⟩
  have hCu : connectedComponentIn (discBd E \ {x, y}) u ∈ {C₁, C₂} :=
    hC ▸ (show connectedComponentIn (discBd E \ {x, y}) u ∈ componentsIn (discBd E \ {x, y})
      from ⟨u, hU', rfl⟩)
  have hCw : connectedComponentIn (discBd E \ {x, y}) w ∈ {C₁, C₂} :=
    hC ▸ (show connectedComponentIn (discBd E \ {x, y}) w ∈ componentsIn (discBd E \ {x, y})
      from ⟨w, hW', rfl⟩)
  have hForce₁ {X : Set S} (hX : IsPreconnected X) (hXE : X ⊆ E \ W)
      {s : S} (hs : s ∈ X) (hs₁ : s ∈ D₁) : X ⊆ D₁ :=
    (hStay hX hXE hs).resolve_right (fun h => (hXE hs).2 (hI ▸ ⟨hs₁, h hs⟩))
  have hForce₂ {X : Set S} (hX : IsPreconnected X) (hXE : X ⊆ E \ W)
      {s : S} (hs : s ∈ X) (hs₂ : s ∈ D₂) : X ⊆ D₂ :=
    (hStay hX hXE hs).resolve_left (fun h => (hXE hs).2 (hI ▸ ⟨h hs, hs₂⟩))
  have hPt₁ {s : S} (hs : s ∈ C₁) : s ∈ D₁ := discBd_subset _ (hB₁.symm ▸ Or.inl hs)
  have hPt₂ {s : S} (hs : s ∈ C₂) : s ∈ D₂ := discBd_subset _ (hB₂.symm ▸ Or.inl hs)
  have hSides : (a ∈ D₁ ∧ b ∈ D₂) ∨ (a ∈ D₂ ∧ b ∈ D₁) := by
    rcases hCu with he | he
    · have hf := hCw.resolve_left (fun hf => hOpp (he.trans hf.symm))
      exact Or.inl ⟨hForce₁ hA hAE hu (hPt₁ (he ▸ mem_connectedComponentIn hU')) ha,
        hForce₂ hB hBE hw (hPt₂ (hf ▸ mem_connectedComponentIn hW')) hb⟩
    · have hf := hCw.resolve_right (fun hf => hOpp (he.trans hf.symm))
      exact Or.inr ⟨hForce₂ hA hAE hu (hPt₂ (he ▸ mem_connectedComponentIn hU')) ha,
        hForce₁ hB hBE hw (hPt₁ (hf ▸ mem_connectedComponentIn hW')) hb⟩
  have hFrom₁ (hv₁ : v ∈ D₁) {z : S} (hz₂ : z ∈ D₂) (hzW : z ∉ W)
      (X : Set S) (hX : IsPreconnected X) (hXE : X ⊆ E \ W) (hvX : v ∈ X) : z ∉ X :=
    fun hzX => hzW (hI ▸ ⟨hForce₁ hX hXE hvX hv₁ hzX, hz₂⟩)
  have hFrom₂ (hv₂ : v ∈ D₂) {z : S} (hz₁ : z ∈ D₁) (hzW : z ∉ W)
      (X : Set S) (hX : IsPreconnected X) (hXE : X ⊆ E \ W) (hvX : v ∈ X) : z ∉ X :=
    fun hzX => hzW (hI ▸ ⟨hz₁, hForce₂ hX hXE hvX hv₂ hzX⟩)
  rcases (hU.symm ▸ hv.1 : v ∈ D₁ ∪ D₂) with hv₁ | hv₂
  · rcases hSides with h | h
    · exact ⟨b, Or.inr rfl, (hBE hb).2, hFrom₁ hv₁ h.2 (hBE hb).2⟩
    · exact ⟨a, Or.inl rfl, (hAE ha).2, hFrom₁ hv₁ h.1 (hAE ha).2⟩
  · rcases hSides with h | h
    · exact ⟨a, Or.inl rfl, (hAE ha).2, hFrom₂ hv₂ h.1 (hAE ha).2⟩
    · exact ⟨b, Or.inr rfl, (hBE hb).2, hFrom₂ hv₂ h.2 (hBE hb).2⟩

/-- A line with ends outside an open disc and finitely many boundary
contacts meets the open disc in the interiors of finitely many chords. -/
theorem exists_chords_of_finite_line_contacts {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {D W : Set S} {x y : S} (hD : IsClosedDisc D)
    (hW : IsLineWithEnds W x y) (hx : x ∉ discInt D) (hy : y ∉ discInt D)
    (hFinite : (W ∩ discBd D).Finite) :
    ∃ (I : Type) (_ : Finite I) (L : I → Set S) (a b : I → S),
      (∀ i, a i ≠ b i ∧ IsLineWithEnds (L i) (a i) (b i) ∧
        L i ⊆ W ∧ L i ∩ discBd D = {a i, b i}) ∧
      (Pairwise fun i j => Disjoint (L i \ discBd D) (L j)) ∧
      discInt D ∩ W ⊆ ⋃ i, L i := by
  classical
  obtain ⟨f, hf0, hf1⟩ := hW
  let g (t : unitInterval) : S := (f t).val
  change g 0 = x at hf0
  change g 1 = y at hf1
  have hCont : Continuous g := continuous_subtype_val.comp f.continuous
  have hInj : Function.Injective g := Subtype.val_injective.comp f.injective
  have hRange : range g = W := by
    refine Subset.antisymm (fun p ⟨t, ht⟩ => ht ▸ (f t).property) ?_
    intro p hp
    exact ⟨f.symm ⟨p, hp⟩, by simp [g]⟩
  let Y := g ⁻¹' discBd D
  have hImage : g '' Y ⊆ W ∩ discBd D := by
    rintro p ⟨t, ht, rfl⟩
    exact ⟨hRange ▸ mem_range_self t, ht⟩
  have hY : Y.Finite := (hFinite.subset hImage).of_finite_image hInj.injOn
  let : Finite Y := hY.to_subtype
  let I := {z : Y × Y | z.1.val < z.2.val ∧ g '' Ioo z.1.val z.2.val ⊆ discInt D}
  let L (i : I) := g '' Icc i.val.1.val i.val.2.val
  let a (i : I) := g i.val.1.val
  let b (i : I) := g i.val.2.val
  refine ⟨I, inferInstance, L, a, b, ?_, ?_, ?_⟩
  · intro i
    have hi := i.property.1
    refine ⟨hInj.ne hi.ne, GM07.isLineWithEnds_image_Icc_of_injOn hCont hi hInj.injOn,
      (image_subset_range _ _).trans hRange.subset, ?_⟩
    refine Subset.antisymm ?_ ?_
    · rintro p ⟨⟨t, ht, rfl⟩, hBd⟩
      rcases ht.1.lt_or_eq with hl | hl
      · rcases ht.2.lt_or_eq with hr | hr
        · exact ((i.property.2 ⟨t, ⟨hl, hr⟩, rfl⟩).2 hBd).elim
        · exact Or.inr (congrArg g hr)
      · exact Or.inl (congrArg g hl.symm)
    · rintro p (hp | hp)
      · change p = g i.val.1.val at hp
        exact hp.symm ▸ ⟨⟨_, ⟨le_rfl, hi.le⟩, rfl⟩, i.val.1.property⟩
      · change p = g i.val.2.val at hp
        exact hp.symm ▸ ⟨⟨_, ⟨hi.le, le_rfl⟩, rfl⟩, i.val.2.property⟩
  · intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro p ⟨⟨t, hti, rfl⟩, hp⟩ ⟨s, hsj, hs⟩
    have he : s = t := hInj hs
    subst s
    have hStrict (k : I) (ht : t ∈ Icc k.val.1.val k.val.2.val) :
        t ∈ Ioo k.val.1.val k.val.2.val := by
      refine ⟨ht.1.lt_of_ne (fun h => hp (h ▸ k.val.1.property)),
        ht.2.lt_of_ne (fun h => hp (h.symm ▸ k.val.2.property))⟩
    have hi := hStrict i hti
    have hj := hStrict j hsj
    have hl (i j : I) (hi : t ∈ Ioo i.val.1.val i.val.2.val)
        (hj : t ∈ Ioo j.val.1.val j.val.2.val) : i.val.1.val ≤ j.val.1.val := by
      by_contra! h
      exact (j.property.2 ⟨_, ⟨h, hi.1.trans hj.2⟩, rfl⟩).2
        i.val.1.property
    have hr (i j : I) (hi : t ∈ Ioo i.val.1.val i.val.2.val)
        (hj : t ∈ Ioo j.val.1.val j.val.2.val) : i.val.2.val ≤ j.val.2.val := by
      by_contra! h
      exact (i.property.2 ⟨_, ⟨hi.1.trans hj.2, h⟩, rfl⟩).2 j.val.2.property
    exact hij (Subtype.ext (Prod.ext (Subtype.ext ((hl i j hi hj).antisymm (hl j i hj hi)))
      (Subtype.ext ((hr i j hi hj).antisymm (hr j i hj hi)))))
  · rintro p ⟨hp, hpW⟩
    have hp' : p ∈ range g := hRange.symm ▸ hpW
    obtain ⟨t, rfl⟩ := hp'
    have hLeft : (Y ∩ Iic t).Nonempty := by
      by_contra h
      have hOff : Disjoint (g '' Icc 0 t) (discBd D) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨s, hs, rfl⟩ hBd
        exact h ⟨s, hBd, hs.2⟩
      rcases hD.side (fun p => (hS.2.2 p).isManifoldPoint)
        (isPreconnected_Icc.image _ hCont.continuousOn) hOff with hIn | hOut
      · exact hx (hf0 ▸ hIn ⟨0, ⟨le_rfl, unitInterval.nonneg'⟩, rfl⟩)
      · exact Set.disjoint_left.mp hOut ⟨t, ⟨unitInterval.nonneg', le_rfl⟩, rfl⟩ hp.1
    have hRight : (Y ∩ Ici t).Nonempty := by
      by_contra h
      have hOff : Disjoint (g '' Icc t 1) (discBd D) := by
        refine Set.disjoint_left.mpr ?_
        rintro _ ⟨s, hs, rfl⟩ hBd
        exact h ⟨s, hBd, hs.1⟩
      rcases hD.side (fun p => (hS.2.2 p).isManifoldPoint)
        (isPreconnected_Icc.image _ hCont.continuousOn) hOff with hIn | hOut
      · exact hy (hf1 ▸ hIn ⟨1, ⟨unitInterval.le_one', le_rfl⟩, rfl⟩)
      · exact Set.disjoint_left.mp hOut ⟨t, ⟨le_rfl, unitInterval.le_one'⟩, rfl⟩ hp.1
    obtain ⟨l, hl, hMax⟩ := Set.exists_max_image (Y ∩ Iic t) id (hY.inter_of_left _) hLeft
    obtain ⟨r, hr, hMin⟩ := Set.exists_min_image (Y ∩ Ici t) id (hY.inter_of_left _) hRight
    have hlt : l < t := lt_of_le_of_ne hl.2 (fun h => hp.2 (h ▸ hl.1))
    have htr : t < r := lt_of_le_of_ne hr.2 (fun h => hp.2 (h.symm ▸ hr.1))
    have hOff : Disjoint (g '' Ioo l r) (discBd D) := by
      refine Set.disjoint_left.mpr ?_
      rintro _ ⟨s, hs, rfl⟩ hBd
      rcases le_total s t with h | h
      · exact hs.1.not_ge (hMax s ⟨hBd, h⟩)
      · exact hs.2.not_ge (hMin s ⟨hBd, h⟩)
    have hIn : g '' Ioo l r ⊆ discInt D :=
      (hD.side (fun p => (hS.2.2 p).isManifoldPoint)
        (isPreconnected_Ioo.image _ hCont.continuousOn) hOff).resolve_right
        (fun h => Set.disjoint_left.mp h ⟨t, ⟨hlt, htr⟩, rfl⟩ hp.1)
    let i : I := ⟨(⟨l, hl.1⟩, ⟨r, hr.1⟩), hlt.trans htr, hIn⟩
    exact mem_iUnion.mpr ⟨i, ⟨t, ⟨hlt.le, htr.le⟩, rfl⟩⟩

/-- Cut a closed disc by finitely many chords whose interiors miss each
other, keeping the subdisc containing a prescribed interior point.
Only chords and the old boundary contribute to the new boundary. -/
theorem exists_disc_after_chord_cuts {S I : Type} [TopologicalSpace S] [T2Space S] [Finite I]
    (hS : IsClosedSurface S) {D : Set S} (hD : IsClosedDisc D)
    (L : I → Set S) (a b : I → S) (hNe : ∀ i, a i ≠ b i)
    (hL : ∀ i, IsLineWithEnds (L i) (a i) (b i))
    (hContact : ∀ i, L i ∩ discBd D = {a i, b i})
    (hDis : Pairwise fun i j => Disjoint (L i \ discBd D) (L j))
    {v : S} (hv : v ∈ discInt D) (hvL : ∀ i, v ∉ L i) :
    ∃ F : Set S, IsClosedDisc F ∧ F ⊆ D ∧ v ∈ discInt F ∧
      discBd F ⊆ discBd D ∪ ⋃ i, L i ∧ ∀ i, Disjoint (discInt F) (L i) := by
  classical
  let : Fintype I := Fintype.ofFinite I
  let old (K : Finset I) := discBd D ∪ ⋃ i ∈ K, L i
  have hOld (K : Finset I) (k : I) : old K ⊆ old (insert k K) := by
    rintro p (hp | hp)
    · exact Or.inl hp
    · obtain ⟨i, hi, hp⟩ := mem_iUnion₂.mp hp
      exact Or.inr (mem_iUnion₂.mpr ⟨i, Finset.mem_insert_of_mem hi, hp⟩)
  have hBuild (K : Finset I) : ∃ F : Set S, IsClosedDisc F ∧ F ⊆ D ∧ v ∈ discInt F ∧
      discBd F ⊆ old K ∧ ∀ i ∈ K, Disjoint (discInt F) (L i) := by
    induction K using Finset.induction_on with
    | empty => exact ⟨D, hD, subset_rfl, hv, subset_union_left, by simp⟩
    | @insert k K hk ih =>
      obtain ⟨F, hF, hFD, hvF, hBdF, hOffF⟩ := ih
      have hEnd (p : S) (hp : p ∈ ({a k, b k} : Set S)) :
          p ∈ discBd D := ((hContact k).symm ▸ hp).2
      have hCut : Disjoint (L k \ {a k, b k}) (discBd F) := by
        refine Set.disjoint_left.mpr fun p hp hB => ?_
        have hpD : p ∉ discBd D := fun h => hp.2 (hContact k ▸ ⟨hp.1, h⟩)
        rcases hBdF hB with h | h
        · exact hpD h
        · obtain ⟨i, hi, h⟩ := mem_iUnion₂.mp h
          exact Set.disjoint_left.mp (hDis (show k ≠ i from fun he => hk (he.symm ▸ hi))) ⟨hp.1, hpD⟩ h
      rcases hF.side (fun z => (hS.2.2 z).isManifoldPoint) (hL k).isPreconnected_diff hCut
        with hInF | hNotF
      · have hLF : L k ⊆ F := (hL k).subset_closure_diff.trans
          (closure_minimal (hInF.trans (discInt_subset _)) hF.isClosed)
        have hContactF : L k ∩ discBd F = {a k, b k} := by
          refine Subset.antisymm (fun p hp => Classical.byContradiction fun h =>
            (hInF ⟨hp.1, h⟩).2 hp.2) ?_
          intro p hp
          have hpL : p ∈ L k := (show p ∈ L k ∩ discBd D from (hContact k).symm ▸ hp).1
          refine ⟨hpL, ?_⟩
          by_contra hpB
          exact (discInt_mono (fun z => (hS.2.2 z).isManifoldPoint) hF hFD
            ⟨hLF hpL, hpB⟩).2 (hEnd p hp)
        obtain ⟨F₁, F₂, A₁, A₂, _, _, hAB, _, hF₁, hF₂, hU, _, hB₁, hB₂, _, _⟩ :=
          GM07.disc_split hF hLF (hNe k) (hL k) hContactF
        have hTake (J A : Set S) (hJ : IsClosedDisc J) (hJF : J ⊆ F)
            (hJA : discBd J = A ∪ L k) (hA : A ⊆ discBd F) (hvJ : v ∈ J) :
            J ⊆ D ∧ v ∈ discInt J ∧ discBd J ⊆ old (insert k K) ∧
              ∀ i ∈ insert k K, Disjoint (discInt J) (L i) := by
          have hvJ' : v ∈ discInt J :=
            ⟨hvJ, fun h => (hJA ▸ h).elim (fun ha => hvF.2 (hA ha)) (hvL k)⟩
          have hB : discBd J ⊆ old (insert k K) := by
            rw [hJA]
            exact union_subset (hA.trans (hBdF.trans (hOld K k)))
              (fun p hp => Or.inr (mem_iUnion₂.mpr ⟨k, Finset.mem_insert_self _ _, hp⟩))
          refine ⟨hJF.trans hFD, hvJ', hB, fun i hi => ?_⟩
          rcases Finset.mem_insert.mp hi with he | hiK
          · subst i
            exact Set.disjoint_left.mpr fun _ hu hL' => hu.2 (hJA.symm ▸ Or.inr hL')
          · exact (hOffF i hiK).mono_left (discInt_mono
              (fun z => (hS.2.2 z).isManifoldPoint) hJ hJF)
        rcases (hU.symm ▸ hvF.1 : v ∈ F₁ ∪ F₂) with h | h
        · exact ⟨F₁, hF₁, hTake F₁ A₁ hF₁ (hU ▸ subset_union_left) hB₁
            (hAB ▸ subset_union_left) h⟩
        · exact ⟨F₂, hF₂, hTake F₂ A₂ hF₂ (hU ▸ subset_union_right) hB₂
            (hAB ▸ subset_union_right) h⟩
      · refine ⟨F, hF, hFD, hvF, hBdF.trans (hOld K k), fun i hi => ?_⟩
        rcases Finset.mem_insert.mp hi with he | hiK
        · subst i
          refine Set.disjoint_left.mpr fun p hp hpL => ?_
          by_cases h : p ∈ ({a k, b k} : Set S)
          · exact (discInt_mono (fun z => (hS.2.2 z).isManifoldPoint) hF hFD hp).2 (hEnd p h)
          · exact Set.disjoint_left.mp hNotF ⟨hpL, h⟩ hp.1
        · exact hOffF i hiK
  obtain ⟨F, hF, hFD, hvF, hBdF, hOffF⟩ := hBuild Finset.univ
  exact ⟨F, hF, hFD, hvF, hBdF.trans (union_subset_union_right _
    (fun p hp => by obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hp; exact mem_iUnion.mpr ⟨i, hi⟩)),
    fun i => hOffF i (Finset.mem_univ _)⟩

/-- The side of a transaction path containing the inner nest can be kept
while a point on the opposite side is discarded. The chords partition
the part of the transaction path in the open disc. -/
theorem exists_inward_disc_of_chord_separation {S I : Type}
    [TopologicalSpace S] [T2Space S] [Finite I]
    (hS : IsClosedSurface S) {D W K : Set S} (hD : IsClosedDisc D)
    (L : I → Set S) (a b : I → S) (hNe : ∀ i, a i ≠ b i)
    (hL : ∀ i, IsLineWithEnds (L i) (a i) (b i))
    (hContact : ∀ i, L i ∩ discBd D = {a i, b i})
    (hDis : Pairwise fun i j => Disjoint (L i \ discBd D) (L j))
    (hLW : ∀ i, L i ⊆ W) (hCover : discInt D ∩ W ⊆ ⋃ i, L i)
    (hK : IsPreconnected K) (hKI : K ⊆ discInt D) (hKW : Disjoint K W)
    {v z : S} (hv : v ∈ K) (hz : z ∉ W)
    (hSep : ∀ A : Set S, IsPreconnected A → A ⊆ D \ W → v ∈ A → z ∉ A) :
    ∃ F : Set S, IsClosedDisc F ∧ F ⊆ D ∧ K ⊆ discInt F ∧ z ∉ F ∧
      discBd F ⊆ discBd D ∪ ⋃ i, L i := by
  have hvW : v ∉ W := Set.disjoint_left.mp hKW hv
  obtain ⟨F, hF, hFD, hvF, hB, hOff⟩ := exists_disc_after_chord_cuts hS hD L a b
    hNe hL hContact hDis (hKI hv) (fun i hp => hvW (hLW i hp))
  have hKf : K ⊆ discInt F := by
    have hKOff : Disjoint K (discBd F) := by
      refine Set.disjoint_left.mpr fun p hp hpB => ?_
      rcases hB hpB with hpD | hpL
      · exact (hKI hp).2 hpD
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hpL
        exact Set.disjoint_left.mp hKW hp (hLW i hi)
    exact (hF.side (fun p => (hS.2.2 p).isManifoldPoint) hK hKOff).resolve_right
      (fun h => Set.disjoint_left.mp h hv hvF.1)
  have hInt : discInt F ⊆ F \ W := by
    refine fun p hp => ⟨hp.1, fun h => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hCover
      ⟨discInt_mono (fun p => (hS.2.2 p).isManifoldPoint) hF hFD hp, h⟩)
    exact Set.disjoint_left.mp (hOff i) hp hi
  have hPre := hF.isPreconnected_discInt.subset_closure hInt
    (sdiff_subset.trans hF.subset_closure_discInt)
  exact ⟨F, hF, hFD, hKf, fun h => hSep _ hPre (sdiff_subset_sdiff_left hFD)
    ⟨hvF.1, hvW⟩ ⟨h, hz⟩, hB⟩

/-- The three-path inward reroute at the level of drawn curves. The new
disc keeps the inner set and omits one of the original boundary
contacts, so that contact can certify strict node loss. -/
theorem exists_inward_disc_of_flanking_transactions {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {E D W A B K : Set S}
    (hE : IsClosedDisc E) (hD : IsClosedDisc D) (hDE : D ⊆ E)
    {x y u w : S} (hW : IsLineWithEnds W x y) (hWE : W ⊆ E)
    (hWB : W ∩ discBd E = {x, y}) (hCross : PairsCrossOn (discBd E) x y u w)
    (hA : IsPreconnected A) (hB : IsPreconnected B) (hAE : A ⊆ E \ W) (hBE : B ⊆ E \ W)
    (hu : u ∈ A) (hw : w ∈ B) {a b v : S} (ha : a ∈ A) (hb : b ∈ B)
    (haBd : a ∈ discBd D) (hbBd : b ∈ discBd D)
    (hK : IsPreconnected K) (hKI : K ⊆ discInt D) (hKW : Disjoint K W)
    (hv : v ∈ K) (hFinite : (W ∩ discBd D).Finite) :
    ∃ F : Set S, IsClosedDisc F ∧ F ⊆ D ∧ K ⊆ discInt F ∧
      discBd F ⊆ discBd D ∪ W ∧ ∃ z ∈ ({a, b} : Set S), z ∈ discBd D ∧ z ∉ F := by
  have hvW : v ∈ E \ W := ⟨hDE (hKI hv).1, Set.disjoint_left.mp hKW hv⟩
  obtain ⟨z, hz, hzW, hSep⟩ := exists_flank_contact_separated_by_chord hE hW hWE hWB
    hCross hA hB hAE hBE hu hw ha hb hvW
  have hInt := discInt_mono (fun p => (hS.2.2 p).isManifoldPoint) hD hDE
  have hx : x ∉ discInt D := fun h => (hInt h).2 hCross.1
  have hy : y ∉ discInt D := fun h => (hInt h).2 hCross.2.2.1
  obtain ⟨I, hI, L, l, r, hChord, hDis, hCover⟩ :=
    exists_chords_of_finite_line_contacts hS hD hW hx hy hFinite
  let : Finite I := hI
  obtain ⟨F, hF, hFD, hKF, hzF, hBd⟩ := exists_inward_disc_of_chord_separation hS hD
    L l r (fun i => (hChord i).1) (fun i => (hChord i).2.1)
    (fun i => (hChord i).2.2.2) hDis (fun i => (hChord i).2.2.1)
    hCover hK hKI hKW hv hzW (fun X hX hXD => hSep X hX (hXD.trans (sdiff_subset_sdiff_left hDE)))
  refine ⟨F, hF, hFD, hKF, hBd.trans (union_subset_union_right _ (iUnion_subset
    (fun i => (hChord i).2.2.1))), z, hz, ?_, hzF⟩
  rcases hz with rfl | rfl
  · exact haBd
  · exact hbBd

open GraphMinor.GM11 in
/-- A boundary curve deformed into a drawing, within a disc and away
from an interior point, supplies a circuit of the drawing surrounding
that point. The deformed curve may visit vertices and edges repeatedly. -/
theorem exists_inside_circuit_of_boundary_homotopy {S : Type} [TopologicalSpace S] [T2Space S]
    [ConnectedSpace S] (hS : IsClosedSurface S) (Γ : Drawing S)
    {D F : Set S} (hD : IsClosedDisc D) (hF : IsClosedDisc F) (hFD : F ⊆ D)
    {v : S} (hv : v ∈ discInt F) (hU : Γ.U ⊆ D \ {v})
    (e : Circle ≃ₜ discBd F) (φ : C(Circle, S)) (hφ : range φ ⊆ Γ.U)
    (hHom : ClosedCurvesHomotopicIn (D \ {v})
      ⟨fun x => (e x).val, continuous_subtype_val.comp e.continuous⟩ φ) :
    ∃ (Q : Drawing S) (E : Set S), Q.IsCircuit ∧ Q.IsSubdrawing Γ ∧
      IsClosedDisc E ∧ E ⊆ D ∧ discBd E = Q.U ∧ v ∈ discInt E := by
  let W := D \ {v}
  have hMan (x : S) : IsManifoldPoint x := (hS.2.2 x).isManifoldPoint
  have hDne : D ≠ univ := by
    intro h
    obtain ⟨f⟩ := hD.isOArc_discBd
    have hNonempty : (discBd D).Nonempty := ⟨_, (f 1).property⟩
    have hEmpty : discBd D = ∅ := by rw [← GM11.IsClosedDisc.frontier_eq_discBd hS hD, h, frontier_univ]
    exact hNonempty.ne_empty hEmpty
  have hFbd : discBd F ⊆ W := by
    intro z hz
    refine ⟨hFD (Surface.discBd_subset F hz), ?_⟩
    rintro rfl
    exact hv.2 hz
  have hEssential : ¬ ClosedCurveIsNullHomotopicIn W φ := by
    rintro ⟨c, hc, hNull⟩
    have hOff : Disjoint (discBd F) (bd S) :=
      Set.disjoint_left.mpr fun x _ hx => hx (hS.2.2 x)
    obtain ⟨K, hKW, hK, hKbd⟩ := epstein_first hS.isSurface hF.isOArc_discBd hFbd hOff
      ⟨e, c, hc, hHom.trans hNull⟩
    have hUnion : F ∪ K ≠ univ := fun h => hDne (eq_univ_of_univ_subset
      (h ▸ union_subset hFD (hKW.trans sdiff_subset)))
    have heq := GM12.eq_of_discBd_eq_of_union_ne_univ hMan hF hK hKbd.symm hUnion
    exact (hKW (heq ▸ hv.1)).2 rfl
  have hFind : ∃ A : Set S, IsOArc A ∧ A ⊆ Γ.U ∧ ¬ IsNullHomotopicOArcIn W A := by
    by_contra! hAll
    let : LocallyConnectedSpace S := GM11.IsClosedSurface.locallyConnectedSpace hS
    have hNice : IsGammaNice Γ Γ.U :=
      isGammaNice_of_frontier (Drawing.IsSubdrawing.refl Γ) subset_rfl Γ.isClosed_U.frontier_subset
    have hMem (s : unitInterval) : φ (arcParam 1 s) ∈ W := hU (hφ (mem_range_self _))
    let a : W := ⟨φ (arcParam 1 0), hMem 0⟩
    let p : Path a a := ⟨⟨fun s => ⟨φ (arcParam 1 s), hMem s⟩, by fun_prop⟩,
      rfl, Subtype.ext (by simp [a])⟩
    have hp : p.Homotopic (Path.refl a) := loop_homotopic_of_null hS Γ.isClosed_U hNice hU p
      (fun _ => hφ (mem_range_self _)) (fun A hA hSub => hAll A hA (hSub.trans (by
        rintro _ ⟨_, ⟨s, rfl⟩, rfl⟩
        exact hφ (mem_range_self _))))
    exact hEssential ⟨a.val, a.property, closedCurvesHomotopicIn_of_path 1 φ
      (ContinuousMap.const _ a.val) p (Path.refl a) (fun _ => rfl) (fun _ => rfl) hp⟩
  obtain ⟨A, hA, hAΓ, hNonNull⟩ := hFind
  obtain ⟨Q, hQ, hQΓ, hQA⟩ := exists_circuit_of_oArc hA hAΓ
  obtain ⟨H, hH, hDH, _⟩ := Surface.exists_disc_around hMan hD (fun x _ => hS.2.2 x)
    isOpen_univ (subset_univ _)
  have hAD := hAΓ.trans (hU.trans sdiff_subset)
  obtain ⟨E, hEH, hE, hEA⟩ := exists_disc_in_openDisc (GM19.isOpenDisc_discInt hMan hH)
    hA (hAD.trans hDH)
  have hED := GM07.disc_subset_of_bd_in_disc hS hH hD hE hDH
    (hEH.trans (discInt_subset H)) (hEA.symm ▸ hAD)
  have hvE : v ∈ E := by
    by_contra hvE
    exact hNonNull (isNullHomotopicOArcIn_of_subset_disc hA
      (fun z hz => ⟨hED hz, fun he => hvE ((mem_singleton_iff.mp he) ▸ hz)⟩) hE
      (hEA ▸ Surface.discBd_subset E))
  have hvBd : v ∉ discBd E := fun h => (hU (hAΓ (hEA ▸ h))).2 rfl
  exact ⟨Q, E, hQ, hQΓ, hE, hED, hEA.trans hQA.symm, ⟨hvE, hvBd⟩⟩

/-- A small cell admits a side between any two distinct contacts. The
two-contact side is the tie-breaker. The three-contact side avoids the
third contact. In either case its closure meets the drawing vertices
only at its ends. -/
theorem exists_grounded_side_of_contacts {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (R : TWCylindricalRendition (S := S) G Ω)
    {C : Set S} (hC : C ∈ R.rendition.dec.cells) (hSmall : ¬ R.rendition.dec.IsVortex C)
    {a b : V} (ha : a ∈ R.rendition.dec.boundary C) (hb : b ∈ R.rendition.dec.boundary C) (hab : a ≠ b) :
    ∃ A : Set S, (∃ p ∈ discBd C \ {R.point a, R.point b},
        A = connectedComponentIn (discBd C \ {R.point a, R.point b}) p) ∧
      ((R.rendition.dec.boundary C).ncard = 2 → A = R.tieBreaker C) ∧
      Disjoint A (R.point '' R.rendition.dec.boundary C) ∧
      IsLineWithEnds (closure A) (R.point a) (R.point b) ∧
      closure A ∩ range R.point ⊆ {R.point a, R.point b} := by
  classical
  let D := R.rendition.dec
  let X := D.boundary C
  let Y := R.point '' X
  let E : Set S := {R.point a, R.point b}
  let F := discBd C \ E
  have hE : E ⊆ Y := by
    rintro _ (rfl | rfl)
    · exact mem_image_of_mem _ ha
    · exact mem_image_of_mem _ hb
  have hPair : ({a, b} : Set V) ⊆ X := by rintro _ (rfl | rfl) <;> assumption
  have hCardX := ncard_le_ncard hPair
  rw [ncard_pair hab] at hCardX
  have hThree : X.ncard ≤ 3 := by
    change ¬ 4 ≤ X.ncard at hSmall
    omega
  obtain ⟨A₀, A₁, hCom, hDis, _, hL₀, hL₁⟩ :=
    GM07.Net.oArc_components_diff_pair (D.closedDisc C hC).isOArc_discBd
      (show R.point a ∈ discBd C from ha) (show R.point b ∈ discBd C from hb) (R.point.injective.ne hab)
  have hChoose : ∃ A ∈ componentsIn F, (X.ncard = 2 → A = R.tieBreaker C) ∧ Disjoint A Y := by
    by_cases hTwo : X.ncard = 2
    · have hEqX : X = {a, b} := (eq_of_subset_of_ncard_le hPair (by rw [hTwo, ncard_pair hab])).symm
      have hEq : Y = E := by simp [Y, E, hEqX]
      obtain ⟨p, hp, hA⟩ := R.tieBreaker_component C hC hTwo
      change p ∈ discBd C \ Y at hp
      change R.tieBreaker C = connectedComponentIn (discBd C \ Y) p at hA
      rw [hEq] at hp hA
      refine ⟨R.tieBreaker C, ⟨p, hp, hA.symm⟩, fun _ => rfl, ?_⟩
      rw [hEq, hA]
      exact Set.disjoint_left.mpr fun _ ha hE' => (connectedComponentIn_subset _ _ ha).2 hE'
    · have hCardY : Y.ncard = 3 := by
        rw [ncard_image_of_injective _ R.point.injective]
        omega
      have hCard := ncard_inter_add_ncard_sdiff_eq_ncard Y E
      rw [inter_eq_right.mpr hE, hCardY, show E.ncard = 2 from ncard_pair (R.point.injective.ne hab)]
        at hCard
      obtain ⟨p, hp⟩ := ncard_eq_one.mp (show (Y \ E).ncard = 1 by omega)
      have hOne (A : Set S) (hA : A ∈ componentsIn F) (hNot : p ∉ A) : Disjoint A Y := by
        obtain ⟨q, _, rfl⟩ := hA
        refine Set.disjoint_left.mpr fun s hs hy => hNot ?_
        have hsF := connectedComponentIn_subset F q hs
        have he : s = p := mem_singleton_iff.mp (hp ▸ (⟨hy, hsF.2⟩ : s ∈ Y \ E))
        exact he ▸ hs
      have h₀ : A₀ ∈ componentsIn F := by rw [hCom]; exact Or.inl rfl
      have h₁ : A₁ ∈ componentsIn F := by rw [hCom]; exact Or.inr rfl
      by_cases h : p ∈ A₀
      · exact ⟨A₁, h₁, fun h => (hTwo h).elim, hOne _ h₁ (Set.disjoint_left.mp hDis h)⟩
      · exact ⟨A₀, h₀, fun h => (hTwo h).elim, hOne _ h₀ h⟩
  obtain ⟨A, hA, hTie, hNo⟩ := hChoose
  have hAC : A ⊆ F := by
    obtain ⟨p, _, rfl⟩ := hA
    exact connectedComponentIn_subset _ _
  have hL : IsLineWithEnds (A ∪ E) (R.point a) (R.point b) := by
    rw [hCom] at hA
    rcases hA with rfl | rfl <;> assumption
  have hClosure : closure A = A ∪ E := by
    have hEq : (A ∪ E) \ E = A := by
      ext p
      exact ⟨fun ⟨hp, hn⟩ => hp.resolve_right hn, fun hp => ⟨Or.inl hp, (hAC hp).2⟩⟩
    have hDense : A ∪ E ⊆ closure ((A ∪ E) \ E) := hL.subset_closure_diff
    rw [hEq] at hDense
    exact Subset.antisymm (closure_minimal subset_union_left hL.isCompact.isClosed) hDense
  refine ⟨A, ?_, hTie, hNo, hClosure.symm ▸ hL, ?_⟩
  · obtain ⟨p, hp, h⟩ := hA
    exact ⟨p, hp, h.symm⟩
  · rintro _ ⟨hp, v, rfl⟩
    rcases hClosure ▸ hp with h | h
    · exact (Set.disjoint_left.mp hNo h (mem_image_of_mem _ (hAC h).1)).elim
    · exact h

/-- Displacing selected sides of distinct cells gives strips that are
disjoint except at common ends. The strips stay in the prescribed disc
and avoid a prescribed closed obstacle except at their ends. -/
theorem exists_grounded_strips_of_cell_sides {S V I : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] [Finite I] {G : SimpleGraph V}
    (hS : IsClosedSurface S) (D : TWDecomposition S G) (hFinite : D.cells.Finite)
    {B Z : Set S} (hB : IsClosedDisc B) (hZ : IsClosed Z)
    (C L : I → Set S) (x y : I → V) (hC : ∀ i, C i ∈ D.cells)
    (hDistinct : Function.Injective C)
    (hLine : ∀ i, IsLineWithEnds (L i) (D.drawing.point (x i)) (D.drawing.point (y i)))
    (hSide : ∀ i, L i ⊆ discBd (C i))
    (hInside : ∀ i, L i ⊆ B ∧
      L i \ {D.drawing.point (x i), D.drawing.point (y i)} ⊆ discInt B)
    (hPoints : ∀ i, L i ∩ range D.drawing.point ⊆
      {D.drawing.point (x i), D.drawing.point (y i)})
    (hAvoid : ∀ i, L i ∩ Z ⊆ {D.drawing.point (x i), D.drawing.point (y i)}) :
    ∃ T γ : I → Set S,
      (∀ i, IsClosedDisc (T i) ∧ T i ⊆ B ∧
        IsLineWithEnds (γ i) (D.drawing.point (x i)) (D.drawing.point (y i)) ∧
        discBd (T i) = L i ∪ γ i ∧
        (∀ F ∈ D.cells, γ i ∩ F ⊆ {D.drawing.point (x i), D.drawing.point (y i)}) ∧
        (∀ F ∈ D.cells, T i ∩ F ⊆ L i) ∧
        T i ∩ (range D.drawing.point ∪ Z) ⊆ {D.drawing.point (x i), D.drawing.point (y i)}) ∧
      Pairwise fun i j => T i ∩ T j ⊆
        {D.drawing.point (x i), D.drawing.point (y i)} ∩
        {D.drawing.point (x j), D.drawing.point (y j)} := by
  classical
  let endSet (i : I) : Set S := {D.drawing.point (x i), D.drawing.point (y i)}
  let other (i : I) := ⋃ F ∈ D.cells \ {C i}, F
  let fixed (i : I) := ((other i ∪ range D.drawing.point) ∪ Z) ∪ (discInt B)ᶜ
  have hEndLine (i : I) : endSet i ⊆ L i := by
    rintro _ (rfl | rfl)
    · exact (hLine i).left_mem
    · exact (hLine i).right_mem
  have hEndPoint (i : I) : endSet i ⊆ range D.drawing.point := by
    rintro _ (rfl | rfl) <;> exact mem_range_self _
  have hFixedClosed (i : I) : IsClosed (fixed i) :=
    ((((hFinite.subset sdiff_subset).isClosed_biUnion
      fun F hF => (D.closedDisc F hF.1).isClosed).union (finite_range _).isClosed).union hZ).union
       (hB.isOpen_discInt (fun z => (hS.2.2 z).isManifoldPoint)).isClosed_compl
  have hFixed (i : I) : fixed i ∩ L i ⊆ endSet i := by
    rintro p ⟨((hOther | hVertex) | hZ') | hOut, hp⟩
    · obtain ⟨F, hF, hpF⟩ := mem_iUnion₂.mp hOther
      exact hPoints i ⟨hp, D.meet_vertices (hC i) hF.1
        (fun he => hF.2 (mem_singleton_iff.mpr he.symm))
        ⟨discBd_subset _ (hSide i hp), hpF⟩⟩
    · exact hPoints i ⟨hp, hVertex⟩
    · exact hAvoid i ⟨hp, hZ'⟩
    · exact Classical.byContradiction (fun hn => hOut ((hInside i).2 ⟨hp, hn⟩))
  let good (i : I) (P : Set S × Set S) := IsClosedDisc P.1 ∧ P.1 ⊆ B ∧
    IsLineWithEnds P.2 (D.drawing.point (x i)) (D.drawing.point (y i)) ∧
    discBd P.1 = L i ∪ P.2 ∧ L i ∩ P.2 = endSet i ∧ P.1 ∩ C i = L i ∧
    P.1 ∩ fixed i ⊆ endSet i
  have hOne (i : I) {A : Set S} (hA : IsClosed A) (hL : A ∩ L i ⊆ endSet i)
      (hSub : fixed i ⊆ A) :
      ∃ P : Set S × Set S, good i P ∧ P.1 ∩ A ⊆ endSet i := by
    obtain ⟨T, γ, hT, hArc, hBd, hLA, hCell, hTA, _⟩ :=
      GM17.disc_strip hS (D.closedDisc _ (hC i)) (hLine i) (hSide i) hA hL
    have hTB : T ⊆ B := by
      intro p hp
      by_contra hNot
      have hOut : p ∉ discInt B := fun h => hNot h.1
      exact hNot ((hInside i).1 (hEndLine i (hTA ⟨hp, hSub (Or.inr hOut)⟩)))
    exact ⟨(T, γ), ⟨hT, hTB, hArc, hBd, hLA, hCell,
      (inter_subset_inter_right _ hSub).trans hTA⟩, hTA⟩
  let : Fintype I := Fintype.ofFinite I
  have hBuild (K : Finset I) : ∃ P : I → Set S × Set S,
      (∀ i ∈ K, good i (P i)) ∧
      ∀ i ∈ K, ∀ j ∈ K, i ≠ j → (P i).1 ∩ (P j).1 ⊆ endSet i ∩ endSet j := by
    induction K using Finset.induction_on with
    | empty => exact ⟨fun _ => (∅, ∅), by simp, by simp⟩
    | @insert k K hk ih =>
      obtain ⟨P, hGood, hSep⟩ := ih
      let A := fixed k ∪ ⋃ j ∈ K, (P j).1
      have hA : IsClosed A := (hFixedClosed k).union
        (K.finite_toSet.isClosed_biUnion fun j hj => (hGood j hj).1.isClosed)
      have hOld {j : I} (hj : j ∈ K) {p : S} (hp : p ∈ (P j).1) (hpL : p ∈ L k) :
          p ∈ endSet k ∩ endSet j := by
        have hNe : C k ≠ C j := fun h => hk ((hDistinct h).symm ▸ hj)
        have hpCell : p ∈ C k := discBd_subset _ (hSide k hpL)
        have hpFixed : p ∈ fixed j := Or.inl (Or.inl (Or.inl
          (mem_iUnion₂.mpr ⟨C k, ⟨hC k, fun h => hNe (mem_singleton_iff.mp h)⟩, hpCell⟩)))
        have hpEnd : p ∈ endSet j := (hGood j hj).2.2.2.2.2.2 ⟨hp, hpFixed⟩
        exact ⟨hPoints k ⟨hpL, hEndPoint j hpEnd⟩, hpEnd⟩
      have hAL : A ∩ L k ⊆ endSet k := by
        rintro p ⟨hp | hp, hpL⟩
        · exact hFixed k ⟨hp, hpL⟩
        · obtain ⟨j, hj, hp⟩ := mem_iUnion₂.mp hp
          exact (hOld hj hp hpL).1
      obtain ⟨Q, hQ, hQA⟩ := hOne k hA hAL subset_union_left
      have hNew (j : I) (hj : j ∈ K) : Q.1 ∩ (P j).1 ⊆ endSet k ∩ endSet j := by
        rintro p ⟨hpQ, hp⟩
        exact hOld hj hp (hEndLine k (hQA ⟨hpQ, Or.inr (mem_iUnion₂.mpr ⟨j, hj, hp⟩)⟩))
      refine ⟨Function.update P k Q, ?_, ?_⟩
      · intro i hi
        rcases Finset.mem_insert.mp hi with he | hiK
        · subst i
          simpa only [Function.update_self] using hQ
        · have hik : i ≠ k := fun h => hk (h ▸ hiK)
          rw [Function.update_of_ne hik]
          exact hGood i hiK
      · intro i hi j hj hij
        rcases Finset.mem_insert.mp hi with he | hiK
        · subst i
          simp only [Function.update_self, Function.update_of_ne hij.symm]
          exact hNew j ((Finset.mem_insert.mp hj).resolve_left hij.symm)
        · have hik : i ≠ k := fun h => hk (h ▸ hiK)
          rcases Finset.mem_insert.mp hj with he | hjK
          · subst j
            simpa only [Function.update_of_ne hik, Function.update_self, inter_comm] using hNew i hiK
          · have hjk : j ≠ k := fun h => hk (h ▸ hjK)
            rw [Function.update_of_ne hik, Function.update_of_ne hjk]
            exact hSep i hiK j hjK hij
  obtain ⟨P, hGood, hSep⟩ := hBuild Finset.univ
  refine ⟨fun i => (P i).1, fun i => (P i).2, fun i => ?_,
    fun i j h => hSep i (Finset.mem_univ _) j (Finset.mem_univ _) h⟩
  obtain ⟨hT, hTB, hArc, hBd, hLA, hCell, hOff⟩ := hGood i (Finset.mem_univ _)
  have hSub : (P i).2 ⊆ (P i).1 := fun p hp =>
    discBd_subset _ (hBd.symm ▸ Or.inr hp)
  have hOther {F : Set S} (hF : F ∈ D.cells) (hne : F ≠ C i) :
      (P i).1 ∩ F ⊆ endSet i := (inter_subset_inter_right _ (show F ⊆ fixed i from
    fun p hp => Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨F, ⟨hF, hne⟩, hp⟩))))).trans hOff
  refine ⟨hT, hTB, hArc, hBd, fun F hF => ?_, fun F hF => ?_, ?_⟩
  · by_cases he : F = C i
    · subst F
      rintro p ⟨hp, hpC⟩
      change p ∈ endSet i
      rw [← hLA, ← hCell]
      exact ⟨⟨hSub hp, hpC⟩, hp⟩
    · exact (inter_subset_inter_left _ hSub).trans (hOther hF he)
  · by_cases he : F = C i
    · subst F
      exact hCell.subset
    · exact (hOther hF he).trans (hEndLine i)
  · refine (inter_subset_inter_right _ ?_).trans hOff
    rintro p (hp | hp)
    · exact Or.inl (Or.inl (Or.inr hp))
    · exact Or.inl (Or.inr hp)

/-- Preselected cycle blocks with available cell sides give a grounded
trace in the same disc. The construction retains the original walk. -/
theorem exists_groundedCycle_of_cell_sides {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hFinite : R.rendition.dec.cells.Finite)
    {B Z : Set S} (hB : IsClosedDisc B) (hSub : B ⊆ R.rendition.disk) (hZ : IsClosed Z)
    {u : V} (W : G.Walk u u) (hW : W.IsCycle) {m : ℕ} (hm : 2 ≤ m)
    (j : Fin m → V) (next : Fin m → Fin m)
    (hNext : ∀ i, (next i).val = (i.val + 1) % m)
    (P : ∀ i, G.Walk (j i) (j (next i))) (C A : Fin m → Set S)
    (hDecomp : W.darts = (List.ofFn fun i => (P i).darts).flatten)
    (hCell : ∀ i, C i ∈ R.rendition.dec.cells)
    (hSmall : ∀ i, ¬ R.rendition.dec.IsVortex (C i))
    (hDistinct : Function.Injective C)
    (hNodes : ∀ i, j i ∈ R.rendition.dec.nodes)
    (hNonempty : ∀ i, 0 < (P i).length)
    (hEdges : ∀ i e, e.val ∈ (P i).edges → e ∈ R.rendition.dec.cellEdges (C i))
    (hComponent : ∀ i, ∃ p ∈ discBd (C i) \ {R.point (j i), R.point (j (next i))},
      A i = connectedComponentIn (discBd (C i) \ {R.point (j i), R.point (j (next i))}) p)
    (hTwo : ∀ i, (R.rendition.dec.boundary (C i)).ncard = 2 → A i = R.tieBreaker (C i))
    (hThree : ∀ i, (R.rendition.dec.boundary (C i)).ncard = 3 →
      Disjoint (A i) (R.point '' R.rendition.dec.boundary (C i)))
    (hLine : ∀ i, IsLineWithEnds (closure (A i)) (R.point (j i)) (R.point (j (next i))))
    (hInside : ∀ i, closure (A i) ⊆ B ∧
      closure (A i) \ {R.point (j i), R.point (j (next i))} ⊆ discInt B)
    (hPoints : ∀ i, closure (A i) ∩ range R.point ⊆ {R.point (j i), R.point (j (next i))})
    (hAvoid : ∀ i, closure (A i) ∩ Z ⊆ {R.point (j i), R.point (j (next i))}) :
    ∃ E : R.GroundedCycle, E.vertices = twWalkVertices W ∧ E.trace ⊆ B ∧
      E.trace ∩ Z ⊆ R.point '' range j := by
  have hSide (i : Fin m) : closure (A i) ⊆ discBd (C i) := by
    obtain ⟨p, _, hp⟩ := hComponent i
    exact ((R.rendition.dec.closedDisc _ (hCell i)).isOArc_discBd.isCompact.isClosed).closure_subset_iff.mpr
      (hp ▸ (connectedComponentIn_subset _ _).trans sdiff_subset)
  obtain ⟨T, γ, hStrip, hDis⟩ := exists_grounded_strips_of_cell_sides hS R.rendition.dec
    hFinite hB hZ C (fun i => closure (A i)) j (j ∘ next) hCell hDistinct hLine hSide
    hInside hPoints hAvoid
  have hTrace (i : Fin m) : γ i ⊆ T i := fun p hp =>
    discBd_subset _ ((hStrip i).2.2.2.1.symm ▸ Or.inr hp)
  let E : R.GroundedCycle := {
    blocks := m
    uses_multiple_cells := hm
    junction := j
    next := next
    next_eq := hNext
    path := P
    cell := C
    cell_mem := hCell
    cell_small := hSmall
    junction_nodes := hNodes
    path_nonempty := hNonempty
    path_in_cell := hEdges
    consecutive_cells := fun i he => by
      have he' := congrArg Fin.val (hDistinct he)
      rw [hNext i] at he'
      by_cases hi : i.val + 1 < m
      · rw [Nat.mod_eq_of_lt hi] at he'
        omega
      · rw [show i.val + 1 = m by omega, Nat.mod_self] at he'
        omega
    start := u
    cycle := W
    isCycle := hW
    cycle_blocks := hDecomp
    side := A
    side_component := hComponent
    side_two := hTwo
    side_three := hThree
    arc := γ
    arc_ends := fun i => (hStrip i).2.2.1
    arc_off_cells := fun i => (hStrip i).2.2.2.2.1
    shift := by
      intro i
      obtain ⟨hT, hTB, _, hBd, _, hCells, hOff⟩ := hStrip i
      exact ⟨T i, hT, hTB.trans hSub, hBd, hCells, fun _ hp => hOff ⟨hp.1, Or.inl hp.2⟩⟩
    arc_intersections := fun i k hik => (inter_subset_inter (hTrace i) (hTrace k)).trans (hDis hik) }
  refine ⟨E, rfl, ?_, ?_⟩
  · intro p hp
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    exact (hStrip i).2.1 (hTrace i hi)
  · rintro p ⟨hp, hpZ⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hp
    rcases (hStrip i).2.2.2.2.2.2 ⟨hTrace i hi, Or.inr hpZ⟩ with h | h
    · exact ⟨j i, mem_range_self _, h.symm⟩
    · exact ⟨j (next i), mem_range_self _, h.symm⟩

end Paper2.ExtTW2022
