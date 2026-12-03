module

public import Paper2.Surfaces.TWCollarCells
public import Paper2.Surfaces.TWCropPreparation
public import Paper2.Surfaces.TWCellAssembly
import GraphMinor.GM14.Section8
import GraphMinor.Surface.DiscMerge
import Mathlib.Data.List.OfFn

/-! Literal single-edge cells give grounded cycles with the chosen
traces and the original graph labels. -/

public section

namespace Paper2.Surfaces

open GraphMinor Surface SimpleGraph Set Function GM09

/-- Read the rim order of a decomposition drawn inside a closed disc. -/
theorem TWDecomposition.exists_disc_rendition
    {S V : Type} [TopologicalSpace S] [Finite V] {G : SimpleGraph V}
    (D : TWDecomposition S G) (hS : IsClosedSurface S)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hDraw : D.drawing.support ⊆ Δ)
    (hCells : ∀ C ∈ D.cells, C ⊆ Δ) :
    ∃ (Ω : CyclicPerm V) (R : TWDiscRendition S G Ω), R.dec = D ∧ R.disk = Δ := by
  obtain ⟨Ω,hBar,hOrder⟩ := GM14.exists_natural_order_injOn hΔ.isOArc_discBd
    (Set.toFinite (D.boundary Δ)) D.drawing.point.injective.injOn
    (fun _ hx => hx : MapsTo D.drawing.point (D.boundary Δ) (discBd Δ))
  have hInner (C : Set S) (hC : C ∈ D.cells) : discInt C ⊆ discInt Δ :=
    discInt_mono (fun x => (hS.2.2 x).isManifoldPoint) (D.closedDisc C hC) (hCells C hC)
  refine ⟨Ω,⟨D,Δ,hΔ,hDraw,hCells,hBar,hOrder,?_,?_⟩,rfl,rfl⟩
  · intro x hx C hC h
    have hxB : x ∈ D.boundary Δ := hBar ▸ hx
    exact (hInner C hC h).2 hxB
  · rintro p ⟨hp,hv | he⟩
    · obtain ⟨v,rfl⟩ := hv
      exact ⟨v,hBar.symm ▸ hp,rfl⟩
    · obtain ⟨e,he⟩ := mem_iUnion.mp he
      obtain ⟨C,hC,hLine⟩ := D.edges_in_cells e
      by_cases h : p ∈ range D.drawing.point
      · obtain ⟨v,rfl⟩ := h
        exact ⟨v,hBar.symm ▸ hp,rfl⟩
      · exact ((hInner C hC (hLine ⟨he,h⟩)).2 hp).elim

namespace TWCylindricalRendition

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V} {Ω : CyclicPerm V}
  (R : TWCylindricalRendition (S := S) G Ω)
  {u : V} (C : G.Walk u u)

/-- Index the darts of a walk by its length. -/
@[expose] def dartAt (i : Fin C.length) : G.Dart :=
  C.darts[i.val]'(C.length_darts.symm ▸ i.isLt)

/-- The closed disc trace uses one two-contact cell per cycle edge. The
result uses the supplied cycle itself and preserves every trace arc. -/
theorem exists_groundedCycle_of_edge_traces [T2Space S] (hCycle : C.IsCycle)
    (E : ∀ i : Fin C.length, TWCollarEdge S (R.point (dartAt C i).fst) (R.point (dartAt C i).snd))
    (L : Fin C.length → Set S) (hTrace : ∀ i, (E i).Traces (L i))
    (hCell : ∀ i, (E i).cell ∈ R.rendition.dec.cells)
    (hTwo : ∀ i, (R.rendition.dec.boundary (E i).cell).ncard = 2)
    (hNode : ∀ i, (dartAt C i).fst ∈ R.rendition.dec.nodes)
    (hEdge : ∀ i, R.rendition.dec.drawing.line
      ⟨(dartAt C i).edge,(dartAt C i).edge_mem⟩ ⊆ (E i).cell)
    (hDistinct : Injective fun i => (E i).cell)
    (hRegion : ∀ i, (E i).region ⊆ R.rendition.disk)
    (hOther : ∀ i Δ, Δ ∈ R.rendition.dec.cells → Δ ≠ (E i).cell →
      (E i).region ∩ Δ ⊆ {R.point (dartAt C i).fst,R.point (dartAt C i).snd})
    (hPoints : ∀ i, (E i).region ∩ range R.point ⊆
      {R.point (dartAt C i).fst,R.point (dartAt C i).snd})
    (hMeet : Pairwise fun i j => (E i).region ∩ (E j).region ⊆
      {R.point (dartAt C i).fst,R.point (dartAt C i).snd} ∩
      {R.point (dartAt C j).fst,R.point (dartAt C j).snd})
    (hEnds : ∀ i, IsLineWithEnds (L i) (R.point (dartAt C i).fst) (R.point (dartAt C i).snd))
    (hTie : ∀ i, ∃ p ∈ discBd (E i).cell \ {R.point (dartAt C i).fst,R.point (dartAt C i).snd},
      ∃ T : Set S, IsClosedDisc T ∧ T ⊆ (E i).region ∧
      let A := connectedComponentIn
        (discBd (E i).cell \ {R.point (dartAt C i).fst,R.point (dartAt C i).snd}) p
      (E i).cell ∩ T = closure A ∧ discBd T = closure A ∪ L i ∧
        R.tieBreaker (E i).cell = A) :
    ∃ N : R.GroundedCycle, N.trace = (⋃ i, L i) ∧ N.vertices = twWalkVertices C ∧
      (∀ i, (N.path i).length = 1) ∧
      ∀ Γ, (∀ i, (E i).region ⊆ Γ) → N.FitsCrop Γ := by
  have hLen := (Walk.isCycle_iff_isPath_tail_and_le_length.mp hCycle).2
  let j (i : Fin C.length) := (dartAt C i).fst
  let next (i : Fin C.length) : Fin C.length := ⟨(i.val+1) % C.length,Nat.mod_lt _ (by omega)⟩
  have hNext (i : Fin C.length) : (dartAt C i).snd = j (next i) := by
    simp only [dartAt,j,Walk.snd_darts_getElem,Walk.fst_darts_getElem,
      List.getElem_tail,List.getElem_dropLast]
    change C.support[i.val+1] = C.support[(i.val+1) % C.length]'(by
      rw [Walk.length_support]
      exact (Nat.mod_lt _ (by omega)).trans (Nat.lt_succ_self _))
    by_cases h : i.val+1 < C.length
    · simp only [Nat.mod_eq_of_lt h]
    · have he : i.val+1 = C.length := by omega
      simp only [he,Nat.mod_self,Walk.support_getElem_length,Walk.support_getElem_zero]
  have hNextNe (i : Fin C.length) : i ≠ next i := by
    intro h
    have he := congrArg Fin.val h
    change i.val = (i.val+1) % C.length at he
    by_cases hi : i.val+1 < C.length
    · rw [Nat.mod_eq_of_lt hi] at he
      omega
    · rw [show i.val+1 = C.length by omega,Nat.mod_self] at he
      omega
  let a (i : Fin C.length) : G.Adj (j i) (j (next i)) := hNext i ▸ (dartAt C i).adj
  let sideDomain (i : Fin C.length) := discBd (E i).cell \ {R.point (j i),R.point (j (next i))}
  have hTrace' (i : Fin C.length) : ∃ p ∈ sideDomain i, ∃ T : Set S,
      IsClosedDisc T ∧ T ⊆ (E i).region ∧
      (E i).cell ∩ T = closure (connectedComponentIn (sideDomain i) p) ∧
      discBd T = closure (connectedComponentIn (sideDomain i) p) ∪ L i ∧
      R.tieBreaker (E i).cell = connectedComponentIn (sideDomain i) p := by
    simpa only [sideDomain,j,← hNext] using hTie i
  choose p hp T hT hTsub hTC hTB hChoice using hTrace'
  let side (i : Fin C.length) := connectedComponentIn (sideDomain i) (p i)
  have hDart (i : Fin C.length) : (a i).toWalk.darts = [dartAt C i] := by
    simp only [Adj.toWalk,Walk.darts_cons,Walk.darts_nil,List.cons.injEq,and_true]
    exact Dart.ext _ _ (Prod.ext rfl (hNext i).symm)
  have hStrip (i : Fin C.length) :
      (∀ Δ ∈ R.rendition.dec.cells, T i ∩ Δ ⊆ closure (side i)) ∧
        T i ∩ range R.point ⊆ {R.point (j i),R.point (j (next i))} := by
    constructor
    · intro Δ hΔ
      by_cases h : Δ = (E i).cell
      · subst Δ
        exact (inter_comm _ _).trans (hTC i) |>.subset
      · have hArc : IsLineWithEnds (L i) (R.point (j i)) (R.point (j (next i))) :=
          hNext i ▸ hEnds i
        have hPair := ends_mem_closed_trace_side (hT i) hArc isClosed_closure (hTB i)
        have hOther' := ((inter_subset_inter_left Δ (hTsub i)).trans (hOther i Δ hΔ h))
        exact hOther'.trans (by simpa only [j,← hNext] using hPair)
    · simpa only [j,← hNext] using
        (inter_subset_inter_left (range R.point) (hTsub i)).trans (hPoints i)
  let N : R.GroundedCycle := {
    blocks := C.length
    uses_multiple_cells := by omega
    junction := j
    next := next
    next_eq := fun _ => rfl
    path := fun i => (a i).toWalk
    cell := fun i => (E i).cell
    cell_mem := hCell
    cell_small := fun i h => by
      change 4 ≤ (R.rendition.dec.boundary (E i).cell).ncard at h
      rw [hTwo] at h
      omega
    junction_nodes := hNode
    path_nonempty := fun i => by simp
    path_in_cell := by
      intro i e he
      rw [Walk.edges_eq_map_darts,hDart,List.map_singleton,List.mem_singleton] at he
      have heq : e = ⟨(dartAt C i).edge,(dartAt C i).edge_mem⟩ := Subtype.ext he
      exact heq.symm ▸ hEdge i
    consecutive_cells := fun i h => hNextNe i (hDistinct h)
    start := u
    cycle := C
    isCycle := hCycle
    cycle_blocks := by
      have hList : (List.ofFn (dartAt C)) = C.darts := by
        apply List.ext_getElem
        · simp
        · intro i hi hi'
          rw [List.getElem_ofFn]
          rfl
      have hf (l : List G.Dart) : (l.map fun d => [d]).flatten = l := by
        induction l <;> simp_all
      rw [← hList,← hf (List.ofFn (dartAt C)),List.map_ofFn]
      congr 1
      exact congrArg List.ofFn (funext fun i => (hDart i).symm)
    side := side
    side_component := fun i => ⟨p i,hp i,rfl⟩
    side_two := fun i _ => (hChoice i).symm
    side_three := fun i h => by rw [hTwo] at h; omega
    arc := L
    arc_ends := fun i => hNext i ▸ hEnds i
    arc_off_cells := by
      intro i Δ hΔ
      by_cases h : Δ = (E i).cell
      · subst Δ
        simpa only [j,← hNext,inter_comm] using (hTrace i).1
      · simpa only [j,← hNext] using
          (inter_subset_inter_left Δ (hTrace i).2.1).trans (hOther i Δ hΔ h)
    shift := fun i => ⟨T i,hT i,(hTsub i).trans (hRegion i),hTB i,(hStrip i).1,(hStrip i).2⟩
    arc_intersections := by
      intro i k hik
      simpa only [j,← hNext] using
        (inter_subset_inter (hTrace i).2.1 (hTrace k).2.1).trans (hMeet hik) }
  exact ⟨N,rfl,rfl,fun _ => rfl,fun Γ hΓ =>
    ⟨fun i => (E i).cell_in_region.trans (hΓ i),fun i =>
      ⟨T i,hT i,(hTsub i).trans (hΓ i),hTB i,(hStrip i).1,(hStrip i).2⟩⟩⟩

end TWCylindricalRendition

end Paper2.Surfaces
