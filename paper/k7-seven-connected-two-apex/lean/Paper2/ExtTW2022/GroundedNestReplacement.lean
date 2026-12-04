module

public import Paper2.ExtTW2022.RimCycleDrawing
import Paper2.ExtTW2022.CollarObstruction

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

/-- Replacing one grounded cycle by a vertex-disjoint inward cycle with
smaller node count gives a lexicographically smaller nest. Earlier
discs only need to be contained in the replacement disc. -/
theorem exists_smallerNest_of_grounded_inward_disc {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    {n : ℕ} (N : R.Nest n) (k : Fin n) (C : R.GroundedCycle) {D : Set S}
    (hD : IsClosedDisc D) (hSub : D ⊆ N.disk k) (hVor : R.vortex ⊆ D)
    (hBd : discBd D = C.trace) (hEarlier : ∀ j < k, N.disk j ⊆ D)
    (hDis : ∀ j ≠ k, Disjoint C.vertices (N.cycle j).vertices)
    (hSize : (R.rendition.dec.nodes ∩ R.rendition.dec.discVertices D).ncard < N.nodeCount k) :
    ∃ N' : R.Nest n, N'.Smaller N := by
  classical
  have hEarlierLt (j : Fin n) (hj : j < k) : N.disk j ⊂ D := by
    apply lt_of_le_of_ne (hEarlier j hj)
    intro he
    let i : Fin C.blocks := ⟨0, by have := C.uses_multiple_cells; omega⟩
    have hOn : R.point (C.junction i) ∈ C.trace :=
      (grounded_trace_vertex_mem_iff C _).mpr (mem_range_self i)
    have hOnJ : R.point (C.junction i) ∈ (N.cycle j).trace :=
      N.trace j ▸ ((congrArg discBd he).symm ▸ (hBd.symm ▸ hOn))
    obtain ⟨l, hEq⟩ := (grounded_trace_vertex_mem_iff (N.cycle j) _).mp hOnJ
    exact Set.disjoint_left.mp (hDis j hj.ne) (junction_mem_cycle C i)
      (hEq ▸ junction_mem_cycle (N.cycle j) l)
  let C' (j : Fin n) := if j = k then C else N.cycle j
  let D' (j : Fin n) := if j = k then D else N.disk j
  have hDC (j : Fin n) : IsClosedDisc (D' j) := by
    by_cases h : j = k
    · simpa only [D', ite_eq_left h] using hD
    · simpa only [D', ite_eq_right h] using N.disk_closed j
  have hDE (j : Fin n) : D' j ⊆ R.rendition.disk := by
    by_cases h : j = k
    · simpa only [D', ite_eq_left h] using hSub.trans (N.disk_le k)
    · simpa only [D', ite_eq_right h] using N.disk_le j
  have hDV (j : Fin n) : R.vortex ⊆ D' j := by
    by_cases h : j = k
    · simpa only [D', ite_eq_left h] using hVor
    · simpa only [D', ite_eq_right h] using N.surrounds j
  have hTrace (j : Fin n) : discBd (D' j) = (C' j).trace := by
    by_cases h : j = k
    · simpa only [C', D', ite_eq_left h] using hBd
    · simpa only [C', D', ite_eq_right h] using N.trace j
  have hDis' : Pairwise (fun i j : Fin n => Disjoint (C' i).vertices (C' j).vertices) := by
    intro i j hij
    rcases eq_or_ne i k with rfl | hi
    · simpa only [C', ite_eq_left rfl, ite_eq_right hij.symm] using hDis j hij.symm
    rcases eq_or_ne j k with rfl | hj
    · simpa only [C', ite_eq_left rfl, ite_eq_right hi] using (hDis i hi).symm
    · simpa only [C', ite_eq_right hi, ite_eq_right hj] using N.disjoint hij
  have hNested : StrictMono D' := by
    intro i j hij
    rcases eq_or_ne i k with rfl | hi
    · simpa only [D', ite_eq_left rfl, ite_eq_right hij.ne'] using lt_of_le_of_lt hSub (N.nested hij)
    rcases eq_or_ne j k with rfl | hj
    · simpa only [D', ite_eq_left rfl, ite_eq_right hi] using hEarlierLt i hij
    · simpa only [D', ite_eq_right hi, ite_eq_right hj] using N.nested hij
  let N' : R.Nest n := ⟨C', D', hDC, hDE, hDV, hTrace, hDis', hNested⟩
  refine ⟨N', k, ?_, ?_⟩
  · simpa only [TWCylindricalRendition.Nest.nodeCount, N', D', ite_eq_left rfl] using hSize
  · intro j hj
    simp only [TWCylindricalRendition.Nest.nodeCount, N', D', ite_eq_right hj.ne]

end Paper2.ExtTW2022
