module

public import Paper2.ExtTW2022.RimCycleDrawing
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.OfFn

public section

namespace Paper2.ExtTW2022

open GraphMinor Paper2.Surfaces Set SimpleGraph Surface

/-- Distinct labels on the darts of a grounded cycle restrict to
distinct labels within and across blocks. -/
theorem grounded_block_lists {S V α : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V} {R : TWCylindricalRendition (S := S) G Ω}
    (C : R.GroundedCycle) (f : G.Dart → α) (hN : (C.cycle.darts.map f).Nodup) :
    (∀ i, ((C.path i).darts.map f).Nodup) ∧
      Pairwise fun i j => ((C.path i).darts.map f).Disjoint ((C.path j).darts.map f) := by
  let P (i : Fin C.blocks) := (C.path i).darts.map f
  have he : List.ofFn P = (List.ofFn fun i => (C.path i).darts).map (List.map f) :=
    List.map_ofFn.symm
  rw [C.cycle_blocks, List.map_flatten, ← he, List.nodup_flatten] at hN
  have hPair := List.pairwise_ofFn.mp hN.2
  exact ⟨fun i => hN.1 (P i) (List.mem_ofFn.mpr ⟨i, rfl⟩), fun i j hij =>
    (lt_or_gt_of_ne hij).elim (fun h => hPair h) (fun h => (hPair h).symm)⟩

/-- A block of a grounded cycle is a path. It can meet junctions and
other blocks only at its ends. -/
theorem grounded_block_path_properties {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : GM09.CyclicPerm V}
    {R : TWCylindricalRendition (S := S) G Ω} (C : R.GroundedCycle) :
    (∀ i, (C.path i).IsPath) ∧
    (∀ i j, C.junction j ∈ (C.path i).support →
      R.point (C.junction j) ∈ ({R.point (C.junction i), R.point (C.junction (C.next i))} : Set S)) ∧
    ∀ ⦃i j⦄, i ≠ j → ∀ ⦃v : V⦄, v ∈ (C.path i).support → v ∈ (C.path j).support →
      R.point v ∈ ({R.point (C.junction i), R.point (C.junction (C.next i))} : Set S) := by
  let start (i : Fin C.blocks) := (C.path i).darts.map (·.fst)
  have hNot (i : Fin C.blocks) : ¬ (C.path i).Nil := fun h => (C.path_nonempty i).ne' h.length_eq_zero
  have hN : (C.cycle.darts.map (·.fst)).Nodup :=
    (C.cycle.map_fst_darts).symm ▸ C.isCycle.nodup_dropLast_support
  obtain ⟨hStartN, hStartDis⟩ := grounded_block_lists C (·.fst) hN
  have hStart (i : Fin C.blocks) : C.junction i ∈ start i := by
    change C.junction i ∈ (C.path i).darts.map (·.fst)
    rw [← (C.path i).cons_tail_eq (hNot i)]
    exact List.mem_cons_self
  have hSupport (i : Fin C.blocks) (v : V) : v ∈ (C.path i).support ↔
      v ∈ start i ∨ v = C.junction (C.next i) := by
    rw [← (C.path i).map_fst_darts_append, List.mem_append, List.mem_singleton]
  have hNext (i : Fin C.blocks) : C.next i ≠ i := by
    intro he
    have hn := C.next_eq i
    rw [he] at hn
    by_cases hi : i.val + 1 < C.blocks
    · rw [Nat.mod_eq_of_lt hi] at hn
      omega
    · have hi' : i.val + 1 = C.blocks := by omega
      rw [hi', Nat.mod_self] at hn
      have hlen := C.uses_multiple_cells
      omega
  have hPath (i : Fin C.blocks) : (C.path i).IsPath := by
    rw [Walk.isPath_def, ← (C.path i).map_fst_darts_append]
    refine (hStartN i).append (List.nodup_singleton _) (List.disjoint_left.mpr fun v hv hEnd => ?_)
    have hv' : v ∈ start (C.next i) := (List.mem_singleton.mp hEnd).symm ▸ hStart (C.next i)
    exact List.disjoint_left.mp (hStartDis (hNext i).symm) hv hv'
  have hJ (i j : Fin C.blocks) (hv : C.junction j ∈ (C.path i).support) :
      R.point (C.junction j) ∈ ({R.point (C.junction i), R.point (C.junction (C.next i))} : Set S) := by
    rcases (hSupport i _).mp hv with hs | he
    · by_cases hij : i = j
      · exact Or.inl (congrArg (R.point ∘ C.junction) hij.symm)
      · exact (List.disjoint_left.mp (hStartDis hij) hs (hStart j)).elim
    · exact Or.inr (congrArg R.point he)
  have hVtx {i j : Fin C.blocks} (hij : i ≠ j) {v : V} (hi : v ∈ (C.path i).support)
      (hj : v ∈ (C.path j).support) :
      R.point v ∈ ({R.point (C.junction i), R.point (C.junction (C.next i))} : Set S) := by
    rcases (hSupport j _).mp hj with hsj | rfl
    · rcases (hSupport i _).mp hi with hsi | hi'
      · exact (List.disjoint_left.mp (hStartDis hij) hsi hsj).elim
      · exact Or.inr (congrArg R.point hi')
    · exact hJ i (C.next j) hi
  exact ⟨hPath, hJ, fun {_ _} h {_} hx hy => hVtx h hx hy⟩

end Paper2.ExtTW2022
