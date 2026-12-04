module

public import Paper2.ExtKNTW18Leaps.BandSplice

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Paper2.ExtKNTW18Leaps
open BoundaryArcs

/-- Identify the first old copy of the shared foot with its outer
copy, keeping the last old copy distinct. -/
def mergeFirstOldFoot {V : Type} (u : V) : Option (Option V) → Option V
  | none => none
  | some none => some u
  | some (some v) => some v

/-- Identifying two copies occurring together in a bag introduces no
new gap traverser. The last old copy remains available for closing the
slit by a separate identification. -/
theorem merge_first_old_foot_arcs {V : Type} {q : ℕ} (u : V)
    (a : BoundaryArcs (Option (Option V)) q) {X : Set (Option (Option V))}
    (hold : some none ∈ X) (houter : some (some u) ∈ X)
    (hmeet : (a.slots (some none) ∩ a.slots (some (some u))).Nonempty) :
    ∃ b : BoundaryArcs (Option V) q,
      (∀ v, a.slots v ⊆ b.slots (mergeFirstOldFoot u v)) ∧
      ∀ j, b.traversers (mergeFirstOldFoot u '' X) j ⊆
        mergeFirstOldFoot u '' a.traversers X j := by
  classical
  obtain ⟨a₀, b₀, hs, hg⟩ := merge_arcs_at_common_slot hmeet
  let b : BoundaryArcs (Option V) q :=
    ⟨fun v => if v = some u then a₀ else a.first (v.map some),
      fun v => if v = some u then b₀ else a.last (v.map some)⟩
  refine ⟨b, ?_, ?_⟩
  · intro v
    rcases v with _ | (_ | v)
    · simp [BoundaryArcs.slots, b, mergeFirstOldFoot]
    · simpa [BoundaryArcs.slots, b, mergeFirstOldFoot] using
        (subset_union_left.trans hs : a.slots (some none) ⊆ arcSlots a₀ b₀)
    · by_cases h : v = u
      · subst v
        simpa [BoundaryArcs.slots, b, mergeFirstOldFoot] using
          (subset_union_right.trans hs : a.slots (some (some u)) ⊆ arcSlots a₀ b₀)
      · simp [BoundaryArcs.slots, b, mergeFirstOldFoot, h]
  · intro j w hw
    by_cases h : w = some u
    · subst w
      have hj : j ∈ arcGaps a₀ b₀ := by simpa [BoundaryArcs.gaps, b] using hw.2
      rcases hg hj with h | h
      · exact ⟨some none, ⟨hold, h⟩, rfl⟩
      · exact ⟨some (some u), ⟨houter, h⟩, rfl⟩
    · obtain ⟨v, hvX, rfl⟩ := hw.1
      rcases v with _ | (_ | v)
      · exact ⟨none, ⟨hvX, by simpa [BoundaryArcs.gaps, b, mergeFirstOldFoot] using hw.2⟩, rfl⟩
      · exact (h rfl).elim
      · have hv : v ≠ u := fun he => h (he ▸ rfl)
        exact ⟨some (some v), ⟨hvX, by
          simpa [BoundaryArcs.gaps, b, mergeFirstOldFoot, hv] using hw.2⟩, rfl⟩

end Paper2.ExtKNTW18Nest
