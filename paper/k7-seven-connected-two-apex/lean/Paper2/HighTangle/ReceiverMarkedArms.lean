module

public import Paper2.HighTangle.ReceiverPolygonalRegistration
import GraphMinor.GM07.Section5b
import GraphMinor.Surface.DiscGrow

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor.Surface

/-- Subdivide an inward port arm at two successive interior marks. Its
three edge lines have the original union and only the prescribed
intersections, so the middle line gives an edge between the marks. -/
theorem receiver_arm_two_successive_marks {X : Type} [TopologicalSpace X] [T2Space X]
    {D L : Set X} {a b : X} (line : IsLineWithEnds L a b)
    (inside : L \ {a, b} ⊆ interior D) :
    ∃ (x y : X) (A M B : Set X),
      x ∈ interior D ∧ y ∈ interior D ∧ x ≠ y ∧
      IsLineWithEnds A a x ∧ IsLineWithEnds M x y ∧ IsLineWithEnds B y b ∧
      A ∪ M ∪ B = L ∧ A ∩ M = {x} ∧ M ∩ B = {y} ∧ Disjoint A B := by
  obtain ⟨f, hf, image, hf0, hf1⟩ := line.exists_arc
  let s : unitInterval := ⟨1 / 3, by constructor <;> norm_num⟩
  let t : unitInterval := ⟨2 / 3, by constructor <;> norm_num⟩
  have hs : (0 : unitInterval) < s := by change (0 : ℝ) < 1 / 3; norm_num
  have hst : s < t := by change (1 / 3 : ℝ) < 2 / 3; norm_num
  have ht : t < (1 : unitInterval) := by change (2 / 3 : ℝ) < 1; norm_num
  have internal (r : unitInterval) (hr0 : 0 < r) (hr1 : r < 1) : f r ∈ interior D := by
    apply inside
    refine ⟨image ▸ mem_range_self r, ?_⟩
    intro h
    rcases h with ha | hb
    · exact hr0.ne' (hf.2 (ha.trans hf0.symm))
    · exact hr1.ne (hf.2 (hb.trans hf1.symm))
  let A := f '' Icc (0 : unitInterval) s
  let M := f '' Icc s t
  let B := f '' Icc t (1 : unitInterval)
  have adjacentIntervals {u v w : unitInterval} (huv : u ≤ v) (hvw : v ≤ w) :
      (f '' Icc u v) ∩ (f '' Icc v w) = {f v} := by
    apply subset_antisymm
    · rintro z ⟨⟨x, hx, hzx⟩, ⟨y, hy, hzy⟩⟩
      have hxy := hf.2 (hzx.trans hzy.symm)
      have hxv : x = v := le_antisymm hx.2 (hxy.symm ▸ hy.1)
      exact mem_singleton_iff.2 (hzx.symm.trans (congrArg f hxv))
    · rintro z rfl
      exact ⟨⟨v, ⟨huv, le_rfl⟩, rfl⟩, ⟨v, ⟨le_rfl, hvw⟩, rfl⟩⟩
  have hA : IsLineWithEnds A a (f s) := hf0 ▸
    GraphMinor.GM07.isLineWithEnds_image_Icc_of_injOn hf.1 hs hf.2.injOn
  have hM : IsLineWithEnds M (f s) (f t) :=
    GraphMinor.GM07.isLineWithEnds_image_Icc_of_injOn hf.1 hst hf.2.injOn
  have hB : IsLineWithEnds B (f t) b := hf1 ▸
    GraphMinor.GM07.isLineWithEnds_image_Icc_of_injOn hf.1 ht hf.2.injOn
  refine ⟨f s, f t, A, M, B, internal s hs (hst.trans ht), internal t (hs.trans hst) ht,
    hf.2.ne hst.ne, hA, hM, hB, ?_, adjacentIntervals hs.le hst.le, adjacentIntervals hst.le ht.le, ?_⟩
  · apply subset_antisymm
    · rw [← image]
      exact union_subset (union_subset (image_subset_range _ _) (image_subset_range _ _))
        (image_subset_range _ _)
    · rw [← image]
      rintro _ ⟨p, rfl⟩
      by_cases hp : p ≤ s
      · exact Or.inl (Or.inl ⟨p, ⟨unitInterval.nonneg', hp⟩, rfl⟩)
      · by_cases hpt : p ≤ t
        · exact Or.inl (Or.inr ⟨p, ⟨le_of_not_ge hp, hpt⟩, rfl⟩)
        · exact Or.inr ⟨p, ⟨le_of_not_ge hpt, unitInterval.le_one'⟩, rfl⟩
  · refine disjoint_left.2 ?_
    rintro z ⟨p, hp, hz⟩ ⟨q, hq, hz'⟩
    have he := hf.2 (hz.trans hz'.symm)
    exact hst.not_ge (hq.1.trans (he ▸ hp.2))

end Paper2.HighTangle
