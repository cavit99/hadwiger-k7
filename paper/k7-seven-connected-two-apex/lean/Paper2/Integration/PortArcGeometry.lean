module

public import Paper2.Surfaces.ArcDrawing
public import GraphMinor.Surface.SurfaceGraph
import GraphMinor.GM19.Section6Tri
import GraphMinor.GM11.EdgeSides
import GraphMinor.Surface.EdgeLens
import GraphMinor.Surface.ArcInPath
import GraphMinor.GM11.Section4c

@[expose] public section

namespace Paper2.Integration

open GraphMinor Surface Set

/-- A vertex in an open part of a surface is the first point of an
injective arc in that open set. -/
theorem exists_arc_with_start_in_open {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : IsClosedSurface X) {O : Set X} (hO : IsOpen O) {u : X} (hu : u ∈ O) :
    ∃ γ : unitInterval → X, Continuous γ ∧ Function.Injective γ ∧
      γ 0 = u ∧ range γ ⊆ O := by
  obtain ⟨D, D', hD, _, hu', hsub, hDO, _⟩ := GM11.exists_closedDisc_nbhd hX hO hu
  have huD : u ∈ D := hsub hu'
  let e := Classical.choice hD
  obtain ⟨z, hz⟩ : (Metric.sphere (0 : EuclideanPlane) 1).Nonempty :=
    NormedSpace.sphere_nonempty.mpr zero_le_one
  have hz0 : z ≠ 0 := by
    intro h
    rw [h, Metric.mem_sphere, dist_self] at hz
    exact zero_ne_one hz
  let p : D := e ⟨0, zero_mem_closedUnitDisc⟩
  let q : D := e ⟨z, Metric.sphere_subset_closedBall hz⟩
  have hne : p ≠ q := fun h => hz0 (congrArg Subtype.val (e.injective h)).symm
  obtain ⟨v, huv⟩ : ∃ v : D, u ≠ v.val := by
    by_cases he : u = p.val
    · exact ⟨q, fun he' => hne (Subtype.ext (he.symm.trans he'))⟩
    · exact ⟨p, he⟩
  obtain ⟨γ, hγ⟩ := hD.isPathConnected.joinedIn u huD v.val v.property
  obtain ⟨f, hf, hfi, h0, _, hle⟩ := exists_arc_of_path γ.continuous (by
    rw [γ.source, γ.target]
    exact huv)
  refine ⟨f, hf, hfi, h0.trans γ.source, hle.trans ?_⟩
  rintro z ⟨t, ht⟩
  exact ht ▸ hDO (hγ t)

/-- Draw a pendant edge at a graph vertex, avoiding the old graph
everywhere after the initial point. -/
theorem exists_pendant_arc {X : Type} [TopologicalSpace X] [T2Space X]
    (hX : IsClosedSurface X) {V : Set X} {E : Set (Set X)} (hG : IsGraph V E)
    {u : X} (hu : u ∈ V) :
    ∃ γ : unitInterval → X, Continuous γ ∧ Function.Injective γ ∧ γ 0 = u ∧
      range γ ∩ gr V E ⊆ {u} := by
  classical
  by_cases hEdge : ∃ L ∈ E, u ∈ L
  · obtain ⟨L, hL, huL⟩ := hEdge
    obtain ⟨x, y, hxy, hOldLine, hEnds⟩ := hG.edge L hL
    obtain ⟨v, huv, hLine, hEnds'⟩ :
        ∃ v, u ≠ v ∧ IsLineWithEnds L u v ∧ L ∩ V = {u, v} := by
      have hu' : u ∈ ({x, y} : Set X) := hEnds ▸ ⟨huL, hu⟩
      rcases hu' with he | he
      · exact ⟨y, he.symm ▸ hxy, he.symm ▸ hOldLine, he.symm ▸ hEnds⟩
      · have hy : u = y := mem_singleton_iff.mp he
        exact ⟨x, hy.symm ▸ hxy.symm, hy.symm ▸ hOldLine.symm, by
          rw [hy, pair_comm]
          exact hEnds⟩
    let Z := V ∪ ⋃₀ (E \ {L})
    have hzclosed : IsClosed Z :=
      hG.fin.isClosed.union (hG.fine.sdiff.isClosed_sUnion fun M hM => by
        obtain ⟨_, _, _, hline, _⟩ := hG.edge M hM.1
        exact hline.isCompact.isClosed)
    have hLZ : L ∩ Z ⊆ {u, v} := by
      intro z hz
      have hzV : z ∈ L ∩ V := by
        refine ⟨hz.1, ?_⟩
        rcases hz.2 with hzV | ⟨M, hM, hzM⟩
        · exact hzV
        · exact hG.disj L hL M hM.1 (fun he => hM.2 he.symm) ⟨hz.1, hzM⟩
      exact hEnds' ▸ hzV
    obtain ⟨D, C, _, _, _, hDZ, _, _, _, _, _, _, _, _, hCL, _, _, _,
      ⟨p, hpD, hpSide⟩, _⟩ :=
      exists_edge_lens hX hLine huv hzclosed hLZ
    let half : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    let γ (t : unitInterval) := p (t * half)
    have hγ : Continuous γ := p.continuous.comp (continuous_id.mul continuous_const)
    have h0 : γ 0 = u := by simp [γ]
    have hmiss {t : unitInterval} (ht : t ≠ 0) : γ t ∉ gr V E := by
      have hpos : 0 < t * half := mul_pos
        (lt_of_le_of_ne (unitInterval.nonneg t) (Ne.symm ht)) (by change (0 : ℝ) < 1 / 2; norm_num)
      have hlt : t * half < 1 := by
        change t.val * (1 / 2) < (1 : ℝ)
        nlinarith [t.property.2]
      have hC := hpSide (t * half) hpos hlt
      have hnotL := fun he => Set.disjoint_left.mp hCL hC he
      intro h
      have hZ : γ t ∈ Z := by
        rcases h with hV | ⟨M, hM, hγM⟩
        · exact Or.inl hV
        · exact Or.inr ⟨M, ⟨hM, fun h => hnotL ((mem_singleton_iff.mp h) ▸ hγM)⟩, hγM⟩
      rcases hDZ ⟨hpD (mem_range_self _), hZ⟩ with h | h
      · exact hnotL (h.symm ▸ hLine.left_mem)
      · exact hnotL (h.symm ▸ hLine.right_mem)
    have h01 : γ 0 ≠ γ 1 := by
      intro he
      apply hmiss one_ne_zero
      rw [← he, h0]
      exact Or.inl hu
    obtain ⟨f, hf, hi, hf₀, _, hsub⟩ := exists_arc_of_path hγ h01
    refine ⟨f, hf, hi, hf₀.trans h0, ?_⟩
    rintro w ⟨hw, hwG⟩
    obtain ⟨t, rfl⟩ := hsub hw
    by_cases ht : t = 0
    · exact mem_singleton_iff.mpr (ht ▸ h0)
    · exact (hmiss ht hwG).elim
  · let Z := (V \ {u}) ∪ ⋃₀ E
    have hzclosed : IsClosed Z :=
      hG.fin.sdiff.isClosed.union (hG.fine.isClosed_sUnion fun M hM => by
        obtain ⟨_, _, _, hline, _⟩ := hG.edge M hM
        exact hline.isCompact.isClosed)
    have huZ : u ∉ Z := by
      rintro (⟨_, h⟩ | ⟨M, hM, huM⟩)
      · exact h rfl
      · exact hEdge ⟨M, hM, huM⟩
    obtain ⟨γ, hγ, hi, h0, hav⟩ := exists_arc_with_start_in_open hX hzclosed.isOpen_compl huZ
    refine ⟨γ, hγ, hi, h0, ?_⟩
    rintro w ⟨hw, hwV | hwE⟩
    · by_contra hn
      exact hav hw (Or.inl ⟨hwV, hn⟩)
    · exact (hav hw (Or.inr hwE)).elim

end Paper2.Integration
