module

public import Paper2.HighTangle.ReceiverBand
import GraphMinor.GM09.NestUncrossing
public import GraphMinor.GM09.RuralClean

@[expose] public section

namespace Paper2.HighTangle

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type}

/-- Vertex-disjoint nested circuits give strict containment of their
closed discs in the same rural presentation. -/
theorem receiver_strict_nested_discs {N : Neighborhood V E} (P : Presentation N)
    {m : ℕ} (C : Fin m → Graph V E) (nest : N.IsNest P C) :
    ∃ D : Fin m → Set EuclideanPlane,
      (∀ k, IsClosedDisc (D k) ∧ frontier (D k) = graphDrawingSubgraphU P.Γ (C k)) ∧
      (∀ k, P.Δ₀ ⊆ D k ∧ D k ⊆ P.Δ) ∧ ∀ k l, k < l → D k ⊆ interior (D l) := by
  obtain ⟨circuits, apart, D, discs, bounds, nested⟩ := nest
  have front (k : Fin m) :
      frontier (D k) = graphDrawingSubgraphU P.Γ (C k) := by
    rw [frontier_eq_discBd_plane (discs k).1, ← subBd_eq_discBd_plane (discs k).1]
    exact (discs k).2
  refine ⟨D, fun k => ⟨(discs k).1, front k⟩, bounds, ?_⟩
  intro k l hkl
  have contained : D k ⊆ interior (D l) := by
    have disjV := apart hkl.ne
    have disjE : Disjoint (C k).edgeSet (C l).edgeSet := by
      refine disjoint_left.2 fun e he₁ he₂ => ?_
      obtain ⟨x, y, h₁⟩ := (C k).exists_isLink_of_mem_edgeSet he₁
      obtain ⟨u, v, h₂⟩ := (C l).exists_isLink_of_mem_edgeSet he₂
      have h : N.G.IsLink e x y := (circuits k).1.isLink_mono h₁
      have h' : N.G.IsLink e u v := (circuits l).1.isLink_mono h₂
      have : x ∈ (C l).vertexSet := by
        rcases h.left_eq_or_eq h' with hx | hx
        · exact hx.symm ▸ h₂.left_mem
        · exact hx.symm ▸ h₂.right_mem
      exact disjoint_left.1 disjV h₁.left_mem this
    have disjFront : Disjoint (frontier (D k)) (frontier (D l)) := by
      rw [disjoint_iff_inter_eq_empty, front, front,
        graphDrawingSubgraphU_inter_of_disjoint_edgeSet P.Γ (circuits k).1 (circuits l).1 disjE,
        disjoint_iff_inter_eq_empty.1 disjV]
      simp
    intro x hx
    by_contra h
    have hxl : x ∈ frontier (D l) := ⟨subset_closure (nested k l hkl.le hx), h⟩
    have hxk : x ∈ frontier (D k) := ⟨subset_closure hx,
      fun hin => h (interior_mono (nested k l hkl.le) hin)⟩
    exact disjoint_left.1 disjFront hxk hxl
  exact contained

/-- Spare rings put the selected junction-free band strictly between
the two boundaries of its rural presentation. -/
theorem receiver_junction_free_nested_band {N : Neighborhood V E} (P : Presentation N)
    (p q : ℕ) (C : Fin (82 * (p + 2 * q + 15)) → Graph V E) (nest : N.IsNest P C)
    (J : Set V) (hJ : J.Finite) (size : J.ncard ≤ 80) :
    ∃ (D : Fin (82 * (p + 2 * q + 15)) → Set EuclideanPlane)
      (i j : Fin (82 * (p + 2 * q + 15))),
      (∀ k, IsClosedDisc (D k) ∧ frontier (D k) = graphDrawingSubgraphU P.Γ (C k)) ∧
      (∀ k l, k < l → D k ⊆ interior (D l)) ∧
      P.Δ₀ ⊆ interior (D i) ∧ D j ⊆ interior P.Δ ∧
      j.val + 1 = i.val + (p + 2 * q + 10) ∧
      Disjoint (D j \ interior (D i)) (vertexPt P.Γ '' J) := by
  obtain ⟨D, discs, bounds, strict⟩ := receiver_strict_nested_discs P C nest
  have size' : (vertexPt P.Γ '' J).ncard ≤ 80 := (ncard_image_le hJ).trans size
  obtain ⟨i, j, hi, hj, width, avoid⟩ :=
    receiver_junction_free_band p q D strict _ (hJ.image _) size'
  let lo : Fin (82 * (p + 2 * q + 15)) := ⟨0, by omega⟩
  let hi' : Fin (82 * (p + 2 * q + 15)) := ⟨j.val + 1, hj⟩
  have low : lo < i := hi
  have high : j < hi' := Nat.lt_succ_self _
  exact ⟨D, i, j, discs, strict, (bounds lo).1.trans (strict lo i low),
    (strict j hi' high).trans (interior_mono (bounds hi').2), width, avoid⟩

end Paper2.HighTangle
