module

public import Paper2.HighTangle.ReceiverWallHole
public import Paper2.HighTangle.CleanDiscPlane
import Paper2.HighTangle.PlaneStar
import GraphMinor.GM16.RectangularGridDrawing
import Mathlib.Analysis.Complex.ReImTopology

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface GM16 Topology

variable {n : ℕ}

/-- The open rectangular hole sits between the two side bands, and
strictly between the gateway rectangle's horizontal rows. -/
def WallRectangle.holeCoordinates (R : WallRectangle n) : Set (ℝ × ℝ) :=
  Ioo ((R.left : ℝ) + 1) (R.right : ℝ) ×ˢ Ioo (R.bottom.val : ℝ) (R.top.val : ℝ)

noncomputable def receiverComplexCoordinates : (ℝ × ℝ) ≃ₜ ℂ :=
  Complex.equivRealProdCLM.symm.toHomeomorph

noncomputable def WallRectangle.holePlane (R : WallRectangle n) : Set ℂ :=
  receiverComplexCoordinates '' R.holeCoordinates

private theorem unit_interval_meets_integer_interval {a b k : ℕ} {x : ℝ}
    (wide : a + 1 < b) (hx : x ∈ Ioo (a : ℝ) (b : ℝ)) (hk : x ∈ Icc (k : ℝ) ((k : ℝ) + 1)) :
    a < k ∧ k < b ∨ a < k + 1 ∧ k + 1 < b := by
  have hlo : a ≤ k := by
    by_contra! h
    have hh : (k : ℝ) + 1 ≤ a := by exact_mod_cast Nat.succ_le_of_lt h
    exact hx.1.not_ge (hk.2.trans hh)
  have hhi : k < b := by
    by_contra! h
    have hh : (b : ℝ) ≤ k := by exact_mod_cast h
    exact hx.2.not_ge (hh.trans hk.1)
  rcases hlo.lt_or_eq with h | h
  · exact Or.inl ⟨h, hhi⟩
  · subst k
    exact Or.inr ⟨Nat.lt_succ_self _, wide⟩

/-- A wall lattice point lies in the open rectangle exactly when it is
one of the deleted vertices. -/
theorem WallRectangle.lattice_in_hole_iff (R : WallRectangle n) (v : WallVertex n) :
    rectangularGridPoint v ∈ R.holeCoordinates ↔ v ∈ R.interior := by
  change ((R.left : ℝ) + 1 < (v.1.val : ℝ) ∧ (v.1.val : ℝ) < R.right) ∧
    ((R.bottom.val : ℝ) < (v.2.val : ℝ) ∧ (v.2.val : ℝ) < R.top.val) ↔
    R.left + 1 < v.1.val ∧ v.1.val < R.right ∧ R.bottom < v.2 ∧ v.2 < R.top
  constructor
  · rintro ⟨⟨hl, hr⟩, hb, ht⟩
    exact ⟨by exact_mod_cast hl, by exact_mod_cast hr, by exact_mod_cast hb, by exact_mod_cast ht⟩
  · rintro ⟨hl, hr, hb, ht⟩
    exact ⟨⟨by exact_mod_cast hl, by exact_mod_cast hr⟩,
      by exact_mod_cast (show R.bottom.val < v.2.val from hb),
      by exact_mod_cast (show v.2.val < R.top.val from ht)⟩

/-- An edge of the surviving lattice shell does not cross its open hole. -/
theorem WallRectangle.receiverShell_line_avoids_hole (R : WallRectangle n)
    {u v : ↥R.interiorᶜ} (e : R.receiverShell.Adj u v) :
    Disjoint (rectangularGridLine s(u.val, v.val)) R.holeCoordinates := by
  have hgrid : s(u.val, v.val) ∈ ((pathGraph (2 * n + 1)) □ (pathGraph n)).edgeSet :=
    sphereWallSimpleGraph_le_rectangular n (show (sphereWallSimpleGraph n).Adj u.val v.val from e)
  have outside {a : WallVertex n} (ha : a ∈ s(u.val, v.val)) : a ∉ R.interior := by
    rcases Sym2.mem_iff.1 ha with h | h
    · exact h.symm ▸ u.2
    · exact h.symm ▸ v.2
  refine Set.disjoint_left.2 ?_
  intro p hp hh
  rcases rectangularGridLine_spec hgrid with ⟨i, j, hi, he, hline⟩ | ⟨i, j, hj, he, hline⟩
  · rw [hline] at hp
    have hrow : R.bottom < j ∧ j < R.top := by
      have hj : (j.val : ℝ) ∈ Ioo (R.bottom.val : ℝ) (R.top.val : ℝ) :=
        (show p.2 = (j.val : ℝ) from hp.2) ▸ (show p.2 ∈ Ioo _ _ from hh.2)
      exact ⟨by exact_mod_cast hj.1, by exact_mod_cast hj.2⟩
    have hcol : p.1 ∈ Ioo (((R.left + 1 : ℕ) : ℝ)) (R.right : ℝ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using hh.1
    rcases unit_interval_meets_integer_interval (by have := R.width; omega) hcol hp.1 with ⟨hlo, hup⟩ | ⟨hlo, hup⟩
    · exact outside (he.symm ▸ Sym2.mem_mk_left (i, j) (⟨i.val + 1, hi⟩, j)) ⟨hlo, hup, hrow.1, hrow.2⟩
    · exact outside (he.symm ▸ Sym2.mem_mk_right (i, j) (⟨i.val + 1, hi⟩, j)) ⟨hlo, hup, hrow.1, hrow.2⟩
  · rw [hline] at hp
    have hcol : R.left + 1 < i.val ∧ i.val < R.right := by
      have hi : (i.val : ℝ) ∈ Ioo ((R.left : ℝ) + 1) (R.right : ℝ) :=
        (show p.1 = (i.val : ℝ) from hp.1) ▸ (show p.1 ∈ Ioo _ _ from hh.1)
      exact ⟨by exact_mod_cast hi.1, by exact_mod_cast hi.2⟩
    rcases unit_interval_meets_integer_interval R.inside_height hh.2 hp.2 with ⟨hlo, hup⟩ | ⟨hlo, hup⟩
    · exact outside (he.symm ▸ Sym2.mem_mk_left (i, j) (i, ⟨j.val + 1, hj⟩)) ⟨hcol.1, hcol.2, hlo, hup⟩
    · exact outside (he.symm ▸ Sym2.mem_mk_right (i, j) (i, ⟨j.val + 1, hj⟩)) ⟨hcol.1, hcol.2, hlo, hup⟩

/-- Draw the retained shell using literal lattice points and lines. The
whole drawing misses the open hole, including edges along its corners. -/
theorem WallRectangle.receiverShell_drawing (R : WallRectangle n) :
    ∃ d : PlaneEmbedding R.receiverShell univ,
      (∀ v, d.pt v = receiverComplexCoordinates (rectangularGridPoint v.val)) ∧
      (∀ u v, ∀ _e : R.receiverShell.Adj u v,
        d.line u v = receiverComplexCoordinates '' rectangularGridLine s(u.val, v.val)) ∧
      Disjoint d.U R.holePlane := by
  obtain ⟨Γ, _, hV, hE⟩ := exists_rectangularGrid_embedded_drawing
    (sphereWallSimpleGraph n) (sphereWallSimpleGraph_le_rectangular n)
    receiverComplexCoordinates receiverComplexCoordinates.isEmbedding
  let D := SurfaceGraphDrawing.ofGraphDrawing Γ
  obtain ⟨d, hpt, hline⟩ := D.plane_embedding_in_chart id IsEmbedding.id (by simp)
  let dR := induced_plane_drawing d R.interiorᶜ
  have hp (v : ↥R.interiorᶜ) : dR.pt v = receiverComplexCoordinates (rectangularGridPoint v.val) :=
    (hpt v.val).trans (hV ⟨v.val, mem_univ _⟩)
  have hL (u v : ↥R.interiorᶜ) (e : R.receiverShell.Adj u v) :
      dR.line u v = receiverComplexCoordinates '' rectangularGridLine s(u.val, v.val) := by
    change d.line u.val v.val = _
    rw [hline u.val v.val (show (sphereWallSimpleGraph n).Adj u.val v.val from e), Set.preimage_id]
    exact hE ⟨s(u.val, v.val), e⟩
  refine ⟨dR, hp, hL, Set.disjoint_left.2 ?_⟩
  intro p hpU hpH
  rcases hpU with ⟨v, _, rfl⟩ | hs
  · rw [hp] at hpH
    have h := receiverComplexCoordinates.injective.mem_set_image.1 hpH
    exact v.2 ((R.lattice_in_hole_iff v.val).1 h)
  · obtain ⟨u, _, hs⟩ := mem_iUnion₂.1 hs
    obtain ⟨v, _, hs⟩ := mem_iUnion₂.1 hs
    obtain ⟨e, he⟩ := mem_iUnion.1 hs
    rw [hL u v e] at he
    obtain ⟨z, hz, rfl⟩ := he
    exact Set.disjoint_left.1 (R.receiverShell_line_avoids_hole e) hz
      (receiverComplexCoordinates.injective.mem_set_image.1 hpH)

end Paper2.HighTangle
