module

public import Paper2.HighTangle.ReceiverCylinderDrawing
public import Paper2.HighTangle.RimOrder
import GraphMinor.GM07.Section8
import GraphMinor.Surface.Cap

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.HP25 GraphMinor.Surface

def receiverCylinderRingDisc {r : ℕ} (q : ℕ) (j : Fin r) : Set ℂ :=
  Icc (↑(receiverCylinderLeft q j).val : ℝ) (↑(receiverCylinderRight q j).val : ℝ) ×ℂ
    Icc (↑(receiverCylinderBottom j).val : ℝ) (↑(receiverCylinderTop j).val : ℝ)

private theorem receiver_cylinder_rect_parameters {r : ℕ} (q : ℕ) (j : Fin r) :
    0 < (receiverCylinderLeft q j).val ∧
    (receiverCylinderLeft q j).val + 1 < (receiverCylinderRight q j).val ∧
    (receiverCylinderRight q j).val < 2 * r + 2 * q + 3 ∧
    0 < (receiverCylinderBottom j).val ∧
    (receiverCylinderBottom j).val + 1 < (receiverCylinderTop j).val ∧
    (receiverCylinderTop j).val < 2 * r + 3 := by
  change 0 < r - j.val ∧ r - j.val + 1 < r + 2 * q + j.val + 2 ∧
    r + 2 * q + j.val + 2 < 2 * r + 2 * q + 3 ∧
    0 < r - j.val ∧ r - j.val + 1 < r + j.val + 2 ∧ r + j.val + 2 < 2 * r + 3
  have := j.isLt
  omega

theorem receiver_cylinder_ring_is_disc {r : ℕ} (q : ℕ) (j : Fin r) :
    IsClosedDisc (receiverCylinderRingDisc q j) ∧
      discBd (receiverCylinderRingDisc q j) = frontier (receiverCylinderRingDisc q j) := by
  have h := receiver_cylinder_rect_parameters q j
  exact isClosedDisc_rect (by exact_mod_cast (lt_of_le_of_lt (Nat.le_succ _) h.2.1))
    (by exact_mod_cast (lt_of_le_of_lt (Nat.le_succ _) h.2.2.2.2.1))

/-- The closed rectangle of each ring lies strictly inside later rings and
inside the reference toe disc. -/
theorem receiver_cylinder_ring_disc_nested {r : ℕ} (q : ℕ) (j : Fin r) :
    receiverCylinderRingDisc q j ⊆ interior (receiverCylinderOuter r q) ∧
      ∀ k : Fin r, j < k → receiverCylinderRingDisc q j ⊆ interior (receiverCylinderRingDisc q k) := by
  have params := receiver_cylinder_rect_parameters q j
  constructor
  · rw [receiverCylinderOuter, Complex.interior_reProdIm, interior_Icc, interior_Icc]
    intro z hz
    obtain ⟨⟨hl, hr⟩, hb, ht⟩ := Complex.mem_reProdIm.1 hz
    exact Complex.mem_reProdIm.2 ⟨⟨(by exact_mod_cast params.1 :
      (0 : ℝ) < (receiverCylinderLeft q j).val).trans_le hl,
      hr.trans_lt (by exact_mod_cast params.2.2.1)⟩,
      ⟨(by exact_mod_cast params.2.2.2.1 :
        (0 : ℝ) < (receiverCylinderBottom j).val).trans_le hb,
        ht.trans_lt (by exact_mod_cast params.2.2.2.2.2)⟩⟩
  · intro k hjk
    change receiverCylinderRingDisc q j ⊆ interior
      (Icc (↑(receiverCylinderLeft q k).val : ℝ) (↑(receiverCylinderRight q k).val : ℝ) ×ℂ
        Icc (↑(receiverCylinderBottom k).val : ℝ) (↑(receiverCylinderTop k).val : ℝ))
    rw [Complex.interior_reProdIm, interior_Icc, interior_Icc]
    have bound : (receiverCylinderLeft q k).val < (receiverCylinderLeft q j).val ∧
        (receiverCylinderRight q j).val < (receiverCylinderRight q k).val ∧
        (receiverCylinderBottom k).val < (receiverCylinderBottom j).val ∧
        (receiverCylinderTop j).val < (receiverCylinderTop k).val := by
      have h : j.val < k.val := hjk
      have := k.isLt
      change r - k.val < r - j.val ∧ r + 2 * q + j.val + 2 < r + 2 * q + k.val + 2 ∧
        r - k.val < r - j.val ∧ r + j.val + 2 < r + k.val + 2
      omega
    intro z hz
    obtain ⟨⟨hl, hr⟩, hb, ht⟩ := Complex.mem_reProdIm.1 hz
    exact Complex.mem_reProdIm.2 ⟨⟨(by exact_mod_cast bound.1 :
      ((receiverCylinderLeft q k).val : ℝ) < (receiverCylinderLeft q j).val).trans_le hl,
      hr.trans_lt (by exact_mod_cast bound.2.1)⟩,
      ⟨(by exact_mod_cast bound.2.2.1 :
        ((receiverCylinderBottom k).val : ℝ) < (receiverCylinderBottom j).val).trans_le hb,
        ht.trans_lt (by exact_mod_cast bound.2.2.2)⟩⟩

private theorem receiver_grid_edge_common_side {r q : ℕ} {j : Fin r} {u v : ReceiverCylinderVertex r q}
    (hu : u ∈ receiverCylinderRingVertices q j) (hv : v ∈ receiverCylinderRingVertices q j)
    (edge : (receiverCylinderGrid r q).Adj u v) :
    (u.1 = receiverCylinderLeft q j ∧ v.1 = receiverCylinderLeft q j) ∨
    (u.1 = receiverCylinderRight q j ∧ v.1 = receiverCylinderRight q j) ∨
    (u.2 = receiverCylinderBottom j ∧ v.2 = receiverCylinderBottom j) ∨
    (u.2 = receiverCylinderTop j ∧ v.2 = receiverCylinderTop j) := by
  have par := receiver_cylinder_rect_parameters q j
  unfold receiverCylinderRingVertices at hu hv
  rcases boxProd_adj.1 edge with ⟨next, row⟩ | ⟨next, column⟩
  · by_cases bottom : u.2 = receiverCylinderBottom j
    · exact Or.inr (Or.inr (Or.inl ⟨bottom, row.symm.trans bottom⟩))
    by_cases top : u.2 = receiverCylinderTop j
    · exact Or.inr (Or.inr (Or.inr ⟨top, row.symm.trans top⟩))
    have sideU := hu.resolve_left (fun h => h.1.elim bottom top)
    have sideV := hv.resolve_left (fun h => h.1.elim
      (fun h => bottom (row.trans h)) (fun h => top (row.trans h)))
    have width := par.2.1
    exfalso
    rcases sideU.1 with he | he <;> rcases sideV.1 with hf | hf <;>
      rcases pathGraph_adj.1 next with hn | hn <;>
      simp only [he, hf] at hn <;> omega
  · by_cases left : u.1 = receiverCylinderLeft q j
    · exact Or.inl ⟨left, column.symm.trans left⟩
    by_cases right : u.1 = receiverCylinderRight q j
    · exact Or.inr (Or.inl ⟨right, column.symm.trans right⟩)
    have sideU := hu.resolve_right (fun h => h.1.elim left right)
    have sideV := hv.resolve_right (fun h => h.1.elim
      (fun h => left (column.trans h)) (fun h => right (column.trans h)))
    have height := par.2.2.2.2.1
    exfalso
    rcases sideU.1 with he | he <;> rcases sideV.1 with hf | hf <;>
      rcases pathGraph_adj.1 next with hn | hn <;>
      simp only [he, hf] at hn <;> omega

private theorem receiver_grid_ring_point_in_disc {r q : ℕ} {j : Fin r} {u : ReceiverCylinderVertex r q}
    (hu : u ∈ receiverCylinderRingVertices q j) :
    receiverComplexCoordinates (rectangularGridPoint u) ∈ receiverCylinderRingDisc q j := by
  have par := receiver_cylinder_rect_parameters q j
  have width : (receiverCylinderLeft q j).val ≤ (receiverCylinderRight q j).val := by
    have := par.2.1
    omega
  have height : (receiverCylinderBottom j).val ≤ (receiverCylinderTop j).val := by
    have := par.2.2.2.2.1
    omega
  have bounds : (receiverCylinderLeft q j).val ≤ u.1.val ∧ u.1.val ≤ (receiverCylinderRight q j).val ∧
      (receiverCylinderBottom j).val ≤ u.2.val ∧ u.2.val ≤ (receiverCylinderTop j).val := by
    rcases hu with ⟨h | h, hl, hr⟩ | ⟨h | h, hb, ht⟩
    · exact ⟨hl, hr, h.symm ▸ le_rfl, h.symm ▸ height⟩
    · exact ⟨hl, hr, h.symm ▸ height, h.symm ▸ le_rfl⟩
    · exact ⟨h.symm ▸ le_rfl, h.symm ▸ width, hb, ht⟩
    · exact ⟨h.symm ▸ width, h.symm ▸ le_rfl, hb, ht⟩
  change (((receiverCylinderLeft q j).val : ℝ) ≤ (u.1.val : ℝ) ∧
    (u.1.val : ℝ) ≤ (receiverCylinderRight q j).val) ∧
    (((receiverCylinderBottom j).val : ℝ) ≤ (u.2.val : ℝ) ∧
    (u.2.val : ℝ) ≤ (receiverCylinderTop j).val)
  exact ⟨⟨by exact_mod_cast bounds.1, by exact_mod_cast bounds.2.1⟩,
    by exact_mod_cast bounds.2.2.1, by exact_mod_cast bounds.2.2.2⟩

private theorem receiver_grid_ring_segment_at_frontier {r q : ℕ} {j : Fin r}
    {u v : ReceiverCylinderVertex r q}
    (hu : u ∈ receiverCylinderRingVertices q j) (hv : v ∈ receiverCylinderRingVertices q j)
    (edge : (receiverCylinderGrid r q).Adj u v) :
    segment ℝ (receiverComplexCoordinates (rectangularGridPoint u))
        (receiverComplexCoordinates (rectangularGridPoint v)) ⊆ frontier (receiverCylinderRingDisc q j) := by
  let D := receiverCylinderRingDisc q j
  have closed : IsClosed D := (isCompact_Icc.reProdIm isCompact_Icc).isClosed
  have convex : Convex ℝ D :=
    ((convex_Icc _ _).is_linear_preimage (f := Complex.reLm) Complex.reLm.isLinear).inter
      ((convex_Icc _ _).is_linear_preimage (f := Complex.imLm) Complex.imLm.isLinear)
  intro z hz
  have box := convex.segment_subset (receiver_grid_ring_point_in_disc hu)
    (receiver_grid_ring_point_in_disc hv) hz
  refine ⟨closed.closure_eq.symm ▸ box, ?_⟩
  intro int
  rw [receiverCylinderRingDisc, Complex.interior_reProdIm, interior_Icc, interior_Icc] at int
  obtain ⟨⟨hl, hr⟩, hb, ht⟩ := Complex.mem_reProdIm.1 int
  obtain ⟨s, t, _, _, sum, eq⟩ := hz
  have re := congrArg Complex.re eq
  have im := congrArg Complex.im eq
  simp only [Complex.add_re, Complex.smul_re, smul_eq_mul] at re
  simp only [Complex.add_im, Complex.smul_im, smul_eq_mul] at im
  change s * (u.1.val : ℝ) + t * (v.1.val : ℝ) = z.re at re
  change s * (u.2.val : ℝ) + t * (v.2.val : ℝ) = z.im at im
  rcases receiver_grid_edge_common_side hu hv edge with ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩ | ⟨h, h'⟩
  · rw [h, h', ← add_mul, sum, one_mul] at re
    exact hl.ne re
  · rw [h, h', ← add_mul, sum, one_mul] at re
    exact hr.ne re.symm
  · rw [h, h', ← add_mul, sum, one_mul] at im
    exact hb.ne im
  · rw [h, h', ← add_mul, sum, one_mul] at im
    exact ht.ne im.symm

/-- Each selected grid ring with its straight-edge drawing is exactly the
boundary of its designated closed rectangle. -/
theorem receiver_grid_ring_disc_boundary {r q : ℕ} {H : SimpleGraph (ReceiverCylinderVertex r q)}
    {X : Set (ReceiverCylinderVertex r q)} (d : PlaneEmbedding H X) (below : H ≤ receiverCylinderGrid r q)
    (straight : ∀ {u v}, H.Adj u v → d.line u v ⊆
      segment ℝ (receiverComplexCoordinates (rectangularGridPoint u))
        (receiverComplexCoordinates (rectangularGridPoint v)))
    {j : Fin r} {L : List (ReceiverCylinderVertex r q)} (cycle : IsCycleList H L)
    (domain : ∀ v ∈ L, v ∈ X) (rectangle : ∀ v ∈ L, v ∈ receiverCylinderRingVertices q j) :
    d.cycleImage L = discBd (receiverCylinderRingDisc q j) := by
  have disc := receiver_cylinder_ring_is_disc q j
  have sub : d.cycleImage L ⊆ discBd (receiverCylinderRingDisc q j) := by
    rw [disc.2]
    intro z hz
    obtain ⟨⟨u, v⟩, hp, hz⟩ := mem_iUnion₂.1 hz
    have e := cycle.2.2 (u, v) hp
    exact receiver_grid_ring_segment_at_frontier (rectangle u (List.of_mem_zip hp).1)
      (rectangle v (List.mem_rotate.1 (List.of_mem_zip hp).2)) (below e) (straight e hz)
  by_contra ne
  exact GM07.not_ssubset_of_isOArc disc.1.isOArc_discBd (d.isOArc_cycleImage cycle domain)
    ⟨sub, fun back => ne (subset_antisymm sub back)⟩

end Paper2.HighTangle
