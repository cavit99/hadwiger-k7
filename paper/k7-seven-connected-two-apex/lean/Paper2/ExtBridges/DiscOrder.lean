module

public import Paper2.DiscBlocks
public import Paper2.ExtBridges.DiscGraphPeeling
import GraphMinor.HP25.EdgeFaces
import GraphMinor.HP25.Prop32

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem face_edgeCount_le_cycle_length [Finite V] (E : PlaneEmbedding G univ)
    {C : List V} (hC : IsCycleList G C) {f : Set ℂ} (hf : frontier f = E.cycleImage C) :
    edgeCount (E.faceGraph f) ≤ C.length := by
  classical
  let L := C.zip (C.rotate 1)
  let A := (fun q : V × V => s(q.1, q.2)) '' (↑L.toFinset : Set (V × V))
  have hsub : (E.faceGraph f).edgeSet ⊆ A := by
    intro e he
    induction e using Sym2.ind with
    | _ u v =>
      have ha : (E.faceGraph f).Adj u v := he
      have hline : E.line u v ⊆ E.cycleImage C := hf ▸ ha.2.2.2
      obtain ⟨q, hq, he⟩ := (E.line_subset_cycleImage_iff hC (fun _ _ => mem_univ _)
        (mem_univ _) (mem_univ _) ha.2.2.1).mp hline
      exact ⟨q, List.mem_toFinset.mpr hq, he.symm⟩
  calc
    edgeCount (E.faceGraph f) ≤ A.ncard := ncard_le_ncard hsub
    _ ≤ L.toFinset.card := by
      rw [← ncard_coe_finset]
      exact ncard_image_le
    _ ≤ C.length := by
      have h := List.toFinset_card_le L
      simpa only [L, List.length_zip, List.length_rotate, min_self] using h

/-- The DeVos–Seymour bound for a connected plane graph whose outer
frontier is drawn by a cycle. -/
theorem ds2003_disc_of_connected_boundary_cycle [Finite V] (E : PlaneEmbedding G univ)
    (hG : G.Connected) {f : Set ℂ} (hf : f ∈ E.faces) (hUnbounded : ¬ Bornology.IsBounded f)
    {C : List V} (hC : IsCycleList G C) (hFrontier : frontier f = E.cycleImage C)
    (hDegree : ∀ v, v ∉ C → 6 ≤ degree G v) :
    12 * order V ≤ C.length ^ 2 + 6 * C.length + 12 := by
  classical
  let B : Set V := {v | E.pt v ∈ frontier f}
  have hd : interiorDefect G B ≤ 0 := by
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro v hv
    have hn : v ∉ B := (Set.toFinite Bᶜ).mem_toFinset.mp hv
    refine Nat.sub_eq_zero_of_le (hDegree v (fun hc => hn ?_))
    change E.pt v ∈ frontier f
    rw [hFrontier]
    exact E.pt_mem_cycleImage hC (fun _ _ => mem_univ _) hc
  obtain ⟨p, hp, _, hEq⟩ := boundaryPeeling_of_connected G E hG hf hUnbounded (by decide : 6 + 0 ≤ 6) hd
  have hle : p ≤ C.length := (hEq ⟨C, hC⟩).trans_le (face_edgeCount_le_cycle_length E hC hFrontier)
  have hsize := ds2003_order_of_boundaryPeeling hp
  have hsq := Nat.pow_le_pow_left hle 2
  omega

/-- DeVos–Seymour Theorem 3.1 for a plane graph whose unbounded face is
bounded by a cycle. The degree condition applies off that cycle. -/
theorem ds2003_disc [Finite V] (E : PlaneEmbedding G univ)
    {f : Set ℂ} (hf : f ∈ E.faces) (hUnbounded : ¬ Bornology.IsBounded f)
    {C : List V} (hC : IsCycleList G C) (hFrontier : frontier f = E.cycleImage C)
    (hDegree : ∀ v, v ∉ C → 6 ≤ degree G v) :
    let Y : Set V := {v | v ∈ C}
    12 * order V ≤ Y.ncard ^ 2 + 6 * Y.ncard + 12 := by
  classical
  let Y : Set V := {v | v ∈ C}
  have hd : interiorDefect G Y ≤ 5 := by
    have hzero : interiorDefect G Y = 0 := by
      apply Finset.sum_eq_zero
      intro v hv
      exact Nat.sub_eq_zero_of_le (hDegree v ((Set.toFinite Yᶜ).mem_toFinset.mp hv))
    omega
  have hG := connected_of_low_defect_and_boundary_connected G E Y (cycle_vertices_connected hC) hd
  have hcard : Y.ncard = C.length := by
    have he : Y = (C.toFinset : Set V) := by ext v; simp [Y]
    rw [he, ncard_coe_finset, List.toFinset_card_of_nodup hC.2.1]
  change 12 * order V ≤ Y.ncard ^ 2 + 6 * Y.ncard + 12
  rw [hcard]
  exact ds2003_disc_of_connected_boundary_cycle E hG hf hUnbounded hC hFrontier hDegree

/-- The KNTW disc bound when the graph already has a boundary cycle and
its vertex set is the entire frontier vertex set. -/
theorem kntwbdtw_7_3_of_connected_boundary_cycle [Finite V] (E : PlaneEmbedding G univ)
    (hG : G.Connected) {f : Set ℂ} (hf : f ∈ E.faces) (hUnbounded : ¬ Bornology.IsBounded f)
    {C : List V} (hC : IsCycleList G C) (hFrontier : frontier f = E.cycleImage C)
    (hd : interiorDefect G {v | E.pt v ∈ frontier f} ≤ 5) :
    2 * order V + 2 ≤ C.length ^ 2 + 3 * C.length := by
  obtain ⟨p, hp, _, hEq⟩ := boundaryPeeling_of_connected G E hG hf hUnbounded (by decide : 1 + 5 ≤ 6) hd
  have hle : p ≤ C.length := (hEq ⟨C, hC⟩).trans_le (face_edgeCount_le_cycle_length E hC hFrontier)
  have hsize := order_le_of_boundaryPeeling (by decide : 1 ≤ 6) hp
  have hsq := Nat.pow_le_pow_left hle 2
  have h3 := hC.1
  omega

end Paper2.ExtBridges
