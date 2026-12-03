module

public import Paper2.ExtBridges.BoundaryCycle
public import Paper2.ExtBridges.DiscOrder

public section

namespace Paper2.ExtBridges

open GraphMinor.HP25 Set Metric SimpleGraph

/-- The disk order bound of KNTW Theorem 7.3, with total interior degree
defect at most five. -/
theorem kntwbdtw_7_3 : KNTWbdtw_7_3 := by
  intro V _ _ G E hE X hX hd
  classical
  obtain ⟨H, F, L, f, hGH, hpts, hL, hY, hf, hfUnbounded, hFrontier, hSphere⟩ :=
    add_disc_boundary_cycle E (fun _ hz => mem_closedBall_zero_iff.mpr (hE hz)) hX
  change {v | v ∈ L} = X at hY
  have hBoundary : {v | F.pt v ∈ frontier f} = X := by
    rw [hSphere]
    ext v
    exact (mem_sphere_zero_iff_norm.trans (hpts v))
  have hdef : interiorDefect H X ≤ 5 := by
    apply le_trans _ hd
    unfold interiorDefect
    apply Finset.sum_le_sum
    intro v _
    exact Nat.sub_le_sub_left (ncard_le_ncard (fun _ h => hGH h)) 6
  have hConn := connected_of_low_defect_and_boundary_connected H F X
    (hY ▸ cycle_vertices_connected hL) hdef
  have hOrder := kntwbdtw_7_3_of_connected_boundary_cycle F hConn hf hfUnbounded hL hFrontier
    (hBoundary.symm ▸ hdef)
  have hc : X.ncard = L.length := by
    have h : X = (L.toFinset : Set V) := by rw [← hY]; ext v; simp
    rw [h, ncard_coe_finset, List.toFinset_card_of_nodup hL.2.1]
  simpa only [hc] using hOrder

/-- The DeVos–Seymour bound for any drawing in a closed disc. -/
theorem ds2003_unitDisc {V : Type} [Finite V] {G : SimpleGraph V}
    (E : PlaneEmbedding G univ) (hE : E.U ⊆ closedBall (0 : ℂ) 1)
    (hDegree : ∀ v ∉ diskBoundaryVertices E, 6 ≤ degree G v) :
    let Y := diskBoundaryVertices E
    12 * order V ≤ Y.ncard ^ 2 + 6 * Y.ncard + 12 := by
  intro Y
  by_cases hY : 3 ≤ Y.ncard
  · obtain ⟨H, F, L, f, hGH, _, hL, hB, hf, hfu, hFrontier, _⟩ := add_disc_boundary_cycle E hE hY
    change {v | v ∈ L} = Y at hB
    have hdeg (v : V) (hv : v ∉ L) : 6 ≤ degree H v := by
      have hvY : v ∉ Y := by rw [← hB]; exact hv
      exact (hDegree v hvY).trans (ncard_le_ncard (fun _ h => hGH h))
    simpa only [hB] using ds2003_disc F hf hfu hL hFrontier hdeg
  · have h₂ : Y.ncard ≤ 2 := by omega
    have hn := order_le_small_boundary_of_minDegree_six G E Y h₂ hDegree
    have hc : Y.ncard = 0 ∨ Y.ncard = 1 ∨ Y.ncard = 2 := by omega
    rcases hc with h | h | h <;> rw [h] at hn ⊢ <;> norm_num at * <;> omega

end Paper2.ExtBridges
