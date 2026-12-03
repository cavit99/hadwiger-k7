module

public import GraphMinor.HP25.Prop32
public import GraphMinor.Surface.CutTree
import GraphMinor.Surface.Crossing
import GraphMinor.Surface.PlaneDisc

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

/-- A connected drawing running from the inner to the outer domain of a
Jordan curve meets the curve. -/
theorem jordan_ring_contact {F K : Set ℂ}
    (hF : IsOArc F) (hK : IsPreconnected K)
    (hin : (K ∩ inner F).Nonempty) (hout : (K ∩ outer F).Nonempty) :
    (K ∩ F).Nonempty := by
  by_contra hn
  have J := isJordanParts hF.some
  have hcov : K ⊆ inner F ∪ outer F := by
    rw [J.union_eq]
    exact fun v h hv => hn ⟨v, h, hv⟩
  rcases IsPreconnected.subset_or_subset J.isOpen_inner J.isOpen_outer J.disjoint hcov hK with
    hi | ho
  · obtain ⟨v, hv, hvout⟩ := hout
    exact Set.disjoint_left.1 J.disjoint (hi hv) hvout
  · obtain ⟨v, hv, hvin⟩ := hin
    exact Set.disjoint_left.1 J.disjoint hvin (ho hv)

/-- Jordan nonalternation for the centre-side paths in Lemma 4.8.
The paths have their given ends on the rim and may use other boundary
vertices. -/
theorem paths_in_disc_nonalternating (φ : PlaneEmbedding G univ)
    {C : List V} (hC : IsCycleList G C)
    {a b c d : ℕ} (hab : a < b) (hbc : b < c) (hcd : c < d) (hd : d < C.length)
    (P : G.Walk C[a] C[c]) (Q : G.Walk C[b] C[d])
    (hp : P.IsPath) (hq : Q.IsPath)
    (hPin : φ.pathImage P.support ⊆ closedInner (φ.cycleImage C))
    (hQin : φ.pathImage Q.support ⊆ closedInner (φ.cycleImage C)) :
    ¬ Disjoint {v | v ∈ P.support} {v | v ∈ Q.support} := by
  intro hdis
  have hP := PlaneEmbedding.isPathList_support hp (fun _ _ => mem_univ _)
  have hQ := PlaneEmbedding.isPathList_support hq (fun _ _ => mem_univ _)
  have hne {i j : ℕ} (hi : i < C.length) (hj : j < C.length) (h : i ≠ j) :
      C[i] ≠ C[j] := fun he => h ((List.Nodup.getElem_inj_iff hC.2.1).1 he)
  have hlength {u v : V} (p : G.Walk u v) (huv : u ≠ v) : 2 ≤ p.support.length := by
    cases p with
    | nil => exact (huv rfl).elim
    | cons _ q => exact Nat.succ_le_succ (List.length_pos_of_mem q.start_mem_support)
  have hPl := hlength P (hne (by omega) (by omega) (by omega))
  have hQl := hlength Q (hne (by omega) hd (by omega))
  obtain ⟨hPc, hPconn⟩ := φ.isCompact_isConnected_pathImage hP hPl
  obtain ⟨hQc, hQconn⟩ := φ.isCompact_isConnected_pathImage hQ hQl
  obtain ⟨hDisc, hBd⟩ := isClosedDisc_closedInner (φ.isOArc_cycleImage hC (fun _ _ => mem_univ _))
  have hcross := φ.pairsCrossOn_cycleImage hC (fun _ _ => mem_univ _) hab hbc hcd hd
  rw [← hBd] at hcross
  have hmeet := disc_crossing (closedInner (φ.cycleImage C))
    (φ.pathImage P.support) (φ.pathImage Q.support) _ _ _ _ hDisc hPin hQin hPc hQc hPconn hQconn
    (φ.pt_mem_pathImage hP hPl P.start_mem_support) (φ.pt_mem_pathImage hP hPl P.end_mem_support)
    (φ.pt_mem_pathImage hQ hQl Q.start_mem_support) (φ.pt_mem_pathImage hQ hQl Q.end_mem_support) hcross
  exact Set.not_disjoint_iff_nonempty_inter.2 hmeet
    (φ.disjoint_pathImage hP hQ (fun _ hx hy => Set.disjoint_left.1 hdis hx hy))

end Paper2.HighTangle
