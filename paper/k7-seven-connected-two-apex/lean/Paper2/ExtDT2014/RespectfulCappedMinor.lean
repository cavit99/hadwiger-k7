module

public import Paper2.ExtDT2014.CellularPortrayal
public import Paper2.ExtDT2014.CappedCuffDeletion
public import Paper2.ExtDT2014.CuffMetricDeletion
public import Paper2.ExtDT2014.FineCuffTangle
import GraphMinor.GM17.CellPartitionFace

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.Hypergraph GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z] [T2Space Z]

/-- The paired cellular drawings give a respectful metric on the rooted
capped minor, with a loss of at most fourteen in order and distance for
each cuff. The resulting tangle agrees with the cell-induced tangle on
separations of the finer drawing whose order fits the final tangle. -/
theorem exists_respectful_capped_drawnMinor
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r m : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (cap : GM19.IsCappedSurface π.S Z)
    (hm : 14 * (cuffs π.S).ncard + 2 ≤ m) (hmr : 3 * m ≤ r)
    (hbudget : 2 * m + (2 * m) * p < θ) :
    ∃ (D Q : Drawing Z) (hV : D.V = cap.emb '' π.Γ.N)
      (T' : Set (Hypergraph Z (Set Z) × Hypergraph Z (Set Z))) (d' : Set Z → Set Z → ℕ),
      D.IsSubdrawing Q ∧ Q.V = D.V ∧ Q.E = D.E ∪ borderGapEdges π.Γ cap ∧
      IsTangle Q.toHypergraph m (GM19.skeletonTangle cap.emb Q.toHypergraph
        (portrayalCellTangle π T (2 * m)) m) ∧
      (∀ e ∈ D.E, ∃ c L u v, π.Γ.IsGap c L u v ∧ ¬ (c ∩ bd π.S).Nonempty ∧
        e = cap.emb '' (L \ π.Γ.N)) ∧
      (∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty → ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
        ∃! L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ D.E) ∧
      GM14.HasTangleMetric D (m - 14 * (cuffs π.S).ncard) T' d' ∧
      (∃ M : MinorModel D.toGraph.toSimpleGraph G.skeleton,
        ∀ (n : π.S) (hn : n ∈ π.Γ.N),
          π.nodeVertex n ∈ M.bag ⟨cap.emb n, show cap.emb n ∈ D.V from hV.symm ▸ mem_image_of_mem cap.emb hn⟩) ∧
      (∀ A B : Hypergraph Z (Set Z),
        (A, B) ∈ GM19.skeletonTangle cap.emb Q.toHypergraph (portrayalCellTangle π T (2 * m)) m →
        separationOrder A B < m - 14 * (cuffs π.S).ncard →
        (A ∩ D.toHypergraph, B ∩ D.toHypergraph) ∈ T') ∧
      ∃ f : cuffs π.S → D.R, Function.Injective f ∧
        (∀ Θ, discInt (portrayalPartDisc π cap (.inr Θ)) ⊆ (f Θ).val) ∧
        ∀ Θ Ψ, Θ ≠ Ψ → m - 14 * (cuffs π.S).ncard ≤ d' (f Θ).val (f Ψ).val := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let : ConnectedSpace π.S := π.connected
  let : ConnectedSpace Z := cap.connected
  obtain ⟨D, hDV, hD, hModel, hgap, _hacc, htri, ⟨f, hf, hpart⟩, hedge, hreg, hcell,
    Q, hQV, hQ, hQE, hQacc⟩ := exists_cellular_drawnMinor_with_borderGaps hT π htrue hw hred cap
  obtain ⟨F, hFV, _, hFE, _, ⟨hFcell, _, hFcap⟩, _⟩ :=
    exists_cappedBoundaryDrawing π.isSurface cap π.Γ hcell hreg
  have hEF (c L : Set π.S) (u v : π.S) (hL : π.Γ.IsGap c L u v) :
      cap.emb '' (L \ π.Γ.N) ∈ F.E :=
    hFE.symm ▸ ⟨L, ⟨c, u, v, hL⟩, rfl⟩
  have hDF : D.IsSubdrawing F :=
    ⟨(hDV.trans hFV.symm).subset, fun e he => by
      obtain ⟨c, L, u, v, hL, _, rfl⟩ := hedge e he
      exact hEF c L u v hL⟩
  have hDQ : D.IsSubdrawing Q := ⟨hQV.symm.subset, hQE.symm ▸ subset_union_left⟩
  have hNonempty : D.V.Nonempty := by
    have h := (π.sub_two_mul_warp_le_ncard_domγ hT htrue.1 hw).2
    have hpos : 0 < π.Γ.N.ncard := by
      have hR := hred.1
      unfold portrayalRedundancy at hR
      omega
    exact hDV.symm ▸ ((ncard_pos π.Γ.finite_N).mp hpos).image _
  let n := (cuffs π.S).ncard
  let : Fintype (cuffs π.S) := (cuff_statement π.S π.isSurface).2.1.fintype
  let index : Fin n ≃ cuffs π.S :=
    (finCongr (by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq])).trans (Fintype.equivFin _).symm
  obtain ⟨H, hHD, hHV, hHF, hstep, hH₀E, hHcap, _, hInc⟩ :=
    exists_cappedSkeleton_cuff_deletion_chain π.isSurface π.Γ cap hFV (hDV.trans hFV.symm)
      hNonempty hDF hD hEF hFcap (fun c hc _ => hFcell c hc) index
  have hH₀ : H 0 = Q := Drawing.ext_of_V_E ((hHV 0).trans (hFV.trans (hQV.trans hDV).symm))
    (hH₀E.trans hQE.symm)
  have hQcap (Θ : Set π.S) (hΘ : Θ ∈ cuffs π.S) : cap.cuffDisc Θ ∈ Q.R :=
    hH₀ ▸ hHcap Θ hΘ
  have hQgap (c : Set π.S) (hc : c ∈ π.Γ.C) (u : π.S) (hu : u ∈ tilde c)
      (v : π.S) (hv : v ∈ tilde c) (huv : u ≠ v) :
      ∃ L, π.Γ.IsGap c L u v ∧ cap.emb '' (L \ π.Γ.N) ∈ Q.E := by
    by_cases hb : (c ∩ bd π.S).Nonempty
    · obtain ⟨L, hL⟩ := π.Γ.exists_gap_pair hc hu hv huv
      exact ⟨L, hL, hQE.symm ▸ Or.inr ⟨c, L, u, v, hL, hb, rfl⟩⟩
    · obtain ⟨L, ⟨hL, he⟩, _⟩ := hgap c hc hb u hu v hv huv
      exact ⟨L, hL, hDQ.2 he⟩
  have hQseam (c : Set π.S) (hc : c ∈ π.Γ.C) (hb : (c ∩ bd π.S).Nonempty) :
      cap.emb '' ((closure c ∩ bd π.S) \ π.Γ.N) ∈ Q.E := by
    obtain ⟨u, v, hL⟩ := border_gap π.isSurface hc hb
    exact hQE.symm ▸ Or.inr ⟨c, _, u, v, hL, hb, rfl⟩
  have hQtri (c : Set π.S) (hc : c ∈ π.Γ.C) (ht : 3 ≤ (tilde c).ncard) :
      cap.emb '' discInt (closure c) ∈ Q.R := by
    let R := cap.emb '' discInt (closure c)
    have hi : ¬ (c ∩ bd π.S).Nonempty := fun hb => by
      have := (π.Γ.border_cell c hc hb).1
      omega
    have hRD : R ∈ D.R := htri c hc hi ht
    have hRF : R ∈ F.R := hFcell c hc
    have hQF : Q.IsSubdrawing F := hH₀ ▸ (hHF 0).1
    obtain ⟨R', hR', hRR'⟩ := region_containing_old_region hQF hRF
    obtain ⟨R'', hR'', hR'R''⟩ := region_containing_old_region hDQ hR'
    obtain ⟨x, hx⟩ := region_nonempty hRD
    have hEq := region_eq_of_mem hRD hR'' hx (hR'R'' (hRR' hx))
    have he : R' = R := (hEq.symm ▸ hR'R'' : R' ⊆ R).antisymm hRR'
    change R ∈ Q.R
    exact he ▸ hR'
  obtain ⟨d, hd, hdist⟩ := exists_metric_of_boundary_drawing hT π htrue hw hred cap
    hQ (hQV.trans hDV) hreg hQacc hQcap hcell hQgap hQseam hQtri (by omega) hmr hbudget
  let T₀ := GM19.skeletonTangle cap.emb (H 0).toHypergraph (portrayalCellTangle π T (2 * m)) m
  have hd₀ : GM14.HasTangleMetric (H 0) m T₀ d := by
    unfold T₀
    rw [hH₀]
    exact hd
  let capFace (i : ℕ) : Set Z := if h : i < n then cap.cuffDisc (index ⟨i, h⟩).val else ∅
  obtain ⟨T', d', hd', hConf, hCompare⟩ := exists_metric_after_cuff_edge_deletions cap.isClosedSurface
    H capFace (n := n) hd₀ (by change 14 * (cuffs π.S).ncard + 1 ≤ m; omega)
    (fun i _ => hstep i) (fun i _ => (hHV i).trans (hHV 0).symm)
    (fun i _ => (hHF i).2) (fun i hi => by
      simp only [capFace, dite_eq_left hi]
      exact hHcap (index ⟨i, hi⟩).val (index ⟨i, hi⟩).2)
    (fun i hi e he => by
      simp only [capFace, dite_eq_left hi]
      exact hInc ⟨i, hi⟩ e he)
  rw [hHD] at hd' hConf hCompare
  rw [hH₀] at hCompare
  have hT₀ : T₀ = GM19.skeletonTangle cap.emb Q.toHypergraph (portrayalCellTangle π T (2 * m)) m := by
    unfold T₀
    rw [hH₀]
  rw [hT₀] at hConf
  have hCapSub (Θ : cuffs π.S) : cap.cuffDisc Θ.val ⊆ (f Θ).val := by
    refine fun x hx => hpart Θ ⟨Or.inl (subset_closure hx), ?_⟩
    have hDisc := (portrayalPartDisc_isClosedDisc π cap (.inr Θ)).1
    have hO : IsOpenDisc (cap.cuffDisc Θ.val) := by
      rw [cap.cuffDisc_eq_discInt π.isSurface Θ.2]
      exact isOpenDisc_interior cap.isClosedSurface (cap.cuffDisc_closedDisc Θ.val Θ.2)
    have hi := interior_maximal (fun y hy => Or.inl (subset_closure hy) :
      cap.cuffDisc Θ.val ⊆ portrayalPartDisc π cap (.inr Θ)) hO.1 hx
    exact fun h => ((IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hDisc).symm ▸ h).2 hi
  refine ⟨D, Q, hDV, T', d', hDQ, hQV, hQE, hd.1.2.1, hedge, hgap,
    hd', hModel, hConf, f, hf, hpart, ?_⟩
  intro Θ Ψ hne
  exact (Nat.sub_le_sub_right (hdist Θ.val Ψ.val Θ.2 Ψ.2 (fun h => hne (Subtype.ext h))) _).trans
    (hCompare _ (Or.inr (hQcap Θ.val Θ.2)) _ (Or.inr (hQcap Ψ.val Ψ.2))
      _ (Or.inr (f Θ).2) _ (Or.inr (f Ψ).2) (hCapSub Θ) (hCapSub Ψ)).1

end Paper2.ExtDT2014
