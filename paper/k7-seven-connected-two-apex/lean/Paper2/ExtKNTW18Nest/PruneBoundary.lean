module

public import Paper2.ExtKNTW18Leaps
import GraphMinor.GM09.Section10e

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.GM09 Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

private theorem exists_slot_collapse {n m : ℕ} {i : Fin (m + 1) → Fin (n + 1)}
    (hi : StrictMono i) :
    ∃ f g, GaloisConnection f g ∧ g (Fin.last m) = Fin.last n ∧ ∀ j, f (i j) = j := by
  classical
  let g (j : Fin (m + 1)) := if j = Fin.last m then Fin.last n else i j
  have hlast : g (Fin.last m) = Fin.last n := by simp [g]
  have hg : Monotone g := by
    intro a b hab
    by_cases hb : b = Fin.last m
    · exact (hb ▸ hlast) ▸ Fin.le_last _
    have ha : a ≠ Fin.last m := fun he => hb (le_antisymm (Fin.le_last _) (he ▸ hab))
    simpa only [g, ha, hb, ite_false] using hi.monotone hab
  let F (k : Fin (n + 1)) := Finset.univ.filter fun j => k ≤ g j
  have hF (k : Fin (n + 1)) : (F k).Nonempty := ⟨Fin.last m, by simp [F, hlast, Fin.le_last]⟩
  let f (k : Fin (n + 1)) := (F k).min' (hF k)
  have hfg : GaloisConnection f g := fun k j =>
    ⟨fun h => ((Finset.mem_filter.mp ((F k).min'_mem (hF k))).2).trans (hg h),
      fun h => (F k).min'_le _ (by simp [F, h])⟩
  refine ⟨f, g, hfg, hlast, fun j => le_antisymm ((hfg _ _).mpr ?_) ?_⟩
  · by_cases h : j = Fin.last m
    · exact (h ▸ hlast) ▸ Fin.le_last _
    · simp [g, h]
  · by_contra! h
    have hf : f (i j) ≠ Fin.last m := fun he => (Fin.le_last j).not_gt (he ▸ h)
    have hj := (hfg (i j) _).mp le_rfl
    rw [show g (f (i j)) = i (f (i j)) by simp [g, hf]] at hj
    exact (hi h).not_ge hj

/-- Restricting to a nonempty subset of the boundary of a society with
unchanged graph preserves its linear depth. Collapse consecutive old
slots and leave the wraparound gap unloaded. -/
theorem depth_of_boundary_restriction {d : ℕ} (hG : U.G = S.G)
    (hres : S.Ω.IsRestriction U.Ω.bar U.Ω) (hU : U.Ω.bar.Nonempty)
    (hd : S.HasLinearDecompositionOfDepthLE d) : U.HasLinearDecompositionOfDepthLE d := by
  classical
  obtain ⟨n | n, t, X, hX, hXd⟩ := hd
  · obtain ⟨u, hu⟩ := hU
    obtain ⟨i, _⟩ := hX.range_t ▸ hres.bar_subset hu
    exact Fin.elim0 i
  let L := (List.ofFn t).filter fun v => decide (v ∈ U.Ω.bar)
  have hL (v : V) : v ∈ L ↔ v ∈ U.Ω.bar := by
    simp only [L, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
    change v ∈ range t ∧ v ∈ U.Ω.bar ↔ _
    rw [hX.range_t]
    exact ⟨And.right, fun h => ⟨hres.bar_subset h, h⟩⟩
  have hpos : 0 < L.length := by
    obtain ⟨v, hv⟩ := hU
    exact List.length_pos_of_mem ((hL v).mpr hv)
  obtain ⟨k, hk⟩ : ∃ k, L.length = k + 1 := ⟨L.length - 1, by omega⟩
  have hsub : L.Sublist (List.ofFn t) := List.filter_sublist
  obtain ⟨e, he⟩ := List.sublist_iff_exists_fin_orderEmbedding_get_eq.mp hsub
  let l (j : Fin (k + 1)) := Fin.cast hk.symm j
  let i (j : Fin (k + 1)) : Fin (n + 1) :=
    ⟨(e (l j)).val, by simpa only [List.length_ofFn] using (e (l j)).isLt⟩
  let w (j : Fin (k + 1)) := L.get (l j)
  have htw (j : Fin (k + 1)) : t (i j) = w j := by
    simpa only [i, w, List.get_eq_getElem, List.getElem_ofFn] using (he (l j)).symm
  have hi : StrictMono i := fun _ _ h => e.strictMono (show l _ < l _ from h)
  have hw : List.ofFn w = L := by
    apply List.ext_getElem
    · simp [hk]
    · intro j hj _
      rw [List.getElem_ofFn]
      rfl
  have hwrange : range w = U.Ω.bar := by
    ext v
    rw [← hL, ← hw]
    exact List.mem_ofFn.symm
  have hcw : U.Ω.IsClockwiseSeq (List.ofFn w) := by
    rw [hw]
    exact hres.isClockwiseSeq_iff.mpr ⟨fun v hv => (hL v).mp hv, hX.clockwise_t.sublist hsub⟩
  obtain ⟨f, g, hfg, hglast, hfi⟩ := exists_slot_collapse hi
  obtain ⟨a, b, hroot, hedge, hgap, hwrap⟩ := arcs_of_linear_decomposition hX hXd
  choose a' b' hslot hg using fun v : V => reindex_arc hfg (a v) (b v)
  have htrans (j : Fin (k + 1)) : {v ∈ V(U.G) | j ∈ arcGaps (a' v) (b' v)} ⊆
      {v ∈ V(S.G) | g j ∈ arcGaps (a v) (b v)} := fun v hv => ⟨hG ▸ hv.1, hg v _ hv.2⟩
  have hwidth (j : Fin k) : {v ∈ V(U.G) | j.castSucc ∈ arcGaps (a' v) (b' v)}.ncard ≤ d := by
    by_cases hgj : g j.castSucc = Fin.last n
    · have hemm := htrans j.castSucc
      rw [hgj, hwrap] at hemm
      rw [eq_empty_of_subset_empty hemm, ncard_empty]
      omega
    · let z : Fin n := ⟨(g j.castSucc).val, lt_of_le_of_ne (Fin.le_last _) (Fin.val_ne_of_ne hgj)⟩
      exact (ncard_le_ncard (htrans j.castSucc) (S.finite_V.subset fun _ h => h.1)).trans (hgap z)
  have hlast : {v ∈ V(U.G) | Fin.last k ∈ arcGaps (a' v) (b' v)}.ncard ≤ 0 := by
    have hs := htrans (Fin.last k)
    rw [hglast, hwrap] at hs
    rw [eq_empty_of_subset_empty hs, ncard_empty]
  have h := linear_depth_of_arc_gaps (S := U) (t := w)
    (by rw [show w = t ∘ i from funext fun j => (htw j).symm]; exact hX.injective_t.comp hi.injective)
    hwrange hcw a' b' (fun j => by
      have hz := hslot (t (i j)) (mem_image_of_mem f (hroot (i j)))
      simpa only [hfi, htw] using hz) (fun e he => by
        obtain ⟨j, hj⟩ := hedge e (hG ▸ he)
        exact ⟨f j, fun v hv => hslot v (mem_image_of_mem f (hj v (hG ▸ hv)))⟩) hwidth hlast
  simpa only [Nat.add_zero] using h

/-- Feet isolated in the exterior and outside the host's boundary may be
removed from the truncation boundary. Its graph and linear depth are preserved. -/
theorem prune_isolated_exterior_feet (htr : IsPlanarTruncation S U N) {d : ℕ}
    (hd : U.HasLinearDecompositionOfDepthLE d) {X : Set V}
    (hXU : X ⊆ U.Ω.bar) (hXS : Disjoint X S.Ω.bar) (hX : ∀ v ∈ X, ∀ e, ¬ N.G.Inc e v)
    (hne : (U.Ω.bar \ X).Nonempty) :
    ∃ W O, IsPlanarTruncation S W O ∧ W.G = U.G ∧ W.Ω.bar = U.Ω.bar \ X ∧
      W.HasLinearDecompositionOfDepthLE d := by
  obtain ⟨hU, hN, hUnion, hΩo, hΩi, hmeet, hr⟩ := htr
  let Y := V(N.G) \ X
  let H := N.G.induce Y
  have hH : H ≤ N.G := induce_le sdiff_subset
  have hE : E(H) = E(N.G) := by
    refine hH.edgeSet_mono.antisymm ?_
    intro e he
    obtain ⟨v, w, hl⟩ := N.G.exists_isLink_of_mem_edgeSet he
    have hclean (u : V) (hu : N.G.Inc e u) : u ∉ X := fun hx => hX u hx e hu
    exact (show H.IsLink e v w from ⟨hl, ⟨hl.left_mem, hclean v hl.inc_left⟩,
      ⟨hl.right_mem, hclean w hl.inc_right⟩⟩).edge_mem
  let Ω := U.Ω.restrict (U.Ω.bar \ X) sdiff_subset
  have hΩ : Ω.bar = U.Ω.bar \ X := U.Ω.restrict_bar _
  let W : Society V E := {U with Ω := Ω, bar_subset := hΩ ▸ sdiff_subset.trans U.bar_subset}
  have hbarO : S.Ω.bar ⊆ V(H) :=
    fun v hv => ⟨N.bar_subset (hΩo.symm ▸ hv), fun hx => Set.disjoint_left.mp hXS hx hv⟩
  let O : Neighborhood V E := ⟨H, S.Ω, Ω, N.finite_V.subset hH.vertexSet_mono,
    N.finite_E.subset hH.edgeSet_mono, hbarO,
    hΩ ▸ sdiff_le_sdiff_right (hΩi ▸ N.bar₀_subset)⟩
  have hr' : O.IsRural := hr.ofSubgraph hH (hΩo ▸ (inter_eq_left.mpr hbarO).symm)
    (fun _ _ _ h => hΩo.symm ▸ h) (by
      change Ω.bar = N.Ω₀.bar ∩ (V(N.G) \ X)
      rw [hΩ, hΩi, ← inter_sdiff_assoc, inter_eq_left.mpr (hΩi ▸ N.bar₀_subset)])
    (fun _ _ _ h => hΩi.symm ▸ ((U.Ω.isClockwise3_restrict_iff sdiff_subset).mp h).2.2.2)
  have hHN := hH.trans hN
  have hcover : subgraphUnion S.G U.G H = S.G := by
    refine (Compatible.of_le_le (subgraphUnion_le hU hHN) le_rfl).ext ?_ ?_
    · rw [vertexSet_subgraphUnion, ← hUnion, vertexSet_subgraphUnion]
      exact (union_subset_union Subset.rfl sdiff_subset).antisymm (by
        rintro v (hv | hv)
        · exact Or.inl hv
        · by_cases hx : v ∈ X
          · exact Or.inl (U.bar_subset (hXU hx))
          · exact Or.inr ⟨hv, hx⟩)
    · rw [edgeSet_subgraphUnion hU hHN, hE, ← edgeSet_subgraphUnion hU hN, hUnion]
  have hI : V(U.G) ∩ V(H) = Ω.bar := by
    change V(U.G) ∩ (V(N.G) \ X) = Ω.bar
    rw [← inter_sdiff_assoc, hmeet, hΩ]
  refine ⟨W, O, ⟨hU, hHN, hcover, rfl, rfl, hI, hr'⟩, rfl, hΩ,
    depth_of_boundary_restriction (S := U) (U := W) rfl ?_ (hΩ ▸ hne) hd⟩
  exact hΩ.symm ▸ U.Ω.isRestriction_restrict sdiff_subset

end Paper2.ExtKNTW18Nest
