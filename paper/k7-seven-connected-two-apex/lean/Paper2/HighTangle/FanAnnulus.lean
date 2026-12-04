module

public import Paper2.HighTangle.AnnularPocket
public import Paper2.HighTangle.AnnulusDrawing
public import Paper2.HighTangle.CycleSplice
public import Paper2.HighTangle.Fans

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} [Finite V] {G : SimpleGraph V} {x : V} {Y R I : Set V} {k : ℕ}

/-- Truncate each arm at its first meeting with the innermost working
boundary. The initial edges and the disjoint tails retain their owners. -/
theorem Fan.trim_at_boundary (P : Fan G x Y k) (inside : Y ⊆ I)
    (guard : boundary G I ⊆ R) (start : ∀ i, P.first i ∉ I) :
    ∃ Q : Fan G x R k, Q.first = P.first ∧ Q.vertices ⊆ P.vertices ∧
      (∀ i, walkVertices (Q.walk i) ∩ R = {Q.last i}) ∧
      ∀ i, walkVertices (Q.walk i) ⊆ walkVertices (P.walk i) := by
  classical
  let B := (Set.toFinite R).toFinset
  have hits (i : Fin k) : ∃ v ∈ B, v ∈ (P.walk i).support := by
    obtain ⟨v, hv, hbd⟩ := boundary_meets_connected_set (P.walk i).connected_induce_support
      ⟨P.last i, (P.walk i).end_mem_support, inside (P.last_mem i)⟩
      ⟨P.first i, (P.walk i).start_mem_support, start i⟩
    exact ⟨v, (Set.toFinite R).mem_toFinset.2 (guard hbd), hv⟩
  have segment (i : Fin k) : ∃ v ∈ R, ∃ Q : G.Walk (P.first i) v,
      Q.IsPath ∧ walkVertices Q ⊆ walkVertices (P.walk i) ∧ walkVertices Q ∩ R = {v} := by
    obtain ⟨v, hv, hP, hfirst⟩ := (P.walk i).exists_mem_support_forall_mem_support_imp_eq B (by
      obtain ⟨v, hv, hP⟩ := hits i
      exact ⟨v, Finset.mem_filter.2 ⟨hv, hP⟩⟩)
    have hvR := (Set.toFinite R).mem_toFinset.1 hv
    let Q := (P.walk i).takeUntil v hP
    refine ⟨v, hvR, Q, (P.isPath i).takeUntil hP, fun _ hz => (P.walk i).support_takeUntil_subset_support hP hz, ?_⟩
    refine subset_antisymm ?_ (singleton_subset_iff.2 ⟨Q.end_mem_support, hvR⟩)
    exact fun z hz => hfirst z ((Set.toFinite R).mem_toFinset.2 hz.2) hz.1
  choose last hlast Q hpath hsub hfirst using segment
  let out : Fan G x R k :=
    { first := P.first
      last := last
      edge := P.edge
      walk := Q
      isPath := hpath
      last_mem := hlast
      center_avoided := fun i h => P.center_avoided i (hsub i h)
      disjoint := fun i j h => (P.disjoint h).mono (hsub i) (hsub j) }
  refine ⟨out, rfl, ?_, hfirst, hsub⟩
  rintro v (rfl | hv)
  · exact Or.inl rfl
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
    exact Or.inr (mem_iUnion.2 ⟨i, hsub i hi⟩)

section Drawings

open GraphMinor Surface GM11 GM09.PlanarNests

variable {S : Type} [TopologicalSpace S] [T2Space S]

omit [T2Space S] in
private theorem boundary_points_of_paths_and_rings {J : Drawing S} {Δ : Set S} {ι κ : Type*}
    (R : ι → Drawing S) (P : κ → Drawing S) (y : κ → S)
    (hJ : J.U = ⋃ i : ι ⊕ κ, (Sum.elim R P i).U)
    (hR : ∀ i, Disjoint (R i).U (discBd Δ)) (hP : ∀ i, (P i).U ∩ discBd Δ = {y i}) :
    J.U ∩ discBd Δ = range y := by
  ext z
  rw [hJ]
  constructor
  · rintro ⟨hz, hb⟩
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rcases i with i | i
    · exact (Set.disjoint_left.1 (hR i) hi hb).elim
    · exact ⟨i, (hP i ▸ ⟨hi, hb⟩ : z ∈ ({y i} : Set S)).symm⟩
  · rintro ⟨i, rfl⟩
    have h : y i ∈ (P i).U ∩ discBd Δ := (hP i).symm ▸ mem_singleton _
    exact ⟨mem_iUnion.2 ⟨Sum.inr i, h.1⟩, h.2⟩

/-- Reroute within the union of the original paths and working rings.
The original fan centres can be omitted from that union before rerouting. -/
theorem annulus_on_paths_and_rings [ConnectedSpace S] (dkw : DKW2012_5_1) (hS : IsClosedSurface S)
    {H : Drawing S} {Δ Δ₀ : Set S} (hΔ : IsClosedDisc Δ)
    {t s : ℕ} (ht : 0 < t) (R : Fin (t + s + 3) → Drawing S)
    (hRN : IsDiscNest H Δ (R 0) (R (Fin.last (t + s + 2))) R)
    (hRbd : ∀ j, Disjoint (R j).U (discBd Δ)) (hRcard : ∀ j, 2 ≤ (R j).V.ncard)
    (hInner : Δ₀ ⊆ GraphMinor.GM14.discIns Δ (R 0)) (X Y : Fin t ↪ S)
    (hX : ∀ i, X i ∈ interior Δ₀) (P : Fin t → Drawing S)
    (hP : ∀ i, (P i).IsSubdrawing H ∧ (P i).IsPathBetween (X i) (Y i) ∧ (P i).U ⊆ Δ)
    (hPbd : ∀ i, (P i).U ∩ discBd Δ = {Y i})
    (hDis : Pairwise fun i j => Disjoint (P i).V (P j).V) :
    ∃ (C : Fin s → Drawing S) (Q : Fin t → Drawing S) (Y' : Fin t ↪ S),
      (∀ j, (C j).IsSubdrawing H ∧ (C j).IsCircuit ∧ (C j).U ⊆ Δ \ discBd Δ ∧
        Δ₀ ⊆ interior (GraphMinor.GM14.discIns Δ (C j))) ∧
      (Pairwise fun i j => Disjoint (C i).V (C j).V) ∧
      Monotone (fun j => GraphMinor.GM14.discIns Δ (C j)) ∧ range Y' = range Y ∧
      (∀ i, (Q i).IsSubdrawing H ∧ (Q i).IsPathBetween (X i) (Y' i)) ∧
      (Pairwise fun i j => Disjoint (Q i).V (Q j).V) ∧
      (∀ i j, IsDrawingPath (Drawing.inf H (C j) (Q i))) ∧
      (∀ i, (Q i).U ⊆ (⋃ j, (R j).U) ∪ ⋃ j, (P j).U) := by
  let A : Fin (t + s + 3) ⊕ Fin t → Drawing S := Sum.elim R P
  have hA : ∀ i, (A i).IsSubdrawing H := Sum.rec (fun j => (hRN.1 j).1) (fun i => (hP i).1)
  obtain ⟨J, hJH, hAJ, hJU⟩ := exists_union_subdrawing A hA
  have hJN : IsDiscNest J Δ (R 0) (R (Fin.last (t + s + 2))) R :=
    ⟨fun j => ⟨hAJ (.inl j), (hRN.1 j).2⟩, hRN.2⟩
  have hJΔ : J.U ⊆ Δ := by
    rw [hJU]
    exact iUnion_subset (Sum.rec (fun j => (hRN.1 j).2.2) (fun i => (hP i).2.2))
  have hY := boundary_points_of_paths_and_rings R P Y hJU hRbd hPbd
  obtain ⟨C, Q, Y', hC, hCd, hCn, hY', hQ, hQd, hi⟩ :=
    annulus dkw hS hΔ hJΔ ht R hJN hRbd hRcard hInner X Y hX hY P
      (fun i => ⟨hAJ (.inr i), (hP i).2.1⟩) hDis
  have hCH j := (hC j).1.trans hJH
  have hQH i := (hQ i).1.trans hJH
  refine ⟨C, Q, Y', fun j => ⟨hCH j, (hC j).2⟩, hCd, hCn, hY',
    fun i => ⟨hQH i, (hQ i).2⟩, hQd, ?_, ?_⟩
  · intro i j
    rw [GraphMinor.GM14.Drawing.ext_UV
      ((Drawing.inf_U (hCH j) (hQH i)).trans (Drawing.inf_U (hC j).1 (hQ i).1).symm)
      ((Drawing.inf_V (hCH j) (hQH i)).trans (Drawing.inf_V (hC j).1 (hQ i).1).symm)]
    exact hi i j
  · intro i z hz
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hJU ▸ (hQ i).1.U_subset hz)
    rcases j with j | j
    · exact Or.inl (mem_iUnion.2 ⟨j, hj⟩)
    · exact Or.inr (mem_iUnion.2 ⟨j, hj⟩)

/-- Trim all original tails at the boundary of the clean core and apply
the annulus lemma on the fan side of that boundary. The new paths use
only the original tails and the working rings. -/
theorem reroute_tails_into_working_annulus [ConnectedSpace S] (dkw : DKW2012_5_1)
    (hS : IsClosedSurface S) {H Z : Drawing S} {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (hZH : Z.IsSubdrawing H) (hZ : discBd Δ = Z.U) {t s : ℕ} (ht : 0 < t)
    (R : Fin (t + s + 3) → Drawing S)
    (hRN : IsDiscNest H Δ (R 0) (R (Fin.last (t + s + 2))) R)
    (hRbd : ∀ j, Disjoint (R j).U (discBd Δ)) (hRcard : ∀ j, 2 ≤ (R j).V.ncard)
    (X : Fin t ↪ S) (Y : Fin t → S) (P : Fin t → Drawing S)
    (hx : ∀ i, X i ∈ interior (GraphMinor.GM14.discIns Δ (R 0))) (hy : ∀ i, Y i ∉ Δ)
    (hP : ∀ i, (P i).IsSubdrawing H ∧ (P i).IsPathBetween (X i) (Y i))
    (hDis : Pairwise fun i j => Disjoint (P i).V (P j).V) :
    ∃ (C : Fin s → Drawing S) (Q : Fin t → Drawing S) (Y' : Fin t ↪ S),
      (∀ j, (C j).IsSubdrawing H ∧ (C j).IsCircuit ∧ (C j).U ⊆ Δ \ discBd Δ ∧
        GraphMinor.GM14.discIns Δ (R 0) ⊆ interior (GraphMinor.GM14.discIns Δ (C j))) ∧
      (Pairwise fun i j => Disjoint (C i).V (C j).V) ∧
      Monotone (fun j => GraphMinor.GM14.discIns Δ (C j)) ∧ range Y' ⊆ Z.V ∧
      (∀ i, (Q i).IsSubdrawing H ∧ (Q i).IsPathBetween (X i) (Y' i)) ∧
      (Pairwise fun i j => Disjoint (Q i).V (Q j).V) ∧
      (∀ i j, IsDrawingPath (Drawing.inf H (C j) (Q i))) ∧
      (∀ i, (Q i).U ⊆ (⋃ j, (R j).U) ∪ ⋃ j, (P j).U) := by
  have hS₀ := (GraphMinor.GM14.discIns_spec hΔ (hRN.1 0).2.1 (hRN.1 0).2.2).1.1
  have ha (i) := interior_mono hS₀ (hx i)
  have hfront := (GM14.IsClosedDisc.frontier_eq_discBd hS hΔ).trans hZ
  choose z hz W hWP hpath hWΔ hmeet using fun i =>
    first_drawn_disc_contact (hP i).1 hZH hΔ.isCompact.isClosed hfront (hP i).2 (ha i) (hy i)
  have hWD : Pairwise fun i j => Disjoint (W i).V (W j).V :=
    fun i j h => (hDis h).mono (hWP i).1 (hWP j).1
  let K : Fin t ↪ S := ⟨z, by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.1 (hWD hne) (path_start_mem (Drawing.IsPathBetween.symm (hpath i)))
      (he.symm ▸ path_start_mem (Drawing.IsPathBetween.symm (hpath j)))⟩
  obtain ⟨C, Q, Y', hC, hCd, hCN, hY', hQ, hQd, hcontact, hUse⟩ :=
    annulus_on_paths_and_rings dkw hS hΔ ht R hRN hRbd hRcard Subset.rfl X K hx W
      (fun i => ⟨(hWP i).trans (hP i).1, hpath i, hWΔ i⟩)
      (fun i => hZ.symm ▸ hmeet i) hWD
  refine ⟨C, Q, Y', hC, hCd, hCN, hY'.symm ▸ range_subset_iff.2 hz, hQ, hQd, hcontact, fun i => ?_⟩
  exact (hUse i).trans (union_subset_union Subset.rfl (iUnion_mono fun j => (hWP j).U_subset))

end Drawings

end Paper2.HighTangle
