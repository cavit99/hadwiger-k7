module

public import Paper2.HighTangle.TerminalAnnulus
import GraphMinor.GM11.ArcDrawings
import GraphMinor.GM11.OArcCircuit
import GraphMinor.GM11.RadialBasics
import GraphMinor.GM11.Walks

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM09.PlanarNests
open Set

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S]

private theorem span_families {H : Drawing S} {ι : Type*} (D : ι → Drawing S)
    (hD : ∀ i, (D i).IsSubdrawing H) :
    let J := H.span (⋃ i, (D i).V) (⋃ i, (D i).E)
    J.V = ⋃ i, (D i).V ∧ J.E = ⋃ i, (D i).E := by
  dsimp only
  have hV : (⋃ i, (D i).V) ⊆ H.V := iUnion_subset fun i => (hD i).1
  have hE : (⋃ i, (D i).E) ⊆ H.E := iUnion_subset fun i => (hD i).2
  constructor
  · rw [Drawing.span_V, Drawing.spanV, inter_eq_left.2 hV, inter_eq_left.2 hE]
    apply union_eq_left.2
    intro x hx
    obtain ⟨e, he, hxe, hxH⟩ := mem_iUnion₂.1 hx
    obtain ⟨i, hi⟩ := mem_iUnion.1 he
    exact mem_iUnion.2 ⟨i, ((hD i).closure_inter_V hi).symm.subset ⟨hxe, hxH⟩ |>.2⟩
  · rw [Drawing.span_E, inter_eq_left.2 hE]

/-- The union of the original rings and paths is a subdrawing. Keeping
this exact drawn set prevents a rerouting from acquiring omitted vertices. -/
theorem exists_union_subdrawing {H : Drawing S} {ι : Type*} (D : ι → Drawing S)
    (hD : ∀ i, (D i).IsSubdrawing H) :
    ∃ J : Drawing S, J.IsSubdrawing H ∧ (∀ i, (D i).IsSubdrawing J) ∧ J.U = ⋃ i, (D i).U := by
  let J := H.span (⋃ i, (D i).V) (⋃ i, (D i).E)
  obtain ⟨hv, he⟩ := span_families D hD
  have hDJ (i : ι) : (D i).IsSubdrawing J := by
    change (D i).V ⊆ J.V ∧ (D i).E ⊆ J.E
    rw [show J.V = ⋃ i, (D i).V from hv, show J.E = ⋃ i, (D i).E from he]
    exact ⟨subset_iUnion (fun i => (D i).V) i, subset_iUnion (fun i => (D i).E) i⟩
  refine ⟨J, Drawing.span_isSubdrawing .., hDJ, ?_⟩
  refine subset_antisymm ?_ (iUnion_subset fun i => (hDJ i).U_subset)
  intro z hz
  have hv' : J.V = ⋃ i, (D i).V := hv
  have he' : J.E = ⋃ i, (D i).E := he
  have hz' := hz
  rw [J.U_eq, hv', he'] at hz'
  rcases hz' with hz | hz
  · obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    exact mem_iUnion.2 ⟨i, (D i).V_subset_U hi⟩
  · obtain ⟨e, he, hze⟩ := mem_iUnion₂.1 hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 he
    exact mem_iUnion.2 ⟨i, (D i).closure_subset_U hi hze⟩

private theorem inf_independent_of_host {H J A B : Drawing S}
    (hAH : A.IsSubdrawing H) (hBH : B.IsSubdrawing H)
    (hAJ : A.IsSubdrawing J) (hBJ : B.IsSubdrawing J) :
    Drawing.inf H A B = Drawing.inf J A B :=
  GraphMinor.GM14.Drawing.ext_UV ((Drawing.inf_U hAH hBH).trans (Drawing.inf_U hAJ hBJ).symm)
    ((Drawing.inf_V hAH hBH).trans (Drawing.inf_V hAJ hBJ).symm)

private theorem boundary_circuit [ConnectedSpace S] {Δ : Set S} (hΔ : IsClosedDisc Δ)
    {Y : Set S} (hY : Y.Finite) (hne : Y.Nonempty) (hsub : Y ⊆ discBd Δ) :
    ∃ B : Drawing S, B.IsCircuit ∧ B.U = discBd Δ ∧ B.V = Y := by
  obtain ⟨D, hDU, hDV⟩ := exists_drawing_on_oArc hΔ.isOArc_discBd hY hne hsub
  obtain ⟨B, hb, hBD, hBU⟩ := exists_circuit_of_oArc hΔ.isOArc_discBd hDU.symm.subset
  refine ⟨B, hb, hBU, hDV ▸ subset_antisymm hBD.1 ?_⟩
  intro v hv
  have hvB : v ∈ B.U := hBU.symm ▸ hDU ▸ D.V_subset_U hv
  by_contra hv'
  obtain ⟨e, he, hve⟩ := B.exists_edge_of_mem hvB hv'
  exact ((hBD.2 he).2.1 hve).2 hv

omit [T2Space S] in
private theorem forget_boundary {H B K : Drawing S}
    (hm : H.U ∩ B.U ⊆ H.V ∩ B.V) (hB : B.V ⊆ H.V)
    (hK : K.IsSubdrawing (H.glue B hm)) (hdis : Disjoint K.E B.E) :
    K.IsSubdrawing H := by
  refine ⟨hK.1.trans (union_subset Subset.rfl hB), ?_⟩
  intro e he
  have he' := hK.2 he
  rw [Drawing.glue_E] at he'
  exact he'.resolve_right (Set.disjoint_left.1 hdis he)

/-- Terminal-preserving annulus rerouting after the original paths have
been split at their last contacts with the first circuit. The released
prefixes must miss the middle circuits. The auxiliary boundary circuit
is constructed here and all output paths and circuits lie in the original
drawing. -/
theorem reroute_annulus_from_clean_prefixes [ConnectedSpace S] (hS : IsClosedSurface S)
    {H : Drawing S} {Δ : Set S} (hΔ : IsClosedDisc Δ)
    {s t : ℕ} (ht : 0 < t)
    (C₀ : Fin (s + 1) → Drawing S) (F T : Fin t → Drawing S)
    (X gate Y : Fin t ↪ S)
    (hY : H.U ∩ discBd Δ = range Y)
    (hC : ∀ j, (C₀ j).IsSubdrawing H ∧ (C₀ j).IsCircuit ∧ (C₀ j).U ⊆ Δ)
    (hCbd : ∀ j, Disjoint (C₀ j).U (discBd Δ))
    (hCdis : Pairwise fun i j => Disjoint (C₀ i).V (C₀ j).V)
    (hNest : Monotone fun j => GraphMinor.GM14.discIns Δ (C₀ j))
    (hF : ∀ i, (F i).IsSubdrawing H ∧ (F i).IsPathBetween (X i) (gate i))
    (hT : ∀ i, (T i).IsSubdrawing H ∧ (T i).IsPathBetween (gate i) (Y i) ∧ (T i).U ⊆ Δ)
    (hGate : ∀ i, gate i ∈ (C₀ 0).V ∧ (T i).V ∩ (C₀ 0).V = {gate i})
    (hFdis : Pairwise fun i j => Disjoint (F i).V (F j).V)
    (hTdis : Pairwise fun i j => Disjoint (T i).V (T j).V)
    (hFT : ∀ i j, (F i).V ∩ (T j).V ⊆ {gate i} ∩ {gate j})
    (hFC : ∀ i j, 0 < (j : Fin (s + 1)).val → Disjoint (F i).U (C₀ j).U) :
    ∃ (C : Fin s → Drawing S) (Q : Fin t → Drawing S) (Y' : Fin t ↪ S),
      (∀ j, (C j).IsSubdrawing H ∧ (C j).IsCircuit ∧
        (C j).U ⊆ Δ \ discBd Δ ∧
        GraphMinor.GM14.discIns Δ (C₀ 0) ⊆
          GraphMinor.GM14.discIns Δ (C j) \ (C j).U) ∧
      (Pairwise fun i j => Disjoint (C i).V (C j).V) ∧
      (Monotone fun j => GraphMinor.GM14.discIns Δ (C j)) ∧ range Y' = range Y ∧
      (∀ i, (Q i).IsSubdrawing H ∧ (Q i).IsPathBetween (X i) (Y' i)) ∧
      (Pairwise fun i j => Disjoint (Q i).V (Q j).V) ∧
      ∀ i j, IsDrawingPath (Drawing.inf H (C j) (Q i)) := by
  classical
  have hYV : range Y ⊆ H.V := by
    rintro _ ⟨i, rfl⟩
    exact (hT i).1.1 (path_start_mem (Drawing.IsPathBetween.symm (hT i).2.1))
  obtain ⟨B, hB, hBU, hBV⟩ := boundary_circuit hΔ (finite_range Y)
    ⟨Y ⟨0, ht⟩, mem_range_self _⟩ (hY.symm ▸ inter_subset_right)
  have hm : H.U ∩ B.U ⊆ H.V ∩ B.V := by
    rw [hBU, hBV, hY]
    exact subset_inter hYV Subset.rfl
  let M := H.glue B hm
  have hHM : H.IsSubdrawing M := ⟨subset_union_left, by rw [Drawing.glue_E]; exact subset_union_left⟩
  have hBM : B.IsSubdrawing M := ⟨subset_union_right, by rw [Drawing.glue_E]; exact subset_union_right⟩
  let D : Fin (s + 2) → Drawing S := Fin.lastCases B C₀
  have hD (j : Fin (s + 2)) : (D j).IsSubdrawing M := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · simpa [D] using hBM
    · simpa [D] using (hC k).1.trans hHM
  let A : Fin (s + 2) ⊕ Fin t → Drawing S := Sum.elim D T
  have hA : ∀ i, (A i).IsSubdrawing M :=
    Sum.rec hD (fun i => (hT i).1.trans hHM)
  let J := M.span (⋃ i, (A i).V) (⋃ i, (A i).E)
  obtain ⟨hJV, hJE⟩ := span_families A hA
  have hJM : J.IsSubdrawing M := Drawing.span_isSubdrawing ..
  have hAJ (i : Fin (s + 2) ⊕ Fin t) : (A i).IsSubdrawing J := by
    change _ ⊆ J.V ∧ _ ⊆ J.E
    rw [hJV, hJE]
    exact ⟨subset_iUnion (fun k => (A k).V) i, subset_iUnion (fun k => (A k).E) i⟩
  have hDJ (j : Fin (s + 2)) : (D j).IsSubdrawing J := hAJ (.inl j)
  have hTJ (i : Fin t) : (T i).IsSubdrawing J := hAJ (.inr i)
  have hDB : D (Fin.last (s + 1)) = B := Fin.lastCases_last ..
  have hD₀ (j : Fin (s + 1)) : D j.castSucc = C₀ j := Fin.lastCases_castSucc ..
  have hfirst : D (0 : Fin (s + 2)) = C₀ 0 := hD₀ 0
  have hBΔ : B.U ⊆ Δ := hBU.symm ▸ Surface.discBd_subset Δ
  have hdiscB : GraphMinor.GM14.discIns Δ B = Δ :=
    ((GraphMinor.GM14.discIns_spec hΔ hB hBΔ).2 Δ Subset.rfl hΔ hBU.symm).symm
  have hDprops (j : Fin (s + 2)) : (D j).IsCircuit ∧ (D j).U ⊆ Δ := by
    refine Fin.lastCases ?_ (fun k => ?_) j
    · rw [hDB]
      exact ⟨hB, hBΔ⟩
    · rw [hD₀]
      exact (hC k).2
  have hCD (j : Fin (s + 1)) : Disjoint (C₀ j).V B.V := by
    refine (hCbd j).mono (C₀ j).V_subset_U ?_
    rw [← hBU]
    exact B.V_subset_U
  have hDdis : Pairwise fun i j => Disjoint (D i).V (D j).V := by
    intro i j
    refine Fin.lastCases ?_ (fun k => ?_) i
    · refine Fin.lastCases (fun h => (h rfl).elim) (fun l _ => ?_) j
      simp only [hDB, hD₀]
      exact (hCD l).symm
    · refine Fin.lastCases (fun _ => ?_) (fun l hne => ?_) j
      · simp only [hDB, hD₀]
        exact hCD k
      · simp only [hD₀]
        exact hCdis (fun h => hne (congrArg Fin.castSucc h))
  have hDN : IsDiscNest J Δ (C₀ 0) B D := by
    refine ⟨fun j => ⟨hDJ j, hDprops j⟩, hDdis, ?_, fun h => ⟨hfirst, ?_⟩⟩
    · intro i j
      refine Fin.lastCases ?_ (fun k => ?_) j
      · intro _
        simp only [hDB, hdiscB]
        exact (GraphMinor.GM14.discIns_spec hΔ (hDprops i).1 (hDprops i).2).1.1
      · refine Fin.lastCases ?_ (fun l => ?_) i
        · intro h
          change s + 1 ≤ k.val at h
          omega
        · intro h
          simp only [hD₀]
          exact hNest (show l.val ≤ k.val from h)
    · rw [show (⟨s + 2 - 1, _⟩ : Fin (s + 2)) = Fin.last (s + 1) from Fin.ext (by simp)]
      exact hDB
  have hTP : IsDiscPaths J Δ (C₀ 0) B T :=
    ⟨fun i => ⟨hTJ i, (hT i).2.2, gate i, (hGate i).1, Y i, hBV.symm ▸ mem_range_self i, (hT i).2.1⟩, hTdis⟩
  have hx {e v u : _} (h : J.toGraph.IsLink e v u) (hv : v ∈ (C₀ 0).V) (hu : u ∉ (C₀ 0).V) :
      v ∈ range gate := by
    have he : e ∈ J.E := h.1
    rw [hJE] at he
    obtain ⟨i, he⟩ := mem_iUnion.1 he
    have hM : M.toGraph.IsLink e v u := (hJM.isLink_iff h.1).1 h
    rcases i with j | j
    · change e ∈ (D j).E at he
      have hlink := ((hD j).isLink_iff he).2 hM
      by_cases hz : j = 0
      · subst j
        exact (hu (hfirst ▸ hlink.2.2.1)).elim
      · exact (Set.disjoint_left.1 (hDdis hz) hlink.2.1 (hfirst.symm ▸ hv)).elim
    · change e ∈ (T j).E at he
      have hlink := (((hT j).1.trans hHM).isLink_iff he).2 hM
      have hvin : v ∈ (T j).V ∩ (C₀ 0).V := ⟨hlink.2.1, hv⟩
      rw [(hGate j).2] at hvin
      exact ⟨j, hvin.symm⟩
  obtain ⟨C, P, start, finish, hCN, hPP, hsrange, hfrange, hPends, hCP⟩ :=
    uncross_annulus_at_prescribed_gates hS hΔ hBU.symm D hDN T hTP gate Y (by intro e v u h hv hu; exact hx h hv hu)
      (by intro e v u h hv hu; exact hBV ▸ hv)
  let mid (j : Fin s) : Fin (s + 2) := ⟨j.val + 1, by omega⟩
  let R (j : Fin s) := C (mid j)
  have hRj (j : Fin s) : (R j).IsSubdrawing J := (hCN.1 (mid j)).1
  have hRC (j : Fin s) : (R j).IsCircuit := (hCN.1 (mid j)).2.1
  have hCL : C 0 = C₀ 0 := (hCN.2.2.2 (by omega)).1
  have hCR : C (Fin.last (s + 1)) = B := by
    have h := (hCN.2.2.2 (by omega)).2
    rw [show Fin.last (s + 1) = (⟨s + 2 - 1, _⟩ : Fin (s + 2)) from Fin.ext (by simp)]
    exact h
  have hRidx (j : Fin s) : mid j ≠ Fin.last (s + 1) := by
    intro h
    have hh := congrArg Fin.val h
    change j.val + 1 = s + 1 at hh
    omega
  have hRB (j : Fin s) : Disjoint (R j).E B.E ∧ Disjoint (R j).U B.U := by
    rw [← hCR]
    exact hCN.disjoint_U (hRidx j)
  have hBVH : B.V ⊆ H.V := hBV.symm ▸ hYV
  have hRH (j : Fin s) : (R j).IsSubdrawing H :=
    forget_boundary hm hBVH ((hRj j).trans hJM) (hRB j).1
  have hPj (i : Fin t) : (P i).IsSubdrawing J := (hPP.1 i).1
  have hPB (i : Fin t) : (P i).U ∩ B.U = {finish i} :=
    path_meets_at_start (hPj i) (hDB ▸ hDJ (Fin.last (s + 1)))
      (Drawing.IsPathBetween.symm (hPends i).1) (hPends i).2.2
  have hPH (i : Fin t) : (P i).IsSubdrawing H := by
    apply forget_boundary hm hBVH ((hPj i).trans hJM)
    refine Set.disjoint_left.2 ?_
    intro e he hb
    obtain ⟨z, hz⟩ := he.2.2.1.nonempty
    have hz' : z = finish i := (hPB i).subset ⟨(he.2.1 hz).1, (hb.2.1 hz).1⟩
    have hv : finish i ∈ (P i).V ∩ B.V := (hPends i).2.2.symm ▸ mem_singleton _
    exact (hb.2.1 hz).2 (hz'.symm ▸ hv.2)
  have hFA (i : Fin t) {v : S} (hfv : v ∈ (F i).V) (hJV' : v ∈ J.V) :
      v ∈ (C₀ 0).V := by
    rw [hJV] at hJV'
    obtain ⟨k, hk⟩ := mem_iUnion.1 hJV'
    rcases k with j | j
    · change v ∈ (D j).V at hk
      revert hk
      refine Fin.lastCases ?_ (fun l => ?_) j
      · rw [hDB, hBV]
        intro hvY
        obtain ⟨k, hk⟩ := hvY
        have hVk : v ∈ (T k).V := hk ▸ path_start_mem (Drawing.IsPathBetween.symm (hT k).2.1)
        exact ((hFT i k ⟨hfv, hVk⟩).1 : v = gate i).symm ▸ (hGate i).1
      · rw [hD₀]
        intro hvl
        by_cases hl : l.val = 0
        · have he : l = 0 := Fin.ext hl
          exact he ▸ hvl
        · exact (Set.disjoint_left.1 (hFC i l (by omega))
            ((F i).V_subset_U hfv) ((C₀ l).V_subset_U hvl)).elim
    · have he : v = gate i := (hFT i j ⟨hfv, hk⟩).1
      exact he.symm ▸ (hGate i).1
  have hFP' : ∀ i j, (F i).V ∩ (P j).V ⊆ {gate i} ∩ {start j} := by
    rintro i j v ⟨hf, hp⟩
    have hvc := hFA i hf ((hPj j).1 hp)
    have hvs : v = start j := (hPends j).2.1.subset ⟨hp, hvc⟩
    obtain ⟨k, hk⟩ : start j ∈ range gate := hsrange ▸ mem_range_self j
    have hvt : v ∈ (T k).V := (hk.trans hvs.symm) ▸ path_start_mem (hT k).2.1
    exact ⟨(hFT i k ⟨hf, hvt⟩).1, hvs⟩
  have hFR (i : Fin t) (j : Fin s) : Disjoint (F i).U (R j).U := by
    have hV : Disjoint (F i).V (R j).V := by
      refine Set.disjoint_left.2 ?_
      intro v hf hr
      have hv := hFA i hf ((hRj j).1 hr)
      have hn : mid j ≠ (0 : Fin (s + 2)) := by
        intro h
        have hh := congrArg Fin.val h
        change j.val + 1 = 0 at hh
        omega
      exact Set.disjoint_left.1 (hCN.2.1 hn) hr (hCL.symm ▸ hv)
    have he := disjoint_E_of_disjoint_V (hF i).1 (hRH j) hV
    rwa [Set.disjoint_iff_inter_eq_empty, GraphMinor.GM14.U_inter_of_disjoint (hF i).1 (hRH j) he,
      ← Set.disjoint_iff_inter_eq_empty]
  have hPR (i : Fin t) (j : Fin s) : IsDrawingPath (Drawing.inf H (R j) (P i)) := by
    rw [inf_independent_of_host (hRH j) (hPH i) (hRj j) (hPj i)]
    exact hCP (mid j) (by change 0 < j.val + 1; omega) (by change j.val + 1 < s + 1; omega) i
  obtain ⟨Q, Y', hY', hQ, hQdis, hQR⟩ := restore_annulus_prefixes R F P X gate start finish
    hRH (fun i => (hF i).1) hPH (fun i => (hF i).2) (fun i => (hPends i).1)
    hFdis hPP.2 hFP' hsrange.symm hFR hPR
  refine ⟨R, Q, Y', fun j => ⟨hRH j, hRC j, ?_, ?_⟩, ?_, ?_, hY'.trans hfrange, hQ, hQdis, hQR⟩
  · refine subset_sdiff.2 ⟨(hCN.1 (mid j)).2.2, ?_⟩
    rw [← hBU]
    exact (hRB j).2
  · have hlt : (0 : Fin (s + 2)) < mid j := by change 0 < j.val + 1; omega
    simpa only [hCL] using (hCN.discIns_subset_diff hS hΔ hlt).2
  · intro i j hne
    exact hCN.2.1 (fun h => hne (Fin.ext (by
      have hh := congrArg Fin.val h
      change i.val + 1 = j.val + 1 at hh
      omega)))
  · intro i j hij
    exact hCN.2.2.1 (show (mid i).val ≤ (mid j).val from Nat.add_le_add_right hij 1)

end Paper2.HighTangle
