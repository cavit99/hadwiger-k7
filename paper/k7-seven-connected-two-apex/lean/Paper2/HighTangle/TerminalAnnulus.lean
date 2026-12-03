module

public import Paper2.HighTangle.AnnulusTail

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.Surface GraphMinor.GM11 GraphMinor.GM09.PlanarNests
open Set

universe u
variable {S : Type u} [TopologicalSpace S] [T2Space S]

private theorem intersection_unchanged {H P Q C D : Drawing S}
    (hP : P.IsSubdrawing H) (hQ : Q.IsSubdrawing P) (hD : D.IsSubdrawing H)
    (hcover : P.U ⊆ C.U ∪ Q.U) (hdis : Disjoint C.U D.U) :
    Drawing.inf H Q D = Drawing.inf H P D := by
  have hQH := hQ.trans hP
  have hU : Q.U ∩ D.U = P.U ∩ D.U := by
    apply subset_antisymm (inter_subset_inter_left _ hQ.U_subset)
    rintro w ⟨hwP, hwD⟩
    exact ⟨(hcover hwP).resolve_left (fun hw => Set.disjoint_left.1 hdis hw hwD), hwD⟩
  have hmem {x : S} (hxH : x ∈ H.V) {A : Drawing S} (hA : A.IsSubdrawing H) (hxA : x ∈ A.U) :
      x ∈ A.V := by
    by_contra hx
    obtain ⟨e, he, hxe⟩ := A.exists_edge_of_mem hxA hx
    exact ((hA.2 he).2.1 hxe).2 hxH
  have hV : Q.V ∩ D.V = P.V ∩ D.V := by
    apply subset_antisymm (inter_subset_inter_left _ hQ.1)
    rintro x ⟨hxP, hxD⟩
    have h : x ∈ Q.U ∩ D.U := hU.symm ▸ ⟨P.V_subset_U hxP, D.V_subset_U hxD⟩
    exact ⟨hmem (hP.1 hxP) hQH h.1, hxD⟩
  exact GraphMinor.GM14.Drawing.ext_UV
    ((Drawing.inf_U hQH hD).trans (hU.trans (Drawing.inf_U hP hD).symm))
    ((Drawing.inf_V hQH hD).trans (hV.trans (Drawing.inf_V hP hD).symm))

/-- Trimming the boundary contacts of an uncrossed annular path leaves
its intersections with every intermediate circuit unchanged. -/
theorem trim_both_annulus_boundaries {H P L R : Drawing S}
    (hP : P.IsSubdrawing H) (hL : L.IsSubdrawing H) (hR : R.IsSubdrawing H)
    (hLR : Disjoint L.U R.U) {a b : S} (hp : P.IsPathBetween a b)
    (ha : a ∈ L.V) (hb : b ∈ R.V)
    (hinfL : IsDrawingPath (Drawing.inf H P L)) (hinfR : IsDrawingPath (Drawing.inf H P R)) :
    ∃ v ∈ L.V, ∃ w ∈ R.V, ∃ Q : Drawing S, Q.IsSubdrawing P ∧ Q.IsPathBetween v w ∧
      Q.V ∩ L.V = {v} ∧ Q.V ∩ R.V = {w} ∧
      ∀ D : Drawing S, D.IsSubdrawing H → Disjoint L.U D.U → Disjoint R.U D.U →
        Drawing.inf H Q D = Drawing.inf H P D := by
  obtain ⟨v, hv, T, hTP, hpT, hTL, hcov⟩ := trim_annulus_initial_boundary hP hL hp ha hinfL
  have hTR := intersection_unchanged hP hTP hR hcov hLR
  obtain ⟨w, hw, Q, hQT, hpQ, hQR, hcov'⟩ := trim_annulus_initial_boundary (hTP.trans hP)
    hR (Drawing.IsPathBetween.symm hpT) hb (hTR.symm ▸ hinfR)
  have hQL : Q.V ∩ L.V = {v} := by
    apply subset_antisymm ((inter_subset_inter_left _ hQT.1).trans hTL.subset)
    rintro z (rfl : z = v)
    exact ⟨path_start_mem (Drawing.IsPathBetween.symm hpQ), hv⟩
  refine ⟨v, hv, w, hw, Q, hQT.trans hTP, Drawing.IsPathBetween.symm hpQ, hQL, hQR, ?_⟩
  intro D hD hLD hRD
  exact (intersection_unchanged (hTP.trans hP) hQT hD hcov' hRD).trans
    (intersection_unchanged hP hTP hD hcov hLD)

omit [T2Space S] in
private theorem exit_vertex_of_single_contact {H P C : Drawing S}
    (hP : P.IsSubdrawing H) {v w : S} (hp : P.IsPathBetween v w) (hne : v ≠ w)
    (hC : P.V ∩ C.V = {v}) :
    ∃ e u, H.toGraph.IsLink e v u ∧ u ∉ C.V := by
  obtain ⟨W, hw, hV, _⟩ := hp
  cases W with
  | nil _ => exact (hne rfl).elim
  | @cons _ u _ e hE Q =>
    have huP : u ∈ P.V := by
      rw [hV]
      exact List.mem_cons_of_mem _ Q.start_mem_support
    have hne' : u ≠ v := fun he => (List.nodup_cons.1 hw).1 (he ▸ Q.start_mem_support)
    have hneC : u ∉ C.V := by
      intro hu
      have hm : u ∈ P.V ∩ C.V := ⟨huP, hu⟩
      rw [hC] at hm
      exact hne' hm
    exact ⟨e, u, (hP.isLink_iff hE.1).1 hE, hneC⟩

/-- The boundary cycles used for uncrossing can be auxiliary cycles. Every
path leaves the inner boundary at a prescribed gate and enters the outer
boundary at a prescribed gate if these are the only exits. Exactly one
rerouted path uses each gate. -/
theorem uncross_annulus_at_prescribed_gates (hS : IsClosedSurface S) {H C_in C_out : Drawing S}
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hbd : discBd Δ = C_out.U)
    {s t : ℕ} (C₀ : Fin (s + 2) → Drawing S) (hC₀ : IsDiscNest H Δ C_in C_out C₀)
    (P₀ : Fin t → Drawing S) (hP₀ : IsDiscPaths H Δ C_in C_out P₀)
    (X Y : Fin t ↪ S)
    (hx : ∀ ⦃e v u⦄, H.toGraph.IsLink e v u → v ∈ C_in.V → u ∉ C_in.V → v ∈ range X)
    (hy : ∀ ⦃e v u⦄, H.toGraph.IsLink e v u → v ∈ C_out.V → u ∉ C_out.V → v ∈ range Y) :
    ∃ (C : Fin (s + 2) → Drawing S) (P : Fin t → Drawing S) (start finish : Fin t ↪ S),
      IsDiscNest H Δ C_in C_out C ∧ IsDiscPaths H Δ C_in C_out P ∧
      range start = range X ∧ range finish = range Y ∧
      (∀ i, (P i).IsPathBetween (start i) (finish i) ∧
        (P i).V ∩ C_in.V = {start i} ∧ (P i).V ∩ C_out.V = {finish i}) ∧
      ∀ (j : Fin (s + 2)), 0 < j.val → j.val < s + 1 → ∀ i,
        IsDrawingPath (Drawing.inf H (C j) (P i)) := by
  classical
  obtain ⟨C, W, hC, _, hW, hCW⟩ := planar_nest_uncrossing_mono hS hΔ hbd C₀ hC₀ ⟨P₀, hP₀⟩
  let first : Fin (s + 2) := ⟨0, by omega⟩
  let last : Fin (s + 2) := ⟨s + 1, by omega⟩
  have hfirst : C first = C_in := (hC.2.2.2 (by omega)).1
  have hlast : C last = C_out := by simpa [last] using (hC.2.2.2 (by omega)).2
  have hLR : Disjoint C_in.U C_out.U := by
    rw [← hfirst, ← hlast]
    exact (hC.disjoint_U (show first ≠ last by intro h; have := congrArg Fin.val h; simp [first, last] at this)).2
  have hIn : C_in.IsSubdrawing H := hfirst ▸ (hC.1 first).1
  have hOut : C_out.IsSubdrawing H := hlast ▸ (hC.1 last).1
  have next (i : Fin t) : ∃ v ∈ C_in.V, ∃ w ∈ C_out.V, ∃ Q : Drawing S,
      Q.IsSubdrawing (W i) ∧ Q.IsPathBetween v w ∧ Q.V ∩ C_in.V = {v} ∧ Q.V ∩ C_out.V = {w} ∧
      ∀ j : Fin (s + 2), 0 < j.val → j.val < s + 1 → IsDrawingPath (Drawing.inf H (C j) Q) := by
    obtain ⟨hWi, _, a, ha, b, hb, hpath⟩ := hW.1 i
    have hWI : IsDrawingPath (Drawing.inf H (W i) C_in) := by
      rw [Drawing.inf_comm hWi hIn, ← hfirst]
      exact hCW first i
    have hWO : IsDrawingPath (Drawing.inf H (W i) C_out) := by
      rw [Drawing.inf_comm hWi hOut, ← hlast]
      exact hCW last i
    obtain ⟨v, hv, w, hw, Q, hQ, hpQ, hQL, hQR, hpres⟩ :=
      trim_both_annulus_boundaries hWi hIn hOut hLR hpath ha hb hWI hWO
    refine ⟨v, hv, w, hw, Q, hQ, hpQ, hQL, hQR, fun j hj hj' => ?_⟩
    have hL : Disjoint C_in.U (C j).U := by
      rw [← hfirst]
      exact (hC.disjoint_U (show first ≠ j by intro h; have := congrArg Fin.val h; simp [first] at this; omega)).2
    have hR : Disjoint C_out.U (C j).U := by
      rw [← hlast]
      exact (hC.disjoint_U (show last ≠ j by intro h; have := congrArg Fin.val h; simp [last] at this; omega)).2
    rw [Drawing.inf_comm (hC.1 j).1 (hQ.trans hWi), hpres _ (hC.1 j).1 hL hR,
      Drawing.inf_comm hWi (hC.1 j).1]
    exact hCW j i
  choose v hv w hw Q hQ hpath hl hr hi using next
  have hsub (i : Fin t) : (Q i).IsSubdrawing H := (hQ i).trans (hW.1 i).1
  have hne (i : Fin t) : v i ≠ w i := fun he => Set.disjoint_left.1 hLR
    (C_in.V_subset_U (hv i)) (he.symm ▸ C_out.V_subset_U (hw i))
  have vX (i : Fin t) : v i ∈ range X := by
    obtain ⟨e, u, hE, hu⟩ := exit_vertex_of_single_contact (hsub i) (hpath i) (hne i) (hl i)
    exact hx hE (hv i) hu
  have wY (i : Fin t) : w i ∈ range Y := by
    obtain ⟨e, u, hE, hu⟩ := exit_vertex_of_single_contact (hsub i)
      (Drawing.IsPathBetween.symm (hpath i)) (hne i).symm (hr i)
    exact hy hE (hw i) hu
  have hQd : Pairwise fun i j => Disjoint (Q i).V (Q j).V :=
    fun i j hne => (hW.2 hne).mono (hQ i).1 (hQ j).1
  have vinj : Function.Injective v := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.1 (hQd hne) (path_start_mem (hpath i)) (he.symm ▸ path_start_mem (hpath j))
  have winj : Function.Injective w := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.1 (hQd hne) (path_start_mem (Drawing.IsPathBetween.symm (hpath i)))
      (he.symm ▸ path_start_mem (Drawing.IsPathBetween.symm (hpath j)))
  have hrange {f : Fin t → S} {g : Fin t ↪ S} (hf : Function.Injective f) (h : range f ⊆ range g) :
      range f = range g := by
    apply eq_of_subset_of_ncard_le h _ (finite_range g)
    rw [ncard_range_of_injective hf, ncard_range_of_injective g.injective]
  refine ⟨C, Q, ⟨v, vinj⟩, ⟨w, winj⟩, hC, ⟨fun i => ?_, hQd⟩,
    hrange vinj (range_subset_iff.2 vX), hrange winj (range_subset_iff.2 wY),
    fun i => ⟨hpath i, hl i, hr i⟩, fun j h1 h2 i => hi i j h1 h2⟩
  exact ⟨hsub i, (hQ i).U_subset.trans (hW.1 i).2.1, v i, hv i, w i, hw i, hpath i⟩

end Paper2.HighTangle
