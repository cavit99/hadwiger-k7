module

public import Paper2.ExtDT2014.CappedNormalArc
public import Paper2.ExtDT2014.CellDiscSlope
import GraphMinor.GM11.CircuitRegions
import GraphMinor.GM17.PasteCuff

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM10 GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

variable {V E Z : Type} {G : Hypergraph V E} [TopologicalSpace Z]

/-- Pull back a small disc across a change of the boundary curve. A cell can
change sides if its chosen point moves, with its nodes charged to the cut. -/
theorem small_cell_disc_pullback (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p : ℕ} (hT : IsTangle G θ T)
    (hcentral : π.IsCentral T) (hw : π.warp ≤ p)
    (point : Set π.S → π.S) (hpoint : ∀ c ∈ π.Γ.C, point c ∈ c)
    (e : Z ≃ₜ Z) {Δ : Set Z} (hΔ : IsClosedDisc Δ)
    (hsmall : IsSmallWrt T (π.areaGraph (cap.emb ⁻¹' Δ)))
    (hfree : ∀ c ∈ π.Γ.C, Disjoint (cap.emb '' c) (discBd Δ))
    {X : Set π.S} (hX : X ⊆ π.Γ.N) (hbudget : X.ncard + X.ncard * p < θ)
    (hcut : ∀ n ∈ π.Γ.N, cap.emb n ∈ discBd Δ → n ∈ X)
    (hmove : ∀ c ∈ π.Γ.C, e (cap.emb (point c)) ≠ cap.emb (point c) → tilde c ⊆ X) :
    IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) (e.symm '' Δ)) := by
  let : T2Space Z := cap.isSurface.2.1
  let : T2Space π.S := π.isSurface.2.1
  let I := {c ∈ π.Γ.C | c ⊆ cap.emb ⁻¹' Δ}
  let J := {c ∈ π.Γ.C | cap.emb (point c) ∈ e.symm '' Δ}
  have hside (c : Set π.S) (hc : c ∈ π.Γ.C) :
      c ⊆ cap.emb ⁻¹' Δ ∨ Disjoint (cap.emb '' c) Δ := by
    refine (subset_or_disjoint_of_frontier hΔ.isClosed
      ((π.Γ.cell_isPathConnected hc).isConnected.isPreconnected.image cap.emb
        cap.isEmbedding.continuous.continuousOn)
      ((IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hΔ).symm ▸ hfree c hc)).imp ?_ id
    exact fun h x hx => h (mem_image_of_mem _ hx)
  have hmem (c : Set π.S) (hc : c ∈ π.Γ.C) :
      c ⊆ cap.emb ⁻¹' Δ ↔ cap.emb (point c) ∈ Δ := by
    refine ⟨fun h => h (hpoint c hc), fun hp => ?_⟩
    exact (hside c hc).resolve_right fun h => disjoint_left.mp h (mem_image_of_mem _ (hpoint c hc)) hp
  have hchanged (c : Set π.S) (hc : c ∈ (I \ J) ∪ (J \ I)) : tilde c ⊆ X := by
    have hcC : c ∈ π.Γ.C := hc.elim (fun h => h.1.1) (fun h => h.1.1)
    apply hmove c hcC
    intro he
    have hj : c ∈ J ↔ c ∈ I := by
      change (c ∈ π.Γ.C ∧ cap.emb (point c) ∈ e.symm '' Δ) ↔
        (c ∈ π.Γ.C ∧ c ⊆ cap.emb ⁻¹' Δ)
      rw [hmem c hcC, e.image_symm, mem_preimage, he]
    exact hc.elim (fun h => h.2 (hj.mpr h.1)) (fun h => h.2 (hj.mp h.1))
  refine (cellPartition_small_iff_of_changed_cells π hT hcentral hw
    (I := I) (J := J) (sep_subset _ _) (sep_subset _ _) hX hbudget ?_ hchanged).mp hsmall
  intro c hc d hd n hn
  have hnc : cap.emb n ∈ closure (cap.emb '' c) :=
    map_mem_closure cap.isEmbedding.continuous hn.1.1 (fun x hx => mem_image_of_mem _ hx)
  have hnd : cap.emb n ∈ closure (cap.emb '' d) :=
    map_mem_closure cap.isEmbedding.continuous hn.2.1 (fun x hx => mem_image_of_mem _ hx)
  have hcΔ : cap.emb n ∈ Δ := closure_minimal (by
    rintro _ ⟨x, hx, rfl⟩
    exact hc.2 hx) hΔ.isClosed hnc
  have hdΔ := (hside d hd.1).resolve_left fun h => hd.2 ⟨hd.1, h⟩
  have hnΔc : cap.emb n ∈ closure Δᶜ :=
    closure_mono (fun _ hx h => disjoint_left.mp hdΔ hx h) hnd
  apply hcut n (π.Γ.tilde_subset_N hc.1 hn.1)
  rw [← IsClosedDisc.frontier_eq_discBd cap.isClosedSurface hΔ, frontier_eq_closure_inter_closure]
  exact ⟨subset_closure hcΔ, hnΔc⟩

/-- A short closed normal curve, lying on the original surface after the
change of boundary, yields a small disc in the capped drawing. Any cap
whose points stay in that cap is disjoint from the pulled-back disc. -/
theorem exists_small_capped_disc_of_closed_normal_curve
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (cap : GM19.IsCappedSurface π.S Z)
    (point : Set π.S → π.S) (hpoint : ∀ c ∈ π.Γ.C, point c ∈ c)
    (e : Z ≃ₜ Z) {U : Set Z} {F : Set π.S} (hb : e '' U = cap.emb '' F)
    (hF : IsOArc F) (hnormal : π.Γ.IsNormal F) (hcount : (F ∩ π.Γ.N).ncard ≤ r)
    {X : Set π.S} (hX : X ⊆ π.Γ.N) (hXcut : F ∩ π.Γ.N ⊆ X)
    (hbudget : X.ncard + X.ncard * p < θ)
    (hmove : ∀ c ∈ π.Γ.C, e (cap.emb (point c)) ≠ cap.emb (point c) → tilde c ⊆ X) :
    ∃ Δ : Set Z, IsClosedDisc Δ ∧ discBd Δ = U ∧
      IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) Δ) ∧
      ∀ Θ ∈ cuffs π.S, Disjoint Δ (e ⁻¹' cap.cuffDisc Θ) := by
  let : T2Space π.S := π.isSurface.2.1
  let : T2Space Z := cap.isSurface.2.1
  obtain ⟨B, hB, hbB, hsB⟩ := (smallDiscs_of_redundant_portrayal hT π htrue hw hred).1 F hF hnormal hcount
  let D := cap.emb '' B
  have hD : IsClosedDisc D := image_emb_disc cap.isEmbedding hB
  have hbD : discBd D = e '' U := (discBd_image cap.isEmbedding B).trans (hbB ▸ hb.symm)
  have hsD : IsSmallWrt T (π.areaGraph (cap.emb ⁻¹' D)) := by
    simpa only [D, preimage_image_eq _ cap.isEmbedding.injective] using hsB
  have hnormalD (n : π.S) (hn : cap.emb n ∈ discBd D) : n ∈ F :=
    cap.isEmbedding.injective.mem_set_image.mp (hb ▸ hbD ▸ hn)
  refine ⟨e.symm '' D, image_emb_disc e.symm.isEmbedding hD, ?_, ?_, ?_⟩
  · rw [discBd_image e.symm.isEmbedding, hbD, ← image_comp]
    simp
  · refine small_cell_disc_pullback π cap hT htrue.1 hw point hpoint e hD hsD ?_ hX hbudget
      (fun n hn hx => hXcut ⟨hnormalD n hx, hn⟩) hmove
    intro c hc
    refine disjoint_left.mpr ?_
    rintro _ ⟨n, hn, rfl⟩ hx
    exact (π.Γ.cell_subset_diff hc hn).2 (hnormal ⟨hnormalD n hx, π.Γ.cell_subset_U hc hn⟩)
  · intro Θ hΘ
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hxcap
    exact cap.notMem_range hΘ (by simpa only [mem_preimage, e.apply_symm_apply] using hxcap)
      (image_subset_range _ _ hx)

/-- The corresponding pullback when the normal curve uses one cap chord.
All other caps are avoided in the normalised drawing. -/
theorem exists_small_capped_disc_of_normal_arc_and_chord
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (π : Portrayal G) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (cap : GM19.IsCappedSurface π.S Z)
    (point : Set π.S → π.S) (hpoint : ∀ c ∈ π.Γ.C, point c ∈ c)
    (e : Z ≃ₜ Z) {U : Set Z} {F Θ : Set π.S} {u v : π.S} (hΘ : Θ ∈ cuffs π.S) (hu : u ∈ Θ)
    (hF : IsLineWithEnds F u v) (hFb : F ∩ bd π.S = {u, v}) (hnormal : π.Γ.IsNormal F)
    (hcount : (F ∩ π.Γ.N).ncard ≤ r)
    {L : Set Z} (hL : IsLineWithEnds L (cap.emb u) (cap.emb v))
    (hLD : L ⊆ closure (cap.cuffDisc Θ)) (hLb : L ∩ (cap.emb '' Θ) = {cap.emb u, cap.emb v})
    (hb : e '' U = cap.emb '' F ∪ L)
    {X : Set π.S} (hX : X ⊆ π.Γ.N) (hXcut : F ∩ π.Γ.N ⊆ X)
    (hbudget : X.ncard + X.ncard * p < θ)
    (hmove : ∀ c ∈ π.Γ.C, e (cap.emb (point c)) ≠ cap.emb (point c) → tilde c ⊆ X) :
    ∃ Δ : Set Z, IsClosedDisc Δ ∧ discBd Δ = U ∧
      IsSmallWrt T (portrayalGraphAt π (cap.emb ∘ point) Δ) ∧
      ∀ Ψ ∈ cuffs π.S, Ψ ≠ Θ → Disjoint Δ (e ⁻¹' cap.cuffDisc Ψ) := by
  let : T2Space π.S := π.isSurface.2.1
  let : T2Space Z := cap.isSurface.2.1
  obtain ⟨D, hD, hbD, hsD, hcaps⟩ := exists_small_disc_across_cap hT π htrue hw hred
    cap hΘ hu hF hFb hnormal hcount hL hLD hLb
  have hnormalD (n : π.S) (hx : cap.emb n ∈ discBd D) : n ∈ F := by
    rcases (hbD ▸ hx : cap.emb n ∈ cap.emb '' F ∪ L) with h | h
    · exact cap.isEmbedding.injective.mem_set_image.mp h
    · have hnΘ : cap.emb n ∈ cap.emb '' Θ := cuffClosure_inter_range π.isSurface cap hΘ ▸
        ⟨hLD h, mem_range_self _⟩
      rcases (hLb ▸ ⟨h, hnΘ⟩ : cap.emb n ∈ ({cap.emb u, cap.emb v} : Set Z)) with h | h
      · exact cap.isEmbedding.injective h ▸ hF.left_mem
      · exact cap.isEmbedding.injective (mem_singleton_iff.mp h) ▸ hF.right_mem
  refine ⟨e.symm '' D, image_emb_disc e.symm.isEmbedding hD, ?_, ?_, ?_⟩
  · rw [discBd_image e.symm.isEmbedding, hbD, ← hb, ← image_comp]
    simp
  · refine small_cell_disc_pullback π cap hT htrue.1 hw point hpoint e hD hsD ?_ hX hbudget
      (fun n hn hx => hXcut ⟨hnormalD n hx, hn⟩) hmove
    intro c hc
    refine disjoint_left.mpr ?_
    rintro _ ⟨n, hn, rfl⟩ hx
    exact (π.Γ.cell_subset_diff hc hn).2 (hnormal ⟨hnormalD n hx, π.Γ.cell_subset_U hc hn⟩)
  · intro Ψ hΨ hne
    refine disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ hxcap
    exact disjoint_left.mp (hcaps Ψ hΨ hne) hx
      (by simpa only [mem_preimage, e.apply_symm_apply] using hxcap)

end Paper2.ExtDT2014
