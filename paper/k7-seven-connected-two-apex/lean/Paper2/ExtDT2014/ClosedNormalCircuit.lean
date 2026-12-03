module

public import Paper2.ExtDT2014.CappedSkeleton
public import Paper2.ExtDT2014.RadialFaceTrace
import GraphMinor.GM11.Separate
import GraphMinor.GM11.Section64
import GraphMinor.GM17.CellPartitionFace
import GraphMinor.GM19.Section15c
import GraphMinor.GM19.Sides
import GraphMinor.Surface.AddCrosscap

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

/-- A radial circuit that stays off the open caps and meets border cells
only at nodes can be made portrayal-normal. The move fixes the caps and
all nodes. The normal curve visits at most half the circuit's length in
nodes. -/
theorem exists_closed_normal_curve_of_radial_circuit {S Z : Type}
    [TopologicalSpace S] [TopologicalSpace Z] [T2Space Z] (hS : IsSurface S)
    (cap : GM19.IsCappedSurface S Z) (Γ : GM17.Painting S) {D K C : Drawing Z}
    (hV : D.V = cap.emb '' Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K)
    (hcell : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (hgap : ∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
      ∃ L, Γ.IsGap c L u v ∧ cap.emb '' (L \ Γ.N) ∈ D.E)
    (htri : ∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → 3 ≤ (tilde c).ncard →
      cap.emb '' discInt (closure c) ∈ D.R)
    (hCsub : C.U ⊆ range cap.emb)
    (hborder : ∀ c ∈ Γ.C, (c ∩ bd S).Nonempty → C.U ∩ (cap.emb '' closure c) ⊆ D.V) :
    ∃ (e : Z ≃ₜ Z) (F : Set S), e '' C.U = cap.emb '' F ∧ IsOArc F ∧ Γ.IsNormal F ∧
      2 * (F ∩ Γ.N).ncard ≤ C.length ∧ EqOn e id (D.V ∪ (range cap.emb)ᶜ) := by
  classical
  let : T2Space S := hS.2.1
  let : ConnectedSpace Z := cap.connected
  let : LocallyConnectedSpace Z := IsClosedSurface.locallyConnectedSpace cap.isClosedSurface
  let I := {c ∈ Γ.C | ¬ (c ∩ bd S).Nonempty}
  let hI := Γ.finite_cells.subset (sep_subset Γ.C _ : I ⊆ Γ.C)
  let s := hI.toFinset
  have hs (c : Set S) : c ∈ s ↔ c ∈ I := hI.mem_toFinset
  let B (c : Set S) := cap.emb '' closure c
  let J := {c ∈ Γ.C | (c ∩ bd S).Nonempty}
  let A := ⋃ Θ ∈ cuffs S, closure (cap.cuffDisc Θ)
  let P := A ∪ ⋃ c ∈ J, B c
  have hb (c : Set S) (hc : c ∈ Γ.C) : IsClosedDisc (B c) :=
    image_emb_disc cap.isEmbedding (Γ.isClosedDisc_closure_cell hc)
  have hP : IsClosed P := ((cuff_statement S hS).2.1.isClosed_biUnion
    (fun _ _ => isClosed_closure)).union ((Γ.finite_cells.subset (sep_subset Γ.C _ : J ⊆ Γ.C)).isClosed_biUnion
      fun c hc => (hb c hc.1).isClosed)
  have hpair (c : Set S) (hc : c ∈ Γ.C) (d : Set S) (hd : d ∈ Γ.C) (hne : c ≠ d) :
      B c ∩ B d ⊆ D.V := by
    rw [show B c = _ from rfl, show B d = _ from rfl, ← image_inter cap.isEmbedding.injective, hV,
      Γ.closure_cell_inter_closure_cell hc hd hne]
    exact image_mono (inter_subset_left.trans (Γ.tilde_subset_N hc))
  have hp (c : Set S) (hc : c ∈ I) : P ∩ B c ⊆ D.V := by
    rintro x ⟨hx | hx, hxb⟩
    · obtain ⟨Θ, hΘ, hxΘ⟩ := mem_iUnion₂.mp hx
      obtain ⟨y, hy, rfl⟩ : x ∈ cap.emb '' Θ :=
        cuffClosure_inter_range hS cap hΘ ▸ ⟨hxΘ, image_subset_range _ _ hxb⟩
      have hyc := cap.isEmbedding.injective.mem_set_image.mp hxb
      have hyn : y ∈ Γ.N := by
        by_contra hn
        exact hc.2 ⟨y, Γ.closure_cell_diff_N hc.1 ▸ ⟨hyc, hn⟩, GM17.cuff_subset hΘ hy⟩
      exact hV.symm ▸ mem_image_of_mem _ hyn
    · obtain ⟨d, hd, hxd⟩ := mem_iUnion₂.mp hx
      exact hpair c hc.1 d hd.1 (fun h => hc.2 (h.symm ▸ hd.2)) ⟨hxb, hxd⟩
  have hBV (c : Set S) (hc : c ∈ Γ.C) : D.V ∩ B c = cap.emb '' tilde c := by
    rw [hV, show B c = _ from rfl, ← image_inter cap.isEmbedding.injective,
      inter_comm Γ.N, Γ.closure_cell_inter_N hc]
  have hshape (c : Set S) (hc : c ∈ s) := (hs c).mp hc
  have hdata : ∀ c ∈ s,
      (∃ u ∈ D.V, ∃ v ∈ D.V, ∃ L : Set Z, IsLineWithEnds L u v ∧ L ⊆ discBd (B c) ∧
        (P ∪ D.V) ∩ B c ⊆ L ∧ C.U ∩ L ⊆ {u, v}) ∨
      (discInt (B c) ∈ D.R ∧ discBd (B c) ⊆ D.U ∧ (D.V ∩ discBd (B c)).ncard ≤ 3 ∧ P ∩ B c ⊆ D.V) := by
    intro c hc
    obtain ⟨hcC, hci⟩ := hshape c hc
    have hbImage : discBd (B c) = cap.emb '' discBd (closure c) := discBd_image cap.isEmbedding _
    by_cases htwo : (tilde c).ncard = 2
    · obtain ⟨u, v, huv, huvC⟩ := ncard_eq_two.mp htwo
      have hu : u ∈ tilde c := huvC.symm ▸ mem_insert _ _
      have hv : v ∈ tilde c := huvC.symm ▸ mem_insert_of_mem _ rfl
      obtain ⟨L, hL, he⟩ := hgap c hcC hci u hu v hv huv
      have hLsub : cap.emb '' L ⊆ D.U := by
        rintro _ ⟨x, hx, rfl⟩
        by_cases hxN : x ∈ Γ.N
        · exact D.V_subset_U (hV.symm ▸ mem_image_of_mem _ hxN)
        · exact D.closure_subset_U he (subset_closure (mem_image_of_mem _ ⟨hx, hxN⟩))
      have hends : D.V ∩ (cap.emb '' L) = {cap.emb u, cap.emb v} := by
        rw [hV, ← image_inter cap.isEmbedding.injective, inter_comm Γ.N, hL.2.2.2, image_pair]
      refine Or.inl ⟨cap.emb u, hV.symm ▸ mem_image_of_mem _ (Γ.tilde_subset_N hcC hu),
        cap.emb v, hV.symm ▸ mem_image_of_mem _ (Γ.tilde_subset_N hcC hv), cap.emb '' L,
        hL.2.1.map_of_embedding cap.isEmbedding, hbImage.symm ▸ image_mono hL.2.2.1, ?_, ?_⟩
      · rintro x ⟨hx, hxc⟩
        have hxn := hx.elim (fun h => hp c (hshape c hc) ⟨h, hxc⟩) id
        have h := hBV c hcC ▸ (show x ∈ D.V ∩ B c from ⟨hxn, hxc⟩)
        exact image_mono (huvC.symm ▸ pair_subset hL.2.1.left_mem hL.2.1.right_mem) h
      · rintro x ⟨hxC, hxL⟩
        have hx : x ∈ (PaintingOrDrawing.drawing D).U ∩ K.U := ⟨hLsub hxL, hCK.U_subset hxC⟩
        rw [hK.2.1.1] at hx
        exact hends ▸ ⟨hx, hxL⟩
    · have hthree : 3 ≤ (tilde c).ncard := by have := hcell c hcC; omega
      have hr : discInt (B c) ∈ D.R := by
        rw [discInt, hbImage, show B c = cap.emb '' closure c from rfl,
          ← image_sdiff cap.isEmbedding.injective]
        exact htri c hcC hci hthree
      have hbd : discBd (B c) ⊆ D.U := by
        intro x hx
        have hsub := closure_region_subset hr
        rw [GM19.closure_discInt (hb c hcC)] at hsub
        exact (hsub (Surface.discBd_subset _ hx)).resolve_left (fun hi => hi.2 hx)
      refine Or.inr ⟨hr, hbd, ?_, hp c (hshape c hc)⟩
      have hcard := ncard_le_ncard (inter_subset_inter_right D.V (Surface.discBd_subset (B c)))
        (D.finite_V.subset inter_subset_left)
      rw [hBV c hcC, ncard_image_of_injective _ cap.isEmbedding.injective] at hcard
      exact hcard.trans (Γ.ncard_tilde_cell_le hcC)
  obtain ⟨e, he, hpush, _⟩ := exists_push_off_radial_cell_discs cap.isClosedSurface hK hC hCK s B hP
    (fun c hc => hb c (hshape c hc).1)
    (fun c hc d hd => hpair c (hshape c hc).1 d (hshape d hd).1) hdata
  have hfix (x : Z) (hx : x ∉ range cap.emb) : e x = x := by
    obtain ⟨Θ, hΘ, hxΘ⟩ := mem_iUnion₂.mp (cap.compl_eq ▸ hx : x ∈ ⋃ Θ ∈ cuffs S, cap.cuffDisc Θ)
    exact he (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨Θ, hΘ, subset_closure hxΘ⟩)))
  have hwithin : e '' C.U ⊆ range cap.emb := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    exact hn ((e.injective (hfix _ hn)).symm ▸ hCsub hx)
  let F := cap.emb ⁻¹' (e '' C.U)
  have himage : cap.emb '' F = e '' C.U := image_preimage_eq_iff.mpr hwithin
  refine ⟨e, F, himage.symm, ?_, ?_, ?_, fun x hx => hx.elim (fun h => he (Or.inr h)) (hfix x)⟩
  · have hfemb := cap.isEmbedding.comp (IsEmbedding.subtypeVal (p := (· ∈ F)))
    have hr : range (fun x : F => cap.emb x.val) = e '' C.U := by
      change range (cap.emb ∘ (Subtype.val : F → S)) = _
      rw [range_comp, Subtype.range_coe, himage]
    obtain ⟨o⟩ := Surface.isOArc_image e.isEmbedding (GM11.IsCircuit.isOArc_U hC)
    exact ⟨o.trans ((Homeomorph.setCongr hr.symm).trans hfemb.toHomeomorph.symm)⟩
  · rintro x ⟨hxF, hxU⟩
    by_contra hxN
    rw [Γ.U_eq_N_union_cells] at hxU
    obtain ⟨c, hc, hxc⟩ := mem_sUnion.mp (hxU.resolve_left hxN)
    have hxB : cap.emb x ∈ B c := mem_image_of_mem _ (subset_closure hxc)
    have hxn : cap.emb x ∈ D.V := by
      by_cases hi : (c ∩ bd S).Nonempty
      · have hxfix : e (cap.emb x) = cap.emb x := he (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨c, ⟨hc, hi⟩, hxB⟩)))
        obtain ⟨y, hyC, heq⟩ := hxF
        have hxy := e.injective (heq.trans hxfix.symm)
        exact hborder c hc hi ⟨hxy ▸ hyC, hxB⟩
      · exact hpush c ((hs c).mpr ⟨hc, hi⟩) ⟨hxF, hxB⟩
    exact hxN (cap.isEmbedding.injective.mem_set_image.mp (hV ▸ hxn))
  · have htrace : cap.emb '' (F ∩ Γ.N) = D.V ∩ C.V := by
      rw [image_inter cap.isEmbedding.injective, himage, ← hV]
      ext x
      constructor
      · rintro ⟨⟨y, hyC, heq⟩, hxV⟩
        have hxy := e.injective (heq.trans (he (Or.inr hxV)).symm)
        exact ⟨hxV, GM19.mem_V_of_mem_U_sub hCK (hxy ▸ hyC) (hK.2.1.2.1 hxV)⟩
      · exact fun hx => ⟨⟨x, C.V_subset_U hx.2, he (Or.inr hx.1)⟩, hx.1⟩
    rw [← ncard_image_of_injective _ cap.isEmbedding.injective, htrace]
    exact two_mul_ncard_le_length D.V (bipartite_of_preRadial hK.2.1) hC hCK

end Paper2.ExtDT2014
