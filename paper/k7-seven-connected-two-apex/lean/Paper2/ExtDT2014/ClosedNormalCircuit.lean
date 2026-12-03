module

public import Paper2.ExtDT2014.CappedSkeleton
public import Paper2.ExtDT2014.PortrayalArrangement
public import Paper2.ExtDT2014.RadialFaceTrace
import GraphMinor.GM11.Separate
import GraphMinor.GM11.Section64
import GraphMinor.GM17.CellPartitionChord
import GraphMinor.GM19.Section15c
import GraphMinor.GM19.Sides
import GraphMinor.Surface.AddCrosscap

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

/-- Push a radial circuit off chosen portrayal cells while fixing a closed
set. For each two-node cell, the fixed set meets its closure only along
the chosen gap. For the remaining cells only the nodes may meet it. -/
theorem exists_push_off_capped_cell_discs {S Z : Type}
    [TopologicalSpace S] [TopologicalSpace Z] [T2Space Z] (hS : IsSurface S)
    (cap : GM19.IsCappedSurface S Z) (Γ : GM17.Painting S) {D K C : Drawing Z}
    (hV : D.V = cap.emb '' Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K)
    (s : Finset (Set S)) (hs : ∀ c ∈ s, c ∈ Γ.C)
    (hcell : ∀ c ∈ s, 2 ≤ (tilde c).ncard)
    {P : Set Z} (hP : IsClosed P)
    (hgap : ∀ c ∈ s, (tilde c).ncard = 2 →
      ∃ L u v, Γ.IsGap c L u v ∧ cap.emb '' (L \ Γ.N) ∈ D.E ∧
        P ∩ (cap.emb '' closure c) ⊆ cap.emb '' L)
    (htri : ∀ c ∈ s, 3 ≤ (tilde c).ncard →
      cap.emb '' discInt (closure c) ∈ D.R ∧ P ∩ (cap.emb '' closure c) ⊆ D.V) :
    ∃ e : Z ≃ₜ Z, EqOn e id (P ∪ D.V) ∧
      (∀ c ∈ s, (e '' C.U) ∩ (cap.emb '' closure c) ⊆ D.V) ∧
      ∀ c ∈ s, C.U ∩ (cap.emb '' closure c) ⊆ D.V → EqOn e id (cap.emb '' closure c) := by
  let : T2Space S := hS.2.1
  let : ConnectedSpace Z := cap.connected
  let : LocallyConnectedSpace Z := IsClosedSurface.locallyConnectedSpace cap.isClosedSurface
  let B (c : Set S) := cap.emb '' closure c
  have hb (c : Set S) (hc : c ∈ Γ.C) : IsClosedDisc (B c) :=
    image_emb_disc cap.isEmbedding (Γ.isClosedDisc_closure_cell hc)
  have hpair (c : Set S) (hc : c ∈ Γ.C) (d : Set S) (hd : d ∈ Γ.C) (hne : c ≠ d) :
      B c ∩ B d ⊆ D.V := by
    rw [show B c = _ from rfl, show B d = _ from rfl, ← image_inter cap.isEmbedding.injective, hV,
      Γ.closure_cell_inter_closure_cell hc hd hne]
    exact image_mono (inter_subset_left.trans (Γ.tilde_subset_N hc))
  have hBV (c : Set S) (hc : c ∈ Γ.C) : D.V ∩ B c = cap.emb '' tilde c := by
    rw [hV, show B c = _ from rfl, ← image_inter cap.isEmbedding.injective,
      inter_comm Γ.N, Γ.closure_cell_inter_N hc]
  have hdata : ∀ c ∈ s,
      (∃ u ∈ D.V, ∃ v ∈ D.V, ∃ L : Set Z, IsLineWithEnds L u v ∧ L ⊆ discBd (B c) ∧
        (P ∪ D.V) ∩ B c ⊆ L ∧ C.U ∩ L ⊆ {u, v}) ∨
      (discInt (B c) ∈ D.R ∧ discBd (B c) ⊆ D.U ∧ (D.V ∩ discBd (B c)).ncard ≤ 3 ∧ P ∩ B c ⊆ D.V) := by
    intro c hc
    have hcC := hs c hc
    have hbImage : discBd (B c) = cap.emb '' discBd (closure c) := discBd_image cap.isEmbedding _
    by_cases htwo : (tilde c).ncard = 2
    · obtain ⟨L, u, v, hL, he, hPL⟩ := hgap c hc htwo
      have hu := hL.left_mem_tilde
      have hv := hL.right_mem_tilde
      have huvC : tilde c = {u, v} :=
        (eq_of_subset_of_ncard_le (pair_subset hu hv) (by rw [htwo, ncard_pair hL.2.1.ne'])
          (Γ.finite_tilde_cell hcC)).symm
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
        have hn : D.V ∩ B c ⊆ cap.emb '' L :=
          (hBV c hcC).trans (congrArg (fun a : Set S => cap.emb '' a) huvC) ▸
            image_mono (pair_subset hL.2.1.left_mem hL.2.1.right_mem)
        exact hx.elim (fun h => hPL ⟨h, hxc⟩) (fun h => hn ⟨h, hxc⟩)
      · rintro x ⟨hxC, hxL⟩
        have hx : x ∈ (PaintingOrDrawing.drawing D).U ∩ K.U := ⟨hLsub hxL, hCK.U_subset hxC⟩
        rw [hK.2.1.1] at hx
        exact hends ▸ ⟨hx, hxL⟩
    · have hthree : 3 ≤ (tilde c).ncard := by have := hcell c hc; omega
      have hr : discInt (B c) ∈ D.R := by
        rw [discInt, hbImage, show B c = cap.emb '' closure c from rfl,
          ← image_sdiff cap.isEmbedding.injective]
        exact (htri c hc hthree).1
      have hbd : discBd (B c) ⊆ D.U := by
        intro x hx
        have hsub := closure_region_subset hr
        rw [GM19.closure_discInt (hb c hcC)] at hsub
        exact (hsub (Surface.discBd_subset _ hx)).resolve_left (fun hi => hi.2 hx)
      refine Or.inr ⟨hr, hbd, ?_, (htri c hc hthree).2⟩
      have hcard := ncard_le_ncard (inter_subset_inter_right D.V (Surface.discBd_subset (B c)))
        (D.finite_V.subset inter_subset_left)
      rw [hBV c hcC, ncard_image_of_injective _ cap.isEmbedding.injective] at hcard
      exact hcard.trans (Γ.ncard_tilde_cell_le hcC)
  exact exists_push_off_radial_cell_discs cap.isClosedSurface hK hC hCK s B hP
    (fun c hc => hb c (hs c hc)) (fun c hc d hd => hpair c (hs c hc) d (hs d hd)) hdata

/-- Normalise a circuit while fixing a closed set whose contacts with each
internal cell lie on the retained two-node gap or at its nodes. Cells
that the circuit already avoids off the vertices are also fixed. -/
theorem exists_closed_normal_curve_preserving {S Z : Type}
    [TopologicalSpace S] [TopologicalSpace Z] [T2Space Z] (hS : IsSurface S)
    (cap : GM19.IsCappedSurface S Z) (Γ : GM17.Painting S) {D K C : Drawing Z}
    (hV : D.V = cap.emb '' Γ.N) (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K)
    (hcell : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (hgap : ∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → ∀ u ∈ tilde c, ∀ v ∈ tilde c, u ≠ v →
      ∃ L, Γ.IsGap c L u v ∧ cap.emb '' (L \ Γ.N) ∈ D.E)
    (htri : ∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → 3 ≤ (tilde c).ncard →
      cap.emb '' discInt (closure c) ∈ D.R)
    {P₀ : Set Z} (hP₀ : IsClosed P₀)
    (hprotect : ∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → ∀ L u v, Γ.IsGap c L u v →
      cap.emb '' (L \ Γ.N) ∈ D.E → (tilde c).ncard = 2 →
      P₀ ∩ (cap.emb '' closure c) ⊆ cap.emb '' L)
    (hprotect' : ∀ c ∈ Γ.C, ¬ (c ∩ bd S).Nonempty → 3 ≤ (tilde c).ncard →
      P₀ ∩ (cap.emb '' closure c) ⊆ D.V)
    (hCsub : C.U ⊆ range cap.emb)
    (hborder : ∀ c ∈ Γ.C, (c ∩ bd S).Nonempty → C.U ∩ (cap.emb '' closure c) ⊆ D.V) :
    ∃ (e : Z ≃ₜ Z) (F : Set S), e '' C.U = cap.emb '' F ∧ IsOArc F ∧ Γ.IsNormal F ∧
      2 * (F ∩ Γ.N).ncard ≤ C.length ∧ EqOn e id (D.V ∪ (range cap.emb)ᶜ) ∧
      EqOn e id (P₀ ∪ ⋃ c ∈ {c ∈ Γ.C | C.U ∩ (cap.emb '' closure c) ⊆ D.V}, cap.emb '' closure c) := by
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
  have hshape (c : Set S) (hc : c ∈ s) := (hs c).mp hc
  obtain ⟨e, he, hpush, hfixed⟩ := exists_push_off_capped_cell_discs hS cap Γ hV hK hC hCK s
    (fun c hc => (hshape c hc).1) (fun c hc => hcell c (hshape c hc).1) (hP.union hP₀)
    (fun c hc htwo => by
      obtain ⟨u, v, huv, hEnds⟩ := ncard_eq_two.mp htwo
      obtain ⟨L, hL, he⟩ := hgap c (hshape c hc).1 (hshape c hc).2 u
        (hEnds ▸ mem_insert _ _) v (hEnds ▸ mem_insert_of_mem _ rfl) huv
      refine ⟨L, u, v, hL, he, fun x hx => ?_⟩
      rcases hx.1 with h | h
      · have hxV := hp c (hshape c hc) ⟨h, hx.2⟩
        have hBv : D.V ∩ (cap.emb '' closure c) = cap.emb '' tilde c := by
          rw [hV, ← image_inter cap.isEmbedding.injective, inter_comm Γ.N, Γ.closure_cell_inter_N (hshape c hc).1]
        exact image_mono (hEnds.symm ▸ pair_subset hL.2.1.left_mem hL.2.1.right_mem) (hBv ▸ ⟨hxV, hx.2⟩)
      · exact hprotect c (hshape c hc).1 (hshape c hc).2 L u v hL he htwo ⟨h, hx.2⟩)
    (fun c hc ht => ⟨htri c (hshape c hc).1 (hshape c hc).2 ht, fun x hx =>
      hx.1.elim (fun h => hp c (hshape c hc) ⟨h, hx.2⟩)
        (fun h => hprotect' c (hshape c hc).1 (hshape c hc).2 ht ⟨h, hx.2⟩)⟩)
  have hfix (x : Z) (hx : x ∉ range cap.emb) : e x = x := by
    obtain ⟨Θ, hΘ, hxΘ⟩ := mem_iUnion₂.mp (cap.compl_eq ▸ hx : x ∈ ⋃ Θ ∈ cuffs S, cap.cuffDisc Θ)
    exact he (Or.inl (Or.inl (Or.inl (mem_iUnion₂.mpr ⟨Θ, hΘ, subset_closure hxΘ⟩))))
  have hwithin : e '' C.U ⊆ range cap.emb := by
    rintro _ ⟨x, hx, rfl⟩
    by_contra hn
    exact hn ((e.injective (hfix _ hn)).symm ▸ hCsub hx)
  let F := cap.emb ⁻¹' (e '' C.U)
  have himage : cap.emb '' F = e '' C.U := image_preimage_eq_iff.mpr hwithin
  refine ⟨e, F, himage.symm, ?_, ?_, ?_, fun x hx => hx.elim (fun h => he (Or.inr h)) (hfix x), ?_⟩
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
      · have hxfix : e (cap.emb x) = cap.emb x := he (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨c, ⟨hc, hi⟩, hxB⟩))))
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
  · rintro x (hx | hx)
    · exact he (Or.inl (Or.inr hx))
    · obtain ⟨c, ⟨hc, hskip⟩, hxc⟩ := mem_iUnion₂.mp hx
      by_cases hb : (c ∩ bd S).Nonempty
      · exact he (Or.inl (Or.inl (Or.inr (mem_iUnion₂.mpr ⟨c, ⟨hc, hb⟩, hxc⟩))))
      · exact hfixed c ((hs _).mpr ⟨hc, hb⟩) hskip hxc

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
  obtain ⟨e, F, heF, hF, hn, hcount, hfix, _⟩ := exists_closed_normal_curve_preserving
    hS cap Γ hV hK hC hCK hcell hgap htri isClosed_empty
    (by simp) (by simp) hCsub hborder
  exact ⟨e, F, heF, hF, hn, hcount, hfix⟩

private theorem discInt_subset_of_subset {Z : Type} [TopologicalSpace Z] [T2Space Z]
    (hZ : IsClosedSurface Z) {B A : Set Z} (hB : IsClosedDisc B) (hA : IsClosedDisc A)
    (hsub : B ⊆ A) : discInt B ⊆ discInt A := by
  rintro x ⟨hx, hxb⟩
  have hi : x ∈ interior B := by
    by_contra hn
    exact hxb ((IsClosedDisc.frontier_eq_discBd hZ hB) ▸ ⟨subset_closure hx, hn⟩)
  exact ⟨hsub hx, fun ha =>
    ((IsClosedDisc.frontier_eq_discBd hZ hA).symm ▸ ha : x ∈ frontier A).2 (interior_mono hsub hi)⟩

/-- A radial subdrawing missing the hubs of the cuff faces stays on the
original surface and meets border-cell closures only at painting nodes. -/
theorem radial_trace_away_from_cuff_faces {V E Z : Type} {G : Hypergraph V E}
    [TopologicalSpace Z] [T2Space Z] (π : Portrayal G) (cap : GM19.IsCappedSurface π.S Z)
    {D K C : Drawing Z} (hDV : D.V = cap.emb '' π.Γ.N)
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K) (hCK : C.IsSubdrawing K)
    (hedges : ∀ f ∈ D.E, ∃ c L u v, π.Γ.IsGap c L u v ∧ ¬ (c ∩ bd π.S).Nonempty ∧
      f = cap.emb '' (L \ π.Γ.N))
    (f : cuffs π.S → D.R)
    (hpart : ∀ Θ, discInt (portrayalPartDisc π cap (.inr Θ)) ⊆ (f Θ).val)
    (havoid : ∀ Θ, Disjoint C.V (f Θ).val) : C.U ⊆ range cap.emb ∧
      ∀ c ∈ π.Γ.C, (c ∩ bd π.S).Nonempty → C.U ∩ (cap.emb '' closure c) ⊆ D.V := by
  let : T2Space π.S := π.isSurface.2.1
  have hdis (Θ : cuffs π.S) : Disjoint C.U (f Θ).val :=
    radial_subdrawing_disjoint_region_of_disjoint_vertices cap.isClosedSurface hK hCK (f Θ).2 (havoid Θ)
  have hcap (Θ : cuffs π.S) : cap.cuffDisc Θ.val ⊆ (f Θ).val := by
    rw [cap.cuffDisc_eq_discInt π.isSurface Θ.2]
    exact (discInt_subset_of_subset cap.isClosedSurface (cap.cuffDisc_closedDisc Θ.val Θ.2)
      (portrayalPartDisc_isClosedDisc π cap (.inr Θ)).1 subset_union_left).trans (hpart Θ)
  refine ⟨?_, ?_⟩
  · intro z hz
    by_contra hn
    obtain ⟨Θ, hΘ, hzΘ⟩ := mem_iUnion₂.mp (cap.compl_eq ▸ hn : z ∈ ⋃ Θ ∈ cuffs π.S, cap.cuffDisc Θ)
    exact disjoint_left.mp (hdis ⟨Θ, hΘ⟩) hz (hcap ⟨Θ, hΘ⟩ hzΘ)
  · intro c hc hb
    obtain ⟨y, hyc, hyb⟩ := hb
    let Θ : cuffs π.S := ⟨connectedComponentIn (bd π.S) y, y, hyb, rfl⟩
    have hcpart : c ∈ portrayalPartCells π (.inr Θ) := ⟨hc, y, hyc, mem_connectedComponentIn hyb⟩
    have hdisD : Disjoint (cap.emb '' c) D.U := by
      refine disjoint_left.mpr ?_
      rintro _ ⟨x, hxc, rfl⟩ hxD
      have hxN := (π.Γ.cell_subset_diff hc hxc).2
      rw [D.U_eq] at hxD
      rcases hxD with h | h
      · exact hxN (cap.isEmbedding.injective.mem_set_image.mp (hDV ▸ h))
      · obtain ⟨a, ha, hxa⟩ := mem_iUnion₂.mp h
        obtain ⟨d, L, u, v, hL, hd, rfl⟩ := hedges a ha
        have hx : x ∈ closure d := by
          rw [(cap.isClosedEmbedding π.isSurface).closure_image_eq] at hxa
          exact closure_minimal (sdiff_subset.trans hL.subset_closure)
            isClosed_closure (cap.isEmbedding.injective.mem_set_image.mp hxa)
        have hxd := π.Γ.closure_cell_diff_N hL.1 ▸ (show x ∈ closure d \ π.Γ.N from ⟨hx, hxN⟩)
        exact hd ((π.Γ.cell_eq_of_mem hc hL.1 hxc hxd) ▸ ⟨y, hyc, hyb⟩)
    let B := cap.emb '' closure c
    have hB : IsClosedDisc B := image_emb_disc cap.isEmbedding (π.Γ.isClosedDisc_closure_cell hc)
    have hBP : B ⊆ portrayalPartDisc π cap (.inr Θ) :=
      fun _ hx => Or.inr (mem_iUnion₂.mpr ⟨c, hcpart, hx⟩)
    obtain ⟨z, hz⟩ := hB.nonempty_discInt
    have hzR : z ∈ (f Θ).val := hpart Θ (discInt_subset_of_subset cap.isClosedSurface hB
      (portrayalPartDisc_isClosedDisc π cap (.inr Θ)).1 hBP hz)
    have hzc : z ∈ cap.emb '' c := by
      obtain ⟨x, hx, rfl⟩ := hz.1
      refine ⟨x, ?_, rfl⟩
      by_contra hxc
      exact hz.2 (discBd_image cap.isEmbedding (closure c) ▸
        mem_image_of_mem _ (π.Γ.tilde_subset_discBd hc ⟨hx, hxc⟩))
    have hsub : cap.emb '' c ⊆ (f Θ).val :=
      subset_region (f Θ).2 ((π.Γ.cell_isPathConnected hc).isConnected.isPreconnected.image cap.emb
        cap.isEmbedding.continuous.continuousOn) hdisD hzc hzR
    rintro x ⟨hxC, ⟨w, hw, rfl⟩⟩
    by_contra hxV
    have hwN : w ∉ π.Γ.N := fun h => hxV (hDV.symm ▸ mem_image_of_mem _ h)
    have hwc := π.Γ.closure_cell_diff_N hc ▸ (show w ∈ closure c \ π.Γ.N from ⟨hw, hwN⟩)
    exact disjoint_left.mp (hdis Θ) hxC (hsub (mem_image_of_mem _ hwc))

end Paper2.ExtDT2014
