module

public import Paper2.ExtDT2014.ClosedNormalCircuit
import GraphMinor.GM17.CellPartitionChord
import GraphMinor.GM19.Section15c

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.GM11 GraphMinor.GM17 GraphMinor.Surface

/-- In a boundary drawing retaining the cuff seams, every cell can be pushed off, including
the border cells. The move fixes every closed cap, so all cap passages
and their cuff contacts are kept. -/
theorem exists_push_off_boundary_cells {S Z : Type}
    [TopologicalSpace S] [TopologicalSpace Z] [T2Space Z] (hS : IsSurface S)
    (cap : GM19.IsCappedSurface S Z) (Γ : GM17.Painting S) {D K C : Drawing Z}
    (hDV : D.V = cap.emb '' Γ.N)
    (h2gap : ∀ c ∈ Γ.C, (tilde c).ncard = 2 →
      ∃ L u v, Γ.IsGap c L u v ∧ cap.emb '' (L \ Γ.N) ∈ D.E)
    (hseam : ∀ c ∈ Γ.C, (c ∩ bd S).Nonempty →
      cap.emb '' ((closure c ∩ bd S) \ Γ.N) ∈ D.E)
    (hcells : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (hfaces : ∀ c ∈ Γ.C, 3 ≤ (tilde c).ncard → cap.emb '' discInt (closure c) ∈ D.R)
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K) :
    ∃ e : Z ≃ₜ Z, EqOn e id ((⋃ Θ ∈ cuffs S, closure (cap.cuffDisc Θ)) ∪ D.V) ∧
      Γ.IsNormal (cap.emb ⁻¹' (e '' C.U)) ∧
      2 * ((cap.emb ⁻¹' (e '' C.U)) ∩ Γ.N).ncard ≤ C.length ∧
      ∀ c ∈ Γ.C, C.U ∩ (cap.emb '' closure c) ⊆ D.V → EqOn e id (cap.emb '' closure c) := by
  classical
  let : T2Space S := hS.2.1
  let caps := ⋃ Θ ∈ cuffs S, closure (cap.cuffDisc Θ)
  let s := Γ.finite_cells.toFinset
  have hs (c : Set S) : c ∈ s ↔ c ∈ Γ.C := Γ.finite_cells.mem_toFinset
  have hcaps : IsClosed caps :=
    (cuff_statement S hS).2.1.isClosed_biUnion fun _ _ => isClosed_closure
  have hcontact {c : Set S} {x : Z} (hx : x ∈ caps ∩ (cap.emb '' closure c)) :
      x ∈ cap.emb '' (closure c ∩ bd S) := by
    obtain ⟨Θ, hΘ, hxΘ⟩ := mem_iUnion₂.mp hx.1
    obtain ⟨y, hy, rfl⟩ : x ∈ cap.emb '' Θ := cuffClosure_inter_range hS cap hΘ ▸
      ⟨hxΘ, image_subset_range _ _ hx.2⟩
    exact mem_image_of_mem _ ⟨cap.isEmbedding.injective.mem_set_image.mp hx.2, cuff_subset hΘ hy⟩
  have hinterior {c : Set S} (hc : c ∈ Γ.C) (hi : ¬ (c ∩ bd S).Nonempty) :
      closure c ∩ bd S ⊆ tilde c := by
    intro x hx
    refine ⟨hx.1, fun h => hi ⟨x, h, hx.2⟩⟩
  have hchoice (c : Set S) (hc : c ∈ s) (ht : (tilde c).ncard = 2) :
      ∃ L u v, Γ.IsGap c L u v ∧ cap.emb '' (L \ Γ.N) ∈ D.E ∧
        caps ∩ (cap.emb '' closure c) ⊆ cap.emb '' L := by
    have hc' := (hs c).mp hc
    by_cases hB : (c ∩ bd S).Nonempty
    · obtain ⟨u, v, hL⟩ := border_gap hS hc' hB
      exact ⟨_, u, v, hL, hseam c hc' hB, fun _ hx => hcontact hx⟩
    · obtain ⟨L, u, v, hL, he⟩ := h2gap c hc' ht
      have hEnds : tilde c = {u, v} :=
        (eq_of_subset_of_ncard_le (pair_subset hL.left_mem_tilde hL.right_mem_tilde)
          (by rw [ht, ncard_pair hL.2.1.ne']) (Γ.finite_tilde_cell hc')).symm
      exact ⟨L, u, v, hL, he, fun _ hx => image_mono ((hinterior hc' hB).trans
        (hEnds.symm ▸ pair_subset hL.2.1.left_mem hL.2.1.right_mem)) (hcontact hx)⟩
  obtain ⟨e, he, hpush, hfix⟩ := exists_push_off_capped_cell_discs hS cap Γ hDV hK hC hCK s
    (fun c hc => (hs c).mp hc) (fun c hc => hcells c ((hs c).mp hc)) hcaps hchoice
    (fun c hc ht => by
      have hc' := (hs c).mp hc
      have hi : ¬ (c ∩ bd S).Nonempty := fun hb => by
        have := (Γ.border_cell c hc' hb).1
        omega
      exact ⟨hfaces c hc' ht, fun _ hx => hDV.symm ▸ image_mono
        ((hinterior hc' hi).trans (Γ.tilde_subset_N hc')) (hcontact hx)⟩)
  refine ⟨e, he, ?_, ?_, fun c hc => hfix c ((hs c).mpr hc)⟩
  · rintro x ⟨hx, hxU⟩
    by_contra hn
    rw [Γ.U_eq_N_union_cells] at hxU
    obtain ⟨c, hc, hxc⟩ := mem_sUnion.mp (hxU.resolve_left hn)
    have hxD := hpush c ((hs c).mpr hc) ⟨hx, mem_image_of_mem _ (subset_closure hxc)⟩
    exact hn (cap.isEmbedding.injective.mem_set_image.mp (hDV ▸ hxD))
  · have hTrace : cap.emb '' ((cap.emb ⁻¹' (e '' C.U)) ∩ Γ.N) = D.V ∩ C.V := by
      ext x
      constructor
      · rintro ⟨y, ⟨⟨w, hw, hwy⟩, hyN⟩, rfl⟩
        have hyD : cap.emb y ∈ D.V := hDV.symm ▸ mem_image_of_mem _ hyN
        have hw' := e.injective (hwy.trans (he (Or.inr hyD)).symm)
        exact ⟨hyD, GM19.mem_V_of_mem_U_sub hCK (hw' ▸ hw) (hK.2.1.2.1 hyD)⟩
      · rintro ⟨hxD, hxC⟩
        obtain ⟨y, hyN, rfl⟩ := hDV ▸ hxD
        exact ⟨y, ⟨⟨cap.emb y, C.V_subset_U hxC, he (Or.inr hxD)⟩, hyN⟩, rfl⟩
    rw [← ncard_image_of_injective _ cap.isEmbedding.injective, hTrace]
    exact two_mul_ncard_le_length D.V (bipartite_of_preRadial hK.2.1) hC hCK

/-- In the full boundary drawing every cell can be pushed off, including
the border cells. The move fixes every closed cap, so all cap passages
and their cuff contacts are kept. -/
theorem exists_push_off_full_boundary_cells {S Z : Type}
    [TopologicalSpace S] [TopologicalSpace Z] [T2Space Z] (hS : IsSurface S)
    (cap : GM19.IsCappedSurface S Z) (Γ : GM17.Painting S) {D K C : Drawing Z}
    (hDV : D.V = cap.emb '' Γ.N)
    (hDE : D.E = (fun L => cap.emb '' (L \ Γ.N)) '' portrayalGaps Γ)
    (hcells : ∀ c ∈ Γ.C, 2 ≤ (tilde c).ncard)
    (hfaces : ∀ c ∈ Γ.C, cap.emb '' discInt (closure c) ∈ D.R)
    (hK : (PaintingOrDrawing.drawing D).IsRadialDrawing K)
    (hC : C.IsCircuit) (hCK : C.IsSubdrawing K) :
    ∃ e : Z ≃ₜ Z, EqOn e id ((⋃ Θ ∈ cuffs S, closure (cap.cuffDisc Θ)) ∪ D.V) ∧
      Γ.IsNormal (cap.emb ⁻¹' (e '' C.U)) ∧
      2 * ((cap.emb ⁻¹' (e '' C.U)) ∩ Γ.N).ncard ≤ C.length ∧
      ∀ c ∈ Γ.C, C.U ∩ (cap.emb '' closure c) ⊆ D.V → EqOn e id (cap.emb '' closure c) := by
  let : T2Space S := hS.2.1
  refine exists_push_off_boundary_cells hS cap Γ hDV ?_ ?_ hcells (fun c hc _ => hfaces c hc) hK hC hCK
  · intro c hc ht
    obtain ⟨u, v, hne, hEnds⟩ := ncard_eq_two.mp ht
    obtain ⟨L, hL⟩ := Γ.exists_gap_pair hc (hEnds ▸ mem_insert _ _)
      (hEnds ▸ mem_insert_of_mem _ rfl) hne
    exact ⟨L, u, v, hL, hDE.symm ▸ ⟨L, ⟨c, u, v, hL⟩, rfl⟩⟩
  · intro c hc hb
    obtain ⟨u, v, hL⟩ := border_gap hS hc hb
    exact hDE.symm ▸ ⟨_, ⟨c, u, v, hL⟩, rfl⟩

end Paper2.ExtDT2014
