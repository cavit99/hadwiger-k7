module

public import GraphMinor.GM17.Section2
import GraphMinor.GM17.Section4

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface GraphMinor.Hypergraph

variable {V E : Type} {G : Hypergraph V E}

/-- A partition of the cells gives a separation of the represented graph.
Each shared node costs at most one vertex, and each node shared by two
border cells on opposite sides costs at most the warp in additional vertices. -/
theorem cellPartition_separation_order (π : Portrayal G) {p : ℕ} (hw : π.warp ≤ p)
    {I J : Set (Set π.S)} (hcov : I ∪ J = π.Γ.C) (hdisj : Disjoint I J)
    {X : Set π.S} (hX : X.Finite)
    (hcut : ∀ c ∈ I, ∀ d ∈ J, tilde c ∩ tilde d ⊆ X)
    {Y : Set π.S} (hY : Y ⊆ π.Γ.N ∩ bd π.S)
    (hborder : ∀ c ∈ I, ∀ d ∈ J, (c ∩ bd π.S).Nonempty → (d ∩ bd π.S).Nonempty →
      tilde c ∩ tilde d ⊆ Y) :
    G.IsSeparation (π.cellsUnion I) (π.cellsUnion J) ∧
      separationOrder (π.cellsUnion I) (π.cellsUnion J) ≤ X.ncard + Y.ncard * p := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let B := (π.cellsUnion I ∩ π.cellsUnion J).vertexSet
  let C := ⋃ n ∈ Y, π.borderSet n
  have hsub : B ⊆ π.nodeVertex '' X ∪ C := by
    intro x hx
    change x ∈ (π.cellsUnion I ∩ π.cellsUnion J).vertexSet at hx
    rw [theorem_2_1_proof π hcov hdisj |>.2] at hx
    rcases hx with hg | hb
    · obtain ⟨c, hc, hg⟩ := mem_iUnion₂.mp hg
      obtain ⟨d, hd, hg⟩ := mem_iUnion₂.mp hg
      rw [← π.gammaImage_inter, Portrayal.mem_gammaImage_iff] at hg
      obtain ⟨n, ⟨hn, _⟩, rfl⟩ := hg
      exact Or.inl (mem_image_of_mem _ (hcut c hc d hd hn))
    · obtain ⟨n, ⟨c, hc, hcb, d, hd, hdb, hn⟩, hnx⟩ := mem_iUnion₂.mp hb
      exact Or.inr (mem_iUnion₂.mpr ⟨n, hborder c hc d hd hcb hdb hn, hnx⟩)
  have hfY := π.Γ.finite_N.subset (hY.trans inter_subset_left)
  have hfC : C.Finite := hfY.biUnion fun n hn => π.borderSet_finite (hY hn)
  have hsum (F : Finset π.S) (hF : (F : Set π.S) ⊆ Y) :
      (⋃ n ∈ F, π.borderSet n).ncard ≤ F.card * p := by
    induction F using Finset.induction_on with
    | empty => simp
    | insert n F hn ih =>
      have hnY := hY (hF (Finset.mem_insert_self n F))
      have hcard := (π.ncard_borderSet_le_warp hnY).trans hw
      have hprev := ih (fun x hx => hF (Finset.mem_insert_of_mem hx))
      rw [Finset.set_biUnion_insert, Finset.card_insert_of_notMem hn, Nat.add_mul, one_mul]
      exact (ncard_union_le _ _).trans (by omega)
  have hC : C.ncard ≤ Y.ncard * p := by
    simpa only [C, Set.Finite.mem_toFinset, ← Set.ncard_eq_toFinset_card Y hfY]
      using hsum hfY.toFinset (fun _ hn => hfY.mem_toFinset.mp hn)
  refine ⟨π.isSeparation_cellsUnion hcov hdisj, ?_⟩
  change B.ncard ≤ _
  calc
    B.ncard ≤ (π.nodeVertex '' X ∪ C).ncard := ncard_le_ncard hsub ((hX.image _).union hfC)
    _ ≤ (π.nodeVertex '' X).ncard + C.ncard := ncard_union_le _ _
    _ ≤ X.ncard + Y.ncard * p := Nat.add_le_add (ncard_image_le hX) hC

private theorem cellsUnion_mono (π : Portrayal G) {I J : Set (Set π.S)} (hIJ : I ⊆ J) :
    π.cellsUnion I ≤ π.cellsUnion J := by
  apply (le_iff_of_le (π.cellsUnion_le I) (π.cellsUnion_le J)).mpr
  constructor
  · intro x hx
    obtain ⟨c, hc, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨c, ⟨hIJ hc.1, hc.2⟩, hx⟩
  · intro e he
    obtain ⟨c, hc, he⟩ := mem_iUnion₂.mp he
    exact mem_iUnion₂.mpr ⟨c, ⟨hIJ hc.1, hc.2⟩, he⟩

private theorem cellsUnion_singleton (π : Portrayal G) {c : Set π.S} (hc : c ∈ π.Γ.C) :
    π.cellsUnion {c} = π.cellGraph c := by
  apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq (π.cellsUnion_le {c}) (π.cellGraph_le c hc)
  · simp [Portrayal.cellsUnion, hc]
  · simp [Portrayal.cellsUnion, hc]

/-- Changing which side contains an ambiguous cell preserves the small
side of a central portrayal, provided the attachment bound holds for the
intermediate choices. This applies to several cells simultaneously. -/
theorem cellPartition_small_iff (π : Portrayal G)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ : ℕ} (hT : IsTangle G θ T)
    (hcentral : π.IsCentral T)
    {I J : Set (Set π.S)} (hIJ : I ⊆ J) (hJ : J ⊆ π.Γ.C)
    (hord : ∀ P, I ⊆ P → P ⊆ J → (attachments G (π.cellsUnion P)).ncard < θ) :
    IsSmallWrt T (π.cellsUnion I) ↔ IsSmallWrt T (π.cellsUnion J) := by
  classical
  constructor
  · intro hsmall
    have haux (F : Finset (Set π.S)) (hF : (F : Set (Set π.S)) ⊆ J \ I) :
        IsSmallWrt T (π.cellsUnion (I ∪ F)) := by
      induction F using Finset.induction_on with
      | empty => simpa using hsmall
      | insert c F hnot ih =>
        have hc : c ∈ J := (hF (Finset.mem_insert_self c F)).1
        have hFs : (F : Set (Set π.S)) ⊆ J \ I :=
          fun d hd => hF (Finset.mem_insert_of_mem hd)
        have hP (d : Set π.S) (hd : d ∈ I ∪ (insert c F : Finset (Set π.S))) : d ∈ J :=
          hd.elim (fun hd => hIJ hd) (fun hd => (hF hd).1)
        have ha := hord (I ∪ (insert c F : Finset (Set π.S))) subset_union_left hP
        have he : I ∪ (insert c F : Finset (Set π.S)) = (I ∪ (F : Set (Set π.S))) ∪ {c} := by
          rw [Finset.coe_insert, ← singleton_union, union_left_comm I, union_comm {c}]
        rw [he, π.cellsUnion_union, cellsUnion_singleton π (hJ hc)] at ha ⊢
        exact (ih hFs).union hT (hcentral c (hJ hc)) ha
    have hf : (J \ I).Finite := π.Γ.finite_cells.subset (sdiff_subset.trans hJ)
    have ha := haux hf.toFinset (by rw [hf.coe_toFinset])
    rwa [hf.coe_toFinset, union_sdiff_cancel hIJ] at ha
  · intro hsmall
    exact hsmall.mono hT (cellsUnion_mono π hIJ) (hord I subset_rfl hIJ)

end Paper2.ExtDT2014
