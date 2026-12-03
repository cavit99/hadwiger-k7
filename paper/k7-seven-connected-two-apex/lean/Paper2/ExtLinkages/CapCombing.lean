module

public import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section10g
import GraphMinor.GM09.DiscDrawing

/-! Comb the radial legs of a target while keeping its cap fixed. Short
returns may remain in the cap on the annular side of the inner boundary. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Graph Set GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.GM11
open GraphMinor.Surface

/-- A linkage from one boundary to the other can be combed on the given
nest without introducing vertices outside the union of the original
linkage and rings. In particular it keeps exactly the prescribed two
sets of ends and each path meets the cap precisely at its inner end. -/
theorem combing_avoiding_cap {V E : Type} {N : Neighborhood V E}
    (D : Presentation N) {p r : ℕ} {C : Fin (p + 5) → Graph V E}
    (hC : N.IsNest D C) (hCo : ∀ j, Disjoint V(C j) N.Ω.bar)
    (hCi : ∀ j, Disjoint V(C j) N.Ω₀.bar)
    {L : Fin r → Graph V E} {a b : Fin r → V}
    (hL : ∀ i, IsFromToPathWithEnds N.G (L i) N.Ω.bar N.Ω₀.bar (a i) (b i))
    (hLd : Pairwise fun i j => Disjoint V(L i) V(L j))
    (cap : Set V) (hcC : ∀ j, Disjoint V(C j) cap)
    (hcL : ∀ i, V(L i) ∩ cap = {b i}) :
    ∃ (N' : Neighborhood V E) (D' : Presentation N')
      (C' : Fin (p + 3) → Graph V E)
      (L' : Fin r → Graph V E) (a' b' : Fin r → V),
      N'.G ≤ N.G ∧ N'.IsNest D' C' ∧
      N'.Ω.bar = range a ∧ N'.Ω₀.bar = range b ∧
      range a' = range a ∧ range b' = range b ∧
      N'.Ω = N.Ω.restrict (range a) (by
        rintro _ ⟨i, rfl⟩
        have h : a i ∈ V(L i) ∩ N.Ω.bar := (hL i).2.1 ▸ mem_singleton _
        exact h.2) ∧
      N'.Ω₀ = N.Ω₀.restrict (range b) (by
        rintro _ ⟨i, rfl⟩
        have h : b i ∈ V(L i) ∩ N.Ω₀.bar := (hL i).2.2 ▸ mem_singleton _
        exact h.2) ∧
      (∀ j, Disjoint V(C' j) cap) ∧
      (∀ i, IsFromToPathWithEnds N'.G (L' i) N'.Ω.bar N'.Ω₀.bar (a' i) (b' i) ∧
        V(L' i) ∩ cap = {b' i}) ∧
      Pairwise (fun i j => Disjoint V(L' i) V(L' j)) ∧
      (∀ i j, ∃ I, IsGraphPath N'.G I ∧ I ≤ L' i ∧ I ≤ C' j ∧
        V(I) = V(L' i) ∩ V(C' j)) ∧
      ∀ k : Fin 4 ↪ Fin r,
        N'.Ω.Crosses (a' (k 0)) (a' (k 2)) (a' (k 1)) (a' (k 3)) ↔
        N'.Ω₀.Crosses (b' (k 0)) (b' (k 2)) (b' (k 1)) (b' (k 3)) := by
  classical
  have ha (i) : a i ∈ N.Ω.bar := ((hL i).2.1 ▸
    mem_singleton (a i) : a i ∈ V(L i) ∩ N.Ω.bar).2
  have hb (i) : b i ∈ N.Ω₀.bar := ((hL i).2.2 ▸
    mem_singleton (b i) : b i ∈ V(L i) ∩ N.Ω₀.bar).2
  have hainj : Function.Injective a := by
    intro i j e
    by_contra h
    exact disjoint_left.mp (hLd h) (hL i).1.left_mem (e ▸ (hL j).1.left_mem)
  have hbinj : Function.Injective b := by
    intro i j e
    by_contra h
    exact disjoint_left.mp (hLd h) (hL i).1.right_mem (e ▸ (hL j).1.right_mem)
  have haSub : range a ⊆ N.Ω.bar := range_subset_iff.mpr ha
  have hbSub : range b ⊆ N.Ω₀.bar := range_subset_iff.mpr hb
  let U := (⋃ i, V(L i)) ∪ (⋃ j, V(C j))
  have hUN : U ⊆ V(N.G) := union_subset
    (iUnion_subset fun i => (hL i).1.le.vertexSet_mono)
    (iUnion_subset fun i => (hC.1 i).1.vertexSet_mono)
  have haU : range a ⊆ U := range_subset_iff.mpr fun i =>
    Or.inl (mem_iUnion.mpr ⟨i, (hL i).1.left_mem⟩)
  have hbU : range b ⊆ U := range_subset_iff.mpr fun i =>
    Or.inl (mem_iUnion.mpr ⟨i, (hL i).1.right_mem⟩)
  have hUo : U ∩ N.Ω.bar = range a := by
    refine subset_antisymm ?_ (subset_inter haU haSub)
    rintro v ⟨hv | hv, ho⟩
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hv
      exact ⟨i, (mem_singleton_iff.mp ((hL i).2.1 ▸ ⟨hi, ho⟩)).symm⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hv
      exact (disjoint_left.mp (hCo j) hj ho).elim
  have hUi : U ∩ N.Ω₀.bar = range b := by
    refine subset_antisymm ?_ (subset_inter hbU hbSub)
    rintro v ⟨hv | hv, hi⟩
    · obtain ⟨i, hv⟩ := mem_iUnion.mp hv
      exact ⟨i, (mem_singleton_iff.mp ((hL i).2.2 ▸ ⟨hv, hi⟩)).symm⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hv
      exact (disjoint_left.mp (hCi j) hj hi).elim
  have hUc : U ∩ cap = range b := by
    refine subset_antisymm ?_ (subset_inter hbU (range_subset_iff.mpr fun i =>
      ((hcL i) ▸ mem_singleton (b i) : b i ∈ V(L i) ∩ cap).2))
    rintro v ⟨hv | hv, hc⟩
    · obtain ⟨i, hv⟩ := mem_iUnion.mp hv
      exact ⟨i, (mem_singleton_iff.mp (hcL i ▸ ⟨hv, hc⟩)).symm⟩
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hv
      exact (disjoint_left.mp (hcC j) hj hc).elim
  let J := N.G.induce U
  have hJ : J ≤ N.G := induce_le hUN
  let O := N.Ω.restrict (range a) haSub
  let I := N.Ω₀.restrict (range b) hbSub
  have hO : O.bar = range a := N.Ω.restrict_bar haSub
  have hI : I.bar = range b := N.Ω₀.restrict_bar hbSub
  let N' : Neighborhood V E := ⟨J, O, I, N.finite_V.subset hJ.vertexSet_mono,
    N.finite_E.subset hJ.edgeSet_mono, hO ▸ haU, hI ▸ hbU⟩
  have hOJ (v : V) (hv : v ∈ V(J)) :
      graphDrawingVertexSet D.Γ v ⊆ subBd D.Δ ↔ v ∈ O.bar := by
    rw [D.mem_bd_Δ_iff v (hJ.vertexSet_mono hv), hO, ← hUo]
    exact ⟨fun h => ⟨hv, h⟩, And.right⟩
  have hIJ (v : V) (hv : v ∈ V(J)) :
      graphDrawingVertexSet D.Γ v ⊆ subBd D.Δ₀ ↔ v ∈ I.bar := by
    rw [D.mem_bd_Δ₀_iff v (hJ.vertexSet_mono hv), hI, ← hUi]
    exact ⟨fun h => ⟨hv, h⟩, And.right⟩
  have hcor {Ω : CyclicPerm V} {Y : Set V} (hY : Y ⊆ Ω.bar)
      {Δ : Set EuclideanPlane} (hag : ∃ φ, IsClockwiseDiscHomeo Δ φ ∧
        DrawingAgreesWithOArcHomeo D.Γ Ω (subBd Δ) φ) :
      ∃ φ, IsClockwiseDiscHomeo Δ φ ∧
        DrawingAgreesWithOArcHomeo D.Γ (Ω.restrict Y hY) (subBd Δ) φ := by
    obtain ⟨φ, hφ, hd⟩ := hag
    refine ⟨φ, hφ, ⟨fun v hv => hd.1 v (hY (Ω.restrict_bar hY ▸ hv)), ?_⟩⟩
    intro u v w h
    exact hd.2 u v w ((Ω.isClockwise3_restrict_iff hY).mp h).2.2.2
  have hD₀ : (D.Δ₀ = ∅ ∧ I.bar = ∅) ∨ (IsClosedDisc D.Δ₀ ∧
      ∃ φ : Circle ≃ₜ subBd D.Δ₀, IsClockwiseDiscHomeo D.Δ₀ φ ∧
      DrawingAgreesWithOArcHomeo D.Γ I (subBd D.Δ₀) φ) := by
    rcases D.agrees_Δ₀ with ⟨h, hi⟩ | ⟨hd, φ, hφ, h⟩
    · exact Or.inl ⟨h, subset_empty_iff.mp (hI ▸ hi ▸ hbSub)⟩
    · exact Or.inr ⟨hd, hcor hbSub ⟨φ, hφ, h⟩⟩
  obtain ⟨D', hΔ', hΔ₀', _, hdraw⟩ := D.exists_of_le (N' := N') hJ
    D.isClosedDisc_Δ D.Δ₀_subset_Δ
    ((graphDrawingSubgraphU_subset_U D.Γ _).trans D.U_subset) hOJ hIJ
    (hcor haSub D.agrees_Δ) hD₀
  have hsub {H : Graph V E} (hH : H ≤ N.G) (h : V(H) ⊆ U) : H ≤ J :=
    ⟨h, fun _ _ _ he => ⟨he.mono hH, h he.left_mem, h he.right_mem⟩⟩
  have hCJ : ∀ j, C j ≤ J := fun j => hsub (hC.1 j).1
    (fun _ h => Or.inr (mem_iUnion.mpr ⟨j, h⟩))
  have hLJ : ∀ i, L i ≤ J := fun i => hsub (hL i).1.le
    (fun _ h => Or.inl (mem_iUnion.mpr ⟨i, h⟩))
  have hC' : N'.IsNest D' C := by
    obtain ⟨hcir, hdisj, K, hK, hKsub, hKmon⟩ := hC
    refine ⟨fun j => ⟨hCJ j, (hcir j).2⟩, hdisj, K, fun j => ⟨(hK j).1, ?_⟩,
      fun j => ?_, hKmon⟩
    · rw [hdraw _ (hCJ j)]
      exact (hK j).2
    · rw [hΔ', hΔ₀']
      exact hKsub j
  have haCard : (range a).ncard = r := (ncard_range_of_injective hainj).trans (Nat.card_fin r)
  have hlinked : N'.IsLinked (range a) := by
    refine ⟨hO.symm.subset, ?_⟩
    rw [haCard]
    refine ⟨L, fun i => ⟨a i, mem_range_self i, b i, ?_, (hL i).1.of_le (hLJ i), ?_, ?_⟩, hLd⟩
    · exact hI ▸ mem_range_self i
    · change V(L i) ∩ O.bar = _
      have h : V(L i) ⊆ U := (hLJ i).vertexSet_mono
      rw [hO, ← hUo, ← inter_assoc, inter_eq_left.mpr h]
      exact (hL i).2.1
    · change V(L i) ∩ I.bar = _
      have h : V(L i) ⊆ U := (hLJ i).vertexSet_mono
      rw [hI, ← hUi, ← inter_assoc, inter_eq_left.mpr h]
      exact (hL i).2.2
  obtain ⟨C', L₀, a₀, b₀, hC', _, hlegs₀, hdisj₀, hmeet₀⟩ :=
    exists_clean_paths D' hC' hlinked
  let e := finCongr haCard.symm
  let L₁ := L₀ ∘ e
  let a₁ := a₀ ∘ e
  let b₁ := b₀ ∘ e
  have hlegs (i : Fin r) := hlegs₀ (e i)
  have hdisj : Pairwise (fun i j => Disjoint V(L₁ i) V(L₁ j)) :=
    fun _ _ h => hdisj₀ (e.injective.ne h)
  have hCap : J.vertexSet ∩ cap = N'.Ω₀.bar := hUc.trans hI.symm
  have haxes (i) := (hlegs i).1
  have ha₁sub : range a₁ ⊆ range a := range_subset_iff.mpr fun i =>
    ((haxes i).2.1 ▸ mem_singleton (a₁ i) : a₁ i ∈ V(L₁ i) ∩ range a).2
  have hb₁sub : range b₁ ⊆ range b := hI ▸
    range_subset_iff.mpr fun i =>
      ((haxes i).2.2 ▸ mem_singleton (b₁ i) : b₁ i ∈ V(L₁ i) ∩ N'.Ω₀.bar).2
  have hends {f : Fin r → V} (hf : ∀ i, f i ∈ V(L₁ i)) : (range f).ncard = r := by
    apply Eq.trans (ncard_range_of_injective ?_) (Nat.card_fin r)
    intro i j e
    by_contra h
    exact disjoint_left.mp (hdisj h) (hf i) (e ▸ hf j)
  have ha₁ : range a₁ = range a := eq_of_subset_of_ncard_le ha₁sub
    (by rw [haCard, hends (f := a₁) fun i => (haxes i).1.left_mem]) (finite_range a)
  have hb₁ : range b₁ = range b := eq_of_subset_of_ncard_le hb₁sub
    (by rw [hends (f := b₁) fun i => (haxes i).1.right_mem, ncard_range_of_injective hbinj, Nat.card_fin])
    (finite_range b)
  let C₁ (j : Fin (p + 3)) := C' j.succ
  obtain ⟨hcir, hdis, K, hK, hKs, hKm⟩ := hC'
  have hNest : N'.IsNest D' C₁ :=
    ⟨fun j => hcir j.succ, fun _ _ h => hdis (Fin.succ_injective _ |>.ne h),
      fun j => K j.succ, fun j => hK j.succ, fun j => hKs j.succ,
      fun j k h => hKm j.succ k.succ (Fin.succ_le_succ_iff.mpr h)⟩
  refine ⟨N', D', C₁, L₁, a₁, b₁, hJ, hNest, hO, hI, ha₁, hb₁, rfl, rfl, ?_, ?_,
    hdisj, fun i j => hmeet₀ (e i) j.succ, ?_⟩
  · intro j
    rw [disjoint_left]
    intro v hv hc
    have hvJ := (hcir j.succ).1.vertexSet_mono hv
    have hfoot : v ∈ N'.Ω₀.bar := hCap ▸ ⟨hvJ, hc⟩
    have hpic : graphDrawingVertexSet D'.Γ v ⊆ K 0 := by
      rw [graphDrawingVertexSet_eq_singleton D'.Γ hvJ, singleton_subset_iff]
      exact (hKs 0).1 (isClosedDisc_Δ₀_and_mem_of_mem_bar₀ D' hfoot).2
    have hbd : graphDrawingVertexSet D'.Γ v ⊆ subBd (K j.succ) :=
      (hK j.succ).2 ▸ graphDrawingVertexSet_subset_subgraphU_of_mem D'.Γ hv
    have hsub : graphDrawingVertexSet D'.Γ v ⊆ graphDrawingSubgraphU D'.Γ (C' 0) :=
      (hK 0).2 ▸ (subset_inter hpic hbd).trans (inter_subBd_subset_subBd (hKm 0 j.succ (Fin.zero_le _)))
    exact disjoint_left.mp (hdis (Fin.succ_ne_zero j)) hv
      (mem_vertexSet_of_graphDrawingVertexSet_subset_subgraphU D'.Γ (hcir 0).1 hvJ hsub)
  · intro i
    have hpath : IsFromToPathWithEnds N'.G (L₁ i) N'.Ω.bar N'.Ω₀.bar (a₁ i) (b₁ i) :=
      ⟨(haxes i).1, (hlegs i).2, (haxes i).2.2⟩
    refine ⟨hpath, ?_⟩
    rw [← hpath.2.2, ← hCap, ← inter_assoc,
      inter_eq_left.mpr hpath.1.le.vertexSet_mono]
  · intro k
    have hR : N'.IsRural := ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ,
      D'.U_subset, D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩
    have ho (i : Fin r) : a₁ i ∈ N'.Ω.bar := hO ▸ ha₁sub (mem_range_self i)
    have hi (i : Fin r) : b₁ i ∈ N'.Ω₀.bar := hI ▸ hb₁sub (mem_range_self i)
    have hd {i j : Fin 4} (h : i ≠ j) : Disjoint V(L₁ (k i)) V(L₁ (k j)) :=
      hdisj (k.injective.ne h)
    exact crosses_outer_iff_crosses_inner_of_disjoint_paths hR
      (haxes (k 0)).1 (ho _) (hi _)
      (haxes (k 1)).1 (ho _) (hi _)
      (haxes (k 2)).1 (ho _) (hi _)
      (haxes (k 3)).1 (ho _) (hi _)
      (hd (by decide : (0 : Fin 4) ≠ 1)) (hd (by decide : (0 : Fin 4) ≠ 2))
      (hd (by decide : (0 : Fin 4) ≠ 3)) (hd (by decide : (1 : Fin 4) ≠ 2))
      (hd (by decide : (1 : Fin 4) ≠ 3)) (hd (by decide : (2 : Fin 4) ≠ 3))

end Paper2.ExtLinkages
