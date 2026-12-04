module

public import Paper2.ExtKNTW18Nest.EarExpansion
import GraphMinor.GM09.Lawns
import GraphMinor.Surface.Circle

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

variable {V E : Type} {G : Graph V E}

private theorem closure_outside_cut (Γ : GraphDrawing G EuclideanPlane)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (hn : IsNormal Γ D) :
    closure (Γ.drawing.U \ D) ∩ D ⊆ frontier D ∩ Γ.drawing.V := by
  let F := {A ∈ Γ.drawing.E | (A \ D).Nonempty}
  have hside {A : Set EuclideanPlane} (hA : A ∈ F) : A ⊆ Dᶜ := by
    let e := Γ.iso.edgeEquiv.symm ⟨A, hA.1⟩
    have he : graphDrawingEdgeSet Γ e.val = A := by
      rw [graphDrawingEdgeSet_eq Γ e.property]
      exact congrArg Subtype.val (Γ.iso.edgeEquiv.apply_symm_apply ⟨A, hA.1⟩)
    have hmiss : Disjoint A (discBd D) := by
      rw [Set.disjoint_iff_inter_eq_empty]
      by_contra h
      have hmeet : (graphDrawingEdgeSet Γ e.val ∩ frontier D).Nonempty := by
        rw [he, frontier_eq_discBd_plane hD]
        exact Set.nonempty_iff_ne_empty.mpr h
      have hsub := hn e.val e.property hmeet
      obtain ⟨z, hz, hzD⟩ := hA.2
      exact hzD (frontier_subset_iff_isClosed.mpr hD.isCompact.isClosed (hsub (he.symm ▸ hz)))
    rcases subset_interior_or_compl hD hA.1.2.2.1.isConnected.isPreconnected hmiss with h | h
    · obtain ⟨z, hz, hzD⟩ := hA.2
      exact (hzD (interior_subset (h hz))).elim
    · exact h
  have hsub : Γ.drawing.U \ D ⊆ Γ.drawing.V ∪ ⋃ A ∈ F, closure A := by
    rintro z ⟨hz, hzD⟩
    by_cases h : z ∈ Γ.drawing.V
    · exact Or.inl h
    · obtain ⟨A, hA, hzA⟩ := exists_edge_of_mem' hz h
      exact Or.inr (mem_iUnion₂.mpr ⟨A, ⟨hA, z, hzA, hzD⟩, subset_closure hzA⟩)
  have hclosed : IsClosed (Γ.drawing.V ∪ ⋃ A ∈ F, closure A) :=
    Γ.drawing.finite_V.isClosed.union
      ((Γ.drawing.finite_edges.subset fun _ h => h.1).isClosed_biUnion fun _ _ => isClosed_closure)
  rintro z ⟨hz, hzD⟩
  have hzfr : z ∈ frontier D := by
    rw [hD.isCompact.isClosed.frontier_eq]
    have h : z ∈ closure Dᶜ := closure_mono (fun _ h => h.2) hz
    rw [closure_compl] at h
    exact ⟨hzD, h⟩
  refine ⟨hzfr, ?_⟩
  rcases closure_minimal hsub hclosed hz with h | h
  · exact h
  obtain ⟨A, hA, hzA⟩ := mem_iUnion₂.mp h
  by_contra hnV
  exact hside hA ((Γ.drawing.closure_diff_V hA.1).subset ⟨hzA, hnV⟩) hzD

private theorem circle_arc_line {f : Circle → EuclideanPlane}
    (hf : Continuous f) (hi : Function.Injective f) {a b : Circle} (hab : a ≠ b) :
    IsLineWithEnds (f '' circleOpenArc a b ∪ {f a, f b}) (f a) (f b) := by
  have hEq : f '' circleOpenArc a b ∪ {f a, f b} = range (f ∘ Circle.path a b) := by
    ext x
    constructor
    · rintro (⟨_, ⟨t, _, rfl⟩, rfl⟩ | (rfl | hx))
      · exact ⟨t, rfl⟩
      · exact ⟨0, by simp⟩
      · rw [mem_singleton_iff.mp hx]
        exact ⟨1, by simp⟩
    · rintro ⟨t, rfl⟩
      by_cases ha : t = 0
      · exact Or.inr (by simp [ha])
      by_cases hb : t = 1
      · exact Or.inr (by simp [hb])
      exact Or.inl ⟨_, ⟨t, ⟨unitInterval.pos_iff_ne_zero.mpr ha,
        unitInterval.lt_one_iff_ne_one.mpr hb⟩, rfl⟩, rfl⟩
  rw [hEq]
  have hemb := (hf.comp (Circle.path a b).continuous).isClosedEmbedding
    (hi.comp (Circle.path_injective_of_ne hab))
  exact ⟨hemb.isEmbedding.toHomeomorph, by simp, by simp⟩

/-- With two distinct drawn vertices where a ring meets the frontier,
its exterior arcs give a finite family of normal exterior bands. The
union retains the whole ring disc in the given drawing. -/
theorem exists_ear_expansion_at_circuit (Γ : GraphDrawing G EuclideanPlane)
    {D R outer : Set EuclideanPlane} (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (ho : IsClosedDisc outer) (hDo : D ⊆ outer) (hRo : R ⊆ outer)
    (hnD : IsNormal Γ D) (hnR : IsNormal Γ R) (hRU : discBd R ⊆ Γ.drawing.U)
    (hcontact : ∃ x y, x ≠ y ∧
      x ∈ discBd R ∩ (frontier D ∩ Γ.drawing.V) ∧
      y ∈ discBd R ∩ (frontier D ∩ Γ.drawing.V)) :
    ∃ (ι : Type) (I : Set ι) (c L A B : ι → Set EuclideanPlane) (x y : ι → EuclideanPlane),
      EarFamily D I c L A B x y ∧
      (∀ i ∈ I, c i ⊆ discBd R ∧ {x i, y i} ⊆ Γ.drawing.V) ∧
      IsClosedDisc (D ∪ ⋃ i ∈ I, L i) ∧ IsNormal Γ (D ∪ ⋃ i ∈ I, L i) ∧
      R ⊆ D ∪ ⋃ i ∈ I, L i ∧ D ∪ ⋃ i ∈ I, L i ⊆ outer := by
  classical
  obtain ⟨φ⟩ := hR.isOArc_discBd
  let f (z : Circle) := (φ z).val
  have hf : Continuous f := continuous_subtype_val.comp φ.continuous
  have hfi : Function.Injective f := fun _ _ h => φ.injective (Subtype.ext h)
  have hfr : range f = discBd R := by
    ext z
    exact ⟨fun ⟨w, hw⟩ => hw ▸ (φ w).2,
      fun hz => ⟨φ.symm ⟨z, hz⟩, congrArg Subtype.val (φ.apply_symm_apply ⟨z, hz⟩)⟩⟩
  let T := f ⁻¹' (frontier D ∩ Γ.drawing.V)
  have hTfin : T.Finite := (Γ.drawing.finite_V.subset inter_subset_right).preimage hfi.injOn
  obtain ⟨x₀, y₀, hxy, hx, hy⟩ := hcontact
  obtain ⟨a₀, ha₀⟩ := hfr.symm ▸ hx.1
  obtain ⟨b₀, hb₀⟩ := hfr.symm ▸ hy.1
  have haT : a₀ ∈ T := show f a₀ ∈ _ from ha₀.symm ▸ hx.2
  have hbT : b₀ ∈ T := show f b₀ ∈ _ from hb₀.symm ▸ hy.2
  have htwo (i : T) : (T \ {i.val}).Nonempty := by
    by_cases hi : a₀ = i.val
    · refine ⟨b₀, hbT, fun h => hxy ?_⟩
      exact ha₀.symm.trans ((congrArg f (hi.trans (mem_singleton_iff.mp h).symm)).trans hb₀)
    · exact ⟨a₀, haT, fun h => hi (mem_singleton_iff.mp h)⟩
  choose next hnext hmin using fun i : T => exists_min_on_finite hTfin.sdiff (htwo i) (Circle.angleDiff i.val)
  let seg (i : T) := f '' nextSegment T i.val
  have hseg (i : T) : nextSegment T i.val = circleOpenArc i.val (next i) :=
    nextSegment_eq_circleOpenArc_of_min (hnext i) (hmin i)
  have hout {i : T} {z : EuclideanPlane} (hz : z ∈ seg i) (hzD : z ∉ D) : seg i ⊆ Dᶜ := by
    intro w hw hwD
    have hconn : IsPreconnected (seg i) := by
      change IsPreconnected (f '' nextSegment T i.val)
      rw [hseg i]
      exact (isPathConnected_circleOpenArc _ _).isConnected.isPreconnected.image f hf.continuousOn
    have hcov : seg i ⊆ closure (Γ.drawing.U \ D) ∪ D := by
      rintro u ⟨v, _, rfl⟩
      by_cases h : f v ∈ D
      · exact Or.inr h
      · exact Or.inl (subset_closure ⟨hRU (hfr ▸ mem_range_self v), h⟩)
    obtain ⟨u, ⟨v, hv, rfl⟩, hu⟩ := (isPreconnected_closed_iff.mp hconn)
      (closure (Γ.drawing.U \ D)) D isClosed_closure hD.isCompact.isClosed hcov
      ⟨z, hz, (hcov hz).resolve_right hzD⟩ ⟨w, hw, hwD⟩
    exact nextSegment_subset_compl hv (closure_outside_cut Γ hD hnD hu)
  let ι := {i : T // seg i ⊆ Dᶜ}
  let x (i : ι) := f i.val.val
  let y (i : ι) := f (next i.val)
  let c (i : ι) := seg i.val ∪ {x i, y i}
  have hne (i : ι) : x i ≠ y i := hfi.ne (Ne.symm (hnext i.val).2)
  have hfeet (i : ι) : {x i, y i} ⊆ frontier D ∩ Γ.drawing.V := by
    rintro z (rfl | rfl)
    · exact i.val.property
    · exact (hnext i.val).1
  have hline (i : ι) : IsLineWithEnds (c i) (x i) (y i) := by
    change IsLineWithEnds (f '' nextSegment T i.val.val ∪ {x i, y i}) (x i) (y i)
    rw [hseg i.val]
    exact circle_arc_line hf hfi (Ne.symm (hnext i.val).2)
  have hex (i : ι) : ∃ L A B, EarData D (c i) L A B (x i) (y i) :=
    exists_earData hD (hline i) (hne i)
      (frontier_eq_discBd_plane hD ▸ (hfeet i (mem_insert _ _)).1)
      (frontier_eq_discBd_plane hD ▸ (hfeet i (mem_insert_of_mem _ rfl)).1)
      (fun _ h => h.1.resolve_left (fun hz => i.property hz h.2))
  choose L A B hE using hex
  have hc (i : ι) : c i ⊆ discBd R :=
    union_subset (fun _ h => hfr ▸ image_subset_range _ _ h)
      (pair_subset (hfr ▸ mem_range_self _) (hfr ▸ mem_range_self _))
  let _ : Finite T := hTfin.to_subtype
  obtain ⟨I, _, F, hI, hnI, hRI, hIo, _⟩ := exists_normal_ear_expansion Γ hD hR ho hDo hRo hnD hnR
    (I := (univ : Set ι)) (L := L) (A := A) (B := B) (x := x) (y := y)
    (Set.toFinite _) (fun i _ => hE i) (by
      intro i _ j _ hij
      rw [Set.disjoint_left]
      rintro u ⟨hi, hni⟩ ⟨hj, hnj⟩
      obtain ⟨v, hv, rfl⟩ := hi.resolve_right hni
      obtain ⟨w, hw, he⟩ := hj.resolve_right hnj
      obtain rfl := hfi he
      have hu := exists_unique_nextSegment_of_mem_compl hTfin ⟨a₀, haT⟩ (nextSegment_subset_compl hv)
      exact hij (Subtype.ext (Subtype.ext (hu.unique ⟨i.val.property, hv⟩ ⟨j.val.property, hw⟩))))
    (fun i _ => hc i) (fun i _ => (hfeet i).trans inter_subset_right) (by
      intro z hz
      by_cases hzD : z ∈ D
      · exact Or.inl hzD
      obtain ⟨v, rfl⟩ := hfr.symm ▸ hz
      have hvT : v ∉ T := fun h => hzD (frontier_subset_iff_isClosed.mpr hD.isCompact.isClosed h.1)
      obtain ⟨i, ⟨hiT, hiv⟩, _⟩ := exists_unique_nextSegment_of_mem_compl hTfin ⟨a₀, haT⟩ hvT
      let j : ι := ⟨⟨i, hiT⟩, hout ⟨v, hiv, rfl⟩ hzD⟩
      exact Or.inr (mem_iUnion₂.mpr ⟨j, mem_univ _, Or.inl ⟨v, hiv, rfl⟩⟩))
  exact ⟨ι, I, c, L, A, B, x, y, F, fun i _ => ⟨hc i, (hfeet i).trans inter_subset_right⟩,
    hI, hnI, hRI, hIo⟩

end Paper2.ExtKNTW18Nest
