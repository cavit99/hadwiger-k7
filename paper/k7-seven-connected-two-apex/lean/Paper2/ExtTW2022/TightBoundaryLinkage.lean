module

public import Paper2.ExtTW2022.NooseSeparator
public import Paper2.Surfaces.TWDepth

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- A rim-to-vortex linkage of the same order as the noose boundary
can be stopped at every boundary vertex, with each stopped path
outside the disc except for its endpoint. -/
theorem exists_linkage_to_tight_boundary {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) {Δ : Set S}
    (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hVor : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    (L : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex)
      (R.rendition.dec.boundary Δ).ncard) :
    ∃ P : TWLinkage G Ω.bar (R.rendition.dec.boundary Δ)
      (R.rendition.dec.boundary Δ).ncard,
      range P.last = R.rendition.dec.boundary Δ ∧
      ∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ Δ := by
  classical
  let X := R.rendition.dec.boundary Δ
  let fs := (Set.toFinite X).toFinset
  have hStop (i : Fin X.ncard) : ∃ x ∈ X, ∃ hx : x ∈ (L.path i).support,
      ∀ v ∈ X, v ∈ ((L.path i).takeUntil x hx).support → v = x := by
    obtain ⟨x, hx, hxX⟩ := noose_meets_rim_vortex_walk hS R hΔ hSub hVor hBd
      (L.first_mem i) (L.last_mem i) (L.path i)
    have hHit : {v ∈ fs | v ∈ (L.path i).support}.Nonempty :=
      ⟨x, Finset.mem_filter.mpr ⟨(Set.Finite.mem_toFinset _).mpr hxX, hx⟩⟩
    obtain ⟨y, hy, hyl, hyFirst⟩ := (L.path i).exists_mem_support_forall_mem_support_imp_eq fs hHit
    exact ⟨y, (Set.Finite.mem_toFinset _).mp hy, hyl,
      fun v hv => hyFirst v ((Set.Finite.mem_toFinset _).mpr hv)⟩
  choose f hf hfSup hfFirst using hStop
  have hInj : Function.Injective f := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (L.disjoint hn) (hfSup i) (he.symm ▸ hfSup j)
  have hRange : range f = X := by
    apply eq_of_subset_of_ncard_le (range_subset_iff.mpr hf)
    rw [ncard_range_of_injective hInj, Nat.card_fin]
  let P : TWLinkage G Ω.bar X X.ncard :=
    { first := L.first
      last := f
      path := fun i => (L.path i).takeUntil (f i) (hfSup i)
      isPath := fun i => (L.isPath i).takeUntil (hfSup i)
      first_mem := L.first_mem
      last_mem := hf
      disjoint := fun i j hij => (L.disjoint hij).mono
        ((L.path i).support_takeUntil_subset_support (hfSup i))
        ((L.path j).support_takeUntil_subset_support (hfSup j)) }
  refine ⟨P, hRange, fun i v hv hNe hvΔ => ?_⟩
  let p := (P.path i).takeUntil v hv
  have hAvoid (w : V) (hw : w ∈ p.support) : R.point w ∉ discBd Δ := by
    intro hwX
    have hwP := (P.path i).support_takeUntil_subset_support hv hw
    have he : w = f i := hfFirst i w hwX hwP
    subst w
    exact Walk.endpoint_notMem_support_takeUntil (P.isPath i) hv (Ne.symm hNe) hw
  have hRimΔ := walk_start_mem_disc_of_avoids_boundary hS R.rendition.dec.drawing
    hΔ (hBd.trans (image_subset_range _ _)) p hvΔ hAvoid
  have hRimBd : P.first i ∈ R.rendition.dec.boundary R.rendition.disk :=
    R.rendition.rim ▸ P.first_mem i
  exact (discInt_mono (fun x => (hS.2.2 x).isManifoldPoint) hΔ hSub
    ⟨hRimΔ, hAvoid _ p.start_mem_support⟩).2 hRimBd

/-- In the inner society, a boundary interval can be cut off from its
complement by at most the transaction depth many vertices. The same
separator remains valid after deleting any additional vertices. -/
theorem exists_interval_separator_of_twDepthAtMost {V : Type} [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {d : ℕ} (hDepth : twDepthAtMost G Ω d)
    {A : Set V} (hA : twSegment Ω A) :
    ∃ Z : Set V, Z.ncard ≤ d ∧ ∀ ⦃x y⦄, x ∈ A → y ∈ Ω.bar \ A →
      ∀ p : G.Walk x y, (twWalkVertices p ∩ Z).Nonempty := by
  obtain ⟨Z, hZ, ⟨L⟩⟩ := exists_minimum_separator_linkage G A (Ω.bar \ A)
  have hBound : Z.ncard ≤ d := by
    by_contra! h
    let f : Fin (d + 1) → Fin Z.ncard := Fin.castLE (by omega)
    have hInj : Function.Injective f := Fin.castLE_injective _
    exact complementary_intervals_of_twDepthAtMost hDepth A hA
      ⟨fun i => ⟨L.first (f i), L.last (f i), L.path (f i), L.isPath (f i),
        L.first_mem (f i), L.last_mem (f i)⟩, fun _ _ h => L.disjoint (hInj.ne h)⟩
  refine ⟨Z, hBound, fun x y hx hy p => ?_⟩
  classical
  obtain ⟨z, hz, hzZ⟩ := hZ hx hy p.bypass p.bypass_isPath
  exact ⟨z, p.support_bypass_subset_support hz, hzZ⟩

end Paper2.ExtTW2022
