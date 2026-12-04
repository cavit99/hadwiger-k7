module

public import Paper2.Surfaces.TWRendition
import GraphMinor.GM07.CuffArcWalk
import GraphMinor.GM14.Section8Core
import GraphMinor.Surface.PlaneDisc

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- Embed a closed disc into a sphere through its disc chart. -/
theorem exists_sphere_embedding_on_disc {S : Type} [TopologicalSpace S]
    {E : Set S} (hE : IsClosedDisc E) :
    ∃ (T : Type) (_ : TopologicalSpace T) (_ : T2Space T) (f : S → T),
      IsClosedSurface T ∧ IsSphere T ∧ ContinuousOn f E ∧ InjOn f E := by
  classical
  obtain ⟨T, tT, ι, hT2, hT, hSphere, hιc, hιi⟩ := GM07.exists_sphere_chart
  let : TopologicalSpace T := tT
  let : T2Space T := hT2
  let chart := hE.some.symm
  let q (x : E) : T := ι (complexPlane.symm (chart x).val)
  let f (x : S) : T := if hx : x ∈ E then q ⟨x, hx⟩ else ι 0
  have hq (x : E) : f x = q x := dite_eq_left x.property
  refine ⟨T, tT, hT2, f, hT, hSphere, ?_, ?_⟩
  · apply continuousOn_iff_continuous_domRestrict.mpr
    have hqC : Continuous q := hιc.comp (complexPlane.symm.continuous.comp
      (continuous_subtype_val.comp chart.continuous))
    exact hqC.congr (fun x => (hq x).symm)
  · intro x hx y hy he
    have he' : q ⟨x, hx⟩ = q ⟨y, hy⟩ := (hq ⟨x, hx⟩).symm.trans (he.trans (hq ⟨y, hy⟩))
    exact congrArg Subtype.val (chart.injective (Subtype.ext (complexPlane.symm.injective (hιi he'))))

/-- Transport a rendition through a homeomorphism of its outer disc.
The two ambient spaces may have arbitrary topology. -/
theorem exists_transport_disc_rendition {S T V : Type} [TopologicalSpace S] [TopologicalSpace T]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (D : TWDiscRendition S G Ω)
    {E : Set T} (e : D.disk ≃ₜ E) :
    ∃ D' : TWDiscRendition T G Ω, D'.disk = E ∧
      ((∀ Γ ∈ D.dec.cells, ¬ D.dec.IsVortex Γ) → ∀ Γ ∈ D'.dec.cells, ¬ D'.dec.IsVortex Γ) := by
  let : Nonempty S := ⟨(D.isDisc.some ⟨0, by simp [ClosedUnitDisc]⟩).val⟩
  let : Nonempty T := ⟨(e (D.isDisc.some ⟨0, by simp [ClosedUnitDisc]⟩)).val⟩
  obtain ⟨f, g, _, hf, hg, he, hl⟩ := GM14.exists_extensions e
  have hInj := hl.injOn
  have hPt (x : V) : D.dec.drawing.point x ∈ D.disk :=
    D.drawing_le (Or.inl (mem_range_self _))
  have hLine (a : G.edgeSet) : D.dec.drawing.line a ⊆ D.disk :=
    fun _ hx => D.drawing_le (Or.inr (mem_iUnion.mpr ⟨a, hx⟩))
  have hP : range D.dec.drawing.point ⊆ D.disk := range_subset_iff.mpr hPt
  have hInv {A : Set S} (hA : A ⊆ D.disk) : ContinuousOn g (f '' A) :=
    hg.mono (he ▸ image_mono hA)
  have hImage {A : Set S} (hA : A ⊆ D.disk) (hAd : IsClosedDisc A) :
      IsClosedDisc (f '' A) ∧ discBd (f '' A) = f '' discBd A :=
    hAd.image (hf.mono hA) (hInv hA) (hl.mono hA)
  have hDiff {A B : Set S} (hA : A ⊆ D.disk) (hB : B ⊆ D.disk) :
      f '' A \ f '' B = f '' (A \ B) := by
    ext q
    constructor
    · rintro ⟨⟨x, hx, rfl⟩, hn⟩
      exact ⟨x, ⟨hx, fun hb => hn (mem_image_of_mem f hb)⟩, rfl⟩
    · rintro ⟨x, ⟨hx, hxb⟩, rfl⟩
      refine ⟨mem_image_of_mem f hx, ?_⟩
      rintro ⟨y, hy, hyx⟩
      exact hxb (hInj (hB hy) (hA hx) hyx ▸ hy)
  have hInt {A : Set S} (hA : A ⊆ D.disk) (hAd : IsClosedDisc A) :
      discInt (f '' A) = f '' discInt A := by
    rw [discInt, (hImage hA hAd).2, hDiff hA ((discBd_subset A).trans hA)]
    rfl
  let point : V ↪ T := ⟨f ∘ D.dec.drawing.point,
    fun x y h => D.dec.drawing.point.injective (hInj (hPt x) (hPt y) h)⟩
  have hRange : range point = f '' range D.dec.drawing.point := by
    change range (f ∘ D.dec.drawing.point) = _
    exact range_comp f D.dec.drawing.point
  let Q : TWCrossingDrawing T G := {
    point := point
    line := fun a => f '' D.dec.drawing.line a
    ends := by
      intro a x y h
      exact GM14.isLineWithEnds_image (D.dec.drawing.ends a h)
        (hf.mono (hLine a)) (hInv (hLine a)) (hl.mono (hLine a))
    line_vertices := fun a x =>
      (hInj.mem_image_iff (hLine a) (hPt x)).trans (D.dec.drawing.line_vertices a x)
    finite_crossings := by
      intro a b hne
      rw [hRange, hDiff (hLine a) hP, hDiff (hLine b) hP,
        ← hInj.image_inter (sdiff_subset.trans (hLine a)) (sdiff_subset.trans (hLine b))]
      exact (D.dec.drawing.finite_crossings hne).image f }
  have hSupport : Q.support = f '' D.dec.drawing.support := by
    change range point ∪ (⋃ a, f '' D.dec.drawing.line a) =
      f '' (range D.dec.drawing.point ∪ ⋃ a, D.dec.drawing.line a)
    rw [hRange, image_union, image_iUnion]
  let F : TWDecomposition T G := {
    drawing := Q
    cells := (fun A => f '' A) '' D.dec.cells
    closedDisc := by
      rintro _ ⟨A, hA, rfl⟩
      exact (hImage (D.cells_le A hA) (D.dec.closedDisc A hA)).1
    disjoint_interiors := by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hn
      rw [hInt (D.cells_le A hA) (D.dec.closedDisc A hA),
        hInt (D.cells_le B hB) (D.dec.closedDisc B hB), Set.disjoint_iff_inter_eq_empty,
        ← hInj.image_inter ((discInt_subset A).trans (D.cells_le A hA))
          ((discInt_subset B).trans (D.cells_le B hB)),
        (D.dec.disjoint_interiors hA hB (fun h => hn (congrArg (fun C => f '' C) h))).inter_eq,
        image_empty]
    boundary_vertices := by
      rintro _ ⟨A, hA, rfl⟩
      change discBd (f '' A) ∩ Q.support ⊆ range point
      rw [(hImage (D.cells_le A hA) (D.dec.closedDisc A hA)).2, hSupport, hRange,
        ← hInj.image_inter ((discBd_subset A).trans (D.cells_le A hA)) D.drawing_le]
      exact image_mono (D.dec.boundary_vertices A hA)
    meet_vertices := by
      rintro _ ⟨A, hA, rfl⟩ _ ⟨B, hB, rfl⟩ hn
      change (f '' A) ∩ (f '' B) ⊆ range point
      rw [hRange, ← hInj.image_inter (D.cells_le A hA) (D.cells_le B hB)]
      exact image_mono (D.dec.meet_vertices hA hB (fun h => hn (congrArg (fun C => f '' C) h)))
    edges_in_cells := fun a => by
      obtain ⟨A, hA, ha⟩ := D.dec.edges_in_cells a
      refine ⟨f '' A, mem_image_of_mem _ hA, ?_⟩
      change (f '' D.dec.drawing.line a) \ range point ⊆ discInt (f '' A)
      rw [hRange, hDiff (hLine a) hP, hInt (D.cells_le A hA) (D.dec.closedDisc A hA)]
      exact image_mono ha }
  have hBoundary {A : Set S} (hA : A ⊆ D.disk) (hAd : IsClosedDisc A) :
      F.boundary (f '' A) = D.dec.boundary A := by
    ext x
    change f (D.dec.drawing.point x) ∈ discBd (f '' A) ↔ D.dec.drawing.point x ∈ discBd A
    rw [(hImage hA hAd).2]
    exact hInj.mem_image_iff ((discBd_subset A).trans hA) (hPt x)
  have hRimEq : Ω.bar = F.boundary (f '' D.disk) :=
    D.rim.trans (hBoundary subset_rfl D.isDisc).symm
  have hOrder : GM14.IsNaturalOrderFrom point Ω (discBd (f '' D.disk)) := by
    rw [(hImage subset_rfl D.isDisc).2]
    obtain ⟨_, φ, hMem, hClock⟩ := D.order
    have hSub := discBd_subset D.disk
    obtain ⟨ψ, hψ⟩ := exists_homeomorph_image (hf.mono hSub) (hInv hSub) (hl.mono hSub)
    refine ⟨⟨φ.trans ψ⟩, φ.trans ψ, fun x hx => mem_image_of_mem f (hMem x hx), ?_⟩
    intro a b c hc
    obtain ⟨u, v, w, huv, hvw, hwu, h₁, h₂, h₃⟩ := hClock a b c hc
    refine ⟨u, v, w, huv, hvw, hwu, ?_, ?_, ?_⟩
    · rw [Homeomorph.trans_apply, hψ, h₁]; rfl
    · rw [Homeomorph.trans_apply, hψ, h₂]; rfl
    · rw [Homeomorph.trans_apply, hψ, h₃]; rfl
  refine ⟨{ dec := F, disk := f '' D.disk, isDisc := (hImage subset_rfl D.isDisc).1
            drawing_le := hSupport.symm ▸ image_mono D.drawing_le
            cells_le := ?_
            rim := hRimEq, order := hOrder
            rim_nodes := ?_
            rim_drawing := ?_ }, he, ?_⟩
  · rintro _ ⟨A, hA, rfl⟩
    exact image_mono (D.cells_le A hA)
  · intro x hx _ hCell
    obtain ⟨A, hA, rfl⟩ := hCell
    change f (D.dec.drawing.point x) ∉ discInt (f '' A)
    rw [hInt (D.cells_le A hA) (D.dec.closedDisc A hA), hInj.mem_image_iff
      ((discInt_subset A).trans (D.cells_le A hA)) (hPt x)]
    exact D.rim_nodes hx A hA
  · change discBd (f '' D.disk) ∩ Q.support ⊆ point '' Ω.bar
    rw [(hImage subset_rfl D.isDisc).2, hSupport,
      ← hInj.image_inter (discBd_subset D.disk) D.drawing_le]
    change f '' (discBd D.disk ∩ D.dec.drawing.support) ⊆
      (f ∘ D.dec.drawing.point) '' Ω.bar
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨v, hv, heq⟩ := D.rim_drawing hp
    exact ⟨v, hv, congrArg f heq⟩
  · intro hSmall _ hCell
    obtain ⟨A, hA, rfl⟩ := hCell
    change ¬ F.IsVortex (f '' A)
    unfold TWDecomposition.IsVortex
    rw [hBoundary (D.cells_le A hA) (D.dec.closedDisc A hA)]
    exact hSmall A hA

end Paper2.ExtTW2022
