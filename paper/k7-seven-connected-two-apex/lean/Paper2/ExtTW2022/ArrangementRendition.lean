module

public import Paper2.Surfaces.TWCellAssembly
import GraphMinor.GM09.Basic
import Paper2.Surfaces.TWVortexDrawing
import GraphMinor.Surface.DiscMerge

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- An arranged collection of edge-disjoint pieces with at most three
contacts per piece yields a vortex-free rendition with the prescribed rim. -/
theorem exists_vortexFree_rendition_of_arranged_pieces
    {S V I : Type} [TopologicalSpace S] [Finite V] {G : SimpleGraph V}
    {Ω : CyclicPerm V} (hS : IsClosedSurface S) {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (F : I → G.Subgraph) (B : I → Set V) (E : I → Set S) (p : V → S)
    (hDisc : ∀ i, IsClosedDisc (E i)) (hSub : ∀ i, E i ⊆ Δ)
    (hCover : ∀ v, ∃ i, v ∈ (F i).verts)
    (hOwner : ∀ e : G.edgeSet, ∃! i, e.val ∈ (F i).edgeSet)
    (hBarSub : ∀ i, B i ⊆ (F i).verts) (hSmall : ∀ i, (B i).ncard ≤ 3)
    (hShared : ∀ ⦃i j⦄, i ≠ j → (F i).verts ∩ (F j).verts ⊆ B i ∩ B j)
    (hInter : ∀ ⦃i j⦄, i ≠ j → E i ∩ E j ⊆ p '' (B i ∩ B j))
    (hRimInter : ∀ i, E i ∩ discBd Δ ⊆ p '' B i)
    (hInjective : InjOn p (⋃ i, B i)) (hPos : ∀ i, MapsTo p (B i) (discBd (E i)))
    (hRim : Ω.bar = {v | v ∈ ⋃ i, B i ∧ p v ∈ discBd Δ})
    (hOrder : GM14.IsNaturalOrderFrom p Ω (discBd Δ)) :
    ∃ D : TWDiscRendition S G Ω, D.disk = Δ ∧
      ∀ Γ ∈ D.dec.cells, ¬ D.dec.IsVortex Γ := by
  classical
  let : T2Space S := hS.2.1
  have hLocal (i : I) : ∃ P : TWCrossingDrawing S (F i).coe,
      P.support ⊆ E i ∧ (∀ x : (F i).verts, x.val ∈ B i → P.point x = p x.val) ∧
      (∀ x : (F i).verts, P.point x ∈ discBd (E i) ↔ x.val ∈ B i) ∧
      ∀ e, P.line e \ range P.point ⊆ discInt (E i) := by
    let f : (F i).verts → S := p ∘ Subtype.val
    exact TWCrossingDrawing.exists_in_disc hS (hDisc i) (B := Subtype.val ⁻¹' B i) f
      (fun x hx y hy he => Subtype.ext (hInjective (mem_iUnion_of_mem i hx)
        (mem_iUnion_of_mem i hy) he)) (fun _ hx => hPos i hx)
  choose P hSupport hP hBd hOpen using hLocal
  choose idx hIdx using hCover
  let q (v : V) : S := (P (idx v)).point ⟨v, hIdx v⟩
  have hPoint (i : I) (x : (F i).verts) : (P i).point x = q x.val := by
    obtain ⟨x, hx⟩ := x
    by_cases he : i = idx x
    · subst i
      rfl
    · have hxB := hShared he ⟨hx, hIdx x⟩
      exact (hP i ⟨x, hx⟩ hxB.1).trans (hP (idx x) ⟨x, hIdx x⟩ hxB.2).symm
  have hPointB (i : I) (v : V) (hv : v ∈ B i) : q v = p v :=
    (hPoint i ⟨v, hBarSub i hv⟩).symm.trans (hP i ⟨v, hBarSub i hv⟩ hv)
  have hQin (i : I) (v : V) (hv : v ∈ (F i).verts) : q v ∈ E i := by
    rw [← hPoint i ⟨v, hv⟩]
    exact hSupport i (Or.inl (mem_range_self _))
  have hMemOfEq (i : I) {v x : V} (hx : x ∈ (F i).verts) (hv : v ∈ B i)
      (he : q x = p v) : x = v :=
    congrArg Subtype.val ((P i).point.injective
      ((hPoint i ⟨x, hx⟩).trans (he.trans (hP i ⟨v, hBarSub i hv⟩ hv).symm)))
  have hQinj : Function.Injective q := by
    intro x y he
    by_cases hij : idx x = idx y
    · have hx := hIdx x
      have hy : y ∈ (F (idx x)).verts := hij.symm ▸ hIdx y
      exact congrArg Subtype.val ((P (idx x)).point.injective
        ((hPoint (idx x) ⟨x, hx⟩).trans (he.trans (hPoint (idx x) ⟨y, hy⟩).symm)))
    · obtain ⟨v, hv, hvx⟩ := hInter hij ⟨hQin _ x (hIdx x), he.symm ▸ hQin _ y (hIdx y)⟩
      exact (hMemOfEq _ (hIdx x) hv.1 hvx.symm).trans
        (hMemOfEq _ (hIdx y) hv.2 (he.symm.trans hvx.symm)).symm
  let point : V ↪ S := ⟨q, hQinj⟩
  have hVerts (i : I) : point ⁻¹' E i = (F i).verts := by
    ext v
    constructor
    · intro hv
      by_cases hi : idx v = i
      · exact hi ▸ hIdx v
      · obtain ⟨w, hw, he⟩ := hInter hi ⟨hQin _ v (hIdx v), hv⟩
        exact (hMemOfEq _ (hIdx v) hw.1 he.symm).symm ▸ hBarSub i hw.2
    · exact hQin i v
  have hContacts : Pairwise fun i j => E i ∩ E j ⊆ discBd (E i) ∩ range point := by
    intro i j hij x hx
    obtain ⟨v, hv, rfl⟩ := hInter hij hx
    exact ⟨hPos i hv.1, v, hPointB i v hv.1⟩
  have hLine (i : I) (e : (F i).coe.edgeSet) : (P i).line e ⊆ E i :=
    fun _ hx => hSupport i (Or.inr (mem_iUnion.mpr ⟨e, hx⟩))
  obtain ⟨D, hCells, hPointD, _, _⟩ :=
    TWDecomposition.exists_of_cell_drawings F E hDisc point hContacts hVerts hOwner P
      hPoint hLine hOpen
  have hOnB : Set.EqOn D.drawing.point p (⋃ i, B i) := by
    intro v hv
    obtain ⟨i, hi⟩ := mem_iUnion.mp hv
    rw [hPointD]
    exact hPointB i v hi
  have hRimEq : Ω.bar = D.boundary Δ := by
    rw [hRim]
    ext x
    constructor
    · intro hx
      change D.drawing.point x ∈ discBd Δ
      rw [hOnB hx.1]
      exact hx.2
    · intro hx
      change D.drawing.point x ∈ discBd Δ at hx
      rw [hPointD] at hx
      have hq : q x ∈ discBd Δ := hx
      obtain ⟨v, hv, he⟩ := hRimInter (idx x) ⟨hQin _ x (hIdx x), hq⟩
      have heq := hMemOfEq _ (hIdx x) hv he.symm
      subst v
      exact ⟨mem_iUnion_of_mem (idx x) hv, he.symm ▸ hq⟩
  obtain ⟨hCircle, φ, hMem, hClock⟩ := hOrder
  have hAgree (v : V) (hv : v ∈ Ω.bar) : D.drawing.point v = p v :=
    hOnB ((hRim ▸ hv).1)
  have hOrderD : GM14.IsNaturalOrderFrom D.drawing.point Ω (discBd Δ) := by
    refine ⟨hCircle, φ, fun v hv => hAgree v hv ▸ hMem v hv, ?_⟩
    intro a b c hc
    obtain ⟨u, v, w, huv, hvw, hwu, h₁, h₂, h₃⟩ := hClock a b c hc
    obtain ⟨_, _, _, ha, hb, hc', _⟩ := Ω.isClockwise3_iff.mp hc
    exact ⟨u, v, w, huv, hvw, hwu, h₁.trans (hAgree a ha).symm,
      h₂.trans (hAgree b hb).symm, h₃.trans (hAgree c hc').symm⟩
  have hCellSub (Γ : Set S) (hΓ : Γ ∈ D.cells) : Γ ⊆ Δ := by
    rw [hCells] at hΓ
    obtain ⟨i, rfl⟩ := hΓ
    exact hSub i
  have hInner (Γ : Set S) (hΓ : Γ ∈ D.cells) : discInt Γ ⊆ discInt Δ :=
    discInt_mono (fun a => (hS.2.2 a).isManifoldPoint) (D.closedDisc Γ hΓ) (hCellSub Γ hΓ)
  refine ⟨{ dec := D, disk := Δ, isDisc := hΔ, drawing_le := ?_, cells_le := hCellSub,
            rim := hRimEq, order := hOrderD, rim_nodes := ?_, rim_drawing := ?_ }, rfl, ?_⟩
  · rintro x (⟨v, rfl⟩ | he)
    · rw [hPointD]
      exact hSub _ (hQin _ v (hIdx v))
    · obtain ⟨e, he⟩ := mem_iUnion.mp he
      by_cases hv : x ∈ range D.drawing.point
      · obtain ⟨v, rfl⟩ := hv
        rw [hPointD]
        exact hSub _ (hQin _ v (hIdx v))
      · obtain ⟨Γ, hΓ, hEdge⟩ := D.edges_in_cells e
        exact (hInner Γ hΓ (hEdge ⟨he, hv⟩)).1
  · intro x hx Γ hΓ hxInt
    have hxBd : x ∈ D.boundary Δ := hRimEq ▸ hx
    exact (hInner Γ hΓ hxInt).2 hxBd
  · rintro x ⟨hx, hxSupport⟩
    have hv : x ∈ range D.drawing.point := by
      rcases hxSupport with hv | he
      · exact hv
      · obtain ⟨e, he⟩ := mem_iUnion.mp he
        by_contra hn
        obtain ⟨Γ, hΓ, hEdge⟩ := D.edges_in_cells e
        exact (hInner Γ hΓ (hEdge ⟨he, hn⟩)).2 hx
    obtain ⟨v, rfl⟩ := hv
    have hmem : v ∈ D.boundary Δ := hx
    exact ⟨v, hRimEq.symm ▸ hmem, rfl⟩
  · intro Γ hΓ
    rw [hCells] at hΓ
    obtain ⟨i, rfl⟩ := hΓ
    have heq : D.boundary (E i) = B i := by
      ext v
      constructor
      · intro hv
        change D.drawing.point v ∈ discBd (E i) at hv
        rw [hPointD] at hv
        have hv' : v ∈ (F i).verts :=
          hVerts i ▸ (show v ∈ point ⁻¹' E i from discBd_subset (E i) hv)
        apply (hBd i ⟨v, hv'⟩).mp
        rwa [hPoint i ⟨v, hv'⟩]
      · intro hv
        change D.drawing.point v ∈ discBd (E i)
        rw [hPointD]
        change q v ∈ discBd (E i)
        rw [hPointB i v hv]
        exact hPos i hv
    unfold TWDecomposition.IsVortex
    rw [heq]
    exact Nat.not_le.mpr (Nat.lt_succ_of_le (hSmall i))

end Paper2.ExtTW2022
