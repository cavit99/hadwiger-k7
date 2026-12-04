module

public import Paper2.ExtTW2022.TightDrawn
public import Paper2.ExtTW2022.SeparatorNoose
import GraphMinor.GM14.Section8

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem TWLinkage.order_le_end_union {V : Type} [Finite V] {G : SimpleGraph V}
    {A B X : Set V} {m : ℕ} (L : TWLinkage G A B m) (hA : A ⊆ X) (hB : B ⊆ X)
    (hDis : Disjoint A B) : m + m ≤ X.ncard := by
  have hFirst : Function.Injective L.first := by
    intro i j h
    by_contra hij
    exact Set.disjoint_left.mp (L.disjoint hij) (L.path i).start_mem_support
      (h.symm ▸ (L.path j).start_mem_support)
  have hLast : Function.Injective L.last := by
    intro i j h
    by_contra hij
    exact Set.disjoint_left.mp (L.disjoint hij) (L.path i).end_mem_support
      (h.symm ▸ (L.path j).end_mem_support)
  have hA' : range L.first ⊆ A := range_subset_iff.mpr L.first_mem
  have hB' : range L.last ⊆ B := range_subset_iff.mpr L.last_mem
  have hCard := ncard_le_ncard (union_subset (hA'.trans hA) (hB'.trans hB))
  rwa [ncard_union_eq (hDis.mono hA' hB'), ncard_range_of_injective hFirst,
    ncard_range_of_injective hLast, Nat.card_fin] at hCard

private theorem exists_transaction_of_depth_failure {V : Type} {G : SimpleGraph V}
    {Ψ : CyclicPerm V} {d : ℕ} (h : ¬ twDepthAtMost G Ψ d) :
    ∃ A B : Set V, twSegment Ψ A ∧ twSegment Ψ B ∧ Disjoint A B ∧
      ∃ L : TWLinkage G A B (d + 1),
        ∀ i, twWalkVertices (L.path i) ∩ Ψ.bar ⊆ {L.first i, L.last i} := by
  classical
  by_contra hn
  apply h
  intro A B hA hB hDis m L hTouch
  by_contra! hm
  let e : Fin (d + 1) ↪ Fin m := ⟨Fin.castLE hm, Fin.castLE_injective _⟩
  exact hn ⟨A, B, hA, hB, hDis,
    { first := L.first ∘ e
      last := L.last ∘ e
      path := fun i => L.path (e i)
      isPath := fun i => L.isPath (e i)
      first_mem := fun i => L.first_mem (e i)
      last_mem := fun i => L.last_mem (e i)
      disjoint := fun _ _ hij => L.disjoint (e.injective.ne hij) }, fun i => hTouch (e i)⟩

/-- A minimum noose either gives drawn tightness or carries a transaction of
order `3 * θ + 1` in its induced graph. In the second case the noose retains
the minimum-separator linkage from the rim to the vortex. -/
theorem isTightDrawn_or_large_transaction {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {n θ : ℕ} (N : R.Nest n) (hn : 2 ≤ n) :
    R.IsTightDrawn θ ∨
    ∃ Δ : Set S, IsClosedDisc Δ ∧ R.vortex ⊆ Δ ∧ Δ ⊆ R.rendition.disk ∧
      discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes ∧
      Nonempty (TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex)
        (R.rendition.dec.boundary Δ).ncard) ∧
      ∃ Ψ : CyclicPerm (R.rendition.dec.discVertices Δ),
        Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ ∧
        GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ) ∧
        ∃ A B : Set (R.rendition.dec.discVertices Δ), twSegment Ψ A ∧ twSegment Ψ B ∧ Disjoint A B ∧
          ∃ L : TWLinkage (G.induce (R.rendition.dec.discVertices Δ)) A B (3 * θ + 1),
            ∀ i, twWalkVertices (L.path i) ∩ Ψ.bar ⊆ {L.first i, L.last i} := by
  classical
  obtain ⟨Δ, hΔ, hV, hSub, hBd, hSep, hL⟩ :=
    exists_minimum_separator_noose hS R hClean (vortex_strictly_inside_of_two_cycles hS N hn)
  by_cases hSize : (R.rendition.dec.boundary Δ).ncard ≤ θ
  · exact Or.inl (Or.inl ⟨_, hSize, fun {_ _} hx hy p _ => hSep hx hy p⟩)
  let Y : Set (R.rendition.dec.discVertices Δ) := Subtype.val ⁻¹' R.rendition.dec.boundary Δ
  obtain ⟨Ψ, hBar, hOrder⟩ := GM14.exists_natural_order_injOn hΔ.isOArc_discBd
    (Set.toFinite Y) (R.point.injective.comp Subtype.val_injective).injOn (fun x hx => hx)
  by_cases hDepth : twDepthAtMost (G.induce (R.rendition.dec.discVertices Δ)) Ψ (3 * θ)
  · exact Or.inl (Or.inr ⟨Δ, hΔ, hV, hSub, hBd, le_of_not_ge hSize, hL, Ψ, hBar, hOrder, hDepth⟩)
  · exact Or.inr ⟨Δ, hΔ, hV, hSub, hBd, hL, Ψ, hBar, hOrder,
      exists_transaction_of_depth_failure hDepth⟩

/-- The drawn noose already gives tightness whenever the rim-to-vortex
linkage number is at most `6 * θ + 1`. -/
theorem isTightDrawn_of_bounded_linkage {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {n θ : ℕ} (N : R.Nest n) (hn : 2 ≤ n)
    (hBound : ¬ Nonempty (TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) (6 * θ + 2))) :
    R.IsTightDrawn θ := by
  rcases isTightDrawn_or_large_transaction (θ := θ) hS R hClean N hn with h | h
  · exact h
  · obtain ⟨Δ, _, _, _, _, ⟨P⟩, Ψ, hBar, _, A, B, hA, hB, hDis, L, _⟩ := h
    have hSize := TWLinkage.order_le_end_union L hA.1 hB.1 hDis
    have hSub : R.rendition.dec.boundary Δ ⊆
        range (Subtype.val : R.rendition.dec.discVertices Δ → V) :=
      fun v hv => ⟨⟨v, discBd_subset Δ hv⟩, rfl⟩
    rw [hBar, ncard_preimage_of_injective_subset_range Subtype.val_injective hSub] at hSize
    let e : Fin (6 * θ + 2) ↪ Fin (R.rendition.dec.boundary Δ).ncard :=
      ⟨Fin.castLE (by omega), Fin.castLE_injective _⟩
    exact (hBound ⟨{
      first := P.first ∘ e
      last := P.last ∘ e
      path := fun i => P.path (e i)
      isPath := fun i => P.isPath (e i)
      first_mem := fun i => P.first_mem (e i)
      last_mem := fun i => P.last_mem (e i)
      disjoint := fun _ _ hij => P.disjoint (e.injective.ne hij) }⟩).elim

end Paper2.ExtTW2022
