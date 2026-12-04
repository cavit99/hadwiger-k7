module

public import Paper2.ExtTW2022.OrderOne
public import Paper2.ExtTW2022.Relabel
public import Paper2.ExtTW2022.TwoPaths

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- A separation with a cross-free retained society gives exactly the
vortex-free shore in Lemma 31, including its restricted cyclic order. -/
theorem vortexFreeSide_of_no_cross_on_retained_side
    {S V : Type} [TopologicalSpace S] [Finite V] {G : SimpleGraph V}
    {Ω : CyclicPerm V} {Δ : Set S} (hΔ : IsClosedDisc Δ)
    {A B : Set V} {k : ℕ} (hAB : A ∪ B = univ) (hSize : (A ∩ B).ncard ≤ k)
    (hSep : ∀ ⦃x y⦄, x ∈ A \ B → y ∈ B \ A → ¬ G.Adj x y)
    (hRim : Ω.bar ∩ B ⊆ A ∩ B)
    {Ω' : CyclicPerm V} {Ω₀ : CyclicPerm ↥(A \ B)}
    (hOrder : Ω.IsRestriction (A \ B) Ω') (hBar : Ω₀.bar = Subtype.val ⁻¹' Ω'.bar)
    (hFun : ∀ x ∈ Ω₀.bar, (Ω₀ x).val = Ω' x.val)
    (hNo : ¬ ∃ P Q, (simpleGraphSociety (G.induce (A \ B)) Ω₀).IsCross P Q) :
    TWVortexFreeSide S G Ω k := by
  obtain ⟨D, _, hSmall⟩ := exists_vortexFree_rendition_of_no_cross hΔ hNo
  exact ⟨A, B, hAB, hSize, hSep, hRim, Ω', Ω₀, D, hOrder, hBar, hFun, hSmall⟩

/-- At order one a cross-free rim gives the conclusion of Lemma 31 with
separator size zero, without using either the depth or the nest length. -/
theorem vortexFreeSide_orderOne_of_no_cross
    {S V : Type} [TopologicalSpace S] [Finite V] {G : SimpleGraph V}
    {Ω : CyclicPerm V} {Δ : Set S} (hΔ : IsClosedDisc Δ)
    (hNo : ¬ ∃ P Q, (simpleGraphSociety G Ω).IsCross P Q) {θ : ℕ} :
    TWVortexFreeSide S G Ω (12 * θ * (1 - 1)) := by
  obtain ⟨D, _, hSmall⟩ := exists_vortexFree_rendition_of_no_cross hΔ hNo
  simpa only [Nat.sub_self, Nat.mul_zero] using vortexFreeSide_zero_of_vortexFree_rendition D hSmall

end Paper2.ExtTW2022
