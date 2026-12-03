module

public import Paper2.ExtTW2022.BoundaryOrderTransfer
public import Paper2.ExtTW2022.BoundarySplice
import Mathlib.Data.Fin.VecNotation

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- Splicing an inner linkage to a clean rim preserves every crossing
between its paths, as well as the entire part in the inner graph. -/
theorem exists_rim_linkage_preserving_crosses {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk) (hVor : R.vortex ⊆ Δ)
    (hBd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    (L : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex)
      (R.rendition.dec.boundary Δ).ncard)
    {U : Set V} (hU : U ⊆ R.rendition.dec.discVertices Δ) {Ψ : CyclicPerm U}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {A B : Set U} {m : ℕ} (Q : TWLinkage (G.induce U) A B m) (hAB : Disjoint A B)
    (hA : A ⊆ Ψ.bar) (hB : B ⊆ Ψ.bar) :
    ∃ P : TWLinkage G Ω.bar Ω.bar m,
      (∀ i, ((Q.path i).map (⟨Subtype.val, fun h => h⟩ : G.induce U →g G)).IsSubwalk (P.path i) ∧
        twWalkVertices (P.path i) ∩ U = Subtype.val '' twWalkVertices (Q.path i)) ∧
      ∀ ⦃i j⦄, i ≠ j →
        (Ω.Crosses (P.first i) (P.last i) (P.first j) (P.last j) ↔
          Ψ.Crosses (Q.first i) (Q.last i) (Q.first j) (Q.last j)) := by
  classical
  obtain ⟨P, hRange, hOutside⟩ := exists_linkage_to_tight_boundary hS R hΔ hSub hVor hBd L
  have hTouch (i) (v) (hv : v ∈ twWalkVertices (P.path i)) (hu : v ∈ U) : v = P.last i :=
    not_not.mp fun h => hOutside i v hv h (hU hu)
  have hTo {D : Set U} (h : D ⊆ Ψ.bar) : Subtype.val '' D ⊆ R.rendition.dec.boundary Δ := by
    rintro x ⟨u, hu, rfl⟩
    change u ∈ Subtype.val ⁻¹' R.rendition.dec.boundary Δ
    rw [← hBar]
    exact h hu
  obtain ⟨K, f, g, hK⟩ := exists_spliced_boundary_linkage_with_ends P hRange hTouch Q hAB
    (hTo hA) (hTo hB)
  refine ⟨K, fun i => (hK i).2.2.2.2, fun i j hij => ?_⟩
  let J : Fin 4 → Fin (R.rendition.dec.boundary Δ).ncard := ![f i, f j, g i, g j]
  let E : Fin 4 → U := ![Q.first i, Q.first j, Q.last i, Q.last j]
  have hF : Q.first i ≠ Q.first j := fun h => Set.disjoint_left.mp (Q.disjoint hij)
    (Q.path i).start_mem_support (h.symm ▸ (Q.path j).start_mem_support)
  have hL : Q.last i ≠ Q.last j := fun h => Set.disjoint_left.mp (Q.disjoint hij)
    (Q.path i).end_mem_support (h.symm ▸ (Q.path j).end_mem_support)
  have hFL (x y : Fin m) : Q.first x ≠ Q.last y := fun h =>
    Set.disjoint_left.mp hAB (Q.first_mem x) (h.symm ▸ Q.last_mem y)
  have hE : Function.Injective E := by
    intro x y h
    fin_cases x <;> fin_cases y <;> simp [E] at h ⊢ <;> first
      | exact (hF h).elim
      | exact (hF h.symm).elim
      | exact (hL h).elim
      | exact (hL h.symm).elim
      | exact (hFL _ _ h).elim
      | exact (hFL _ _ h.symm).elim
  have hEnds (j' : Fin 4) : (E j').val = P.last (J j') := by
    fin_cases j' <;> simp [E, J, (hK i).1, (hK i).2.1, (hK j).1, (hK j).2.1]
  have hJ : Function.Injective J := by
    intro x y he
    apply hE
    exact Subtype.ext ((hEnds x).trans (he ▸ (hEnds y).symm))
  have hIn (j' : Fin 4) : E j' ∈ Ψ.bar := by
    fin_cases j'
    · exact hA (Q.first_mem i)
    · exact hA (Q.first_mem j)
    · exact hB (Q.last_mem i)
    · exact hB (Q.last_mem j)
  have hCross := tight_boundary_linkage_preserves_crosses hS R hClean hΔ hSub hVor hBd P
    hOutside hOrder ⟨J,hJ⟩ E hEnds hIn
  rw [(hK i).2.2.1, (hK j).2.2.1, (hK i).2.2.2.1, (hK j).2.2.2.1]
  exact hCross

end Paper2.ExtTW2022
