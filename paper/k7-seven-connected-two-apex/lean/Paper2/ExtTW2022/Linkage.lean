module

public import Paper2.Surfaces.TWRendition
import GraphMinor.Menger.SimpleGraph

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph

/-- A finite graph has a minimum path separator and a linkage of the same size. -/
theorem exists_minimum_separator_linkage {V : Type} [Finite V]
    (G : SimpleGraph V) (A B : Set V) :
    ∃ Z : Set V,
      (∀ ⦃x y⦄, x ∈ A → y ∈ B → ∀ p : G.Walk x y, p.IsPath →
        (twWalkVertices p ∩ Z).Nonempty) ∧
      Nonempty (TWLinkage G A B Z.ncard) := by
  let P : Set ℕ := {k | ∃ Z : Set V, Z.ncard = k ∧
    ∀ p : PathFromTo G A B, (twWalkVertices p.walk ∩ Z).Nonempty}
  have hP : P.Nonempty := ⟨A.ncard, A, rfl, fun p =>
    ⟨p.first, p.walk.start_mem_support, p.first_mem⟩⟩
  obtain ⟨k, hk, hmin⟩ := wellFounded_lt.has_min P hP
  obtain ⟨Z, rfl, hZ⟩ := hk
  obtain ⟨paths, hpaths⟩ := Menger.exists_disjointPaths G A B inferInstance Z.ncard
    (fun W hW => le_of_not_gt (hmin W.ncard ⟨W, rfl, hW⟩))
  exact ⟨Z, fun {x y} hx hy p hp => hZ ⟨x, y, p, hp, hx, hy⟩,
    ⟨{ first := fun i => (paths i).first
       last := fun i => (paths i).last
       path := fun i => (paths i).walk
       isPath := fun i => (paths i).isPath
       first_mem := fun i => (paths i).first_mem
       last_mem := fun i => (paths i).last_mem
       disjoint := hpaths }⟩⟩

/-- The small-separator case of Lemma 28 follows from Menger's theorem.
The other case gives a minimum separator of order greater than `θ`
and a linkage of that size. -/
theorem isTight_or_large_linkage {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (R : TWCylindricalRendition (S := S) G Ω)
    (θ : ℕ) :
    R.IsTight θ ∨ ∃ Z : Set V, θ < Z.ncard ∧
      (∀ ⦃x y⦄, x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
        ∀ p : G.Walk x y, p.IsPath → (twWalkVertices p ∩ Z).Nonempty) ∧
      Nonempty (TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) Z.ncard) := by
  obtain ⟨Z, hZ, hL⟩ := exists_minimum_separator_linkage G Ω.bar
    (R.rendition.dec.boundary R.vortex)
  rcases le_or_gt Z.ncard θ with hsmall | hlarge
  · exact Or.inl (Or.inl ⟨Z, hsmall, hZ⟩)
  · exact Or.inr ⟨Z, hlarge, hZ, hL⟩

end Paper2.ExtTW2022
