module

public import Paper2.CapCrossRelocation
public import Paper2.ShortenedStrip

/-! Extend a literal exterior cross to a shortened strip. Both boundary
incidence proofs use its actual advancing carriers. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph PathRailShifts

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}
variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q}
variable {a u v b : Fin (n + 1)} {A : Set V}

/-- The arm data is local to the collars. Global exterior disjointness
follows from the two precise attachment tests. -/
def CrossRelocation.of_shortened {m : ℕ} {oldBoundary : Fin m ↪ V}
    (hom : D.Homogeneous) (hab : a ≤ b) (huv : u ≤ v) (hau : a ≤ u) (hvb : v ≤ b)
    (moving : ∀ i, ¬ D.Stationary (ρ i))
    (newAdvance : ∀ i, D.contact u (ρ i) ≠ D.contact v (ρ i))
    (X : RimCrossIn G oldBoundary (D.stripExteriorVertices (hab := hab) ρ A))
    (cover : range (D.stripEnd a b ρ) ⊆ range oldBoundary)
    (left : Bool) (ends : Fin 4 → Fin (t+t+0))
    (order : StrictMono (fun i => ends (relocateRank left i)))
    (arm : ∀ i, G.Walk (oldBoundary (X.ends i)) ((PortalOrder.ordinary huv newAdvance).boundary (ends i)))
    (disjoint : Pairwise (fun i j => Disjoint (walkVertices (arm i)) (walkVertices (arm j))))
    (armInside : ∀ i, walkVertices (arm i) ⊆ D.stripExteriorVertices (hab := huv) ρ A)
    (armOldCarrier : ∀ i, walkVertices (arm i) ⊆ insert (oldBoundary (X.ends i))
      (D.advancingSectionVertices hab ρ))
    (oldPortal : ∀ i x, x ∈ walkVertices (arm i) → x ∈ range (D.stripEnd a b ρ) →
      x = oldBoundary (X.ends i))
    (newPortal : ∀ i x, x ∈ walkVertices (arm i) → x ∈ range (D.stripEnd u v ρ) →
      x = (PortalOrder.ordinary huv newAdvance).boundary (ends i))
    (retained : ∀ i, oldBoundary (X.ends i) ∈ range (D.stripEnd u v ρ) →
      oldBoundary (X.ends i) = (PortalOrder.ordinary huv newAdvance).boundary (ends i)) :
    CrossRelocation X (PortalOrder.ordinary huv newAdvance).boundary
      (D.stripExteriorVertices (hab := huv) ρ A) := by
  have boundary := ordinary_boundary_range huv newAdvance
  refine ⟨left,ends,order,arm,disjoint,armInside,?_,?_,?_,?_⟩
  · exact fun i => (X.inside i).trans (exterior_subset_shortened hom hab huv hau hvb moving)
  · intro i x hx hp
    exact newPortal i x hx (boundary ▸ hp)
  · intro i x hx hp
    have hp' : x ∈ range (D.stripEnd u v ρ) := boundary ▸ hp
    have hOld := old_exterior_on_new_portal hab huv hau hvb (X.inside i hx) hp'
    rcases X.boundary_only i false hx (cover hOld) with h | h
    · have own : x = oldBoundary (X.ends (crossRank i false)) := h
      exact Or.inl (own.trans (retained _ (own ▸ hp')))
    · have own : x = oldBoundary (X.ends (crossRank i true)) := h
      exact Or.inr (own.trans (retained _ (own ▸ hp')))
  · intro i j h₀ h₁
    apply Set.disjoint_left.mpr
    intro x hX ha
    have own : x = oldBoundary (X.ends j) := by
      rcases armOldCarrier j ha with hx | hx
      · exact hx
      · have hp : x ∈ range (D.stripEnd a b ρ) := by
          by_contra hn
          exact (X.inside i hX).1 ⟨hx,hn⟩
        exact oldPortal j x ha hp
    have hb : x ∈ range oldBoundary := ⟨_,own.symm⟩
    rcases X.boundary_only i false hX hb with h | h
    · have h' : oldBoundary (X.ends j) = oldBoundary (X.ends (crossRank i false)) := own.symm.trans h
      exact h₀ (X.ordered.injective (oldBoundary.injective h'))
    · have h' : oldBoundary (X.ends j) = oldBoundary (X.ends (crossRank i true)) := own.symm.trans h
      exact h₁ (X.ordered.injective (oldBoundary.injective h'))

end Paper2.CapModels
