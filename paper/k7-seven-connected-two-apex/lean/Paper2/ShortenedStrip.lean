module

public import Paper2.CapStationaryArm

/-! Literal exterior and portal incidence after restricting the strip
to a smaller interval. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph PathRailShifts

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}
variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q}
variable {a u v b : Fin (n + 1)} {A : Set V}

theorem ordinary_boundary_range (hab : a ≤ b)
    (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i)) :
    range (PortalOrder.ordinary hab advance).boundary = range (D.stripEnd a b ρ) := by
  change range (D.stripEnd a b ρ ∘ (finSumFinEquiv : Fin t ⊕ Fin t ≃ Fin (t+t)).symm) = _
  exact (finSumFinEquiv : Fin t ⊕ Fin t ≃ Fin (t+t)).symm.surjective.range_comp _

theorem portal_of_narrowed_slab {x : V} (hun : x ∈ D.cuts.slab a u) (hvn : x ∈ D.cuts.slab u v) :
    x ∈ D.cuts.decomposition.portal u := by
  rw [D.cuts.decomposition_portal]
  exact ⟨hun.2,hvn.1⟩

theorem outer_portal_inter_narrowed (hom : D.Homogeneous) (hab : a ≤ b) (huv : u ≤ v)
    (hau : a ≤ u) (hvb : v ≤ b)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) :
    range (D.stripEnd a b ρ) ∩ D.advancingSectionVertices huv ρ ⊆ range (D.stripEnd u v ρ) := by
  rintro x ⟨⟨i | i,rfl⟩,hnew⟩
  · rcases hau.eq_or_lt with rfl | hlt
    · exact ⟨.inl i,rfl⟩
    · have hstat := Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary huv ρ moving) hnew
      have hslab := D.advancingSectionVertices_within huv ρ hnew
      have hp := (D.contact_mem a (ρ i.rev)).2
      exact (Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := v) hlt)
        ⟨PortalCollars.portal_self_slab hp,hstat⟩ ⟨hslab,hstat⟩).elim
  · rcases hvb.eq_or_lt with rfl | hlt
    · exact ⟨.inr i,rfl⟩
    · have hstat := Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary huv ρ moving) hnew
      have hslab := D.advancingSectionVertices_within huv ρ hnew
      have hp := (D.contact_mem b (ρ i)).2
      exact (Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom (a := u) (d := b) hlt)
        ⟨hslab,hstat⟩ ⟨PortalCollars.portal_self_slab hp,hstat⟩).elim

/-- The former exterior remains outside the strict interior after
moving one or both of its end portals inward. -/
theorem exterior_subset_shortened (hom : D.Homogeneous) (hab : a ≤ b) (huv : u ≤ v)
    (hau : a ≤ u) (hvb : v ≤ b)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) :
    D.stripExteriorVertices (hab := hab) ρ A ⊆ D.stripExteriorVertices (hab := huv) ρ A := by
  intro x hx
  refine ⟨fun h => ?_,hx.2⟩
  have houter : x ∈ D.advancingSectionVertices hab ρ := component_mono ρ hab huv hau hvb h.1
  have hportal : x ∈ range (D.stripEnd a b ρ) := by
    by_contra hn
    exact hx.1 ⟨houter,hn⟩
  exact h.2 (outer_portal_inter_narrowed hom hab huv hau hvb moving ⟨hportal,h.1⟩)

/-- A path in the old exterior that meets a new portal can meet it
only at a vertex of the old portal that remains on the boundary. -/
theorem old_exterior_on_new_portal (hab : a ≤ b) (huv : u ≤ v)
    (hau : a ≤ u) (hvb : v ≤ b) {x : V}
    (outside : x ∈ D.stripExteriorVertices (hab := hab) ρ A)
    (newPortal : x ∈ range (D.stripEnd u v ρ)) : x ∈ range (D.stripEnd a b ρ) := by
  by_contra hn
  obtain ⟨i,rfl⟩ := newPortal
  exact outside.1 ⟨component_mono ρ hab huv hau hvb (D.stripEnd_mem ρ i),hn⟩

end Paper2.CapModels
