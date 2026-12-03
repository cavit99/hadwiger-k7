module

public import Paper2.CapPortalArms
public import Paper2.CylinderCrosses

/-! Host paths of the cross in the literal strip exterior. -/

@[expose] public section

namespace Paper2.RailDecomp

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}
variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a ≤ b}
variable (ρ : Fin t ↪ Fin q) (A : Set V)
variable (moving : ∀ i, ¬ D.Stationary (ρ i))
variable (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
variable (hA : A ⊆ D.stationaryVertices)

/-- The actual set of exterior vertices in the original host. -/
def stripExteriorVertices : Set V :=
  (D.advancingSectionVertices hab ρ \ range (D.stripEnd a b ρ))ᶜ \ A

/-- The host inclusion of the doubly induced exterior graph. -/
def stripExteriorHom : ((delete G A).induce (D.stripOutside hab ρ A)) →g G :=
  ⟨fun x => x.val.val, fun h => h⟩

/-- Boundary vertices of the actual exterior, viewed in the host. -/
noncomputable def stripBoundary [Finite V] :
    Fin (t + t + (D.advancingSectionStationary hab ρ \ A).ncard) ↪ V :=
  (D.stripSociety hab ρ A moving advance hA).boundary.trans
    ⟨D.stripExteriorHom ρ A, Subtype.val_injective.comp Subtype.val_injective⟩

theorem stripBoundary_portals [Finite V] :
    range (D.stripEnd a b ρ) ⊆ range (D.stripBoundary (hab := hab) ρ A moving advance hA) := by
  rintro _ ⟨i,rfl⟩
  have outside : D.stripEnd a b ρ i ∈ D.stripExteriorVertices (hab := hab) ρ A := by
    refine ⟨fun hn => hn.2 ⟨i,rfl⟩, fun ha => ?_⟩
    exact Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary hab ρ moving)
      (D.stripEnd_mem ρ i) (hA ha)
  let x : D.stripOutside hab ρ A := ⟨⟨D.stripEnd a b ρ i,outside.2⟩,outside.1⟩
  obtain ⟨j,hj⟩ := (D.stripSociety_boundary ρ A moving advance hA x).mpr (Or.inl ⟨i,rfl⟩)
  exact ⟨j, congrArg (fun z : D.stripOutside hab ρ A => z.val.val) hj⟩

theorem stripBoundary_range [Finite V] :
    range (D.stripBoundary (hab := hab) ρ A moving advance hA) =
      range (D.stripEnd a b ρ) ∪ (D.advancingSectionStationary hab ρ \ A) := by
  ext x
  constructor
  · rintro ⟨i,rfl⟩
    exact (D.stripSociety_boundary ρ A moving advance hA
      ((D.stripSociety hab ρ A moving advance hA).boundary i)).mp (mem_range_self i)
  · rintro (hx | ⟨hx,hnot⟩)
    · exact D.stripBoundary_portals ρ A moving advance hA hx
    · have hstat := D.advancingSectionStationary_subset hab ρ hx
      let y : D.stripOutside hab ρ A := ⟨⟨x,hnot⟩,fun h =>
        Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary hab ρ moving) h.1 hstat⟩
      obtain ⟨j,hj⟩ := (D.stripSociety_boundary ρ A moving advance hA y).mpr (Or.inr ⟨hx,hnot⟩)
      exact ⟨j,congrArg (fun z : D.stripOutside hab ρ A => z.val.val) hj⟩

theorem stripBoundary_left [Finite V] (i : Fin t) :
    D.stripBoundary ρ A moving advance hA
      ((i.castAdd t).castAdd (D.advancingSectionStationary hab ρ \ A).ncard) =
      D.contact a (ρ i.rev) := by
  simp [stripBoundary, stripSociety, stripExteriorHom, RailDecomp.stripEnd]
  rfl

theorem stripBoundary_right [Finite V] (i : Fin t) :
    D.stripBoundary ρ A moving advance hA
      ((i.natAdd t).castAdd (D.advancingSectionStationary hab ρ \ A).ncard) =
      D.contact b (ρ i) := by
  have index : finSumFinEquiv.symm (i.addNat t) = (Sum.inr i : Fin t ⊕ Fin t) := by
    rw [← Fin.natAdd_eq_addNat, finSumFinEquiv_symm_apply_natAdd]
  simp [stripBoundary, stripSociety, stripExteriorHom, RailDecomp.stripEnd, index]
  rfl

/-- Retain the order, exact host support and clean boundary incidences
of the paths supplied by the exterior cross theorem. -/
theorem host_cross_of_stripSociety [Finite V]
    (h : (D.stripSociety hab ρ A moving advance hA).HasCross) :
    Nonempty (RimCrossIn G (D.stripBoundary (hab := hab) ρ A moving advance hA)
      (D.stripExteriorVertices (hab := hab) ρ A)) :=
  DiscSociety.lift_cross _ h (D.stripExteriorHom (hab := hab) ρ A)
    (Subtype.val_injective.comp Subtype.val_injective) _ (fun _ => rfl)
      _ (fun x => ⟨x.property, x.val.property⟩)

end Paper2.RailDecomp

namespace Paper2.RimCrossIn

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {m : ℕ} {boundary : Fin m ↪ V} {A : Set V}
variable (X : RimCrossIn G boundary A)

def orientedEnd (i : Fin 2) (reverse side : Bool) : V :=
  boundary (X.ends (if side = reverse then firstCrossEnd i else secondCrossEnd i))

def oriented (i : Fin 2) (reverse : Bool) :
    G.Walk (X.orientedEnd i reverse false) (X.orientedEnd i reverse true) :=
  match reverse with
  | false => X.path i
  | true => (X.path i).reverse

theorem oriented_vertices (i : Fin 2) (reverse : Bool) :
    walkVertices (X.oriented i reverse) = walkVertices (X.path i) := by
  cases reverse
  · rfl
  · ext x
    change x ∈ (X.path i).reverse.support ↔ x ∈ (X.path i).support
    rw [Walk.support_reverse,List.mem_reverse]

theorem oriented_isPath (i : Fin 2) (reverse : Bool) : (X.oriented i reverse).IsPath := by
  cases reverse
  · exact X.isPath i
  · exact (X.isPath i).reverse

theorem disjoint_paths {i j : Fin 2} (h : i ≠ j) :
    Disjoint (walkVertices (X.path i)) (walkVertices (X.path j)) := by
  fin_cases i <;> fin_cases j
  · exact (h rfl).elim
  · exact X.disjoint
  · exact X.disjoint.symm
  · exact (h rfl).elim

theorem boundary_only (i : Fin 2) (reverse : Bool) {x : V}
    (hx : x ∈ walkVertices (X.oriented i reverse)) (hb : x ∈ range boundary) :
    x = X.orientedEnd i reverse false ∨ x = X.orientedEnd i reverse true := by
  have hs : x ∈ walkVertices (X.path i) := X.oriented_vertices i reverse ▸ hx
  have h : x = boundary (X.ends (firstCrossEnd i)) ∨ x = boundary (X.ends (secondCrossEnd i)) := by
    by_contra hn
    exact X.avoids i x hs (fun h => hn (Or.inl h)) (fun h => hn (Or.inr h)) hb
  cases reverse
  · exact h
  · exact h.symm

/-- Reindex the four ends at a differently ordered boundary, orienting
the same two disjoint host paths to match their new indices. -/
def remap {m' : ℕ} {boundary' : Fin m' ↪ V} {A' : Set V} (ends : Fin 4 → Fin m')
    (ordered : StrictMono ends) (perm : Fin 2 ≃ Fin 2) (rev : Fin 2 → Bool)
    (endpoint_eq : ∀ i s, X.orientedEnd (perm i) (rev i) s =
      boundary' (ends (if s then secondCrossEnd i else firstCrossEnd i)))
    (boundary_sub : range boundary' ⊆ range boundary) (inside : A ⊆ A') :
    RimCrossIn G boundary' A' := by
  let P (i : Fin 2) := (X.oriented (perm i) (rev i)).copy (endpoint_eq i false) (endpoint_eq i true)
  have support (i : Fin 2) : walkVertices (P i) = walkVertices (X.oriented (perm i) (rev i)) := by
    ext x
    change x ∈ (P i).support ↔ x ∈ (X.oriented (perm i) (rev i)).support
    rw [Walk.support_copy]
  refine ⟨ends,ordered,P,?_,?_,?_,?_⟩
  · intro i
    exact (Walk.isPath_copy _ _ _).mpr (X.oriented_isPath (perm i) (rev i))
  · intro i x hx
    apply inside
    exact X.inside (perm i) ((support i |>.trans (X.oriented_vertices _ _)) ▸ hx)
  · intro i x hx hx₀ hx₁ h
    have e := X.boundary_only (perm i) (rev i) (support i ▸ show x ∈ walkVertices (P i) from hx)
      (boundary_sub h)
    rw [endpoint_eq i false,endpoint_eq i true] at e
    exact e.elim hx₀ hx₁
  · rw [support,support,X.oriented_vertices,X.oriented_vertices]
    exact X.disjoint_paths (perm.injective.ne (by decide))

end Paper2.RimCrossIn

namespace Paper2.CapModels.PortalCollars

open Set SimpleGraph PathRailShifts

variable {V : Type} {G : SimpleGraph V} {q n t r l k : ℕ}
variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q}
variable {a u v b : Fin (n + 1)} {T : Template r} {M : MarkedCells G T}

/-- Selecting and orienting a cross suffices when its support is
exterior and its ordered boundary contains the two ordinary portals. -/
def attach_to_cross {m : ℕ} {boundary : Fin m ↪ V}
    (C : PortalCollars D ρ a u v b l k)
    (hom : D.Homogeneous) (hau : a < u) (huv : u < v) (hvb : v < b)
    (A : Set V) (hA : A ⊆ D.stationaryVertices)
    (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (gridSupport : ∀ c, M.cell c ⊆ D.advancingSectionVertices huv.le ρ)
    (triple : ∀ i, M.stationary i ∈ A)
    (chooseArm : Fin 2 × Bool ↪ Fin l ⊕ Fin k)
    (owner : Fin 2 → Bool → Cell r)
    (assigned : ∀ i s, C.inner (chooseArm (i,s)) ∈ M.region (.inl (owner i s)))
    (edgeIndex : ∀ x y, (x,y) ∈ T.cross → ∃ i, x = owner i false ∧ y = owner i true)
    (X : RimCrossIn G boundary (D.stripExteriorVertices (hab := hau.le.trans (huv.le.trans hvb.le)) ρ A))
    (cover : range (D.stripEnd a b ρ) ⊆ range boundary)
    (perm : Fin 2 ≃ Fin 2) (reverse : Fin 2 → Bool)
    (matched : ∀ i s, X.orientedEnd (perm i) (reverse i) s = C.outer (chooseArm (i,s))) :
    ExteriorCrossArms M := by
  let P (i : Fin 2) := (X.oriented (perm i) (reverse i)).copy (matched i false) (matched i true)
  have support (i : Fin 2) : walkVertices (P i) = walkVertices (X.path (perm i)) := by
    refine Eq.trans ?_ (X.oriented_vertices (perm i) (reverse i))
    ext x
    change x ∈ (P i).support ↔ x ∈ (X.oriented (perm i) (reverse i)).support
    rw [Walk.support_copy]
  refine C.toExteriorCrossArms hom hau huv hvb advance gridSupport (fun i => hA (triple i))
    chooseArm owner assigned edgeIndex P ?_ ?_ ?_ ?_
  · rw [support,support]
    exact X.disjoint_paths (perm.injective.ne (by decide))
  · intro i x hx
    exact (X.inside (perm i) (support i ▸ hx)).1
  · intro i x hx hb
    have hs : x ∈ walkVertices (X.oriented (perm i) (reverse i)) := by
      rw [X.oriented_vertices]
      exact support i ▸ hx
    simpa only [matched] using X.boundary_only (perm i) (reverse i) hs (cover hb)
  · intro i j hx
    exact (X.inside (perm i) (support i ▸ hx)).2 (triple j)

/-- Use the literal strip society as the cross boundary. -/
noncomputable def attach_cross [Finite V] (C : PortalCollars D ρ a u v b l k)
    (hom : D.Homogeneous) (hau : a < u) (huv : u < v) (hvb : v < b)
    (A : Set V) (hA : A ⊆ D.stationaryVertices)
    (moving : ∀ i, ¬ D.Stationary (ρ i))
    (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (gridSupport : ∀ c, M.cell c ⊆ D.advancingSectionVertices huv.le ρ)
    (triple : ∀ i, M.stationary i ∈ A)
    (chooseArm : Fin 2 × Bool ↪ Fin l ⊕ Fin k)
    (owner : Fin 2 → Bool → Cell r)
    (assigned : ∀ i s, C.inner (chooseArm (i,s)) ∈ M.region (.inl (owner i s)))
    (edgeIndex : ∀ x y, (x,y) ∈ T.cross → ∃ i, x = owner i false ∧ y = owner i true)
    (X : RimCrossIn G (D.stripBoundary (hab := hau.le.trans (huv.le.trans hvb.le)) ρ A moving advance hA)
      (D.stripExteriorVertices (hab := hau.le.trans (huv.le.trans hvb.le)) ρ A))
    (perm : Fin 2 ≃ Fin 2) (reverse : Fin 2 → Bool)
    (matched : ∀ i s, X.orientedEnd (perm i) (reverse i) s = C.outer (chooseArm (i,s))) :
    ExteriorCrossArms M :=
  C.attach_to_cross hom hau huv hvb A hA advance gridSupport triple chooseArm owner assigned edgeIndex X
    (D.stripBoundary_portals ρ A moving advance hA) perm reverse matched

end Paper2.CapModels.PortalCollars
