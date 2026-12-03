module

public import Paper2.CapCrossArms
public import Paper2.StripExterior

/-! Ownership of the four ordinary portal arms of a non-rural cap cross. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph Paper2.PathRailShifts

variable {V : Type} {G : SimpleGraph V} {q n t r l k : ℕ}
variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q}
variable {a u v b : Fin (n + 1)}

/-- The two already routed collar linkages. The first index set lists
paths at the left end and the second at the right end. -/
structure PortalCollars (D : RailDecomp G q (n + 1)) (ρ : Fin t ↪ Fin q)
    (a u v b : Fin (n + 1)) (l k : ℕ) where
  leftOuter : Positions l t
  leftInner : Positions l t
  rightInner : Positions k t
  rightOuter : Positions k t
  left : Routing D ρ a u leftOuter leftInner
  right : Routing D ρ v b rightInner rightOuter

namespace PortalCollars

variable (C : PortalCollars D ρ a u v b l k)

def inner : Fin l ⊕ Fin k → V
  | .inl i => D.contact u (ρ (C.leftInner i))
  | .inr i => D.contact v (ρ (C.rightInner i))

def outer : Fin l ⊕ Fin k → V
  | .inl i => D.contact a (ρ (C.leftOuter i))
  | .inr i => D.contact b (ρ (C.rightOuter i))

def arm : ∀ e, G.Walk (C.inner e) (C.outer e)
  | .inl i => (C.left.walk i).reverse
  | .inr i => C.right.walk i

private theorem left_arm_vertices (i : Fin l) :
    walkVertices (C.arm (.inl i)) = walkVertices (C.left.walk i) := by
  ext x
  change x ∈ (C.left.walk i).reverse.support ↔ x ∈ (C.left.walk i).support
  rw [Walk.support_reverse, List.mem_reverse]

theorem arm_avoids_stationary (i : Fin l ⊕ Fin k) :
    Disjoint (walkVertices (C.arm i)) D.stationaryVertices := by
  apply Set.disjoint_left.mpr
  intro x hx
  cases i with
  | inl i => exact (C.left.within i (C.left_arm_vertices i ▸ hx)).2
  | inr i => exact (C.right.within i hx).2

theorem arms_disjoint (hom : D.Homogeneous) (huv : u < v) :
    Pairwise (fun i j => Disjoint (walkVertices (C.arm i)) (walkVertices (C.arm j))) := by
  intro i j h
  cases i with
  | inl i =>
    rw [C.left_arm_vertices]
    cases j with
    | inl j => rw [C.left_arm_vertices]; exact C.left.disjoint (fun e => h (congrArg Sum.inl e))
    | inr j => exact (RailDecomp.slabs_inter_disjoint_off_stationary hom huv).mono (C.left.within i) (C.right.within j)
  | inr i =>
    cases j with
    | inl j =>
      rw [C.left_arm_vertices]
      exact (RailDecomp.slabs_inter_disjoint_off_stationary hom huv).symm.mono (C.right.within i) (C.left.within j)
    | inr j => exact C.right.disjoint (fun e => h (congrArg Sum.inr e))

theorem arm_in_strip (hau : a ≤ u) (huv : u ≤ v) (hvb : v ≤ b) (hab : a ≤ b) (i : Fin l ⊕ Fin k) :
    walkVertices (C.arm i) ⊆ D.advancingSectionVertices hab ρ := by
  cases i with
  | inl i =>
    rw [C.left_arm_vertices]
    exact (C.left.component i hau).trans
      (component_mono ρ hab hau le_rfl (huv.trans hvb))
  | inr i =>
    exact (C.right.component i hvb).trans
      (component_mono ρ hab hvb (hau.trans huv) le_rfl)

theorem outer_mem_portals (i : Fin l ⊕ Fin k) :
    C.outer i ∈ range (D.stripEnd a b ρ) := by
  cases i with
  | inl i => exact ⟨.inl ((C.leftOuter i).rev), by simp [outer,RailDecomp.stripEnd]⟩
  | inr i => exact ⟨.inr (C.rightOuter i),rfl⟩

theorem outer_injective (hab : a ≤ b) (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i)) :
    Function.Injective C.outer := by
  let f : Fin l ⊕ Fin k → Fin t ⊕ Fin t
    | .inl i => .inl ((C.leftOuter i).rev)
    | .inr i => .inr (C.rightOuter i)
  have hf : Function.Injective f := by
    rintro (i | i) (j | j) h
    · exact congrArg Sum.inl (C.leftOuter.injective (Fin.rev_injective (Sum.inl_injective h)))
    · cases h
    · cases h
    · exact congrArg Sum.inr (C.rightOuter.injective (Sum.inr_injective h))
  have ordered : Function.Injective (D.stripEnd a b ρ) := D.stripEnd_injective (hab := hab) ρ advance
  have points (i : Fin l ⊕ Fin k) : C.outer i = D.stripEnd a b ρ (f i) := by
    cases i <;> simp [outer,f,RailDecomp.stripEnd]
  intro i j he
  exact hf (ordered ((points i).symm.trans (he.trans (points j))))

theorem arm_meets_middle_only (i : Fin l ⊕ Fin k) {x : V}
    (hx : x ∈ walkVertices (C.arm i)) (hmid : x ∈ D.cuts.slab u v) : x = C.inner i := by
  cases i with
  | inl i =>
    have h := C.left_arm_vertices i ▸ hx
    have hp : x ∈ D.cuts.decomposition.portal u :=
      D.cuts.decomposition_portal u ▸ ⟨(C.left.within i h).1.2,hmid.1⟩
    exact C.left.onlyRight i x h hp
  | inr i =>
    have hp : x ∈ D.cuts.decomposition.portal v :=
      D.cuts.decomposition_portal v ▸ ⟨hmid.2,(C.right.within i hx).1.1⟩
    exact C.right.onlyLeft i x hx hp

theorem portal_cases {x : V} (hx : x ∈ range (D.stripEnd a b ρ)) :
    x ∈ D.cuts.decomposition.portal a ∨ x ∈ D.cuts.decomposition.portal b := by
  rcases hx with ⟨i | i,rfl⟩
  · exact Or.inl (D.contact_mem a (ρ i.rev)).2
  · exact Or.inr (D.contact_mem b (ρ i)).2

theorem portal_self_slab {c : Fin (n + 1)} {x : V}
    (hp : x ∈ D.cuts.decomposition.portal c) : x ∈ D.cuts.slab c c := by
  have h := D.cuts.decomposition_portal c ▸ hp
  exact ⟨h.2,h.1⟩

theorem arm_meets_outer_portals_only (hom : D.Homogeneous) (hau : a < u) (huv : u < v) (hvb : v < b)
    (i : Fin l ⊕ Fin k) {x : V} (hx : x ∈ walkVertices (C.arm i))
    (portal : x ∈ D.cuts.decomposition.portal a ∨ x ∈ D.cuts.decomposition.portal b) :
    x = C.outer i := by
  rcases i with i | i <;> rcases portal with hp | hp
  · exact C.left.onlyLeft i x (C.left_arm_vertices i ▸ hx) hp
  · have hx' := C.left.within i (C.left_arm_vertices i ▸ hx)
    have hsep := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := b) (huv.trans hvb)
    exact (Set.disjoint_left.mp hsep hx' ⟨portal_self_slab hp,hx'.2⟩).elim
  · have hx' := C.right.within i hx
    have hsep := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := b) (hau.trans huv)
    exact (Set.disjoint_left.mp hsep ⟨portal_self_slab hp,hx'.2⟩ hx').elim
  · exact C.right.onlyRight i x hx hp

/-- Extend a cross avoiding the strict strip interior to the two selected
pairs of cells. Each initial collar touches the grid at its nominated
portal vertex, and each exterior path meets the collars of its own ends. -/
def toExteriorCrossArms {T : Template r} {M : MarkedCells G T}
    (hom : D.Homogeneous) (hau : a < u) (huv : u < v) (hvb : v < b)
    (advance : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (gridSupport : ∀ c, M.cell c ⊆ D.advancingSectionVertices huv.le ρ)
    (tripleStationary : ∀ i, M.stationary i ∈ D.stationaryVertices)
    (chooseArm : Fin 2 × Bool ↪ Fin l ⊕ Fin k)
    (owner : Fin 2 → Bool → Cell r)
    (assigned : ∀ i s, C.inner (chooseArm (i,s)) ∈ M.region (.inl (owner i s)))
    (edgeIndex : ∀ x y, (x,y) ∈ T.cross → ∃ i, x = owner i false ∧ y = owner i true)
    (exterior : ∀ i, G.Walk (C.outer (chooseArm (i,false))) (C.outer (chooseArm (i,true))))
    (extDisjoint : Disjoint (walkVertices (exterior 0)) (walkVertices (exterior 1)))
    (extOutside : ∀ i, walkVertices (exterior i) ⊆
      (D.advancingSectionVertices (hau.le.trans (huv.le.trans hvb.le)) ρ \ range (D.stripEnd a b ρ))ᶜ)
    (extPortal : ∀ i x, x ∈ walkVertices (exterior i) → x ∈ range (D.stripEnd a b ρ) →
      x = C.outer (chooseArm (i,false)) ∨ x = C.outer (chooseArm (i,true)))
    (extAvoid : ∀ i j, M.stationary j ∉ walkVertices (exterior i)) : ExteriorCrossArms M := by
  have hab := hau.le.trans (huv.le.trans hvb.le)
  have moving (i : Fin t) : ¬ D.Stationary (ρ i) := fun h => advance i ((h a).trans (h b).symm)
  refine {
    cell := owner
    edgeIndex := edgeIndex
    outer i s := C.outer (chooseArm (i,s))
    inner i s := C.inner (chooseArm (i,s))
    assigned := assigned
    exterior := exterior
    arm i s := C.arm (chooseArm (i,s))
    exteriorDisjoint := extDisjoint
    armsDisjoint := ?_
    separated := ?_
    outsideGrid := ?_
    armOnlyEnd := ?_
    exteriorAvoidsTriple := extAvoid
    armsAvoidTriple := ?_ }
  · intro i j s t ne
    apply C.arms_disjoint hom huv
    intro he
    exact ne (congrArg Prod.fst (chooseArm.injective he))
  · intro i j s ne
    apply Set.disjoint_left.mpr
    intro x he ha
    have hport : x ∈ range (D.stripEnd a b ρ) := by
      by_contra hn
      exact extOutside i he ⟨C.arm_in_strip hau.le huv.le hvb.le hab _ ha,hn⟩
    have hj := C.arm_meets_outer_portals_only hom hau huv hvb _ ha (portal_cases hport)
    have no (b : Bool) (hi : x = C.outer (chooseArm (i,b))) : False :=
      ne (congrArg Prod.fst (chooseArm.injective
        (C.outer_injective hab advance (hi.symm.trans hj))))
    exact (extPortal i x he hport).elim (no false) (no true)
  · intro i c
    apply Set.disjoint_left.mpr
    intro x he hc
    have hm := gridSupport c hc
    have hport : x ∈ range (D.stripEnd a b ρ) := by
      by_contra hn
      exact extOutside i he ⟨component_mono ρ hab huv.le hau.le hvb.le hm,hn⟩
    have hstat := Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary huv.le ρ moving) hm
    have hs : x ∈ D.cuts.slab u v \ D.stationaryVertices :=
      ⟨D.advancingSectionVertices_within huv.le ρ hm,hstat⟩
    rcases portal_cases hport with hl | hr
    · exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom
        (a := a) (d := v) hau) ⟨portal_self_slab hl,hstat⟩ hs
    · exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom
        (a := u) (d := b) hvb) hs ⟨portal_self_slab hr,hstat⟩
  · intro i s x ha hx c hc
    exact hx (C.arm_meets_middle_only _ ha (D.advancingSectionVertices_within huv.le ρ (gridSupport c hc)))
  · intro i s j ha
    exact Set.disjoint_left.mp (C.arm_avoids_stationary _) ha (tripleStationary j)

end PortalCollars

end Paper2.CapModels
