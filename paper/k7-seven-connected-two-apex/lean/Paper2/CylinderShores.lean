module

public import Paper2.CylinderSeparators

/-! The shores of the endpoint-allowing separator in a cylinder exterior. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

namespace CylindricalPortion

variable (P : CylindricalPortion G S m t)

/-- A separation of the exterior with the two original portals in the
designated shores. Both shores retain the separator. -/
structure ExteriorShores (P : CylindricalPortion G S m t) (Z : Set P.exterior.verts) where
  left : G.Subgraph
  right : G.Subgraph
  covering : left ⊔ right = P.exterior
  overlap : left.verts ∩ right.verts = Subtype.val '' Z
  left_rim : range (P.portal 0) ⊆ left.verts
  right_rim : range (P.portal (Fin.last m)) ⊆ right.verts

/-- Take the left shore by reachability from the surviving left rim and
the right shore by its complement. An endpoint separated by (Z)
is retained in both shores. -/
theorem exterior_shores (Z : Set P.exterior.verts)
    (hZ : ∀ L : PathFromTo P.exterior.coe P.exteriorLeft P.exteriorRight,
      ∃ x ∈ L.walk.support, x ∈ Z) : Nonempty (ExteriorShores P Z) := by
  classical
  let H := P.exterior.coe.induce Zᶜ
  let A : Set ↥(Zᶜ) := {x | ∃ u : ↥(Zᶜ), u.val ∈ P.exteriorLeft ∧ H.Reachable u x}
  let B := Aᶜ
  let L : Set P.exterior.verts := Subtype.val '' A ∪ Z
  let R : Set P.exterior.verts := Subtype.val '' B ∪ Z
  let l : Set V := Subtype.val '' L
  let r : Set V := Subtype.val '' R
  have classify (x : P.exterior.verts) : x ∈ L ∨ x ∈ R := by
    by_cases hx : x ∈ Z
    · exact Or.inl (Or.inr hx)
    · let v : ↥(Zᶜ) := ⟨x, hx⟩
      by_cases ha : v ∈ A
      · exact Or.inl (Or.inl ⟨v, ha, rfl⟩)
      · exact Or.inr (Or.inl ⟨v, ha, rfl⟩)
  have haZ {u : P.exterior.verts} (hu : u ∉ Z) (hl : u ∈ L) : (⟨u, hu⟩ : ↥(Zᶜ)) ∈ A := by
    obtain ⟨v, hv, he⟩ := hl.resolve_right hu
    have eq : v = (⟨u, hu⟩ : ↥(Zᶜ)) := Subtype.ext he
    exact eq ▸ hv
  have hbZ {u : P.exterior.verts} (hu : u ∉ Z) (hr : u ∈ R) : (⟨u, hu⟩ : ↥(Zᶜ)) ∈ B := by
    obtain ⟨v, hv, he⟩ := hr.resolve_right hu
    have eq : v = (⟨u, hu⟩ : ↥(Zᶜ)) := Subtype.ext he
    exact eq ▸ hv
  have no_cross {x y : P.exterior.verts} (hx : x ∈ L) (hy : y ∈ R)
      (hxz : x ∉ Z) (hyz : y ∉ Z) (he : P.exterior.coe.Adj x y) : False := by
    obtain ⟨u, hu, hr⟩ := haZ hxz hx
    exact hbZ hyz hy ⟨u, hu, hr.trans (show H.Adj ⟨x, hxz⟩ ⟨y, hyz⟩ from he).reachable⟩
  have no_right {x : P.exterior.verts} (hx : x ∈ P.exteriorRight) (hd : x ∉ Z) :
      (⟨x, hd⟩ : ↥(Zᶜ)) ∈ B := by
    intro hA
    obtain ⟨u, hu, ⟨w⟩⟩ := hA
    let incl : H →g P.exterior.coe := ⟨Subtype.val, fun he => he⟩
    let p := w.map incl
    obtain ⟨y, hy, hyZ⟩ := hZ ⟨u.val, x, p.toPath.val, p.toPath.property, hu, hx⟩
    have hw := p.support_toPath_subset_support hy
    change y ∈ (w.map incl).support at hw
    rw [Walk.support_map] at hw
    obtain ⟨z, -, rfl⟩ := List.mem_map.mp hw
    exact z.property hyZ
  have left_portal_exterior {x : V} (hx : x ∈ range (P.portal 0)) : x ∈ P.exterior.verts := by
    have h : x ∈ P.boundary := Or.inl hx
    change x ∈ range (P.portal 0) ∪ range (P.portal (Fin.last m)) at h
    rw [← P.exterior_portals] at h
    exact h.2
  have right_portal_exterior {x : V} (hx : x ∈ range (P.portal (Fin.last m))) : x ∈ P.exterior.verts := by
    have h : x ∈ P.boundary := Or.inr hx
    change x ∈ range (P.portal 0) ∪ range (P.portal (Fin.last m)) at h
    rw [← P.exterior_portals] at h
    exact h.2
  refine ⟨⟨P.exterior.induce l, P.exterior.induce r, ?_, ?_, ?_, ?_⟩⟩
  · apply le_antisymm
    · apply sup_le
      · exact ⟨by rintro _ ⟨v, -, rfl⟩; exact v.property, fun _ _ he => he.2.2⟩
      · exact ⟨by rintro _ ⟨v, -, rfl⟩; exact v.property, fun _ _ he => he.2.2⟩
    · constructor
      · intro x hx
        exact (classify ⟨x, hx⟩).elim
          (fun hl => Or.inl ⟨⟨x, hx⟩, hl, rfl⟩) (fun hr => Or.inr ⟨⟨x, hx⟩, hr, rfl⟩)
      · intro x y he
        let u : P.exterior.verts := ⟨x, he.fst_mem⟩
        let v : P.exterior.verts := ⟨y, he.snd_mem⟩
        have lAdj (hu : u ∈ L) (hv : v ∈ L) :
            (P.exterior.induce l).Adj x y := ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, he⟩
        have rAdj (hu : u ∈ R) (hv : v ∈ R) :
            (P.exterior.induce r).Adj x y := ⟨⟨u, hu, rfl⟩, ⟨v, hv, rfl⟩, he⟩
        rcases classify u with hul | hur <;> rcases classify v with hvl | hvr
        · exact Or.inl (lAdj hul hvl)
        · by_cases huz : u ∈ Z
          · exact Or.inr (rAdj (Or.inr huz) hvr)
          by_cases hvz : v ∈ Z
          · exact Or.inl (lAdj hul (Or.inr hvz))
          exact (no_cross hul hvr huz hvz he).elim
        · by_cases huz : u ∈ Z
          · exact Or.inl (lAdj (Or.inr huz) hvl)
          by_cases hvz : v ∈ Z
          · exact Or.inr (rAdj hur (Or.inr hvz))
          exact (no_cross hvl hur hvz huz (P.exterior.adj_symm he)).elim
        · exact Or.inr (rAdj hur hvr)
  · change l ∩ r = Subtype.val '' Z
    ext x
    constructor
    · rintro ⟨⟨u, hu, rfl⟩, ⟨v, hv, he⟩⟩
      have hv' : u ∈ R := Subtype.ext he ▸ hv
      refine ⟨u, ?_, rfl⟩
      by_contra hz
      exact hbZ hz hv' (haZ hz hu)
    · rintro ⟨u, hu, rfl⟩
      exact ⟨⟨u, Or.inr hu, rfl⟩, ⟨u, Or.inr hu, rfl⟩⟩
  · intro x hx
    let u : P.exterior.verts := ⟨x, left_portal_exterior hx⟩
    refine ⟨u, ?_, rfl⟩
    by_cases h : u ∈ Z
    · exact Or.inr h
    · exact Or.inl ⟨⟨u, h⟩, ⟨⟨u, h⟩, hx, Reachable.rfl⟩, rfl⟩
  · intro x hx
    let u : P.exterior.verts := ⟨x, right_portal_exterior hx⟩
    refine ⟨u, ?_, rfl⟩
    by_cases h : u ∈ Z
    · exact Or.inr h
    · exact Or.inl ⟨⟨u, h⟩, no_right hx h, rfl⟩

end CylindricalPortion
end Paper2
