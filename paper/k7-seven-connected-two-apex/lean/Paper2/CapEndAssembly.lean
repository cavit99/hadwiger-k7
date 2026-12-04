module

public import Paper2.CapEndShift

/-! Assemble the ordinary and stationary arms at one end of the cap. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph PathRailShifts

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}
variable {D : RailDecomp G q (n + 1)} {ρ : Fin t ↪ Fin q}
variable {a b c : Fin (n + 1)} {left : Bool} {A : Set V} {d : V}

abbrev newLeft (left : Bool) (a c : Fin (n+1)) := if left then c else a
abbrev newRight (left : Bool) (c b : Fin (n+1)) := if left then b else c
abbrev stripOld (left : Bool) (a b : Fin (n+1)) := if left then a else b
abbrev stripFixed (left : Bool) (a b : Fin (n+1)) := if left then b else a
abbrev shiftLeft (left : Bool) (a c : Fin (n+1)) := if left then a else c
abbrev shiftRight (left : Bool) (c b : Fin (n+1)) := if left then c else b

theorem new_window_pos (left : Bool) (hac : a < c) (hcb : c < b) :
    newLeft left a c < newRight left c b := by cases left <;> assumption

theorem shift_window_pos (left : Bool) (hac : a < c) (hcb : c < b) :
    shiftLeft left a c < shiftRight left c b := by cases left <;> assumption

theorem same_end_larger (left : Bool) (hac : a ≤ c) (hcb : c ≤ b) :
    a ≤ newLeft left a c ∧ newRight left c b ≤ b := by cases left <;> exact ⟨by first | exact le_rfl | assumption, by first | exact le_rfl | assumption⟩

theorem shift_window_in_larger (left : Bool) (hac : a ≤ c) (hcb : c ≤ b) :
    a ≤ shiftLeft left a c ∧ shiftRight left c b ≤ b := by cases left <;> exact ⟨by first | exact le_rfl | assumption, by first | exact le_rfl | assumption⟩

theorem original_portal (left : Bool) {x : V} (h : x ∈ range (D.stripEnd a b ρ)) :
    x ∈ D.cuts.decomposition.portal (stripOld left a b) ∨
      x ∈ D.cuts.decomposition.portal (stripFixed left a b) := by
  have h' := PortalCollars.portal_cases h
  cases left
  · exact h'.symm
  · exact h'

theorem shifted_portal (left : Bool) {x : V}
    (h : x ∈ range (D.stripEnd (newLeft left a c) (newRight left c b) ρ)) :
    x ∈ D.cuts.decomposition.portal c ∨ x ∈ D.cuts.decomposition.portal (stripFixed left a b) := by
  have h' := PortalCollars.portal_cases h
  cases left
  · exact h'.symm
  · exact h'

theorem shift_slab_meets_new_at_portal (left : Bool) {x : V}
    (h₁ : x ∈ D.cuts.slab (shiftLeft left a c) (shiftRight left c b))
    (h₂ : x ∈ D.cuts.slab (newLeft left a c) (newRight left c b)) :
    x ∈ D.cuts.decomposition.portal c := by
  cases left
  · exact portal_of_narrowed_slab h₂ h₁
  · exact portal_of_narrowed_slab h₁ h₂

theorem never_fixed_portal (left : Bool) (hom : D.Homogeneous) (hac : a < c) (hcb : c < b)
    {x : V} (h : x ∈ D.cuts.slab (shiftLeft left a c) (shiftRight left c b) \ D.stationaryVertices) :
    x ∉ D.cuts.decomposition.portal (stripFixed left a b) := by
  intro hp
  cases left
  · exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := b) hac)
      ⟨PortalCollars.portal_self_slab hp,h.2⟩ h
  · exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom (a := a) (d := b) hcb)
      h ⟨PortalCollars.portal_self_slab hp,h.2⟩

/-- Attach the two local collar arms. The unaffected old ends retain
their exact vertices in the shortened exterior. -/
theorem cross_of_end_shift {m : ℕ} {oldBoundary : Fin m ↪ V}
    (hom : D.Homogeneous) (hac : a < c) (hcb : c < b)
    (hA : A ⊆ D.stationaryVertices)
    (moving : ∀ i, ¬ D.Stationary (ρ i))
    (advance : ∀ i, D.contact (newLeft left a c) (ρ i) ≠ D.contact (newRight left c b) (ρ i))
    (X : RimCrossIn G oldBoundary (D.stripExteriorVertices (hab := (hac.trans hcb).le) ρ A))
    (cover : range (D.stripEnd a b ρ) ⊆ range oldBoundary)
    (ht : 2 ≤ t) (ordinary : ∀ i, i ≠ 3 → (X.ends i).val < t+t)
    (onLeft : left = shiftToLeft t X.ends)
    (dStat : d ∈ D.stationaryVertices) (dEnd : oldBoundary (X.ends 3) = d)
    (s bottom far : Fin t)
    (C : EndShift D ρ (shiftLeft left a c) (shiftRight left c b) (stripOld left a b) c
      d s bottom far (shift_window_pos left hac hcb).le)
    (moveOrigin : ∀ i, i ≠ 3 → shifts t X.ends i → oldBoundary (X.ends i) = D.contact (stripOld left a b) (ρ s))
    (moveEnd : ∀ i, i ≠ 3 → shifts t X.ends i →
      (PortalOrder.ordinary (new_window_pos left hac hcb).le advance).boundary
        (relocatedEnd t ht X.ends ordinary i) = D.contact c (ρ bottom))
    (farEnd : (PortalOrder.ordinary (new_window_pos left hac hcb).le advance).boundary
      (relocatedEnd t ht X.ends ordinary 3) = D.contact c (ρ far))
    (fixedEnd : ∀ i, i ≠ 3 → ¬ shifts t X.ends i →
      oldBoundary (X.ends i) ∈ D.cuts.decomposition.portal (stripFixed left a b) ∧
      oldBoundary (X.ends i) = (PortalOrder.ordinary (new_window_pos left hac hcb).le advance).boundary
        (relocatedEnd t ht X.ends ordinary i)) :
    Nonempty (RimCrossIn G (PortalOrder.ordinary (new_window_pos left hac hcb).le advance).boundary
      (D.stripExteriorVertices (hab := (new_window_pos left hac hcb).le) ρ A)) := by
  classical
  let E := PortalOrder.ordinary (new_window_pos left hac hcb).le advance
  let hab := (hac.trans hcb).le
  let hs := (shift_window_pos left hac hcb).le
  let hw := (new_window_pos left hac hcb).le
  let new := relocatedEnd t ht X.ends ordinary
  let start (i : Fin 4) := oldBoundary (X.ends i)
  let finish (i : Fin 4) := E.boundary (new i)
  have inj : Function.Injective start := oldBoundary.injective.comp X.ordered.injective
  let arm (i : Fin 4) : G.Walk (start i) (finish i) :=
    if he : i = 3 then C.farArm.copy (by subst i; exact dEnd.symm) (by subst i; exact farEnd.symm)
    else if hm : shifts t X.ends i then
      C.bottomArm.copy (moveOrigin i he hm).symm (moveEnd i he hm).symm
    else Walk.nil.copy rfl (fixedEnd i he hm).2
  have far_walk (i : Fin 4) (he : i = 3) : walkVertices (arm i) = walkVertices C.farArm := by
    ext x
    change x ∈ (arm i).support ↔ x ∈ C.farArm.support
    simp only [arm,dite_eq_left he,Walk.support_copy]
  have bottom_walk (i : Fin 4) (he : i ≠ 3) (hm : shifts t X.ends i) :
      walkVertices (arm i) = walkVertices C.bottomArm := by
    ext x
    change x ∈ (arm i).support ↔ x ∈ C.bottomArm.support
    simp only [arm,dite_eq_right he,dite_eq_left hm,Walk.support_copy]
  have fixed_walk (i : Fin 4) (he : i ≠ 3) (hm : ¬ shifts t X.ends i) :
      walkVertices (arm i) = {start i} := by
    ext x
    change x ∈ (arm i).support ↔ x = start i
    simp only [arm,dite_eq_right he,dite_eq_right hm,Walk.support_copy,Walk.support_nil,List.mem_singleton]
  have fixed_hits (i : Fin 4) (he : i ≠ 3) (hm : ¬ shifts t X.ends i)
      {x : V} (hx : x ∈ walkVertices (arm i)) : x = start i :=
    Set.mem_singleton_iff.mp (fixed_walk i he hm ▸ hx)
  have narrow_inclusion := same_end_larger left hac.le hcb.le
  have shift_inclusion := shift_window_in_larger left hac.le hcb.le
  have include_shift := component_mono (D := D) ρ hab hs shift_inclusion.1 shift_inclusion.2
  have shiftClean : Disjoint (D.advancingSectionVertices hs ρ) D.stationaryVertices :=
    D.advancingSectionVertices_avoids_stationary hs ρ moving
  have domain (i : Fin 4) : walkVertices (arm i) ⊆ insert (start i) (D.advancingSectionVertices hs ρ) := by
    intro x hx
    by_cases he : i = 3
    · have heq : start i = d := he ▸ dEnd
      rw [heq]
      exact C.farInside (far_walk i he ▸ hx)
    · by_cases hm : shifts t X.ends i
      · exact Or.inr (C.bottomInside (bottom_walk i he hm ▸ hx))
      · exact Or.inl (fixed_hits i he hm hx)
  have not_other {x : V} (hx : x ∈ D.advancingSectionVertices hs ρ) :
      x ∉ D.cuts.decomposition.portal (stripFixed left a b) :=
    never_fixed_portal left hom hac hcb
      ⟨D.advancingSectionVertices_within hs ρ hx,Set.disjoint_left.mp shiftClean hx⟩
  have old_hits (i : Fin 4) (x : V) (hx : x ∈ walkVertices (arm i))
      (hp : x ∈ range (D.stripEnd a b ρ)) : x = start i := by
    by_cases he : i = 3
    · rcases domain i hx with hx | hv
      · exact hx
      · rcases original_portal left hp with hl | hr
        · have dstart : start i = d := he ▸ dEnd
          by_contra hn
          exact C.farOld x (far_walk i he ▸ hx) (dstart ▸ hn) hl
        · exact (not_other hv hr).elim
    · by_cases hm : shifts t X.ends i
      · rcases original_portal left hp with hl | hr
        · exact (C.bottomOld x (bottom_walk i he hm ▸ hx) hl).trans (moveOrigin i he hm).symm
        · exact (not_other (C.bottomInside (bottom_walk i he hm ▸ hx)) hr).elim
      · exact fixed_hits i he hm hx
  have new_hits (i : Fin 4) (x : V) (hx : x ∈ walkVertices (arm i))
      (hp : x ∈ range (D.stripEnd (newLeft left a c) (newRight left c b) ρ)) : x = finish i := by
    have hxNew : x ∈ D.advancingSectionVertices hw ρ := by
      obtain ⟨k,rfl⟩ := hp
      exact D.stripEnd_mem ρ k
    have not_d : x ≠ d := fun h => Set.disjoint_left.mp
      (D.advancingSectionVertices_avoids_stationary hw ρ moving) hxNew (h.symm ▸ dStat)
    by_cases he : i = 3
    · have hds : start i = d := he ▸ dEnd
      have hlocal := (domain i hx).resolve_left (hds.symm ▸ not_d)
      rcases shifted_portal left hp with hl | hr
      · exact (C.farFresh x (far_walk i he ▸ hx) not_d hl).trans (he ▸ farEnd.symm)
      · exact (not_other hlocal hr).elim
    · by_cases hm : shifts t X.ends i
      · rcases shifted_portal left hp with hl | hr
        · exact (C.bottomFresh x (bottom_walk i he hm ▸ hx) hl).trans (moveEnd i he hm).symm
        · exact (not_other (C.bottomInside (bottom_walk i he hm ▸ hx)) hr).elim
      · exact (Set.mem_singleton_iff.mp (fixed_walk i he hm ▸ hx)).trans (fixedEnd i he hm).2
  have retained (i : Fin 4) (hp : start i ∈ range (D.stripEnd (newLeft left a c) (newRight left c b) ρ)) :
      start i = finish i := new_hits i _ (arm i).start_mem_support hp
  have startOutside (i : Fin 4) : start i ∈ D.stripExteriorVertices (hab := hab) ρ A := by
    have h (s : Fin 2) (side : Bool) : start (crossRank s side) ∈
        D.stripExteriorVertices (hab := hab) ρ A := by
      cases side
      · exact X.inside s (X.path s).start_mem_support
      · exact X.inside s (X.path s).end_mem_support
    fin_cases i
    · exact h 0 false
    · exact h 1 false
    · exact h 0 true
    · exact h 1 true
  have armsInside (i : Fin 4) : walkVertices (arm i) ⊆ D.stripExteriorVertices (hab := hw) ρ A := by
    intro x hx
    refine ⟨fun h => ?_,?_⟩
    · by_cases hEq : x = start i
      · exact (exterior_subset_shortened hom hab hw narrow_inclusion.1 narrow_inclusion.2 moving
          (hEq.symm ▸ startOutside i)).1 h
      · have hLocal := (domain i hx).resolve_left hEq
        have hport := shift_slab_meets_new_at_portal left
          (D.advancingSectionVertices_within hs ρ hLocal) (D.advancingSectionVertices_within hw ρ h.1)
        by_cases he : i = 3
        · have hd : start i = d := he ▸ dEnd
          have hf := C.farFresh x (far_walk i he ▸ hx) (hd ▸ hEq) hport
          exact h.2 (by
            cases left
            · exact ⟨.inr far,hf.symm⟩
            · exact ⟨.inl far.rev,by simpa [RailDecomp.stripEnd,newLeft] using hf.symm⟩)
        · by_cases hm : shifts t X.ends i
          · have hb := C.bottomFresh x (bottom_walk i he hm ▸ hx) hport
            exact h.2 (by
              cases left
              · exact ⟨.inr bottom,hb.symm⟩
              · exact ⟨.inl bottom.rev,by simpa [RailDecomp.stripEnd,newLeft] using hb.symm⟩)
          · exact hEq (fixed_hits i he hm hx)
    · exact (domain i hx).elim (fun h => h.symm ▸ (startOutside i).2)
        (fun h hm => Set.disjoint_left.mp shiftClean h (hA hm))
  have armPair : Pairwise (fun i j => Disjoint (walkVertices (arm i)) (walkVertices (arm j))) := by
    intro i j ne
    apply Set.disjoint_left.mpr
    intro x hi hj
    have fixedBlocks (k l : Fin 4) (hn : k ≠ l) (hk : k ≠ 3) (hs : ¬ shifts t X.ends k)
        (hx : x ∈ walkVertices (arm k)) (hy : x ∈ walkVertices (arm l)) : False := by
      have he : x = start k := fixed_hits k hk hs hx
      rcases domain l hy with hc | hc
      · exact hn (inj (he.symm.trans hc))
      · exact not_other hc (he.symm ▸ (fixedEnd k hk hs).1)
    by_cases h₀ : i = 3
    · have h₁ : j ≠ 3 := fun e => ne (h₀.trans e.symm)
      by_cases hshift : shifts t X.ends j
      · exact Set.disjoint_left.mp C.disjoint (bottom_walk j h₁ hshift ▸ hj) (far_walk i h₀ ▸ hi)
      · exact fixedBlocks j i ne.symm h₁ hshift hj hi
    · by_cases h₁ : j = 3
      · by_cases hshift : shifts t X.ends i
        · exact Set.disjoint_left.mp C.disjoint (bottom_walk i h₀ hshift ▸ hi) (far_walk j h₁ ▸ hj)
        · exact fixedBlocks i j ne h₀ hshift hi hj
      · by_cases hi' : shifts t X.ends i
        · by_cases hj' : shifts t X.ends j
          · exact ne (unique_shift X.ordered h₀ h₁ hi' hj')
          · exact fixedBlocks j i ne.symm h₁ hj' hj hi
        · exact fixedBlocks i j ne h₀ hi' hi hj
  let R := CrossRelocation.of_shortened hom hab hw narrow_inclusion.1 narrow_inclusion.2 moving
    advance X cover left new (onLeft.symm ▸ relocatedEnd_order ht X.ends X.ordered ordinary)
    arm armPair armsInside
    (fun i => (domain i).trans (Set.insert_subset_insert include_shift)) old_hits new_hits retained
  exact ⟨R.cross⟩

end Paper2.CapModels
