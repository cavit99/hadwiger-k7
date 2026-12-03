module

public import Paper2.CrossedRuralRims
public import Paper2.RuralRimOrder

/-! Match an actual facial cycle with the returned inner rim. -/

@[expose] public section

namespace Paper2.RuralStrip.MarkedRimPair

open Set SimpleGraph OffsidePinwheel

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}
variable (P : MarkedRimPair D)

/-- The actual inner rim meets each marked rung at its inner foot. -/
theorem rung_contact_returned_inner (hom : D.Homogeneous) (j : Fin 154) (x : V)
    (hx : x ∈ walkVertices (P.rung j).walk)
    (hd : x ∈ P.F.middleRail D (P.rails 1) ∪ walkVertices (P.returns.path 1)) :
    x = (P.rung j).foot 1 := by
  by_contra! h
  rcases hd with hl | hr
  · by_cases h₀ : x = (P.rung j).foot 0
    · have hm : x ∈ P.F.middleRail D (P.rails 0) :=
        h₀.symm ▸ D.route_support_mono P.F.middleOrder (P.width j).le
          (P.after_inner j).le (P.before_inner j).le (P.rails 0) ((P.rung j).foot_mem 0)
      exact Set.disjoint_left.mp (D.route_disjoint P.F.middleOrder P.F.middleOrder
        (P.rails.injective.ne (by decide : (0 : Fin 2) ≠ 1))) hm hl
    · have hm : x ∈ walkVertices (D.route (P.width j).le (P.rails 1)) := by
        change x ∈ {z | z ∈ (D.route _ _).support}
        rw [← D.route_support_restrict P.F.middleOrder (P.width j).le
          (P.after_inner j).le (P.before_inner j).le]
        exact ⟨hl, (P.rung j).in_slab hx⟩
      exact (P.rung j).clean x hx h₀ h (P.rails 1) (by simp) hm
  · exact Set.disjoint_left.mp (P.rung_avoids_returns hom j 1) hx hr

/-- Once the facial cycle has been located on the opposite side of the
internal rungs, the second rim is forced by the straight return. -/
theorem ordered_rims_of_facial_cycle (hom : D.Homogeneous) (euler : BipartiteEulerBound)
    (planar : IsPlanar (delete G (range P.apices)))
    (back : G.Walk (D.contact P.F.innerRight (P.rails 0)) (D.contact P.F.innerLeft (P.rails 0)))
    (outerCycle : ((D.route P.F.middleOrder (P.rails 0)).append back).IsCycle)
    (outer_avoids_apex : Disjoint (walkVertices ((D.route P.F.middleOrder (P.rails 0)).append back))
      (range P.apices))
    (inner_disjoint : Disjoint (walkVertices ((D.route P.F.middleOrder (P.rails 0)).append back))
      (P.F.middleRail D (P.rails 1) ∪ walkVertices (P.returns.path 1)))
    (outer_contact : ∀ j x, x ∈ walkVertices (P.rung j).walk →
      x ∈ walkVertices ((D.route P.F.middleOrder (P.rails 0)).append back) → x = (P.rung j).foot 0) :
    ∃ R : OrderedRimPair P,
      R.rim 0 = (D.route P.F.middleOrder (P.rails 0)).append back ∧
      walkVertices (R.rim 1) = P.F.middleRail D (P.rails 1) ∪ walkVertices (P.returns.path 1) := by
  obtain ⟨back', cycle, support, _, apices⟩ := RuralStrip.ReturnFrame.straight_cycles_with_returns
    P.F P.rails (range P.apices) hom P.returns (P.returns_straight hom euler planar) P.moving P.apices_stationary
  let ret (s : Fin 2) : G.Walk (D.contact P.F.innerRight (P.rails s)) (D.contact P.F.innerLeft (P.rails s)) :=
    if h : s = 0 then back.copy (by rw [h]) (by rw [h]) else back' s
  have ret0 : ret 0 = back := by simp [ret]
  have ret1 : ret 1 = back' 1 := by simp [ret]
  have two_cases : ∀ s : Fin 2, s = 0 ∨ s = 1 := by decide
  let R : OrderedRimPair P := {
    back := ret
    cycle := by
      intro s
      rcases two_cases s with rfl | rfl
      · simpa only [ret0] using outerCycle
      · simpa only [ret1] using cycle 1
    disjoint := by rw [ret0, ret1, support]; exact inner_disjoint
    avoids_apices := by
      intro s
      rcases two_cases s with rfl | rfl
      · simpa only [ret0] using outer_avoids_apex
      · simpa only [ret1] using apices 1
    rung_contact := by
      intro j s
      rcases two_cases s with rfl | rfl
      · simpa only [ret0] using outer_contact j
      · rw [ret1, support]
        exact fun x => P.rung_contact_returned_inner hom j x }
  exact ⟨R, congrArg ((D.route P.F.middleOrder (P.rails 0)).append ·) ret0,
    (congrArg (fun w => walkVertices ((D.route P.F.middleOrder (P.rails 1)).append w)) ret1).trans (support 1)⟩

end Paper2.RuralStrip.MarkedRimPair
