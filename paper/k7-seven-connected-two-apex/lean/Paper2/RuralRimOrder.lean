module

public import Paper2.RuralMarkedRims
public import Paper2.RuralCycleCuts

/-! The marked rim vertices occur in their slab order along the two cyclic rims. -/

@[expose] public section

namespace Paper2.RuralStrip

open Set SimpleGraph OffsidePinwheel

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}

/-- The facial cycle on the first rail and the returned cycle on the
second, each starting with its actual middle rail. -/
structure OrderedRimPair (P : MarkedRimPair D) where
  back : ∀ s, G.Walk (D.contact P.F.innerRight (P.rails s)) (D.contact P.F.innerLeft (P.rails s))
  cycle : ∀ s, ((D.route P.F.middleOrder (P.rails s)).append (back s)).IsCycle
  disjoint : Disjoint
    (walkVertices ((D.route P.F.middleOrder (P.rails 0)).append (back 0)))
    (walkVertices ((D.route P.F.middleOrder (P.rails 1)).append (back 1)))
  avoids_apices : ∀ s, Disjoint
    (walkVertices ((D.route P.F.middleOrder (P.rails s)).append (back s))) (range P.apices)
  rung_contact : ∀ j s x, x ∈ walkVertices (P.rung j).walk →
    x ∈ walkVertices ((D.route P.F.middleOrder (P.rails s)).append (back s)) → x = (P.rung j).foot s

namespace OrderedRimPair

variable {P : MarkedRimPair D} (R : OrderedRimPair P)

noncomputable def rim (s : Fin 2) : G.Walk (D.contact P.F.innerLeft (P.rails s)) (D.contact P.F.innerLeft (P.rails s)) :=
  (D.route P.F.middleOrder (P.rails s)).append (R.back s)

theorem isCycle (s : Fin 2) : (R.rim s).IsCycle := R.cycle s

noncomputable def position (s : Fin 2) (x : V) : ℕ :=
  D.vertexPosition (P.rails s) x - D.position (P.rails s) P.F.innerLeft

variable (P) in
noncomputable def footPos (s : Fin 2) (j : Fin 154) : ℕ :=
  position (P := P) s ((P.rung j).foot s)

variable (P) in
noncomputable def markPos (j : Fin 154) : ℕ :=
  position (P := P) 0 (P.mark j)

private theorem foot_lt_right (hom : D.Homogeneous) (s : Fin 2) (j : Fin 154) :
    D.vertexPosition (P.rails s) ((P.rung j).foot s) < D.position (P.rails s) P.F.innerRight := by
  classical
  have bounds := D.vertexPosition_bounds (P.width j).le (P.rails s) ((P.rung j).foot_mem s)
  refine bounds.2.1.trans_lt (lt_of_le_of_ne (D.ordered _ (P.before_inner j).le) fun he => ?_)
  apply RailDecomp.neq_of_not_stationary hom (P.before_inner j) (P.moving s)
  rw [← D.getVert_position, ← D.getVert_position, he]

private theorem foot_ge_left (s : Fin 2) (j : Fin 154) :
    D.position (P.rails s) P.F.innerLeft ≤ D.vertexPosition (P.rails s) ((P.rung j).foot s) := by
  classical
  exact (D.ordered _ (P.after_inner j).le).trans
    (D.vertexPosition_bounds (P.width j).le (P.rails s) ((P.rung j).foot_mem s)).1

private theorem at_position_lt (s : Fin 2) {x : V}
    (hl : D.position (P.rails s) P.F.innerLeft ≤ D.vertexPosition (P.rails s) x)
    (hr : D.vertexPosition (P.rails s) x < D.position (P.rails s) P.F.innerRight) :
    position (P := P) s x < (D.route P.F.middleOrder (P.rails s)).length := by
  classical
  rw [RailDecomp.route_length]
  unfold position
  omega

private theorem getVert_at_position (s : Fin 2) {x : V}
    (hx : (D.rail (P.rails s)).walk.getVert (D.vertexPosition (P.rails s) x) = x)
    (hl : D.position (P.rails s) P.F.innerLeft ≤ D.vertexPosition (P.rails s) x)
    (hr : D.vertexPosition (P.rails s) x < D.position (P.rails s) P.F.innerRight) :
    (R.rim s).getVert (position (P := P) s x) = x := by
  classical
  rw [rim, Walk.getVert_append, ite_eq_left (at_position_lt s hl hr)]
  rw [position, D.route_getVert P.F.middleOrder (P.rails s) (Nat.sub_le_sub_right hr.le _),
    Nat.add_sub_of_le hl]
  exact hx

theorem getVert_foot (hom : D.Homogeneous) (s : Fin 2) (j : Fin 154) :
    (R.rim s).getVert (footPos P s j) = (P.rung j).foot s := by
  classical
  apply R.getVert_at_position s
  · exact (D.vertexPosition_bounds (P.width j).le (P.rails s) ((P.rung j).foot_mem s)).2.2
  · exact foot_ge_left s j
  · exact foot_lt_right hom s j

theorem foot_lt (hom : D.Homogeneous) (s : Fin 2) (j : Fin 154) :
    footPos P s j < (R.rim s).length := by
  classical
  have h := at_position_lt (P := P) s (foot_ge_left s j) (foot_lt_right hom s j)
  exact h.trans_le (by rw [rim, Walk.length_append]; exact Nat.le_add_right _ _)

theorem foot_order (hom : D.Homogeneous) (s : Fin 2) : StrictMono (footPos P s) := by
  classical
  intro i j hij
  have hgap := P.separated hij
  have ix := D.vertexPosition_bounds (P.width i).le (P.rails s) ((P.rung i).foot_mem s)
  have jx := D.vertexPosition_bounds (P.width j).le (P.rails s) ((P.rung j).foot_mem s)
  have hlt : D.position (P.rails s) (P.right i) < D.position (P.rails s) (P.left j) := by
    refine lt_of_le_of_ne (D.ordered _ hgap.le) (fun he => ?_)
    apply RailDecomp.neq_of_not_stationary hom hgap (P.moving s)
    rw [← D.getVert_position, ← D.getVert_position, he]
  have hl := foot_ge_left (P := P) s i
  unfold footPos position
  omega

private theorem mark_bounds (j : Fin 154) :
    D.position (P.rails 0) P.F.innerLeft ≤ D.vertexPosition (P.rails 0) (P.mark j) ∧
    D.vertexPosition (P.rails 0) (P.mark j) ≤ D.position (P.rails 0) P.F.innerRight ∧
    (D.rail (P.rails 0)).walk.getVert (D.vertexPosition (P.rails 0) (P.mark j)) = P.mark j :=
  D.vertexPosition_bounds P.F.middleOrder (P.rails 0) (P.mark_on_rim j)

theorem mark_before_foot (j : Fin 154) : markPos P j < footPos P 0 j := by
  classical
  have hl := (mark_bounds (P := P) j).1
  have h := P.mark_before j
  unfold markPos footPos position
  omega

theorem mark_after_foot {i j : Fin 154} (hij : i < j) : footPos P 0 i < markPos P j := by
  classical
  have hl := foot_ge_left (P := P) 0 i
  have h := P.mark_after hij
  unfold markPos footPos position
  omega

theorem mark_order : StrictMono (markPos P) :=
  fun _ _ h => (mark_before_foot _).trans (mark_after_foot h)

theorem getVert_mark (hom : D.Homogeneous) (j : Fin 154) : (R.rim 0).getVert (markPos P j) = P.mark j :=
  R.getVert_at_position 0 (mark_bounds j).2.2 (mark_bounds j).1
    ((P.mark_before j).trans (foot_lt_right hom 0 j))

theorem mark_lt (hom : D.Homogeneous) (j : Fin 154) : markPos P j < (R.rim 0).length :=
  (mark_before_foot j).trans (R.foot_lt hom 0 j)

end OrderedRimPair

end Paper2.RuralStrip
