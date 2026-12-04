module

public import Paper2.RuralSectorBoundary
public import Paper2.RuralFacialRims
public import Paper2.ClawExteriorFan
public import Paper2.PlaneEmbeddingTransport

/-! A stationary apex with only facial neighbours is drawn in that face. -/

public section

namespace Paper2.RuralStrip

open Set SimpleGraph GraphMinor

variable {V : Type} {G : SimpleGraph V}

/-- Restore one deleted vertex as an exterior star over a Jordan boundary. -/
theorem restore_facial_vertex [Finite V] {A : Set V} {z : V}
    (E : HP25.PlaneEmbedding G Aᶜ) (F : Set ℂ) (jordan : Surface.IsOArc F)
    (inside : E.U ⊆ Surface.closedInner F)
    (facial : ∀ x ∉ A, G.Adj z x → E.pt x ∈ F) :
    IsPlanar (delete G (A \ {z})) := by
  classical
  let X : Set V := {x | x ∉ A ∧ G.Adj z x}
  obtain ⟨E', hDisc, hX⟩ := ClawDrawing.reparametrise_closed_side (T := X)
    E jordan inside (fun _ h => facial _ h.1 h.2)
  let J := delete G A
  let W := Aᶜ
  let incl : ↥(univ : Set W) → V := fun x => x.val.val
  have hinj : Function.Injective incl := fun _ _ h => Subtype.ext (Subtype.ext h)
  have hp (x : ↥(univ : Set W)) : incl x ∈ Aᶜ := x.val.property
  have he (x y : ↥(univ : Set W)) (adj : J.Adj x.val y.val) : G.Adj (incl x) (incl y) := adj
  let K : HP25.PlaneEmbedding J univ := PlaneEmbeddingTransport.onSupport E' incl hinj hp he
  have Kdisc : K.U ⊆ {w : ℂ | ‖w‖ ≤ 1} :=
    (PlaneEmbeddingTransport.onSupport_U_subset E' incl hinj hp he).trans hDisc
  let ends : Set W := {x | G.Adj z x.val}
  have hEnds (x : W) (hx : x ∈ ends) : ‖K.pt x‖ = 1 := by
    have eq : K.pt x = E'.pt x.val := PlaneEmbeddingTransport.point_eq E' incl x (mem_univ _)
    rw [eq]
    exact hX x.val ⟨x.property, hx⟩
  obtain ⟨fan⟩ := ClawDrawing.planar_exterior_fan K Kdisc ends hEnds
  let S := A \ {z}
  let H := delete G S
  let j (x : ↥(univ : Set ↥Sᶜ)) : W ⊕ Unit :=
    if h : x.val.val ∈ A then .inr () else .inl ⟨x.val.val, h⟩
  have eq_z (x : ↥(univ : Set ↥Sᶜ)) (h : x.val.val ∈ A) : x.val.val = z := by
    by_contra hne
    exact x.val.property ⟨h, hne⟩
  have h_j : Function.Injective j := by
    intro x y he
    by_cases hx : x.val.val ∈ A <;> by_cases hy : y.val.val ∈ A
    · exact Subtype.ext (Subtype.ext ((eq_z x hx).trans (eq_z y hy).symm))
    · simp [j, hx, hy] at he
    · simp [j, hx, hy] at he
    · simp [j, hx, hy] at he
      exact Subtype.ext (Subtype.ext he)
  have h_e (x y : ↥(univ : Set ↥Sᶜ)) (adj : H.Adj x.val y.val) :
      (ClawAugmentation.exteriorFan J ends).Adj (j x) (j y) := by
    change G.Adj x.val.val y.val.val at adj
    unfold j
    by_cases hx : x.val.val ∈ A <;> by_cases hy : y.val.val ∈ A
    · exact (adj.ne ((eq_z x hx).trans (eq_z y hy).symm)).elim
    · rw [dite_eq_left hx, dite_eq_right hy]
      change G.Adj z y.val.val
      exact (eq_z x hx) ▸ adj
    · rw [dite_eq_right hx, dite_eq_left hy]
      change G.Adj z x.val.val
      exact (eq_z y hy) ▸ adj.symm
    · rw [dite_eq_right hx, dite_eq_right hy]
      exact adj
  exact ⟨PlaneEmbeddingTransport.onSupport fan j h_j (fun _ => mem_univ _) h_e⟩

namespace OrderedRimPair

variable {q n : ℕ} {D : RailDecomp G q (n + 1)} {P : MarkedRimPair D}
variable (R : OrderedRimPair P) {E : HP25.PlaneEmbedding G (range P.apices)ᶜ}

/-- If one of the stationary apices has all its retained neighbours on
the facial cycle, deleting only the other two makes the graph planar. -/
theorem two_apex_of_facial_neighbours [Finite V] (hom : D.Homogeneous)
    (inside : E.U ⊆ Surface.closedInner (R.facialCurve E))
    (i : Fin 3) (facial : ∀ x ∉ range P.apices, G.Adj (P.apices i) x → x ∈ walkVertices (R.rim 0)) :
    IsTwoApex G := by
  have jordan : Surface.IsOArc (R.facialCurve E) := (R.drawn_rim_cut hom 0 E inside).1
  have pt_on_face (x : V) (hx : x ∉ range P.apices) (hadj : G.Adj (P.apices i) x) :
      E.pt x ∈ R.facialCurve E :=
    DrawnPath.pt_mem_lines E (R.rim 0) (Walk.not_nil_iff_lt_length.mp (R.isCycle 0).not_nil)
      (fun _ h => Set.disjoint_left.mp (R.avoids_apices 0) h) (facial x hx hadj)
  have hcard : (range P.apices).ncard = 3 := by
    rw [Set.ncard_range_of_injective P.apices.injective, Nat.card_fin]
  have count : (range P.apices \ {P.apices i}).ncard ≤ 2 := by
    rw [Set.ncard_sdiff_singleton_of_mem (mem_range_self i), hcard]
  exact ⟨range P.apices \ {P.apices i}, count,
    restore_facial_vertex E (R.facialCurve E) jordan inside pt_on_face⟩

/-- Close both rural outcomes from the facial cycle and its connected
complement. -/
theorem two_apex_of_facial_disc [Finite V] (hom : D.Homogeneous)
    (inside : E.U ⊆ Surface.closedInner (R.facialCurve E))
    (conn : (G.induce (walkVertices (R.rim 0) ∪ range P.apices)ᶜ).Connected)
    (no_minor : ¬ HasK7Minor G) : IsTwoApex G := by
  classical
  by_cases h : ∃ i, ∀ x ∉ range P.apices, G.Adj (P.apices i) x → x ∈ walkVertices (R.rim 0)
  · obtain ⟨i, hi⟩ := h
    exact R.two_apex_of_facial_neighbours hom inside i hi
  · have offFace (i : Fin 3) :
        ∃ x ∉ walkVertices (R.rim 0) ∪ range P.apices, G.Adj (P.apices i) x := by
      by_contra! hn
      apply h
      refine ⟨i, fun x hx hadj => ?_⟩
      by_contra hc
      exact hn x (fun hm => hm.elim hc hx) hadj
    exact (no_minor (R.hasK7Minor_of_facial_disc hom inside conn offFace)).elim

end OrderedRimPair

namespace MarkedRimPair

variable {q n : ℕ} {D : RailDecomp G q (n + 1)} (P : MarkedRimPair D)

/-- Close the rural case from the literal facial walk in the glued drawing.
The return pairing and the seven sector regions are derived internally. -/
theorem two_apex_of_facial_cycle [Finite V] (hom : D.Homogeneous) (euler : BipartiteEulerBound)
    (E : HP25.PlaneEmbedding G (range P.apices)ᶜ)
    (back : G.Walk (D.contact P.F.innerRight (P.rails 0)) (D.contact P.F.innerLeft (P.rails 0)))
    (cyc : ((D.route P.F.middleOrder (P.rails 0)).append back).IsCycle)
    (inside : let c := (D.route P.F.middleOrder (P.rails 0)).append back
      E.U ⊆ Surface.closedInner (DrawnPath.lines E c c.length))
    (outer_retained : Disjoint (walkVertices ((D.route P.F.middleOrder (P.rails 0)).append back))
      (range P.apices))
    (inner_disjoint : Disjoint (walkVertices ((D.route P.F.middleOrder (P.rails 0)).append back))
      (P.F.middleRail D (P.rails 1) ∪ walkVertices (P.returns.path 1)))
    (outer_contact : ∀ j x, x ∈ walkVertices (P.rung j).walk →
      x ∈ walkVertices ((D.route P.F.middleOrder (P.rails 0)).append back) → x = (P.rung j).foot 0)
    (conn : (G.induce (walkVertices ((D.route P.F.middleOrder (P.rails 0)).append back) ∪
      range P.apices)ᶜ).Connected)
    (no_minor : ¬ HasK7Minor G) : IsTwoApex G := by
  let incl : ↥(univ : Set ↥(range P.apices)ᶜ) → V := fun x => x.val.val
  have planar : IsPlanar (delete G (range P.apices)) :=
    ⟨PlaneEmbeddingTransport.onSupport E incl (fun _ _ h => Subtype.ext (Subtype.ext h))
      (fun x => x.val.property) (fun _ _ h => h)⟩
  obtain ⟨R, hC, _⟩ := P.ordered_rims_of_facial_cycle hom euler planar back cyc outer_retained
    inner_disjoint outer_contact
  have geometry : E.U ⊆ Surface.closedInner (R.facialCurve E) := by
    rw [OrderedRimPair.facialCurve, hC]
    exact inside
  exact R.two_apex_of_facial_disc hom geometry (hC.symm ▸ conn) no_minor

end MarkedRimPair

end Paper2.RuralStrip
