module

public import Paper2.RuralReturnedRails

/-! Many ordered marks and rungs on the actual extreme-rail pair. -/

@[expose] public section

namespace Paper2.RuralStrip

open Set SimpleGraph OffsidePinwheel

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}

/-- Twenty marked blocks per sector, with a separate boundary block at
each end. Marks lie on the extreme rail; both feet of the corresponding
rung lie on the two selected rails. -/
structure MarkedRimPair (D : RailDecomp G q (n + 1)) where
  F : Paper2.ReturnFrame q (n + 1)
  rails : Fin 2 ↪ Fin q
  moving : ∀ i, ¬ D.Stationary (rails i)
  apices : Fin 3 ↪ V
  apices_stationary : range apices ⊆ D.stationaryVertices
  returns : ReturnFrame.ReturnedPair (D := D) F rails (range apices)
  left : Fin 154 → Fin (n + 1)
  right : Fin 154 → Fin (n + 1)
  width : ∀ j, left j < right j
  after_inner : ∀ j, F.innerLeft < left j
  before_inner : ∀ j, right j < F.innerRight
  separated : ∀ ⦃i j⦄, i < j → right i < left j
  rung : ∀ j, SlabRung D (width j).le rails
  mark : Fin 154 → V
  mark_on_rim : ∀ j, mark j ∈ F.middleRail D (rails 0)
  mark_sees : ∀ i j, G.Adj (apices i) (mark j)
  mark_before : ∀ j, D.vertexPosition (rails 0) (mark j) <
    D.vertexPosition (rails 0) ((rung j).foot 0)
  mark_after : ∀ ⦃i j⦄, i < j → D.vertexPosition (rails 0) ((rung i).foot 0) <
    D.vertexPosition (rails 0) (mark j)

namespace MarkedRimPair

variable {D : RailDecomp G q (n + 1)} (P : MarkedRimPair D)

theorem rungs_disjoint (hom : D.Homogeneous) :
    Pairwise fun i j => Disjoint (walkVertices (P.rung i).walk) (walkVertices (P.rung j).walk) := by
  have h {i j : Fin 154} (hij : i < j) :
      Disjoint (walkVertices (P.rung i).walk) (walkVertices (P.rung j).walk) :=
    hom.support_disjoint_of_gap (P.separated hij) (P.rung i).in_slab (P.rung j).in_slab
      ((P.rung i).avoids_stationary P.moving (empty_subset _))
      ((P.rung j).avoids_stationary P.moving (empty_subset _))
  intro i j hne
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact h hlt
  · exact (h hlt).symm

theorem rung_avoids_returns (hom : D.Homogeneous) (j : Fin 154) (s : Fin 2) :
    Disjoint (walkVertices (P.rung j).walk) (walkVertices (P.returns.path s)) :=
  ReturnFrame.rung_disjoint_return P.F P.rails (range P.apices) hom P.returns P.moving
    (P.after_inner j) (P.before_inner j) (P.rung j) s

theorem straight_cycles (hom : D.Homogeneous) (straight : P.returns.crossed = false) :
    ∃ C : ∀ s, G.Walk (D.contact P.F.innerLeft (P.rails s)) (D.contact P.F.innerLeft (P.rails s)),
      (∀ s, (C s).IsCycle) ∧
      (∀ s, walkVertices (C s) = P.F.middleRail D (P.rails s) ∪ walkVertices (P.returns.path s)) ∧
      (Pairwise fun s t => Disjoint (walkVertices (C s)) (walkVertices (C t))) ∧
      ∀ s, Disjoint (walkVertices (C s)) (range P.apices) :=
  ReturnFrame.straight_cycles P.F P.rails (range P.apices) hom P.returns straight P.moving P.apices_stationary

end MarkedRimPair

end Paper2.RuralStrip

namespace Paper2.GroupedRailSections

open Set SimpleGraph OffsidePinwheel RuralStrip SectionRailBoundary

variable {V : Type} [Finite V] {G : SimpleGraph V} {q n m g t w : ℕ}

/-- Select the 154 actual marks and rungs used for the seven rural
sectors, and obtain both returns after deleting the stationary triple. -/
theorem marked_rim_pair_of_frequent_triple
    (D : GroupedRailSections G q n m g) (hconn : IsSevenConnected G)
    (hq : q ≤ w) (ht : 2 ≤ t) (ρ : Fin t ↪ Fin q)
    (moving : ∀ i, ¬ D.fine.Stationary (ρ i)) (j₀ : Fin n)
    (next : ∀ r s, railLinearNext r s → D.fine.BridgeAdjacent j₀.castSucc_le_succ (ρ r) (ρ s))
    (start : ℕ) (hfit : start + cleanSectionCount w ≤ m) (side : Fin 2) (u v z : Fin q)
    {blocks : ℕ} (lo hi : Fin blocks → Fin (m + 1)) (active : Finset (Fin blocks))
    (freq : pathBlockFrequency w < active.card)
    (bounds : ∀ j, start + 1 + sectionGroupSize w ≤ (lo j).val ∧
      (hi j).val + sectionGroupSize w + 1 ≤ start + cleanSectionCount w)
    (width : ∀ j, (hi j).val = (lo j).val + pathBlockLength t)
    (gap : ∀ ⦃j k⦄, j < k → (hi j).val + pathBlockLength t ≤ (lo k).val)
    (marked : ∀ j ∈ active, ∀ h : lo j < hi j,
      PathBlockMark.realized D.grouped h ρ ht (.inr (side, u, v, z))) :
    ∃ M : MarkedRimPair D.grouped, M.rails 0 = ρ (sideRail ht side) ∧
      M.apices 0 = D.grouped.contact 0 u ∧ M.apices 1 = D.grouped.contact 0 v ∧
      M.apices 2 = D.grouped.contact 0 z ∧
      M.F.outerLeft.val = start + 1 ∧ M.F.outerRight.val = start + cleanSectionCount w - 1 := by
  classical
  let P := D.grouped
  have hg : 2 * q + 5 ≤ sectionGroupSize w := by
    unfold sectionGroupSize
    have hpow : w + 2 ≤ (w + 2) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  have he : 5 ≤ pathBlockLength t := by unfold pathBlockLength; omega
  have hcard : 154 ≤ active.card := by
    have hb : 10 ^ 4 ≤ pathBlockFrequency w := Nat.le_mul_of_pos_right _ (by positivity)
    omega
  let pick : Fin 154 ↪o Fin blocks := (Fin.castLEOrderEmb hcard).trans (active.orderEmbOfFin rfl)
  have hpick (j : Fin 154) : pick j ∈ active := active.orderEmbOfFin_mem rfl (Fin.castLE hcard j)
  have hwidth (j : Fin 154) : lo (pick j) < hi (pick j) := by
    change (lo (pick j)).val < (hi (pick j)).val
    rw [width]
    omega
  have H (j : Fin 154) :
      ∃ x, u ≠ v ∧ u ≠ z ∧ v ≠ z ∧ P.Stationary u ∧ P.Stationary v ∧ P.Stationary z ∧
        G.Adj x (P.contact 0 u) ∧ G.Adj x (P.contact 0 v) ∧ G.Adj x (P.contact 0 z) ∧
        x ∈ walkVertices (P.route (hwidth j).le (ρ (sideRail ht side))) := by
    obtain ⟨x, _, _, h⟩ := marked (pick j) (hpick j) (hwidth j)
    exact ⟨x, h⟩
  obtain ⟨_, huv, huz, hvz, hu, hv, hz, _⟩ := H 0
  let labels : Fin 3 ↪ Fin q :=
    ⟨fun j => if j.val = 0 then u else if j.val = 1 then v else z, by
      intro i j h
      fin_cases i <;> fin_cases j <;> try rfl
      · exact (huv h).elim
      · exact (huz h).elim
      · exact (huv h.symm).elim
      · exact (hvz h).elim
      · exact (huz h.symm).elim
      · exact (hvz h.symm).elim⟩
  let A := labels.trans ⟨P.contact 0, P.contact_injective 0⟩
  have hstat : range A ⊆ P.stationaryVertices := by
    rintro _ ⟨i, rfl⟩
    fin_cases i
    · exact ⟨u, hu, rfl⟩
    · exact ⟨v, hv, rfl⟩
    · exact ⟨z, hz, rfl⟩
  let y : Fin t := ⟨if side.val = 0 then 1 else t - 2, by split <;> omega⟩
  have adj : D.fine.BridgeAdjacent j₀.castSucc_le_succ (ρ (sideRail ht side)) (ρ y) := by
    fin_cases side
    · exact next (sideRail ht 0) y rfl
    · have step : railLinearNext y (sideRail ht 1) := by
        change t - 2 + 1 = t - 1
        omega
      exact D.fine.bridgeAdjacent_symm _ (next y (sideRail ht 1) step)
  have different : ρ (sideRail ht side) ≠ ρ y := adj.1
  let rim : Fin 2 ↪ Fin q :=
    ⟨fun j => if j.val = 0 then ρ (sideRail ht side) else ρ y, by
      intro a b h
      fin_cases a <;> fin_cases b <;> try rfl
      · exact (different h).elim
      · exact (different h.symm).elim⟩
  have hmove (j : Fin 2) : ¬ P.Stationary (rim j) := by
    fin_cases j
    · exact D.grouped_moving (hwidth 0) (moving _)
    · exact D.grouped_moving (hwidth 0) (moving y)
  let outerLeft : Fin (m + 1) := ⟨start + 1, by
    have h := (bounds (pick 0)).1
    have := (lo (pick 0)).isLt
    omega⟩
  let outerRight : Fin (m + 1) := ⟨start + cleanSectionCount w - 1, by omega⟩
  have middleWidth : outerLeft.val + (4 * q + 4) ≤ outerRight.val := by
    have hleft := (bounds (pick 0)).1
    have hright := (bounds (pick 0)).2
    have h := hwidth 0
    change (lo (pick 0)).val < (hi (pick 0)).val at h
    change start + 1 + (4 * q + 4) ≤ start + cleanSectionCount w - 1
    omega
  let F : Paper2.ReturnFrame q (m + 1) := Paper2.ReturnFrame.ofInterval middleWidth
  have fleft : F.innerLeft.val = start + 1 + (2 * q + 1) := rfl
  have fright : F.innerRight.val = start + cleanSectionCount w - 1 - (2 * q + 1) := rfl
  let a (j : Fin 154) : Fin (m + 1) := ⟨(hi (pick j)).val + 1, by
    have := (bounds (pick j)).2; omega⟩
  let b (j : Fin 154) : Fin (m + 1) := ⟨(hi (pick j)).val + 2, by
    have := (bounds (pick j)).2; omega⟩
  have w (j : Fin 154) : a j < b j := Nat.lt_succ_self _
  have hleft (j : Fin 154) : F.innerLeft < lo (pick j) := by
    have := (bounds (pick j)).1
    change F.innerLeft.val < (lo (pick j)).val
    omega
  have ha (j : Fin 154) : F.innerLeft < a j := by
    have hl := hleft j
    have hw := hwidth j
    change F.innerLeft.val < (lo (pick j)).val at hl
    change (lo (pick j)).val < (hi (pick j)).val at hw
    change F.innerLeft.val < (hi (pick j)).val + 1
    omega
  have hb (j : Fin 154) : b j < F.innerRight := by
    have := (bounds (pick j)).2
    change (hi (pick j)).val + 2 < F.innerRight.val
    omega
  have sep {i j : Fin 154} (h : i < j) : b i < lo (pick j) := by
    have hgap := gap (pick.strictMono h)
    change (hi (pick i)).val + 2 < (lo (pick j)).val
    omega
  have R (j : Fin 154) : Nonempty (SlabRung P (w j).le rim) := by
    have h : P.BridgeAdjacent (w j).le (rim 0) (rim 1) :=
      D.homogeneous.bridgeAdjacent_in_slab (D.increasing (w j)) j₀ adj
    exact SlabRung.exists_of_adjacent h
  let rung (j : Fin 154) := (R j).some
  have hmarks (j : Fin 154) :
      ∃ x, x ∈ walkVertices (P.route (hwidth j).le (rim 0)) ∧ ∀ k, G.Adj (A k) x := by
    obtain ⟨x, _, _, _, _, _, _, hx₀, hx₁, hx₂, hx⟩ := H j
    refine ⟨x, hx, fun k => ?_⟩
    fin_cases k
    · exact hx₀.symm
    · exact hx₁.symm
    · exact hx₂.symm
  choose mark mark_on mark_sees using hmarks
  have stricter {x y : Fin (m + 1)} (h : x < y) : P.position (rim 0) x < P.position (rim 0) y := by
    refine (P.ordered (rim 0) h.le).lt_of_ne (fun he => RailDecomp.neq_of_not_stationary
      D.grouped_homogeneous h (hmove 0) ?_)
    change P.position (rim 0) x = P.position (rim 0) y at he
    rw [← P.getVert_position (rim 0) x, ← P.getVert_position (rim 0) y, he]
  obtain ⟨ret⟩ := ReturnFrame.acquired_returns F rim (range A) hconn D.grouped_homogeneous hmove
    hstat (by rw [Set.ncard_range_of_injective A.injective, Nat.card_fin])
  refine ⟨{
    F := F, rails := rim, moving := hmove, apices := A, apices_stationary := hstat, returns := ret
    left := a, right := b, width := w, after_inner := ha, before_inner := hb, separated := ?_
    rung := rung, mark := mark, mark_on_rim := ?_, mark_sees := fun i j => mark_sees j i
    mark_before := ?_, mark_after := ?_ }, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · intro i j h
    exact (sep h).trans ((hwidth j).trans (Nat.lt_succ_self _))
  · intro j
    exact P.route_support_mono F.middleOrder (hwidth j).le (hleft j).le
      ((show hi (pick j) < b j from Nat.lt_succ_of_lt (Nat.lt_succ_self _)).trans (hb j)).le _ (mark_on j)
  · intro j
    exact ((P.vertexPosition_bounds (hwidth j).le (rim 0) (mark_on j)).2.1.trans_lt
      (stricter (show hi (pick j) < a j from Nat.lt_succ_self _))).trans_le
        (P.vertexPosition_bounds (w j).le (rim 0) ((rung j).foot_mem 0)).1
  · intro i j h
    exact ((P.vertexPosition_bounds (w i).le (rim 0) ((rung i).foot_mem 0)).2.1.trans_lt
      (stricter (sep h))).trans_le (P.vertexPosition_bounds (hwidth j).le (rim 0) (mark_on j)).1

end Paper2.GroupedRailSections
