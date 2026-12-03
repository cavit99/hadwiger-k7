module

public import Paper2.RuralMarkedRims
public import Paper2.CycleArcIntervals

/-! Crossed returns and three ordered rungs in the rural path component. -/

@[expose] public section

namespace Paper2.RuralStrip

open Set SimpleGraph OffsidePinwheel

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}

namespace MarkedRimPair

variable (P : MarkedRimPair D)

def sample (i : Fin 3) : Fin 154 := i.castLE (by decide)

private noncomputable def rimPos (s : Fin 2) (x : V) : ℕ :=
    D.vertexPosition (P.rails s) x - D.position (P.rails s) P.F.innerLeft

private theorem sample_pos (hom : D.Homogeneous) (s : Fin 2) (i : Fin 3) :
    let c := D.route P.F.middleOrder (P.rails s)
    let x := (P.rung (sample i)).foot s
    P.rimPos s x < c.length ∧ c.getVert (P.rimPos s x) = x := by
  classical
  let j := sample i
  let c := D.route P.F.middleOrder (P.rails s)
  let x := (P.rung j).foot s
  have xlocal := D.vertexPosition_bounds (P.width j).le (P.rails s) ((P.rung j).foot_mem s)
  have hlow : D.position (P.rails s) P.F.innerLeft ≤ D.vertexPosition (P.rails s) x :=
    (D.ordered _ (P.after_inner j).le).trans xlocal.1
  have hup : D.vertexPosition (P.rails s) x < D.position (P.rails s) P.F.innerRight := by
    refine xlocal.2.1.trans_lt (lt_of_le_of_ne (D.ordered _ (P.before_inner j).le) fun he => ?_)
    apply RailDecomp.neq_of_not_stationary hom (P.before_inner j) (P.moving s)
    rw [← D.getVert_position, ← D.getVert_position, he]
  have hp : P.rimPos s x < c.length := by
    change P.rimPos s x < (D.route P.F.middleOrder (P.rails s)).length
    rw [RailDecomp.route_length]
    unfold rimPos
    omega
  refine ⟨hp, ?_⟩
  change (D.route P.F.middleOrder (P.rails s)).getVert
    (D.vertexPosition (P.rails s) x - D.position (P.rails s) P.F.innerLeft) = x
  rw [D.route_getVert P.F.middleOrder (P.rails s) (Nat.sub_le_sub_right hup.le _)]
  rw [Nat.add_sub_of_le hlow]
  exact xlocal.2.2

private theorem sample_order (hom : D.Homogeneous) (s : Fin 2) :
    StrictMono (fun i : Fin 3 => P.rimPos s ((P.rung (sample i)).foot s)) := by
  classical
  intro i j hij
  have hij' : sample i < sample j := hij
  have hgap := P.separated hij'
  have xlocal := D.vertexPosition_bounds (P.width (sample i)).le (P.rails s)
    ((P.rung (sample i)).foot_mem s)
  have ylocal := D.vertexPosition_bounds (P.width (sample j)).le (P.rails s)
    ((P.rung (sample j)).foot_mem s)
  have hlt : D.position (P.rails s) (P.right (sample i)) < D.position (P.rails s) (P.left (sample j)) := by
    refine lt_of_le_of_ne (D.ordered _ hgap.le) (fun he => ?_)
    apply RailDecomp.neq_of_not_stationary hom hgap (P.moving s)
    rw [← D.getVert_position, ← D.getVert_position, he]
  have hle : D.position (P.rails s) P.F.innerLeft ≤
      D.vertexPosition (P.rails s) ((P.rung (sample i)).foot s) :=
    (D.ordered _ (P.after_inner (sample i)).le).trans xlocal.1
  change (D.vertexPosition (P.rails s) ((P.rung (sample i)).foot s) -
    D.position (P.rails s) P.F.innerLeft) <
      (D.vertexPosition (P.rails s) ((P.rung (sample j)).foot s) -
        D.position (P.rails s) P.F.innerLeft)
  omega

private theorem append_end {x y z : V} {p : G.Walk x y} {q : G.Walk y z}
    (hp : p.IsPath) (hq : q.IsPath)
    (h : ∀ w ∈ p.support, w ∈ q.support → w = y) : (p.append q).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hp, hq.tail, ?_⟩
  intro w hp' hq'
  have hw := h w hp' (List.mem_of_mem_tail hq')
  have hn := hq.support_nodup
  rw [← q.cons_tail_support] at hn
  exact (List.nodup_cons.mp hn).1 (hw ▸ hq')

/-- A swapped pairing has a literal six-point cycle traced in the order
of the first three feet on the first rail and then on the second rail. -/
theorem crossed_cycle (hom : D.Homogeneous) (crossed : P.returns.crossed = true) :
    ∃ (c : G.Walk (D.contact P.F.innerLeft (P.rails 0)) (D.contact P.F.innerLeft (P.rails 0)))
      (pos : Fin 6 → ℕ), c.IsCycle ∧ StrictMono pos ∧ (∀ i, pos i < c.length) ∧
      (∀ i : Fin 3, c.getVert (pos (SixCycle.first i)) = (P.rung (sample i)).foot 0) ∧
      (∀ i : Fin 3, c.getVert (pos (SixCycle.opposite i)) = (P.rung (sample i)).foot 1) ∧
      walkVertices c =
        (P.F.middleRail D (P.rails 0) ∪ P.F.middleRail D (P.rails 1)) ∪
          (walkVertices (P.returns.path 0) ∪ walkVertices (P.returns.path 1)) := by
  let F := P.F
  let ρ := P.rails
  let R := P.returns
  let lane (s : Fin 2) := D.route F.middleOrder (ρ s)
  let back0 : G.Walk (D.contact F.innerRight (ρ 1)) (D.contact F.innerLeft (ρ 0)) :=
    (R.path 0).reverse.copy (by change D.contact F.innerRight (ρ (Handoff.returnSide R.crossed 0)) = _; rw [crossed]; rfl) rfl
  let back1 : G.Walk (D.contact F.innerRight (ρ 0)) (D.contact F.innerLeft (ρ 1)) :=
    (R.path 1).reverse.copy (by change D.contact F.innerRight (ρ (Handoff.returnSide R.crossed 1)) = _; rw [crossed]; rfl) rfl
  let u := (lane 0).append back1
  let v := (lane 1).append back0
  let c := u.append v
  have back₀ : walkVertices back0 = walkVertices (R.path 0) := by ext x; simp [back0, walkVertices]
  have back₁ : walkVertices back1 = walkVertices (R.path 1) := by ext x; simp [back1, walkVertices]
  have hdis := D.route_disjoint F.middleOrder F.middleOrder (ρ.injective.ne (by decide : (0 : Fin 2) ≠ 1))
  have own0 {x : V} (hp : x ∈ walkVertices (lane 0)) (hq : x ∈ walkVertices back1) :
      x = D.contact F.innerRight (ρ 0) := by
    rcases ReturnFrame.return_hits_rail F ρ (range P.apices) R (back₁ ▸ hq) hp with h | h
    · exact (Set.disjoint_left.mp hdis (h ▸ hp) (lane 1).start_mem_support).elim
    · rw [crossed] at h
      exact h
  have own1 {x : V} (hp : x ∈ walkVertices (lane 1)) (hq : x ∈ walkVertices back0) :
      x = D.contact F.innerRight (ρ 1) := by
    rcases ReturnFrame.return_hits_rail F ρ (range P.apices) R (back₀ ▸ hq) hp with h | h
    · exact (Set.disjoint_left.mp hdis (lane 0).start_mem_support (h ▸ hp)).elim
    · rw [crossed] at h
      exact h
  have opp0 {x : V} (hp : x ∈ walkVertices (lane 0)) (hq : x ∈ walkVertices back0) :
      x = D.contact F.innerLeft (ρ 0) := by
    rcases ReturnFrame.return_hits_rail F ρ (range P.apices) R (back₀ ▸ hq) hp with h | h
    · exact h
    · rw [crossed] at h
      have he : x = D.contact F.innerRight (ρ 1) := h
      exact (Set.disjoint_left.mp hdis (he ▸ hp) (lane 1).end_mem_support).elim
  have opp1 {x : V} (hp : x ∈ walkVertices (lane 1)) (hq : x ∈ walkVertices back1) :
      x = D.contact F.innerLeft (ρ 1) := by
    rcases ReturnFrame.return_hits_rail F ρ (range P.apices) R (back₁ ▸ hq) hp with h | h
    · exact h
    · rw [crossed] at h
      have he : x = D.contact F.innerRight (ρ 0) := h
      exact (Set.disjoint_left.mp hdis (lane 0).end_mem_support (he ▸ hp)).elim
  have hU : u.IsPath := append_end (D.route_isPath F.middleOrder _) (by
    simpa only [back1, Walk.isPath_copy] using (R.isPath 1).reverse) (fun _ hp hq => own0 hp hq)
  have hV : v.IsPath := append_end (D.route_isPath F.middleOrder _) (by
    simpa only [back0, Walk.isPath_copy] using (R.isPath 0).reverse) (fun _ hp hq => own1 hp hq)
  have meet {x : V} (hx : x ∈ u.support) (hy : x ∈ v.support) :
      x = D.contact F.innerLeft (ρ 0) ∨ x = D.contact F.innerLeft (ρ 1) := by
    rcases (Walk.mem_support_append_iff _ _).mp hx with hx | hx <;>
      rcases (Walk.mem_support_append_iff _ _).mp hy with hy | hy
    · exact (Set.disjoint_left.mp hdis hx hy).elim
    · exact Or.inl (opp0 hx hy)
    · exact Or.inr (opp1 hy hx)
    · exact (Set.disjoint_left.mp (R.disjoint (by decide : (1 : Fin 2) ≠ 0)) (show x ∈ walkVertices (R.path 1) from back₁ ▸ hx)
        (show x ∈ walkVertices (R.path 0) from back₀ ▸ hy)).elim
  have cycle : c.IsCycle := by
    have len : 1 < u.length := by
      have h0 : 0 < (lane 0).length := Walk.not_nil_iff_lt_length.mp
        (fun hn => RailDecomp.neq_of_not_stationary hom (F.before_middle.trans F.after_middle) (P.moving 0) hn.eq)
      have h1 : 0 < back1.length := Walk.not_nil_iff_lt_length.mp
        (fun hn => Set.disjoint_left.mp hdis (lane 0).end_mem_support (hn.eq.symm ▸ (lane 1).start_mem_support))
      change 1 < ((lane 0).append back1).length
      rw [Walk.length_append]
      omega
    refine hU.isCycle_append hV ?_ (Or.inl len)
    intro x hx hy
    have avoid {x y : V} {p : G.Walk x y} (hp : p.IsPath) : x ∉ p.support.tail := by
      have h := hp.support_nodup
      rw [← p.cons_tail_support] at h
      exact (List.nodup_cons.mp h).1
    rcases meet (List.mem_of_mem_tail hx) (List.mem_of_mem_tail hy) with h | h
    · exact avoid hU (h ▸ hx)
    · exact avoid hV (h ▸ hy)
  let t0 (i : Fin 3) := P.rimPos 0 ((P.rung (sample i)).foot 0)
  let t1 (i : Fin 3) := P.rimPos 1 ((P.rung (sample i)).foot 1)
  let pos (i : Fin 6) := if hi : i.val < 3 then t0 ⟨i.val, hi⟩ else
    u.length + t1 ⟨i.val - 3, by have := i.isLt; omega⟩
  have lo (i : Fin 3) : t0 i < (lane 0).length := (P.sample_pos hom 0 i).1
  have hi (i : Fin 3) : t1 i < (lane 1).length := (P.sample_pos hom 1 i).1
  have ltU (i : Fin 3) : t0 i < u.length := (lo i).trans_le (by
    change (lane 0).length ≤ ((lane 0).append back1).length; rw [Walk.length_append]; omega)
  have ltV (i : Fin 3) : t1 i < v.length := (hi i).trans_le (by
    change (lane 1).length ≤ ((lane 1).append back0).length; rw [Walk.length_append]; omega)
  have posOrd : StrictMono pos := by
    intro i j h
    have hlt : i.val < j.val := h
    by_cases hi' : i.val < 3 <;> by_cases hj' : j.val < 3
    · simpa only [pos, dite_eq_left hi', dite_eq_left hj'] using
        P.sample_order hom 0 (show (⟨i.val, hi'⟩ : Fin 3) < ⟨j.val, hj'⟩ from hlt)
    · simp only [pos, dite_eq_left hi', dite_eq_right hj']
      exact (ltU _).trans_le (Nat.le_add_right _ _)
    · omega
    · simp only [pos, dite_eq_right hi', dite_eq_right hj']
      exact Nat.add_lt_add_left (P.sample_order hom 1
        (show (⟨i.val - 3, by have := i.isLt; omega⟩ : Fin 3) < ⟨j.val - 3, by have := j.isLt; omega⟩ from
          by change i.val - 3 < j.val - 3; omega)) _
  refine ⟨c, pos, cycle, posOrd, ?_, ?_, ?_, ?_⟩
  · intro i
    change pos i < (u.append v).length
    rw [Walk.length_append]
    by_cases hi : i.val < 3
    · simp only [pos, dite_eq_left hi]
      exact (ltU _).trans_le (Nat.le_add_right _ _)
    · simp only [pos, dite_eq_right hi]
      exact Nat.add_lt_add_left (ltV _) _
  · intro i
    have h : pos (SixCycle.first i) = t0 i := by simp [pos, SixCycle.first, i.isLt]
    change ((lane 0).append back1 |>.append v).getVert (pos (SixCycle.first i)) = _
    rw [h, Walk.getVert_append, ite_eq_left (ltU i), Walk.getVert_append, ite_eq_left (lo i)]
    exact (P.sample_pos hom 0 i).2
  · intro i
    have h : pos (SixCycle.opposite i) = u.length + t1 i := by
      simp [pos, SixCycle.opposite]
    change (u.append ((lane 1).append back0)).getVert (pos (SixCycle.opposite i)) = _
    rw [h, Walk.getVert_append, ite_eq_right (show ¬ u.length + t1 i < u.length by omega),
      Nat.add_sub_cancel_left, Walk.getVert_append, ite_eq_left (hi i)]
    exact (P.sample_pos hom 1 i).2
  · ext x
    change x ∈ ((lane 0).append back1 |>.append ((lane 1).append back0)).support ↔ _
    simp only [Walk.mem_support_append_iff]
    change ((x ∈ F.middleRail D (ρ 0) ∨ x ∈ walkVertices back1) ∨
      (x ∈ F.middleRail D (ρ 1) ∨ x ∈ walkVertices back0)) ↔ _
    rw [back₀, back₁]
    change _ ↔ (x ∈ F.middleRail D (ρ 0) ∨ x ∈ F.middleRail D (ρ 1)) ∨
      (x ∈ walkVertices (R.path 0) ∨ x ∈ walkVertices (R.path 1))
    tauto

/-- The three actual ordered rungs exclude the crossed return pairing in a
planar drawing with the common stationary triple deleted. -/
theorem returns_straight (hom : D.Homogeneous) (euler : BipartiteEulerBound)
    (planar : IsPlanar (delete G (range P.apices))) : P.returns.crossed = false := by
  classical
  by_contra hn
  have crossed : P.returns.crossed = true := by
    cases h : P.returns.crossed <;> simp_all
  obtain ⟨c, pos, hc, hp, hlen, first, opposite, cover⟩ := P.crossed_cycle hom crossed
  let chord (i : Fin 3) : G.Walk (c.getVert (pos (SixCycle.first i)))
      (c.getVert (pos (SixCycle.opposite i))) :=
    (P.rung (sample i)).walk.copy (first i).symm (opposite i).symm
  have support_eq (i : Fin 3) : walkVertices (chord i) = walkVertices (P.rung (sample i)).walk := by
    simp [walkVertices, chord]
  have path (i : Fin 3) : (chord i).IsPath := by
    simpa only [chord, Walk.isPath_copy] using (P.rung (sample i)).path
  have disjoint : Pairwise fun i j => Disjoint (walkVertices (chord i)) (walkVertices (chord j)) := by
    intro i j ne
    rw [support_eq, support_eq]
    exact P.rungs_disjoint hom (fun eq => ne (Fin.ext (congrArg (fun k : Fin 154 => k.val) eq)))
  have clean (i : Fin 3) (x : V) (hx : x ∈ walkVertices (chord i)) (hy : x ∈ walkVertices c) :
      x = c.getVert (pos (SixCycle.first i)) ∨ x = c.getVert (pos (SixCycle.opposite i)) := by
    rw [support_eq] at hx
    rw [first, opposite]
    by_cases h0 : x = (P.rung (sample i)).foot 0
    · exact Or.inl h0
    by_cases h1 : x = (P.rung (sample i)).foot 1
    · exact Or.inr h1
    have no_lane (s : Fin 2) (hl : x ∈ P.F.middleRail D (P.rails s)) : False := by
      have hm : x ∈ walkVertices (D.route (P.width (sample i)).le (P.rails s)) := by
        change x ∈ {z | z ∈ (D.route _ _).support}
        rw [← D.route_support_restrict P.F.middleOrder (P.width (sample i)).le
          (P.after_inner (sample i)).le (P.before_inner (sample i)).le]
        exact ⟨hl, (P.rung (sample i)).in_slab hx⟩
      exact (P.rung (sample i)).clean x hx h0 h1 (P.rails s) (by simp) hm
    rw [cover] at hy
    rcases hy with (h | h) | (h | h)
    · exact (no_lane 0 h).elim
    · exact (no_lane 1 h).elim
    · exact (Set.disjoint_left.mp (P.rung_avoids_returns hom (sample i) 0) hx h).elim
    · exact (Set.disjoint_left.mp (P.rung_avoids_returns hom (sample i) 1) hx h).elim
  have rim_inside : walkVertices c ⊆ (range P.apices)ᶜ := by
    intro x hx hap
    rw [cover] at hx
    rcases hx with (h | h) | (h | h)
    · exact Set.disjoint_left.mp (D.route_avoids_stationary P.F.middleOrder (P.moving 0))
        h (P.apices_stationary hap)
    · exact Set.disjoint_left.mp (D.route_avoids_stationary P.F.middleOrder (P.moving 1))
        h (P.apices_stationary hap)
    · exact (P.returns.in_retained 0 h).2 (Or.inl hap)
    · exact (P.returns.in_retained 1 h).2 (Or.inl hap)
  have chord_inside (i : Fin 3) : walkVertices (chord i) ⊆ (range P.apices)ᶜ := by
    intro x hx hap
    rw [support_eq] at hx
    exact Set.disjoint_left.mp ((P.rung (sample i)).avoids_stationary P.moving (empty_subset _))
      hx (P.apices_stationary hap)
  obtain ⟨K, hK⟩ := SixCycle.exists_K33_in hc pos hp hlen chord path disjoint clean _
    rim_inside chord_inside
  exact (K.induceHost _ hK).not_planar euler planar

end MarkedRimPair

end Paper2.RuralStrip
