module

public import Paper2.RuralRimOrder

/-! The seven choices of detour, freed marks and retained spokes. -/

public section

namespace Paper2.RuralStrip

open Set SimpleGraph OffsidePinwheel

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}
variable {P : MarkedRimPair D}

namespace OrderedRimPair

/-- The twenty marked blocks between the two surrounding side rungs. -/
@[expose] def sectorIndex (k : Fin 7) (j : Fin 22) : Fin 154 :=
  ⟨22 * k.val + j.val, by have := k.isLt; have := j.isLt; omega⟩

theorem sectorIndex_order (k : Fin 7) : StrictMono (sectorIndex k) := by
  intro i j h
  exact Nat.add_lt_add_left h _

theorem sectorIndex_separated {i j : Fin 7} (h : i < j) :
    sectorIndex i 21 < sectorIndex j 0 := by
  change 22 * i.val + 21 < 22 * j.val + 0
  change i.val < j.val at h
  omega

/-- The side rungs defining the closed sector in the annulus. -/
@[expose] def sideIndex (k : Fin 7) (s : Fin 2) : Fin 154 := sectorIndex k (if s = 0 then 0 else 21)

/-- The two fresh rungs replacing an outer subarc by an inner detour. -/
@[expose] def flankIndex (k : Fin 7) (s : Fin 2) : Fin 154 := sectorIndex k (if s = 0 then 1 else 5)

/-- The three common neighbours reserved to connect the three apex pairs. -/
noncomputable def reserveIndex (k : Fin 7) (i : StationaryPair 3) : Fin 154 :=
  let pair : StationaryPair 3 ≃ Fin 3 := Fintype.equivOfCardEq (by decide)
  sectorIndex k ⟨2 + (pair i).val, by have := (pair i).isLt; omega⟩

/-- The retained marks, with their separate spoke feet immediately after them. -/
@[expose] def retainedIndex (k : Fin 7) (i : Fin 3) : Fin 154 :=
  sectorIndex k ⟨7 + i.val, by have := i.isLt; omega⟩

private theorem flank_order (k : Fin 7) : flankIndex k 0 < flankIndex k 1 :=
  sectorIndex_order k (by decide)

private theorem flank_retained (k : Fin 7) (i : Fin 3) : flankIndex k 1 < retainedIndex k i := by
  apply sectorIndex_order
  change 5 < 7 + i.val
  omega

private theorem retained_order (k : Fin 7) : StrictMono (retainedIndex k) := by
  intro i j h
  exact sectorIndex_order k (Nat.add_lt_add_left h _)

private theorem reserve_left (k : Fin 7) (i : StationaryPair 3) : flankIndex k 0 < reserveIndex k i := by
  unfold flankIndex reserveIndex
  apply sectorIndex_order
  change 1 < 2 + _
  omega

private theorem reserve_right (k : Fin 7) (i : StationaryPair 3) : reserveIndex k i < flankIndex k 1 := by
  unfold flankIndex reserveIndex
  apply sectorIndex_order
  change 2 + (Fintype.equivOfCardEq (by decide : Fintype.card (StationaryPair 3) = Fintype.card (Fin 3)) i).val < 5
  have h := (Fintype.equivOfCardEq (by decide : Fintype.card (StationaryPair 3) = Fintype.card (Fin 3)) i).isLt
  omega

private theorem reserve_inj (k : Fin 7) : Function.Injective (reserveIndex k) := by
  intro i j h
  apply (Fintype.equivOfCardEq (by decide : Fintype.card (StationaryPair 3) = Fintype.card (Fin 3))).injective
  apply Fin.ext
  have he := congrArg (fun a : Fin 22 => a.val) ((sectorIndex_order k).injective h)
  change 2 + _ = 2 + _ at he
  omega

variable (R : OrderedRimPair P) (hom : D.Homogeneous) (k : Fin 7)

@[expose] noncomputable def flankPos (s t : Fin 2) : ℕ := footPos P s (flankIndex k t)
@[expose] noncomputable def retainedPos (i : Fin 3) : ℕ := markPos P (retainedIndex k i)

private theorem flankPos_order (hom : D.Homogeneous) (s : Fin 2) : flankPos (P := P) k s 0 < flankPos (P := P) k s 1 :=
  foot_order hom s (flank_order k)

private theorem retainedPos_order : StrictMono (retainedPos (P := P) k) :=
  mark_order.comp (retained_order k)

private theorem flankPos_retained (i : Fin 3) :
    flankPos (P := P) k 0 1 < retainedPos (P := P) k i :=
  mark_after_foot (flank_retained k i)

private theorem flankPos_lt (hom : D.Homogeneous) (s t : Fin 2) : flankPos (P := P) k s t < (R.rim s).length :=
  R.foot_lt hom s _

private theorem retainedPos_lt (hom : D.Homogeneous) (i : Fin 3) : retainedPos (P := P) k i < (R.rim 0).length :=
  R.mark_lt hom _

private theorem vert_inj (s : Fin 2) {a b : ℕ} (ha : a < (R.rim s).length)
    (hb : b < (R.rim s).length) (h : (R.rim s).getVert a = (R.rim s).getVert b) : a = b :=
  (R.isCycle s).getVert_injOn' (by change a ≤ (R.rim s).length - 1; omega)
    (by change b ≤ (R.rim s).length - 1; omega) h

private theorem rim_eq_on_interval (s : Fin 2) {a b j : ℕ} (ab : a ≤ b)
    (hb : b < (R.rim s).length) (hj : j < (R.rim s).length)
    (h : (R.rim s).getVert j ∈ walkVertices (walkInterval (R.rim s) a b ab)) : a ≤ j ∧ j ≤ b := by
  obtain ⟨d, had, hdb, he⟩ := walkInterval_support _ a b ab h
  have h := R.vert_inj s (hdb.trans_lt hb) hj he
  exact h ▸ ⟨had, hdb⟩

private theorem vertices_copy {u v u' v' : V} (p : G.Walk u v) (h₀ : u = u') (h₁ : v = v') :
    walkVertices (p.copy h₀ h₁) = walkVertices p := by
  unfold walkVertices
  rw [Walk.support_copy]

/-- Cut the actual rings at the two elected flanks and at the three retained marks. -/
noncomputable def sector : Sector G := by
  classical
  let c := R.rim 0
  let d := R.rim 1
  let x := flankPos (P := P) k 0
  let y := flankPos (P := P) k 1
  let z := retainedPos (P := P) k
  have xo : x 0 < x 1 := flankPos_order k hom 0
  have yo : y 0 < y 1 := flankPos_order k hom 1
  have z₀ : x 1 < z 0 := flankPos_retained k 0
  have z₁ : z 0 < z 1 := retainedPos_order k (by decide)
  have z₂ : z 1 < z 2 := retainedPos_order k (by decide)
  have xNe : c.getVert (x 0) ≠ c.getVert (x 1) :=
    fun h => xo.ne (R.vert_inj 0 (R.flankPos_lt k hom 0 0) (R.flankPos_lt k hom 0 1) h)
  have yNe : d.getVert (y 0) ≠ d.getVert (y 1) :=
    fun h => yo.ne (R.vert_inj 1 (R.flankPos_lt k hom 1 0) (R.flankPos_lt k hom 1 1) h)
  let flank (i : Fin 2) : G.Walk (c.getVert (x i)) (d.getVert (y i)) :=
    (P.rung (flankIndex k i)).walk.copy (R.getVert_foot hom 0 _).symm (R.getVert_foot hom 1 _).symm
  have fSupport (i : Fin 2) : walkVertices (flank i) = walkVertices (P.rung (flankIndex k i)).walk := by
    exact vertices_copy _ _ _
  let g := walkInterval c (x 0) (x 1) xo.le
  let a₀ := walkInterval c (x 1) (z 0) z₀.le
  let a₁ := walkInterval c (z 0) (z 1) z₁.le
  let a₂ := walkInterval c (z 1) (z 2) z₂.le
  let a₃ := cycleWrap c (x 0) (z 2)
  have out_eq : (((a₀.append a₁).append a₂).append a₃) = cycleWrap c (x 0) (x 1) := by
    simp only [a₀, a₁, a₂, a₃, walkInterval_append, walkInterval_append_cycleWrap]
  have out_cover : walkVertices (g.append (((a₀.append a₁).append a₂).append a₃)) = walkVertices c := by
    rw [out_eq]
    exact cycle_wrap_cover xo.le
  have in_cover : walkVertices ((walkInterval d (y 0) (y 1) yo.le).append (cycleWrap d (y 0) (y 1))) =
      walkVertices d := cycle_wrap_cover yo.le
  refine {
    apex := P.apices
    mark := ⟨fun i => c.getVert (z i), fun i j h => (retainedPos_order (P := P) k).injective
      (R.vert_inj 0 (R.retainedPos_lt k hom i) (R.retainedPos_lt k hom j) h)⟩
    xLeft := c.getVert (x 0)
    xRight := c.getVert (x 1)
    yLeft := d.getVert (y 0)
    yRight := d.getVert (y 1)
    x_ne := xNe
    y_ne := yNe
    outerGap := g
    outerLead := a₀
    outer₀₁ := a₁
    outer₁₂ := a₂
    outerTail := a₃
    innerGap := walkInterval d (y 0) (y 1) yo.le
    innerRest := cycleWrap d (y 0) (y 1)
    flankLeft := flank 0
    flankRight := flank 1
    outer_isCycle := by rw [out_eq]; exact cycle_wrap_isCycle (R.isCycle 0) xo.le
    inner_isCycle := cycle_wrap_isCycle (R.isCycle 1) yo.le
    inner_rest_length := ?_
    flankLeft_isPath := by
      change (((P.rung (flankIndex k 0)).walk).copy _ _).IsPath
      exact (Walk.isPath_copy _ _ _).mpr (P.rung (flankIndex k 0)).path
    flankRight_isPath := by
      change (((P.rung (flankIndex k 1)).walk).copy _ _).IsPath
      exact (Walk.isPath_copy _ _ _).mpr (P.rung (flankIndex k 1)).path
    rings_disjoint := by rw [out_cover, in_cover]; exact R.disjoint
    flanks_disjoint := by rw [fSupport, fSupport]; exact P.rungs_disjoint hom (flank_order k).ne
    left_outer := ?_
    right_outer := ?_
    left_inner := ?_
    right_inner := ?_ }
  · have h₀ : y 1 < footPos P 1 (retainedIndex k 0) := foot_order hom 1 (flank_retained k 0)
    have h₁ : footPos P 1 (retainedIndex k 0) < d.length := R.foot_lt hom 1 _
    rw [cycleWrap_length, Nat.min_eq_left ((R.flankPos_lt k hom 1 0).le)]
    omega
  · intro w hw hc
    rw [out_cover] at hc
    exact (R.rung_contact _ _ _ (fSupport 0 ▸ hw) hc).trans (R.getVert_foot hom 0 _).symm
  · intro w hw hc
    rw [out_cover] at hc
    exact (R.rung_contact _ _ _ (fSupport 1 ▸ hw) hc).trans (R.getVert_foot hom 0 _).symm
  · intro w hw hc
    rw [in_cover] at hc
    exact (R.rung_contact _ _ _ (fSupport 0 ▸ hw) hc).trans (R.getVert_foot hom 1 _).symm
  · intro w hw hc
    rw [in_cover] at hc
    exact (R.rung_contact _ _ _ (fSupport 1 ▸ hw) hc).trans (R.getVert_foot hom 1 _).symm

theorem sector_outer : walkVertices (R.sector hom k).outer = walkVertices (R.rim 0) := by
  unfold Sector.outer Sector.outerRest sector
  dsimp only
  rw [walkInterval_append, walkInterval_append, walkInterval_append_cycleWrap]
  exact cycle_wrap_cover _

theorem sector_inner : walkVertices (R.sector hom k).inner = walkVertices (R.rim 1) := by
  unfold Sector.inner sector
  dsimp only
  exact cycle_wrap_cover _

theorem sector_apex : (R.sector hom k).apex = P.apices := by
  unfold sector
  rfl

theorem sector_mark (i : Fin 3) : (R.sector hom k).mark i = P.mark (retainedIndex k i) :=
  R.getVert_mark hom _

theorem sector_flank_left :
    walkVertices (R.sector hom k).flankLeft = walkVertices (P.rung (flankIndex k 0)).walk := by
  unfold sector
  dsimp only
  exact vertices_copy _ _ _

theorem sector_flank_right :
    walkVertices (R.sector hom k).flankRight = walkVertices (P.rung (flankIndex k 1)).walk := by
  unfold sector
  dsimp only
  exact vertices_copy _ _ _

theorem sector_innerGap_support :
    ∀ v ∈ walkVertices (R.sector hom k).innerGap,
      ∃ i, flankPos (P := P) k 1 0 ≤ i ∧ i ≤ flankPos (P := P) k 1 1 ∧ (R.rim 1).getVert i = v :=
  fun _ h => walkInterval_support _ _ _ (flankPos_order k hom 1).le h

theorem sector_detour_support :
    walkVertices (R.sector hom k).detour = walkVertices (P.rung (flankIndex k 0)).walk ∪
      walkVertices (R.sector hom k).innerGap ∪ walkVertices (P.rung (flankIndex k 1)).walk := by
  ext x
  have h₀ := Set.ext_iff.mp (R.sector_flank_left hom k) x
  have h₁ := Set.ext_iff.mp (R.sector_flank_right hom k) x
  change x ∈ (((R.sector hom k).flankLeft.append (R.sector hom k).innerGap).append
    (R.sector hom k).flankRight.reverse).support ↔ _
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, mem_union]
  exact or_congr (or_congr h₀ Iff.rfl) h₁

private theorem rung_avoids_apices (j : Fin 154) :
    Disjoint (walkVertices (P.rung j).walk) (range P.apices) :=
  ((P.rung j).avoids_stationary P.moving (empty_subset _)).mono_right P.apices_stationary

/-- The three retained spokes start at fresh feet following the three marked
vertices, in their respective triangle bags. The detour frees three
other common neighbours for the stationary pairs. -/
noncomputable def sectorMarks : Marks (R.sector hom k) := by
  classical
  let S := R.sector hom k
  let c := R.rim 0
  let d := R.rim 1
  let x := flankPos (P := P) k 0
  let y := flankPos (P := P) k 1
  let z := retainedPos (P := P) k
  let retained := retainedIndex k
  have present (i : Fin 3) : (P.rung (retained i)).foot 1 ∈ walkVertices S.inner := by
    rw [R.sector_inner hom k, ← R.getVert_foot hom 1 (retained i)]
    exact d.getVert_mem_support _
  have avoidGap (i : Fin 3) : (P.rung (retained i)).foot 1 ∉ walkVertices S.innerGap := by
    intro h
    rw [← R.getVert_foot hom 1 (retained i)] at h
    change d.getVert (footPos P 1 (retained i)) ∈ walkVertices (walkInterval d (y 0) (y 1) (flankPos_order k hom 1).le) at h
    have h' := R.rim_eq_on_interval 1 _ (R.flankPos_lt k hom 1 1) (R.foot_lt hom 1 _) h
    exact (not_le_of_gt (foot_order hom 1 (flank_retained k i))) h'.2
  refine {
    reserve := ⟨P.mark ∘ reserveIndex k, ?_⟩
    reserve_on_gap := ?_
    reserve_sees := fun p i => P.mark_sees i (reserveIndex k p)
    mark_sees := fun i j => (R.sector_mark hom k j).symm ▸ P.mark_sees i (retained j)
    spokeStart := fun i => (P.rung (retained i)).foot 0
    spoke_start_bag := ?_
    spokeFoot := fun i => (P.rung (retained i)).foot 1
    spoke := fun i => (P.rung (retained i)).walk
    spoke_path := fun i => (P.rung (retained i)).path
    spoke_foot := fun i => (S.remainder_eq_inner_diff_gap).symm ▸ ⟨present i, avoidGap i⟩
    spoke_outer := ?_
    spoke_detour := ?_
    outer_avoids_apex := by rw [R.sector_outer hom k]; exact R.avoids_apices 0
    inner_avoids_apex := by rw [R.sector_inner hom k]; exact R.avoids_apices 1
    flanks_avoid_apex := by
      rw [R.sector_flank_left hom k, R.sector_flank_right hom k]
      exact (rung_avoids_apices _).union_left (rung_avoids_apices _)
    spokes_avoid_apex := fun _ => rung_avoids_apices _ }
  · intro i j h
    apply reserve_inj k
    apply (mark_order (P := P)).injective
    exact congrArg (D.vertexPosition (P.rails 0) · - D.position (P.rails 0) P.F.innerLeft) h
  · intro i
    have h₀ : x 0 < markPos P (reserveIndex k i) := mark_after_foot (reserve_left k i)
    have h₁ : markPos P (reserveIndex k i) < x 1 :=
      (mark_before_foot _).trans (foot_order hom 0 (reserve_right k i))
    change P.mark (reserveIndex k i) ∈ walkVertices S.outerGap ∧
      P.mark (reserveIndex k i) ≠ S.xLeft ∧ P.mark (reserveIndex k i) ≠ S.xRight
    rw [← R.getVert_mark hom (reserveIndex k i)]
    refine ⟨walkInterval_vertex c (flankPos_order k hom 0).le h₀.le h₁.le, ?_, ?_⟩
    · intro eq
      exact h₀.ne (R.vert_inj 0 (R.flankPos_lt k hom 0 0) (R.mark_lt hom _) eq.symm)
    · intro eq
      exact h₁.ne (R.vert_inj 0 (R.mark_lt hom _) (R.flankPos_lt k hom 0 1) eq)
  · intro i
    have lower : z i < footPos P 0 (retained i) := mark_before_foot _
    rw [← R.getVert_foot hom 0 (retained i)]
    fin_cases i
    · have upper : footPos P 0 (retained 0) < z 1 := mark_after_foot (retained_order k (by decide))
      exact walkInterval_mem_dropLast c ((retainedPos_order (P := P) k (show (0 : Fin 3) < 1 by decide)).le)
        (R.retainedPos_lt k hom 1).le lower.le upper
    · have upper : footPos P 0 (retained 1) < z 2 := mark_after_foot (retained_order k (by decide))
      exact walkInterval_mem_dropLast c ((retainedPos_order (P := P) k (show (1 : Fin 3) < 2 by decide)).le)
        (R.retainedPos_lt k hom 2).le lower.le upper
    · change c.getVert (footPos P 0 (retained 2)) ∈ walkVertices S.finalArc.dropLast
      have h := cycleWrap_contains c (a := x 0) lower.le
      apply Walk.mem_dropLast_of_mem_ne_end
      · exact Walk.support_subset_support_append_left _ _
          (Walk.support_subset_support_append_left _ _ h)
      · intro eq
        have eq' := R.vert_inj 0 (R.foot_lt hom 0 _) (R.retainedPos_lt k hom 0) eq
        exact ((retainedPos_order (P := P) k (show (0 : Fin 3) < 2 by decide)).trans lower).ne eq'.symm
  · intro i x hx hy
    exact R.rung_contact _ _ _ hx (R.sector_outer hom k ▸ hy)
  · intro i
    apply Set.disjoint_left.mpr
    intro w hw hdet
    change w ∈ ((S.flankLeft.append S.innerGap).append S.flankRight.reverse).support at hdet
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hdet
    rcases hdet with (h | h) | h
    · exact Set.disjoint_left.mp (P.rungs_disjoint hom ((flank_order k).trans (flank_retained k i)).ne.symm) hw (R.sector_flank_left hom k ▸ h)
    · have h' : w ∈ walkVertices (walkInterval d (y 0) (y 1) (flankPos_order k hom 1).le) := h
      have onRim := (walkInterval_le d _ h' : w ∈ walkVertices d)
      have eq := R.rung_contact _ 1 _ hw onRim
      exact avoidGap i (eq ▸ h)
    · exact Set.disjoint_left.mp (P.rungs_disjoint hom (flank_retained k i).ne.symm)
        hw (R.sector_flank_right hom k ▸ h)

end OrderedRimPair

end Paper2.RuralStrip
