module

public import Paper2.RuralMarkedSectors
public import Paper2.RuralCrosscut

/-! The two outer side rungs of each sector give a proper crosscut. -/

public section

namespace Paper2.RuralStrip.OrderedRimPair

open Set SimpleGraph GraphMinor OffsidePinwheel

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}
variable {P : MarkedRimPair D} (R : OrderedRimPair P)

@[expose] noncomputable def sidePos (k : Fin 7) (s t : Fin 2) : ℕ := footPos P s (sideIndex k t)

theorem sidePos_order (hom : D.Homogeneous) (k : Fin 7) (s : Fin 2) :
    sidePos (P := P) k s 0 < sidePos (P := P) k s 1 :=
  foot_order hom s (sectorIndex_order k (show (0 : Fin 22) < 21 by decide))

theorem sidePos_lt (hom : D.Homogeneous) (k : Fin 7) (s t : Fin 2) :
    sidePos (P := P) k s t < (R.rim s).length :=
  R.foot_lt hom s _

@[expose] noncomputable def sideVertex (k : Fin 7) (s t : Fin 2) : V :=
  (R.rim s).getVert (sidePos (P := P) k s t)

theorem sideVertex_eq (hom : D.Homogeneous) (k : Fin 7) (s t : Fin 2) :
    R.sideVertex k s t = (P.rung (sideIndex k t)).foot s :=
  R.getVert_foot hom s _

@[expose] noncomputable def sideRung (hom : D.Homogeneous) (k : Fin 7) (t : Fin 2) :
    G.Walk (R.sideVertex k 0 t) (R.sideVertex k 1 t) :=
  (P.rung (sideIndex k t)).walk.copy (R.sideVertex_eq hom k 0 t).symm (R.sideVertex_eq hom k 1 t).symm

theorem sideRung_path (hom : D.Homogeneous) (k : Fin 7) (t : Fin 2) :
    (R.sideRung hom k t).IsPath :=
  (Walk.isPath_copy _ _ _).mpr (P.rung (sideIndex k t)).path

theorem sideRung_support (hom : D.Homogeneous) (k : Fin 7) (t : Fin 2) :
    walkVertices (R.sideRung hom k t) = walkVertices (P.rung (sideIndex k t)).walk := by
  unfold walkVertices sideRung
  rw [Walk.support_copy]

@[expose] noncomputable def sideArc (hom : D.Homogeneous) (k : Fin 7) (s : Fin 2) :
    G.Walk (R.sideVertex k s 0) (R.sideVertex k s 1) :=
  walkInterval (R.rim s) _ _ (sidePos_order hom k s).le

@[expose] noncomputable def sideComplement (k : Fin 7) (s : Fin 2) :
    G.Walk (R.sideVertex k s 1) (R.sideVertex k s 0) :=
  cycleWrap (R.rim s) (sidePos (P := P) k s 0) (sidePos (P := P) k s 1)

theorem sideArc_long (hom : D.Homogeneous) (k : Fin 7) (s : Fin 2) : 1 < (R.sideArc hom k s).length := by
  have h₀ : sidePos (P := P) k s 0 < footPos P s (sectorIndex k 1) :=
    foot_order hom s (sectorIndex_order k (show (0 : Fin 22) < 1 by decide))
  have h₁ : footPos P s (sectorIndex k 1) < sidePos (P := P) k s 1 :=
    foot_order hom s (sectorIndex_order k (show (1 : Fin 22) < 21 by decide))
  have length_eq : (R.sideArc hom k s).length = sidePos (P := P) k s 1 - sidePos (P := P) k s 0 :=
    walkInterval_length (R.rim s) (sidePos_order hom k s).le (R.sidePos_lt hom k s 1).le
  omega

theorem sideArc_cycle (hom : D.Homogeneous) (k : Fin 7) (s : Fin 2) :
    ((R.sideArc hom k s).append (R.sideComplement k s)).IsCycle :=
  cycle_wrap_isCycle (R.isCycle s) _

theorem sideArc_path (hom : D.Homogeneous) (k : Fin 7) (s : Fin 2) :
    (R.sideArc hom k s).IsPath :=
  cycleArc_isPath (R.isCycle s) _ (R.sidePos_lt hom k s 1).le (Or.inr (R.sidePos_lt hom k s 1))

theorem sideComplement_path (hom : D.Homogeneous) (k : Fin 7) (s : Fin 2) :
    (R.sideComplement k s).IsPath :=
  (R.sideArc_cycle hom k s).isPath_of_append_right
    (Walk.not_nil_iff_lt_length.mpr (Nat.zero_lt_one.trans (R.sideArc_long hom k s)))

theorem sideArc_le (hom : D.Homogeneous) (k : Fin 7) (s : Fin 2) :
    walkVertices (R.sideArc hom k s) ⊆ walkVertices (R.rim s) :=
  walkInterval_le _ _

theorem sideComplement_le (hom : D.Homogeneous) (k : Fin 7) (s : Fin 2) :
    walkVertices (R.sideComplement k s) ⊆ walkVertices (R.rim s) := by
  intro x hx
  exact (cycle_wrap_cover (c := R.rim s) (sidePos_order hom k s).le) ▸
    (Walk.support_subset_support_append_right (R.sideArc hom k s) (R.sideComplement k s) hx)

private theorem side_contact (hom : D.Homogeneous) (k : Fin 7) (s t : Fin 2) {x : V}
    (hx : x ∈ walkVertices (R.sideRung hom k t)) (hy : x ∈ walkVertices (R.rim s)) :
    x = R.sideVertex k s t :=
  (R.rung_contact _ s x (R.sideRung_support hom k t ▸ hx) hy).trans (R.sideVertex_eq hom k s t).symm

private theorem side_rungs_disjoint (hom : D.Homogeneous) (k : Fin 7) :
    Disjoint (walkVertices (R.sideRung hom k 0)) (walkVertices (R.sideRung hom k 1)) := by
  rw [R.sideRung_support hom k 0, R.sideRung_support hom k 1]
  exact P.rungs_disjoint hom ((sectorIndex_order k) (show (0 : Fin 22) < 21 by decide)).ne

private theorem append_path_at {a b c : V} {p : G.Walk a b} {r : G.Walk b c}
    (hp : p.IsPath) (hr : r.IsPath)
    (common : ∀ x ∈ walkVertices p, x ∈ walkVertices r → x = b) :
    (p.append r).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hp, hr.tail, ?_⟩
  intro x hx hy
  have eq := common x hx (List.mem_of_mem_tail hy)
  have h := hr.support_nodup
  rw [← r.cons_tail_support] at h
  exact (List.nodup_cons.mp h).1 (eq ▸ hy)

/-- The crosscut follows the left side rung, the inner side arc and the
right side rung in reverse. -/
@[expose] noncomputable def divider (hom : D.Homogeneous) (k : Fin 7) :
    G.Walk (R.sideVertex k 0 0) (R.sideVertex k 0 1) :=
  ((R.sideRung hom k 0).append (R.sideArc hom k 1)).append (R.sideRung hom k 1).reverse

theorem divider_path (hom : D.Homogeneous) (k : Fin 7) : (R.divider hom k).IsPath := by
  apply append_path_at
  · exact append_path_at (R.sideRung_path hom k 0) (R.sideArc_path hom k 1)
      (fun _ hx hy => R.side_contact hom k 1 0 hx (R.sideArc_le hom k 1 hy))
  · exact (R.sideRung_path hom k 1).reverse
  · intro x hx hy
    change x ∈ ((R.sideRung hom k 0).append (R.sideArc hom k 1)).support at hx
    change x ∈ (R.sideRung hom k 1).reverse.support at hy
    rw [Walk.mem_support_append_iff] at hx
    rw [Walk.support_reverse, List.mem_reverse] at hy
    rcases hx with h | h
    · exact (Set.disjoint_left.mp (R.side_rungs_disjoint hom k) h hy).elim
    · exact R.side_contact hom k 1 1 hy (R.sideArc_le hom k 1 h)

theorem divider_long (hom : D.Homogeneous) (k : Fin 7) : 1 < (R.divider hom k).length := by
  have h := R.sideArc_long hom k 1
  rw [divider, Walk.length_append, Walk.length_append]
  omega

theorem divider_outer_contact (hom : D.Homogeneous) (k : Fin 7) :
    walkVertices (R.divider hom k) ∩ walkVertices (R.rim 0) ⊆
      {R.sideVertex k 0 0, R.sideVertex k 0 1} := by
  rintro x ⟨hx, hy⟩
  change x ∈ ((R.sideRung hom k 0).append (R.sideArc hom k 1) |>.append
    (R.sideRung hom k 1).reverse).support at hx
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
  rcases hx with (h | h) | h
  · exact Or.inl (R.side_contact hom k 0 0 h hy)
  · exact (Set.disjoint_left.mp R.disjoint hy (R.sideArc_le hom k 1 h)).elim
  · exact Or.inr (R.side_contact hom k 0 1 h hy)

theorem sideVertex_ne (hom : D.Homogeneous) (k : Fin 7) : R.sideVertex k 0 0 ≠ R.sideVertex k 0 1 :=
  fun he => Set.disjoint_left.mp (R.side_rungs_disjoint hom k)
    (R.sideRung hom k 0).start_mem_support (he.symm ▸ (R.sideRung hom k 1).start_mem_support)

theorem sideArc_contact (hom : D.Homogeneous) (k : Fin 7) :
    walkVertices (R.sideArc hom k 0) ∩ walkVertices (R.sideComplement k 0).reverse ⊆
      {R.sideVertex k 0 0, R.sideVertex k 0 1} := by
  rintro x ⟨hx, hy⟩
  change x ∈ (R.sideComplement k 0).reverse.support at hy
  rw [Walk.support_reverse, List.mem_reverse] at hy
  exact cycle_arcs_meet_at_ends (R.sideVertex_ne hom k) (R.sideArc_cycle hom k 0) hx hy

theorem divider_retained (hom : D.Homogeneous) (k : Fin 7) :
    walkVertices (R.divider hom k) ⊆ (range P.apices)ᶜ := by
  intro x hx hA
  change x ∈ ((R.sideRung hom k 0).append (R.sideArc hom k 1) |>.append
    (R.sideRung hom k 1).reverse).support at hx
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
  have avoid (i : Fin 2) (hx : x ∈ walkVertices (R.sideRung hom k i)) : False := by
    rw [R.sideRung_support hom k i] at hx
    exact Set.disjoint_left.mp ((P.rung (sideIndex k i)).avoids_stationary P.moving (empty_subset _))
      hx (P.apices_stationary hA)
  rcases hx with (h | h) | h
  · exact avoid 0 h
  · exact Set.disjoint_left.mp (R.avoids_apices 1) (R.sideArc_le hom k 1 h) hA
  · exact avoid 1 h

/-- Each actual sector boundary is obtained by a crosscut of the
facial disc, using the two side rungs and their intervening inner arc. -/
theorem drawn_rim_cut (hom : D.Homogeneous) (k : Fin 7)
    (E : HP25.PlaneEmbedding G (range P.apices)ᶜ)
    (inside : E.U ⊆ Surface.closedInner (DrawnPath.lines E (R.rim 0) (R.rim 0).length)) :
    let c := R.rim 0
    let p := R.sideArc hom k 0
    let q := (R.sideComplement k 0).reverse
    let r := R.divider hom k
    Surface.IsOArc (DrawnPath.lines E c c.length) ∧
      ∃ a b e : unitInterval → ℂ, Surface.IsCut (DrawnPath.lines E c c.length) a b e ∧
        range a = DrawnPath.lines E p p.length ∧ range b = DrawnPath.lines E q q.length ∧
        range e = DrawnPath.lines E r r.length := by
  let c := R.rim 0
  let p := R.sideArc hom k 0
  let p' := R.sideComplement k 0
  let q := p'.reverse
  let r := R.divider hom k
  have hp' : walkVertices q ⊆ walkVertices c := by
    intro x hx
    change x ∈ p'.reverse.support at hx
    rw [Walk.support_reverse, List.mem_reverse] at hx
    exact R.sideComplement_le hom k 0 hx
  have hC : walkVertices c ⊆ (range P.apices)ᶜ :=
    fun _ hx => Set.disjoint_left.mp (R.avoids_apices 0) hx
  have ink : DrawnPath.lines E p p.length ∪ DrawnPath.lines E q q.length = DrawnPath.lines E c c.length := by
    rw [DrawnPath.lines_reverse, ← DrawnPath.lines_append, DrawnPath.lines_eq_edges, DrawnPath.lines_eq_edges]
    have hc : (p.append p').edgeSet = c.edgeSet := cycle_wrap_edges (sidePos_order hom k 0).le
    rw [hc]
  have h := DrawnPath.exists_cut_of_walks (E := E) p q r (R.sideVertex_ne hom k)
    (R.sideArc_path hom k 0) (R.sideComplement_path hom k 0).reverse (R.divider_path hom k)
    ((R.sideArc_le hom k 0).trans hC) (hp'.trans hC) (R.divider_retained hom k)
    (R.sideArc_long hom k 0) (R.divider_long hom k) (R.sideArc_contact hom k)
    (fun _ h => R.divider_outer_contact hom k ⟨h.1, R.sideArc_le hom k 0 h.2⟩)
    (fun _ h => R.divider_outer_contact hom k ⟨h.1, hp' h.2⟩) (ink.symm ▸ inside)
  dsimp only at h ⊢
  rw [ink] at h
  exact h

theorem sideArc_of_foot (hom : D.Homogeneous) (k : Fin 7) (s : Fin 2) (j : Fin 154)
    (h : (P.rung j).foot s ∈ walkVertices (R.sideArc hom k s)) :
    sideIndex k 0 ≤ j ∧ j ≤ sideIndex k 1 := by
  have hj := R.getVert_foot hom s j
  have hs := R.sidePos_lt hom k s 1
  rw [← hj] at h
  change (R.rim s).getVert (footPos P s j) ∈ walkVertices
    (walkInterval (R.rim s) _ _ (sidePos_order hom k s).le) at h
  obtain ⟨p, h₀, h₁, eq⟩ := walkInterval_support (R.rim s) _ _ _ h
  have he := (R.isCycle s).getVert_injOn'
    (show p ≤ (R.rim s).length - 1 by omega)
    (show footPos P s j ≤ (R.rim s).length - 1 by have := R.foot_lt hom s j; omega) eq
  subst p
  exact ⟨(foot_order hom s).le_iff_le.mp h₀, (foot_order hom s).le_iff_le.mp h₁⟩

theorem sideArc_pairwise (hom : D.Homogeneous) (s : Fin 2) :
    Pairwise fun i j => Disjoint (walkVertices (R.sideArc hom i s)) (walkVertices (R.sideArc hom j s)) := by
  have ordered {i j : Fin 7} (hij : i < j) :
      Disjoint (walkVertices (R.sideArc hom i s)) (walkVertices (R.sideArc hom j s)) := by
    apply Set.disjoint_left.mpr
    intro x hi hj
    change x ∈ walkVertices (walkInterval (R.rim s) _ _ (sidePos_order hom i s).le) at hi
    change x ∈ walkVertices (walkInterval (R.rim s) _ _ (sidePos_order hom j s).le) at hj
    obtain ⟨a, _, ha, ea⟩ := walkInterval_support (R.rim s) _ _ _ hi
    obtain ⟨b, hb, hb', eb⟩ := walkInterval_support (R.rim s) _ _ _ hj
    have hla := R.sidePos_lt hom i s 1
    have hlb := R.sidePos_lt hom j s 1
    have h : a < b :=
      ha.trans_lt ((foot_order hom s (sectorIndex_separated hij)).trans_le hb)
    exact h.ne ((R.isCycle s).getVert_injOn'
      (show a ≤ (R.rim s).length - 1 by omega)
      (show b ≤ (R.rim s).length - 1 by omega) (ea.trans eb.symm))
  intro i j h
  rcases lt_or_gt_of_ne h with h | h
  · exact ordered h
  · exact (ordered h).symm

theorem sideIndex_separated {i j : Fin 7} (h : i < j) (s t : Fin 2) :
    sideIndex i s < sideIndex j t := by
  have h₁ : sideIndex i s ≤ sectorIndex i 21 :=
    (sectorIndex_order i).monotone (Fin.le_last _)
  have h₂ : sectorIndex j 0 ≤ sideIndex j t :=
    (sectorIndex_order j).monotone (Fin.zero_le _)
  exact h₁.trans_lt ((sectorIndex_separated h).trans_le h₂)

theorem sideRung_pairwise (hom : D.Homogeneous) {i j : Fin 7} (h : i ≠ j) (s t : Fin 2) :
    Disjoint (walkVertices (R.sideRung hom i s)) (walkVertices (R.sideRung hom j t)) := by
  rw [R.sideRung_support, R.sideRung_support]
  apply P.rungs_disjoint hom
  rcases lt_or_gt_of_ne h with h | h
  · exact (sideIndex_separated h s t).ne
  · exact (sideIndex_separated h t s).ne.symm

theorem sideRung_avoids_other_arc (hom : D.Homogeneous) {i j : Fin 7} (h : i ≠ j) (s t : Fin 2) :
    Disjoint (walkVertices (R.sideRung hom i s)) (walkVertices (R.sideArc hom j t)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  have he := (R.side_contact hom i t s hx (R.sideArc_le hom j t hy)).trans (R.sideVertex_eq hom i t s)
  have hm := R.sideArc_of_foot hom j t (sideIndex i s) (he ▸ hy)
  rcases lt_or_gt_of_ne h with h | h
  · exact (sideIndex_separated h s 0).not_ge hm.1
  · exact (sideIndex_separated h 1 s).not_ge hm.2

/-- The four sides are the exact support of the closed sector outline. -/
theorem sector_outline_support (hom : D.Homogeneous) (k : Fin 7) :
    walkVertices ((R.sideArc hom k 0).append (R.divider hom k).reverse) =
      walkVertices (R.sideArc hom k 0) ∪ walkVertices (R.sideArc hom k 1) ∪
        walkVertices (R.sideRung hom k 0) ∪ walkVertices (R.sideRung hom k 1) := by
  ext x
  change x ∈ ((R.sideArc hom k 0).append
    (((R.sideRung hom k 0).append (R.sideArc hom k 1)).append (R.sideRung hom k 1).reverse).reverse).support ↔ _
  simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse]
  change _ ↔ ((x ∈ (R.sideArc hom k 0).support ∨ x ∈ (R.sideArc hom k 1).support) ∨
    x ∈ (R.sideRung hom k 0).support) ∨ x ∈ (R.sideRung hom k 1).support
  tauto

theorem sector_outlines_disjoint (hom : D.Homogeneous) :
    Pairwise fun i j => Disjoint
      (walkVertices ((R.sideArc hom i 0).append (R.divider hom i).reverse))
      (walkVertices ((R.sideArc hom j 0).append (R.divider hom j).reverse)) := by
  intro i j h
  rw [R.sector_outline_support hom i, R.sector_outline_support hom j]
  have arcs (s t : Fin 2) :
      Disjoint (walkVertices (R.sideArc hom i s)) (walkVertices (R.sideArc hom j t)) := by
    by_cases hn : s = t
    · subst t
      exact R.sideArc_pairwise hom s h
    · have eqs : (s = 0 ∧ t = 1) ∨ (s = 1 ∧ t = 0) := (by decide :
          ∀ x y : Fin 2, x ≠ y → (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0)) s t hn
      rcases eqs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact R.disjoint.mono (R.sideArc_le hom i 0) (R.sideArc_le hom j 1)
      · exact R.disjoint.symm.mono (R.sideArc_le hom i 1) (R.sideArc_le hom j 0)
  have rungs := R.sideRung_pairwise hom h
  have rung_arc := R.sideRung_avoids_other_arc hom h
  have arc_rung (s t : Fin 2) := (R.sideRung_avoids_other_arc hom h.symm t s).symm
  have against_arc (t : Fin 2) :=
    (((arcs 0 t).union_left (arcs 1 t)).union_left (rung_arc 0 t)).union_left (rung_arc 1 t)
  have against_rung (t : Fin 2) :=
    (((arc_rung 0 t).union_left (arc_rung 1 t)).union_left (rungs 0 t)).union_left (rungs 1 t)
  exact (((against_arc 0).union_right (against_arc 1)).union_right (against_rung 0)).union_right
    (against_rung 1)

end Paper2.RuralStrip.OrderedRimPair
