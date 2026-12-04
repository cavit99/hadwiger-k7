module

public import Paper2.ReturnFrame

/-! The arms along labelled rails, including the restored interface
segments used by a transferred contact. -/

@[expose] public section

namespace Paper2
namespace ReturnFrame

open GraphMinor Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}
variable {D : RailDecomp G q (n + 1)} (F : ReturnFrame q (n + 1))
variable {held nominated : Set (Fin q)} {deleted : Set V}

namespace Contact

def tipIndex (s : Bool) (i : Fin q) : Contact D held nominated deleted → Fin (n + 1)
  | .stationary .. => 0
  | .outside .. => if s then F.evenFinish s i else F.evenStart s i
  | .nominated .. | .middle .. => if s then F.evenStart s i else F.evenFinish s i

def armLower (s : Bool) (i : Fin q) (t : Contact D held nominated deleted) : Fin (n + 1) :=
  min (t.position F s) (t.tipIndex F s i)

def armUpper (s : Bool) (i : Fin q) (t : Contact D held nominated deleted) : Fin (n + 1) :=
  max (t.position F s) (t.tipIndex F s i)

theorem armBounds_le (s : Bool) (i : Fin q) (t : Contact D held nominated deleted) :
    t.armLower F s i ≤ t.armUpper F s i :=
  (min_le_left _ _).trans (le_max_left _ _)

noncomputable def railArm (s : Bool) (i : Fin q) (t : Contact D held nominated deleted) :
    G.Walk (t.vertex F s) (D.contact (t.tipIndex F s i) t.label) :=
  if h : t.position F s ≤ t.tipIndex F s i then D.route h t.label
  else (D.route (le_of_lt (lt_of_not_ge h)) t.label).reverse

theorem railArm_vertices (s : Bool) (i : Fin q) (t : Contact D held nominated deleted) :
    walkVertices (t.railArm F s i) = walkVertices (D.route (t.armBounds_le F s i) t.label) := by
  have support_eq {a b c d : Fin (n + 1)} (hab : a ≤ b) (hcd : c ≤ d)
      (ha : a = c) (hb : b = d) :
      walkVertices (D.route hab t.label) = walkVertices (D.route hcd t.label) := by
    subst c
    subst d
    rfl
  unfold railArm vertex
  by_cases h : t.position F s ≤ t.tipIndex F s i
  · rw [dite_eq_left h]
    exact support_eq h (t.armBounds_le F s i) (min_eq_left h).symm (max_eq_right h).symm
  · rw [dite_eq_right h]
    have he : t.tipIndex F s i ≤ t.position F s := le_of_not_ge h
    have hSupport := support_eq he (t.armBounds_le F s i) (min_eq_right he).symm (max_eq_left he).symm
    simpa only [walkVertices, Walk.support_reverse, List.mem_reverse] using hSupport

theorem tip_on_even_rail (s : Bool) (i : Fin q)
    (t : Contact D held nominated deleted) :
    D.contact (t.tipIndex F s i) t.label ∈
      (D.route (F.even_nonempty s i).le t.label).support := by
  cases t <;> cases s <;> first
  | exact (D.route (F.even_nonempty _ i).le _).start_mem_support
  | exact (D.route (F.even_nonempty _ i).le _).end_mem_support
  | rename_i r hr hk
    change D.contact 0 r ∈ (D.route (F.even_nonempty _ i).le r).support
    rw [← hr (F.evenStart _ i)]
    exact (D.route (F.even_nonempty _ i).le r).start_mem_support

theorem stationary_tip_eq (s : Bool) (i : Fin q) (t : Contact D held nominated deleted)
    (h : t.label ∉ D.movingRails) :
    D.contact (t.tipIndex F s i) t.label = t.vertex F s := by
  have hs : D.Stationary t.label := by simpa [RailDecomp.movingRails] using h
  exact (hs (t.tipIndex F s i)).trans (hs (t.position F s)).symm

theorem tip_avoids_deleted (s : Bool) (i : Fin q)
    (t : Contact D held nominated deleted)
    (hNom : nominated ⊆ D.movingRails) (hD : deleted ⊆ D.stationaryVertices) :
    D.contact (t.tipIndex F s i) t.label ∉ deleted := by
  have moving {r : Fin q} (hr : r ∈ D.movingRails) (j : Fin (n + 1)) :
      D.contact j r ∉ deleted :=
    fun hx => Set.disjoint_left.mp (D.route_avoids_stationary (a := j) (b := j) le_rfl hr)
      (D.route le_rfl r).start_mem_support (hD hx)
  cases t with
  | stationary _ _ h => exact h
  | outside _ hr => exact moving hr _
  | nominated _ hr => exact moving (hNom hr) _
  | middle _ hr _ => exact moving hr _

private theorem distinct_arm_intervals
    (hNom : nominated ⊆ D.movingRails) (hHeld : nominated ⊆ held)
    (i : Bool → Fin q) {s t : Bool} (x y : Contact D held nominated deleted)
    (hxy : x.label = y.label) (hne : x.vertex F s ≠ y.vertex F t) :
    x.armUpper F s (i s) < y.armLower F t (i t) ∨
      y.armUpper F t (i t) < x.armLower F s (i s) := by
  have hl₁ := F.before_even false (i false)
  have hl₂ := F.even_nonempty false (i false)
  have hl₃ := F.after_even false (i false)
  have hr₁ := F.before_even true (i true)
  have hr₂ := F.even_nonempty true (i true)
  have hr₃ := F.after_even true (i true)
  have hlm := F.before_middle
  have hmr := F.after_middle
  change F.outerLeft < _ at hl₁
  change _ < F.innerLeft at hl₃
  change F.innerRight < _ at hr₁
  change _ < F.outerRight at hr₃
  cases s <;> cases t <;> cases x <;> cases y <;> simp only [label] at hxy <;> subst_vars
  all_goals first
    | exact (hne rfl).elim
    | exfalso; change ∀ ⦃r⦄, r ∈ nominated → ¬ D.Stationary r at hNom
      solve_by_elim [hNom, hHeld, RailDecomp.movingRails]
    | simp [armUpper, armLower, position, tipIndex, ReturnFrame.outside, ReturnFrame.inside]
      omega

theorem railArm_ownership (h : D.Homogeneous)
    (hNom : nominated ⊆ D.movingRails) (hHeld : nominated ⊆ held)
    (i : Bool → Fin q) {s t : Bool} (x y : Contact D held nominated deleted)
    (hne : x.vertex F s ≠ y.vertex F t) :
    Disjoint (walkVertices (x.railArm F s (i s))) (walkVertices (y.railArm F t (i t))) := by
  rw [x.railArm_vertices, y.railArm_vertices]
  by_cases hr : x.label = y.label
  · have hx : x.label ∈ D.movingRails := by
      by_contra hn
      have hs : D.Stationary x.label := by simpa [RailDecomp.movingRails] using hn
      have hs' : D.Stationary y.label := hr ▸ hs
      exact hne ((hs (x.position F s)).trans
        ((congrArg (D.contact 0) hr).trans (hs' (y.position F t)).symm))
    have hy : y.label ∈ D.movingRails := hr ▸ hx
    have hxSub : walkVertices (D.route (x.armBounds_le F s (i s)) x.label) ⊆
        D.cuts.slab (x.armLower F s (i s)) (x.armUpper F s (i s)) \ D.stationaryVertices :=
      fun _ hz => ⟨D.route_in_slab _ _ hz, Set.disjoint_left.mp (D.route_avoids_stationary _ hx) hz⟩
    have hySub : walkVertices (D.route (y.armBounds_le F t (i t)) y.label) ⊆
        D.cuts.slab (y.armLower F t (i t)) (y.armUpper F t (i t)) \ D.stationaryVertices :=
      fun _ hz => ⟨D.route_in_slab _ _ hz, Set.disjoint_left.mp (D.route_avoids_stationary _ hy) hz⟩
    rcases distinct_arm_intervals F hNom hHeld i x y hr hne with hg | hg
    · exact (RailDecomp.slabs_inter_disjoint_off_stationary h hg).mono hxSub hySub
    · exact (RailDecomp.slabs_inter_disjoint_off_stationary h hg).symm.mono hxSub hySub
  · exact D.route_disjoint _ _ hr

end Contact

theorem _root_.Paper2.RailDecomp.route_vertices_union (D : RailDecomp G q (n + 1))
    {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b ≤ c) (r : Fin q) :
    walkVertices (D.route (hab.trans hbc) r) =
      walkVertices (D.route hab r) ∪ walkVertices (D.route hbc r) := by
  apply Set.Subset.antisymm
  · intro x hx
    obtain ⟨i, hi, hia, hic⟩ := D.route_vertex_position (hab.trans hbc) r hx
    by_cases hib : i ≤ D.position r b
    · exact Or.inl (hi ▸ D.mem_route_of_position hab r hia hib)
    · exact Or.inr (hi ▸ D.mem_route_of_position hbc r (le_of_not_ge hib) hic)
  · exact Set.union_subset
      (D.route_support_mono (hab.trans hbc) hab le_rfl hbc r)
      (D.route_support_mono (hab.trans hbc) hbc hab le_rfl r)

theorem _root_.Paper2.RailDecomp.moving_segment_after (D : RailDecomp G q (n + 1))
    (h : D.Homogeneous) {a b c : Fin (n + 1)} (hab : a ≤ b) (hca : c < a)
    {r : Fin q} (hr : r ∈ D.movingRails) :
    Disjoint (D.cuts.left c) (walkVertices (D.route hab r)) := by
  rw [Set.disjoint_left]
  intro x hx hxR
  have hR := D.route_in_slab hab r hxR
  have ha := D.contact_unique a r x (D.route_support hab r hxR)
    (D.cuts.decomposition_portal a ▸ ⟨D.cuts.left_mono hca.le hx, hR.1⟩)
  have hc := D.contact_unique c r x (D.route_support hab r hxR)
    (D.cuts.decomposition_portal c ▸ ⟨hx, D.cuts.right_anti hca.le hR.1⟩)
  exact RailDecomp.neq_of_not_stationary h hca hr (hc.symm.trans ha)

theorem _root_.Paper2.RailDecomp.moving_segment_before (D : RailDecomp G q (n + 1))
    (h : D.Homogeneous) {a b c : Fin (n + 1)} (hab : a ≤ b) (hbc : b < c)
    {r : Fin q} (hr : r ∈ D.movingRails) :
    Disjoint (D.cuts.right c) (walkVertices (D.route hab r)) := by
  rw [Set.disjoint_left]
  intro x hx hxR
  have hR := D.route_in_slab hab r hxR
  have hb := D.contact_unique b r x (D.route_support hab r hxR)
    (D.cuts.decomposition_portal b ▸ ⟨hR.2, D.cuts.right_anti hbc.le hx⟩)
  have hc := D.contact_unique c r x (D.route_support hab r hxR)
    (D.cuts.decomposition_portal c ▸ ⟨D.cuts.left_mono hbc.le hR.2, hx⟩)
  exact RailDecomp.neq_of_not_stationary h hbc hr (hb.symm.trans hc)

namespace Contact

theorem railArm_fixed_contact (h : D.Homogeneous) (hNom : nominated ⊆ D.movingRails)
    (hHeld : nominated ⊆ held) (s : Bool) (i : Fin q) (t : Contact D held nominated deleted)
    {z : V} (hz : z ∈ ((F.originalEnd D.cuts false ∪ F.originalEnd D.cuts true) ∪
      (F.nominatedVertices D nominated false ∪ F.nominatedVertices D nominated true)))
    (hzArm : z ∈ walkVertices (t.railArm F s i)) : z = t.vertex F s := by
  rw [t.railArm_vertices] at hzArm
  let a := t.armLower F s i
  let b := t.armUpper F s i
  let hab : a ≤ b := t.armBounds_le F s i
  change z ∈ walkVertices (D.route hab t.label) at hzArm
  by_cases hm : t.label ∈ D.movingRails
  swap
  · have hs : D.Stationary t.label := by simpa [RailDecomp.movingRails] using hm
    have he : walkVertices (D.route hab t.label) = {D.contact 0 t.label} :=
      D.stationary_route_support hab hs
    rw [he] at hzArm
    exact (Set.mem_singleton_iff.mp hzArm).trans (hs (t.position F s)).symm
  have left_before : F.outerLeft < a ∨ (a = F.outerLeft ∧ t.position F s = F.outerLeft) := by
    have hl₁ : F.outerLeft < F.evenStart false i := F.before_even false i
    have hl₂ := F.even_nonempty false i
    have hl₃ : F.evenFinish false i < F.innerLeft := F.after_even false i
    have hr₁ : F.innerRight < F.evenStart true i := F.before_even true i
    have hr₂ := F.even_nonempty true i
    have hr₃ : F.evenFinish true i < F.outerRight := F.after_even true i
    have hlm := F.before_middle
    have hmr := F.after_middle
    cases s <;> cases t
    all_goals first
      | exact (hm ‹D.Stationary _›).elim
      | simp [a, armLower, position, tipIndex, ReturnFrame.outside, ReturnFrame.inside,
          min_eq_left hl₁.le, min_eq_right hr₃.le]
        all_goals omega
  have right_after : b < F.outerRight ∨ (b = F.outerRight ∧ t.position F s = F.outerRight) := by
    have hl₁ : F.outerLeft < F.evenStart false i := F.before_even false i
    have hl₂ := F.even_nonempty false i
    have hl₃ : F.evenFinish false i < F.innerLeft := F.after_even false i
    have hr₁ : F.innerRight < F.evenStart true i := F.before_even true i
    have hr₂ := F.even_nonempty true i
    have hr₃ : F.evenFinish true i < F.outerRight := F.after_even true i
    have hlm := F.before_middle
    have hmr := F.after_middle
    cases s <;> cases t
    all_goals first
      | exact (hm ‹D.Stationary _›).elim
      | simp [b, armUpper, position, tipIndex, ReturnFrame.outside, ReturnFrame.inside,
          max_eq_right hl₁.le, max_eq_left hr₃.le]
        all_goals omega
  rcases hz with (hz | hz) | hz
  · change z ∈ D.cuts.left F.outerLeft at hz
    rcases left_before with hl | ⟨he, hp⟩
    · exact (Set.disjoint_left.mp (D.moving_segment_after h hab hl hm) hz hzArm).elim
    · have hS := D.route_in_slab hab t.label hzArm
      have hP : z ∈ D.cuts.decomposition.portal F.outerLeft :=
        D.cuts.decomposition_portal F.outerLeft ▸ ⟨hz, he ▸ hS.1⟩
      simpa only [vertex, hp] using D.contact_unique F.outerLeft t.label z (D.route_support hab t.label hzArm) hP
  · change z ∈ D.cuts.right F.outerRight at hz
    rcases right_after with hl | ⟨he, hp⟩
    · exact (Set.disjoint_left.mp (D.moving_segment_before h hab hl hm) hz hzArm).elim
    · have hS := D.route_in_slab hab t.label hzArm
      have hP : z ∈ D.cuts.decomposition.portal F.outerRight :=
        D.cuts.decomposition_portal F.outerRight ▸ ⟨he ▸ hS.2, hz⟩
      simpa only [vertex, hp] using D.contact_unique F.outerRight t.label z (D.route_support hab t.label hzArm) hP
  · have nom (side : Bool) (hz : z ∈ F.nominatedVertices D nominated side) : z = t.vertex F s := by
      obtain ⟨r, hr, rfl⟩ := hz
      have he : t.label = r := by
        by_contra hn
        exact Set.disjoint_left.mp (D.disjoint hn) (D.route_support hab t.label hzArm)
          (D.contact_mem (F.inside side) r).1
      have hj := D.contact_in_slab_index h (hNom hr) (D.route_in_slab hab t.label hzArm)
      have hp : F.inside side = t.position F s := by
        have hl₁ : F.outerLeft < F.evenStart false i := F.before_even false i
        have hl₂ := F.even_nonempty false i
        have hl₃ : F.evenFinish false i < F.innerLeft := F.after_even false i
        have hr₁ : F.innerRight < F.evenStart true i := F.before_even true i
        have hr₂ := F.even_nonempty true i
        have hr₃ : F.evenFinish true i < F.outerRight := F.after_even true i
        have hlm := F.before_middle
        have hmr := F.after_middle
        cases s <;> cases side <;> cases t <;> simp only [label] at he <;> subst r
        all_goals first
          | rfl
          | exact (hm ‹D.Stationary _›).elim
          | exfalso; solve_by_elim [hHeld]
          | simp [a, b, armLower, armUpper, position, tipIndex, ReturnFrame.outside, ReturnFrame.inside] at hj ⊢
            omega
      rw [vertex, he, hp]
    exact hz.elim (nom false) (nom true)

end Contact

variable (D)

abbrev middleOrder : F.innerLeft ≤ F.innerRight :=
  (F.before_middle.trans F.after_middle).le

def middleRail (r : Fin q) : Set V := walkVertices (D.route F.middleOrder r)

def enlargedEnds : Set V := D.cuts.left F.innerLeft ∪ D.cuts.right F.innerRight

def retainedVertices (held nominated : Set (Fin q)) (deleted : Set V) : Set V :=
  (F.enlargedEnds D ∪ ⋃ r ∈ heldᶜ, F.middleRail D r) \
    (deleted ∪ (⋃ r ∈ held, F.middleRail D r) \
      (F.nominatedVertices D nominated false ∪ F.nominatedVertices D nominated true))

theorem retain_left (h : D.Homogeneous) {held nominated : Set (Fin q)} {deleted : Set V}
    (hHeld : held ⊆ D.movingRails) {j : Fin (n + 1)} (hj : j < F.innerLeft)
    {x : V} (hx : x ∈ D.cuts.left j) (hD : x ∉ deleted) :
    x ∈ F.retainedVertices D held nominated deleted := by
  refine ⟨Or.inl (Or.inl (D.cuts.left_mono hj.le hx)), fun h' => h'.elim hD ?_⟩
  intro hBad
  obtain ⟨r, hr, hxR⟩ := Set.mem_iUnion₂.mp hBad.1
  exact Set.disjoint_left.mp (D.moving_segment_after h F.middleOrder hj (hHeld hr)) hx hxR

theorem retain_right (h : D.Homogeneous) {held nominated : Set (Fin q)} {deleted : Set V}
    (hHeld : held ⊆ D.movingRails) {j : Fin (n + 1)} (hj : F.innerRight < j)
    {x : V} (hx : x ∈ D.cuts.right j) (hD : x ∉ deleted) :
    x ∈ F.retainedVertices D held nominated deleted := by
  refine ⟨Or.inl (Or.inr (D.cuts.right_anti hj.le hx)), fun h' => h'.elim hD ?_⟩
  intro hBad
  obtain ⟨r, hr, hxR⟩ := Set.mem_iUnion₂.mp hBad.1
  exact Set.disjoint_left.mp (D.moving_segment_before h F.middleOrder hj (hHeld hr)) hx hxR

namespace Contact

theorem railArm_retained (h : D.Homogeneous) (hHeld : held ⊆ D.movingRails)
    (hNom : nominated ⊆ held) (hDeleted : deleted ⊆ D.stationaryVertices)
    (s : Bool) (i : Fin q) (t : Contact D held nominated deleted) :
    walkVertices (t.railArm F s i) ⊆ F.retainedVertices D held nominated deleted := by
  intro z hz
  rw [t.railArm_vertices] at hz
  let a := t.armLower F s i
  let b := t.armUpper F s i
  let hab : a ≤ b := t.armBounds_le F s i
  change z ∈ walkVertices (D.route hab t.label) at hz
  have hN := hNom.trans hHeld
  have hmDeleted {r : Fin q} (hr : r ∈ D.movingRails)
      (hz : z ∈ walkVertices (D.route hab r)) : z ∉ deleted :=
    fun hd => Set.disjoint_left.mp (D.route_avoids_stationary hab hr) hz (hDeleted hd)
  have hEvenL : F.evenFinish false i < F.innerLeft := F.after_even false i
  have hEvenR : F.innerRight < F.evenStart true i := F.before_even true i
  cases t with
  | stationary r hr hKeep =>
    have hEq : walkVertices (D.route hab r) = {D.contact 0 r} :=
      D.stationary_route_support hab hr
    change z ∈ walkVertices (D.route hab r) at hz
    rw [hEq] at hz
    have he := Set.mem_singleton_iff.mp hz
    have hPort : z ∈ D.cuts.decomposition.portal F.outerLeft :=
      D.stationaryVertices_in_portal F.outerLeft ⟨r, hr, he.symm⟩
    rw [D.cuts.decomposition_portal] at hPort
    exact F.retain_left D h hHeld F.left_order hPort.1 (he.symm ▸ hKeep)
  | outside r hr =>
    change z ∈ walkVertices (D.route hab r) at hz
    have hZ := D.route_in_slab hab r hz
    cases s
    · have hb : b < F.innerLeft := by
        have ho : F.outerLeft < F.evenStart false i := F.before_even false i
        simp [b, armUpper, position, tipIndex, ReturnFrame.outside, max_eq_right ho.le]
        exact (F.even_nonempty false i).trans hEvenL
      exact F.retain_left D h hHeld hb hZ.2 (hmDeleted hr hz)
    · have ha : F.innerRight < a := by
        have ho : F.evenFinish true i < F.outerRight := F.after_even true i
        simp [a, armLower, position, tipIndex, ReturnFrame.outside, min_eq_right ho.le]
        exact hEvenR.trans (F.even_nonempty true i)
      exact F.retain_right D h hHeld ha hZ.1 (hmDeleted hr hz)
  | nominated r hr =>
    change z ∈ walkVertices (D.route hab r) at hz
    have hZ := D.route_in_slab hab r hz
    have keep : ∀ u ∈ held, z ∈ F.middleRail D u →
        z ∈ F.nominatedVertices D nominated false ∪ F.nominatedVertices D nominated true := by
      intro u hu hzR
      have he : r = u := by
        by_contra hn
        exact Set.disjoint_left.mp (D.route_disjoint hab F.middleOrder hn) hz hzR
      subst u
      cases s
      · have hb : b = F.innerLeft := by
          simp [b, armUpper, position, tipIndex, ReturnFrame.inside, max_eq_left hEvenL.le]
        have hZr := D.routes_intersect_at_contact hab hb.le F.middleOrder r hz hzR
        exact Or.inl ⟨r, hr, (congrArg (fun j => D.contact j r) hb).symm.trans hZr.symm⟩
      · have ha : a = F.innerRight := by
          simp [a, armLower, position, tipIndex, ReturnFrame.inside, min_eq_left hEvenR.le]
        have hZr := D.routes_intersect_at_contact F.middleOrder ha.ge hab r hzR hz
        exact Or.inr ⟨r, hr, hZr.symm⟩
    refine ⟨Or.inl ?_, fun hb => hb.elim (hmDeleted (hN hr) hz) ?_⟩
    · cases s
      · have hb : b = F.innerLeft := by
          simp [b, armUpper, position, tipIndex, ReturnFrame.inside, max_eq_left hEvenL.le]
        exact Or.inl (hb ▸ hZ.2)
      · have ha : a = F.innerRight := by
          simp [a, armLower, position, tipIndex, ReturnFrame.inside, min_eq_left hEvenR.le]
        exact Or.inr (ha ▸ hZ.1)
    · rintro ⟨hZr, hn⟩
      obtain ⟨u, hu, huz⟩ := Set.mem_iUnion₂.mp hZr
      exact hn (keep u hu huz)
  | middle r hr hKeep =>
    change z ∈ walkVertices (D.route hab r) at hz
    refine ⟨?_, fun hb => hb.elim (hmDeleted hr hz) ?_⟩
    · cases s
      · have ha : a = F.evenFinish false i := by
          simp [a, armLower, position, tipIndex, min_eq_right (hEvenL.trans F.before_middle).le]
        have hb : b = F.middle := by
          simp [b, armUpper, position, tipIndex, max_eq_left (hEvenL.trans F.before_middle).le]
        have hZ := D.route_support_mono (hEvenL.le.trans F.middleOrder) hab ha.ge
          (hb.trans_le F.after_middle.le) r hz
        change z ∈ walkVertices (D.route (hEvenL.le.trans F.middleOrder) r) at hZ
        rw [D.route_vertices_union hEvenL.le F.middleOrder r] at hZ
        exact hZ.elim (fun hz => Or.inl (Or.inl (D.route_in_slab hEvenL.le r hz).2))
          (fun hz => Or.inr (Set.mem_iUnion₂.mpr ⟨r, hKeep, hz⟩))
      · have ha : a = F.middle := by
          simp [a, armLower, position, tipIndex, min_eq_left (F.after_middle.trans hEvenR).le]
        have hb : b = F.evenStart true i := by
          simp [b, armUpper, position, tipIndex, max_eq_right (F.after_middle.trans hEvenR).le]
        have hZ := D.route_support_mono (F.middleOrder.trans hEvenR.le) hab
          (F.before_middle.le.trans_eq ha.symm) hb.le r hz
        change z ∈ walkVertices (D.route (F.middleOrder.trans hEvenR.le) r) at hZ
        rw [D.route_vertices_union F.middleOrder hEvenR.le r] at hZ
        exact hZ.elim (fun hz => Or.inr (Set.mem_iUnion₂.mpr ⟨r, hKeep, hz⟩))
          (fun hz => Or.inl (Or.inr (D.route_in_slab hEvenR.le r hz).1))
    · rintro ⟨hZr, _⟩
      obtain ⟨u, hu, huz⟩ := Set.mem_iUnion₂.mp hZr
      have hne : r ≠ u := fun he => hKeep (he.symm ▸ hu)
      exact Set.disjoint_left.mp (D.route_disjoint hab F.middleOrder hne) hz huz

end Contact

noncomputable def railArmsIn {H : SimpleGraph V}
    (h : D.Homogeneous) (hHeld : held ⊆ D.movingRails)
    (hNom : nominated ⊆ held) (hDeleted : deleted ⊆ D.stationaryVertices)
    (hH : ∀ (s : Bool) (i : Fin q) (t : Contact D held nominated deleted) ⦃e⦄,
      e ∈ (t.railArm F s i).edges → e ∈ H.edgeSet) :
    F.Arms D held nominated deleted H := by
  let Term s := F.terminal D held nominated deleted s
  let label (s : Bool) (t : Term s) := F.terminalContact D held nominated deleted t
  let tip (s : Bool) (i : Fin q) (t : Term s) :=
    D.contact ((label s t).tipIndex F s i) (label s t).label
  let arm (s : Bool) (i : Fin q) (t : Term s) : H.Walk t.val (tip s i t) :=
    (((label s t).railArm F s i).transfer H (fun _ h => hH s i (label s t) h)).copy
      (F.terminalContact_vertex D held nominated deleted t) rfl
  have support (s : Bool) (i : Fin q) (t : Term s) :
      walkVertices (arm s i t) = walkVertices ((label s t).railArm F s i) := by
    simp only [arm, walkVertices, Walk.support_copy, Walk.support_transfer]
  refine ⟨tip, arm, ?_, ?_, ?_, ?_, ?_⟩
  · exact fun s i t => (label s t).tip_on_even_rail F s i
  · intro s i t hn
    exact ((label s t).stationary_tip_eq F s i hn).trans
      (F.terminalContact_vertex D held nominated deleted t)
  · exact fun s i t => (label s t).tip_avoids_deleted F s i (hNom.trans hHeld) hDeleted
  · intro i s t x y hne
    rw [support, support]
    apply Contact.railArm_ownership F h (hNom.trans hHeld) hNom i
    rw [F.terminalContact_vertex D held nominated deleted x,
      F.terminalContact_vertex D held nominated deleted y]
    exact hne
  · intro s i t x hFixed hx
    rw [support] at hx
    exact ((label s t).railArm_fixed_contact F h (hNom.trans hHeld) hNom s i hFixed hx).trans
      (F.terminalContact_vertex D held nominated deleted t)

noncomputable def railArms (h : D.Homogeneous) (hHeld : held ⊆ D.movingRails)
    (hNom : nominated ⊆ held) (hDeleted : deleted ⊆ D.stationaryVertices) :
    F.Arms D held nominated deleted (returnGraph G (F.retainedVertices D held nominated deleted)) := by
  refine F.railArmsIn D h hHeld hNom hDeleted (fun s i t e => ?_)
  induction e using Sym2.inductionOn with
  | hf x y =>
    intro he
    let p := t.railArm F s i
    have kept := t.railArm_retained D F h hHeld hNom hDeleted s i
    exact ⟨p.edges_subset_edgeSet he, kept (p.fst_mem_support_of_mem_edges he),
      kept (p.snd_mem_support_of_mem_edges he)⟩

/-- Lemma 5.5 on a homogeneous rail decomposition with the stated two
collars. The support graph omits the discarded stationaries and every
protected middle rail vertex other than the four nominated terminals. -/
theorem linkage [Finite V] (hG : IsSevenConnected G) (h : D.Homogeneous)
    (hHeld : held ⊆ D.movingRails) (hNom : nominated ⊆ held) (hNomSize : nominated.ncard = 2)
    (hDeleted : deleted ⊆ D.stationaryVertices) (budget : deleted.ncard + held.ncard + 2 ≤ 7) :
    HasDisjointPaths (returnGraph G (F.retainedVertices D held nominated deleted))
      (F.nominatedVertices D nominated false) (F.nominatedVertices D nominated true) 2 := by
  apply F.linkage_with_arms D held nominated deleted hG h (hNom.trans hHeld) hNomSize hDeleted budget
    (F.railArms D h hHeld hNom hDeleted)
  · intro s x y hxy
    have hxD : x ∉ deleted := fun hd => hxy.2.1.2 (Or.inl hd)
    have hyD : y ∉ deleted := fun hd => hxy.2.2.2 (Or.inl hd)
    cases s
    · exact ⟨hxy.1, F.retain_left D h hHeld F.left_order hxy.2.1.1 hxD,
        F.retain_left D h hHeld F.left_order hxy.2.2.1 hyD⟩
    · exact ⟨hxy.1, F.retain_right D h hHeld F.right_order hxy.2.1.1 hxD,
        F.retain_right D h hHeld F.right_order hxy.2.2.1 hyD⟩
  · intro s i x y hxy
    cases s
    · have he : F.evenFinish false i < F.innerLeft := F.after_even false i
      exact ⟨hxy.1, F.retain_left D h hHeld he hxy.2.1.1.2 hxy.2.1.2,
        F.retain_left D h hHeld he hxy.2.2.1.2 hxy.2.2.2⟩
    · have he : F.innerRight < F.evenStart true i := F.before_even true i
      exact ⟨hxy.1, F.retain_right D h hHeld he hxy.2.1.1.1 hxy.2.1.2,
        F.retain_right D h hHeld he hxy.2.2.1.1 hxy.2.2.2⟩

end ReturnFrame
end Paper2
