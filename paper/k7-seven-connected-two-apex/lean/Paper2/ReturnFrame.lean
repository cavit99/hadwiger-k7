module

public import Paper2.ReturnSections

/-! The five portals and the even sections of a Return Lemma interval. -/

@[expose] public section

namespace Paper2

open GraphMinor Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q m : ℕ}

/-- From left to right, the two bounding portals of the left collar, the
central interface, and the two bounding portals of the right collar. -/
structure ReturnFrame (q m : ℕ) where
  outerLeft : Fin m
  innerLeft : Fin m
  middle : Fin m
  innerRight : Fin m
  outerRight : Fin m
  left_width : outerLeft.val + (2 * q + 1) ≤ innerLeft.val
  before_middle : innerLeft < middle
  after_middle : middle < innerRight
  right_width : innerRight.val + (2 * q + 1) ≤ outerRight.val

namespace ReturnFrame

variable (F : ReturnFrame q m)

def ofInterval {a b : Fin m} (h : a.val + (4 * q + 4) ≤ b.val) :
    ReturnFrame q m where
  outerLeft := a
  innerLeft := ⟨a.val + (2 * q + 1), by have := b.isLt; omega⟩
  middle := ⟨a.val + (2 * q + 2), by have := b.isLt; omega⟩
  innerRight := ⟨b.val - (2 * q + 1), by have := b.isLt; omega⟩
  outerRight := b
  left_width := le_rfl
  before_middle := by change a.val + (2 * q + 1) < a.val + (2 * q + 2); omega
  after_middle := by change a.val + (2 * q + 2) < b.val - (2 * q + 1); omega
  right_width := by change b.val - (2 * q + 1) + (2 * q + 1) ≤ b.val; omega

theorem left_order : F.outerLeft < F.innerLeft :=
  show F.outerLeft.val < F.innerLeft.val from by have := F.left_width; omega

theorem right_order : F.innerRight < F.outerRight :=
  show F.innerRight.val < F.outerRight.val from by have := F.right_width; omega

def outside (s : Bool) : Fin m := if s then F.outerRight else F.outerLeft

def inside (s : Bool) : Fin m := if s then F.innerRight else F.innerLeft

def collarStart (s : Bool) : Fin m := if s then F.innerRight else F.outerLeft

def collarFinish (s : Bool) : Fin m := if s then F.outerRight else F.innerLeft

theorem width (s : Bool) : (F.collarStart s).val + (2 * q + 1) ≤ (F.collarFinish s).val := by
  cases s
  · exact F.left_width
  · exact F.right_width

def evenStart (s : Bool) (i : Fin q) : Fin m :=
  ⟨(F.collarStart s).val + (2 * i.val + 1), by have := F.width s; have := (F.collarFinish s).isLt; have := i.isLt; omega⟩

def evenFinish (s : Bool) (i : Fin q) : Fin m :=
  ⟨(F.collarStart s).val + (2 * i.val + 2), by have := F.width s; have := (F.collarFinish s).isLt; have := i.isLt; omega⟩

theorem even_nonempty (s : Bool) (i : Fin q) : F.evenStart s i < F.evenFinish s i := by
  change (F.collarStart s).val + (2 * i.val + 1) < (F.collarStart s).val + (2 * i.val + 2)
  omega

theorem even_gap (s : Bool) {i j : Fin q} (hij : i < j) : F.evenFinish s i < F.evenStart s j := by
  change i.val < j.val at hij
  change (F.collarStart s).val + (2 * i.val + 2) < (F.collarStart s).val + (2 * j.val + 1)
  omega

theorem before_even (s : Bool) (i : Fin q) : F.collarStart s < F.evenStart s i := by
  change (F.collarStart s).val < (F.collarStart s).val + (2 * i.val + 1)
  omega

theorem after_even (s : Bool) (i : Fin q) : F.evenFinish s i < F.collarFinish s := by
  have := F.width s
  have := i.isLt
  change (F.collarStart s).val + (2 * i.val + 2) < (F.collarFinish s).val
  omega

/-- Three of the five portals separate elementary pieces into four zones:
the two original end graphs and the two half-slabs. -/
def markCut (i : Fin 3) : Fin m :=
  if i.val = 0 then F.outerLeft else if i.val = 1 then F.middle else F.outerRight

theorem markCut_strictMono : StrictMono F.markCut := by
  intro i j hij
  have hl := F.left_order.trans F.before_middle
  have hr := F.after_middle.trans F.right_order
  fin_cases i <;> fin_cases j <;> simp [markCut] at hij ⊢
  · exact hl
  · exact hl.trans hr
  · exact hr

def originalEnd (C : NestedVertexCuts G m) (s : Bool) : Set V :=
  if s then C.right F.outerRight else C.left F.outerLeft

def half (C : NestedVertexCuts G m) (s : Bool) : Set V :=
  if s then C.slab F.middle F.outerRight else C.slab F.outerLeft F.middle

theorem classify_zone (C : NestedVertexCuts G m) {a b : V} {p : G.Walk a b}
    {S : Set V} {I : ReturnSplit.Interval p S} (hp : p.IsPath)
    (hS : ∀ j : Fin 3, C.decomposition.portal (F.markCut j) ⊆ S) :
    (∃ s, walkVertices I.walk ⊆ F.originalEnd C s) ∨
      ∃ s, walkVertices I.walk ⊆ F.half C s := by
  let c := C.select F.markCut F.markCut_strictMono
  have hMark : (⋃ j, c.decomposition.portal j) ⊆ S := by
    rintro v hv
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hv
    exact hS j ((C.select_portal F.markCut F.markCut_strictMono j) ▸ hj)
  obtain ⟨j, h⟩ := I.in_linear_bag c.decomposition hp hMark
  fin_cases j
  · exact Or.inl ⟨false, fun _ hx => (h hx).1⟩
  · exact Or.inr ⟨false, fun _ hx => ⟨(h hx).2, (h hx).1⟩⟩
  · exact Or.inr ⟨true, fun _ hx => ⟨(h hx).2, (h hx).1⟩⟩
  · exact Or.inl ⟨true, fun _ hx => (h hx).2⟩

end ReturnFrame

namespace RailDecomp

variable {n : ℕ} (D : RailDecomp G q (n + 1))

/-- A moving contact cannot recur in a slab strictly on one side of
its own portal. -/
theorem contact_in_slab_index (h : D.Homogeneous)
    {a b j : Fin (n + 1)} {r : Fin q} (hr : D.movingRails r)
    (hm : D.contact j r ∈ D.cuts.slab a b) : a ≤ j ∧ j ≤ b := by
  have hc := (D.contact_mem j r).2
  rw [D.cuts.decomposition_portal] at hc
  constructor
  · by_contra! hj
    have hm' : D.contact j r ∈ D.cuts.decomposition.portal a :=
      D.cuts.decomposition_portal a ▸ ⟨D.cuts.left_mono hj.le hc.1, hm.1⟩
    exact neq_of_not_stationary h hj hr
      (D.contact_unique a r _ (D.contact_mem j r).1 hm')
  · by_contra! hj
    have hm' : D.contact j r ∈ D.cuts.decomposition.portal b :=
      D.cuts.decomposition_portal b ▸ ⟨hm.2, D.cuts.right_anti hj.le hc.2⟩
    exact neq_of_not_stationary h hj hr
      (D.contact_unique b r _ (D.contact_mem j r).1 hm').symm

end RailDecomp

namespace ReturnFrame

variable {n : ℕ} (D : RailDecomp G q (n + 1)) (F : ReturnFrame q (n + 1))
variable (held nominated : Set (Fin q)) (deleted : Set V)

def nominatedVertices (s : Bool) : Set V :=
  D.contact (F.inside s) '' nominated

def forbiddenPreliminary : Set V :=
  deleted ∪ D.contact F.middle '' held

def marks : Set V :=
  ((⋃ j : Fin 3, D.cuts.decomposition.portal (F.markCut j)) ∪ D.stationaryVertices) ∪
    (F.nominatedVertices D nominated false ∪ F.nominatedVertices D nominated true)

/-- Original contacts of a half-slab that can occur on a piece after
deleting the protected contacts of the central interface. -/
inductive Contact where
  | stationary (r : Fin q) (hr : D.Stationary r) (keep : D.contact 0 r ∉ deleted)
  | outside (r : Fin q) (hr : r ∈ D.movingRails)
  | nominated (r : Fin q) (hr : r ∈ nominated)
  | middle (r : Fin q) (hr : r ∈ D.movingRails) (keep : r ∉ held)

section

variable {D held nominated deleted}

def Contact.label : Contact D held nominated deleted → Fin q
  | .stationary r .. | .outside r .. | .nominated r .. | .middle r .. => r

def Contact.position (s : Bool) : Contact D held nominated deleted → Fin (n + 1)
  | .stationary .. => 0
  | .outside .. => F.outside s
  | .nominated .. => F.inside s
  | .middle .. => F.middle

def Contact.vertex (s : Bool) (t : Contact D held nominated deleted) : V :=
  D.contact (t.position F s) t.label

end

def terminal (s : Bool) : Set V :=
  Set.range (Contact.vertex F s : Contact D held nominated deleted → V)

def halfStart (s : Bool) : Fin (n + 1) := if s then F.middle else F.outerLeft

def halfFinish (s : Bool) : Fin (n + 1) := if s then F.outerRight else F.middle

theorem half_nonempty (s : Bool) : F.halfStart s < F.halfFinish s := by
  cases s
  · exact F.left_order.trans F.before_middle
  · exact F.after_middle.trans F.right_order

theorem half_eq (s : Bool) :
    F.half D.cuts s = D.cuts.slab (F.halfStart s) (F.halfFinish s) := by
  cases s <;> rfl

theorem contact_on_half_rail (s : Bool) (t : Contact D held nominated deleted) :
    t.vertex F s ∈ (D.route (F.half_nonempty s).le t.label).support := by
  cases t with
  | stationary r hr _ =>
      rw [Contact.vertex, Contact.position, Contact.label, ← hr (F.halfStart s)]
      exact (D.route (F.half_nonempty s).le r).start_mem_support
  | outside r _ =>
      cases s
      · exact (D.route (F.half_nonempty false).le r).start_mem_support
      · exact (D.route (F.half_nonempty true).le r).end_mem_support
  | nominated r _ =>
      cases s
      · exact D.contact_mem_route F.left_order.le F.before_middle.le r
      · exact D.contact_mem_route F.after_middle.le F.right_order.le r
  | middle r _ _ =>
      cases s
      · exact (D.route (F.half_nonempty false).le r).end_mem_support
      · exact (D.route (F.half_nonempty true).le r).start_mem_support

/-- A marked surviving vertex of a half-slab has the appropriate
stationary, outer, nominated or transferable contact on that side. -/
theorem marked_mem_terminal (h : D.Homogeneous) (hNom : nominated ⊆ D.movingRails)
    (s : Bool) {x : V} (hxS : x ∈ F.marks D nominated) (hxH : x ∈ F.half D.cuts s)
    (hxD : x ∉ F.forbiddenPreliminary D held deleted) :
    x ∈ F.terminal D held nominated deleted s := by
  classical
  have stat {j : Fin (n + 1)} {r : Fin q} (hr : D.Stationary r) (hx : D.contact j r = x) :
      x ∈ F.terminal D held nominated deleted s := by
    have hEq := (hr j).symm.trans hx
    exact ⟨.stationary r hr (fun h => hxD (Or.inl (hEq ▸ h))), hEq⟩
  obtain hx | hx := hxS
  · obtain hx | hx := hx
    · obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hx
      obtain ⟨r, hr⟩ := D.covers_portal (F.markCut j) x hj
      by_cases hrS : D.Stationary r
      · exact stat hrS hr
      have hi := D.contact_in_slab_index h (r := r) hrS
        (show D.contact (F.markCut j) r ∈ D.cuts.slab (F.halfStart s) (F.halfFinish s)
          from hr.symm ▸ (F.half_eq D s ▸ hxH))
      have hP (he : F.markCut j = F.middle) : r ∉ held :=
        fun hp => hxD (Or.inr ⟨r, hp, he ▸ hr⟩)
      cases s <;> fin_cases j
      · exact ⟨.outside r hrS, hr⟩
      · exact ⟨.middle r hrS (hP rfl), hr⟩
      · exact ((F.after_middle.trans F.right_order).not_ge hi.2).elim
      · exact ((F.left_order.trans F.before_middle).not_ge hi.1).elim
      · exact ⟨.middle r hrS (hP rfl), hr⟩
      · exact ⟨.outside r hrS, hr⟩
    · obtain ⟨r, hr, rfl⟩ := hx
      exact stat hr rfl
  · rcases hx with ⟨r, hr, rfl⟩ | ⟨r, hr, rfl⟩
    · cases s
      · exact ⟨.nominated r hr, rfl⟩
      · rw [F.half_eq D] at hxH
        have h := D.contact_in_slab_index h (hNom hr) hxH
        exact (F.before_middle.not_ge h.1).elim
    · cases s
      · rw [F.half_eq D] at hxH
        have h := D.contact_in_slab_index h (hNom hr) hxH
        exact (F.after_middle.not_ge h.2).elim
      · exact ⟨.nominated r hr, rfl⟩

noncomputable def terminalContact {s : Bool}
    (t : F.terminal D held nominated deleted s) : Contact D held nominated deleted :=
  t.property.choose

theorem terminalContact_vertex {s : Bool} (t : F.terminal D held nominated deleted s) :
    (F.terminalContact D held nominated deleted t).vertex F s = t.val :=
  t.property.choose_spec

/-- The elementary host pieces are classified from the original cuts,
including pieces consisting of a single portal edge. -/
theorem classify_piece (h : D.Homogeneous) (hNom : nominated ⊆ D.movingRails)
    {a b : V} (ha : a ∈ F.nominatedVertices D nominated false)
    (hb : b ∈ F.nominatedVertices D nominated true) {p : G.Walk a b}
    (hp : p.IsPath) (hpD : walkVertices p ⊆ (F.forbiddenPreliminary D held deleted)ᶜ)
    (I : ReturnSplit.Interval p (F.marks D nominated)) :
    (∃ s, walkVertices I.walk ⊆ F.originalEnd D.cuts s) ∨
      ∃ s, ∃ x y : F.terminal D held nominated deleted s,
        x.val = p.getVert I.first ∧ y.val = p.getVert I.last ∧
          let J := D.bridgeGraph (F.left_order.trans F.before_middle)
          let r := (F.terminalContact D held nominated deleted x).label
          let t := (F.terminalContact D held nominated deleted y).label
          (∃ K, RailAttached J D.movingRails r K ∧ RailAttached J D.movingRails t K) ∨
            (r ∉ D.movingRails ∧ t ∉ D.movingRails ∧ J.Adj r t) := by
  rcases F.classify_zone D.cuts (I := I) hp
    (fun j _ hx => Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨j, hx⟩))) with hEnd | ⟨s, hs⟩
  · exact Or.inl hEnd
  have mark {j : ℕ} (hj : ReturnSplit.Marked p (F.marks D nominated) j) :
      p.getVert j ∈ F.marks D nominated := by
    rcases hj.2 with he | he | he
    · rw [he, Walk.getVert_zero]
      exact Or.inr (Or.inl ha)
    · rw [he, Walk.getVert_length]
      exact Or.inr (Or.inr hb)
    · exact he
  let x : F.terminal D held nominated deleted s :=
    ⟨_, F.marked_mem_terminal D held nominated deleted h hNom s (mark I.marked_first)
      (hs I.walk.start_mem_support) (hpD (p.getVert_mem_support _))⟩
  let y : F.terminal D held nominated deleted s :=
    ⟨_, F.marked_mem_terminal D held nominated deleted h hNom s (mark I.marked_last)
      (hs I.walk.end_mem_support) (hpD (p.getVert_mem_support _))⟩
  refine Or.inr ⟨s, x, y, rfl, rfl, ?_⟩
  refine D.classify_return_piece (F.left_order.trans F.before_middle) h
    (F.half_nonempty s) I hp (fun _ hz => Or.inl (Or.inr hz)) (F.half_eq D s ▸ hs) ?_ ?_
  · change x.val ∈ _
    exact (F.terminalContact_vertex D held nominated deleted x) ▸
      F.contact_on_half_rail D held nominated deleted s (F.terminalContact D held nominated deleted x)
  · change y.val ∈ _
    exact (F.terminalContact_vertex D held nominated deleted y) ▸
      F.contact_on_half_rail D held nominated deleted s (F.terminalContact D held nominated deleted y)

theorem nominated_disjoint_preliminary (h : D.Homogeneous) (hNom : nominated ⊆ D.movingRails)
    (hD : deleted ⊆ D.stationaryVertices) (s : Bool) :
    Disjoint (F.nominatedVertices D nominated s) (F.forbiddenPreliminary D held deleted) := by
  rw [Set.disjoint_left]
  rintro x ⟨r, hr, rfl⟩ (hx | ⟨t, _, ht⟩)
  · exact Set.disjoint_left.mp (D.route_avoids_stationary (a := F.inside s) (b := F.inside s)
      le_rfl (hNom hr)) (D.route le_rfl r).start_mem_support (hD hx)
  · have hrt : r = t := by
      by_contra hn
      exact Set.disjoint_left.mp (D.disjoint hn) (D.contact_mem (F.inside s) r).1
        (ht ▸ (D.contact_mem F.middle t).1)
    subst t
    cases s
    · exact RailDecomp.neq_of_not_stationary h F.before_middle (hNom hr) ht.symm
    · exact RailDecomp.neq_of_not_stationary h F.after_middle (hNom hr) ht

/-- Retention and ownership certificates for the actual arms of the frame.
A transferred contact's arm includes the segment back to the interface. -/
structure Arms (H : SimpleGraph V) where
  tip : (s : Bool) → Fin q → F.terminal D held nominated deleted s → V
  walk : ∀ s i t, H.Walk t.val (tip s i t)
  tip_on_rail : ∀ s i t, tip s i t ∈
    (D.route (F.even_nonempty s i).le (F.terminalContact D held nominated deleted t).label).support
  stationary_tip : ∀ s i t, (F.terminalContact D held nominated deleted t).label ∉ D.movingRails →
    tip s i t = t.val
  tip_survives : ∀ s i t, tip s i t ∉ deleted
  own : ∀ (i : Bool → Fin q) {s t} (x : F.terminal D held nominated deleted s)
    (y : F.terminal D held nominated deleted t), x.val ≠ y.val →
    Disjoint (walkVertices (walk s (i s) x)) (walkVertices (walk t (i t) y))
  fixed_contact : ∀ s i t ⦃x⦄, x ∈ ((F.originalEnd D.cuts false ∪ F.originalEnd D.cuts true) ∪
      (F.nominatedVertices D nominated false ∪ F.nominatedVertices D nominated true)) →
    x ∈ walkVertices (walk s i t) → x = t.val

/-- The complete two-collar routing argument for the five-cut frame,
given the actual retained-arm certificates. -/
theorem linkage_with_arms [Finite V] (hG : IsSevenConnected G) (h : D.Homogeneous)
    (hNom : nominated ⊆ D.movingRails) (hNomSize : nominated.ncard = 2)
    (hDeleted : deleted ⊆ D.stationaryVertices) (budget : deleted.ncard + held.ncard + 2 ≤ 7)
    {H : SimpleGraph V} (L : F.Arms D held nominated deleted H)
    (keep_end : ∀ s, returnGraph G (F.originalEnd D.cuts s \ F.forbiddenPreliminary D held deleted) ≤ H)
    (keep_even : ∀ s i, returnGraph G (D.cuts.slab (F.evenStart s i) (F.evenFinish s i) \ deleted) ≤ H) :
    HasDisjointPaths H (F.nominatedVertices D nominated false)
      (F.nominatedVertices D nominated true) 2 := by
  classical
  let a := F.left_order.trans F.before_middle
  let C (s : Bool) := D.returnCollar a h hDeleted (F.evenStart s) (F.evenFinish s)
    (F.even_nonempty s) (fun {_ _} => F.even_gap s) (keep_even s)
    (fun t => (F.terminalContact D held nominated deleted t).label) (L.tip s) (L.walk s)
    (L.tip_on_rail s) (L.stationary_tip s) (L.tip_survives s)
  let R : ReturnSlab G H (F.forbiddenPreliminary D held deleted) (F.marks D nominated)
      (F.nominatedVertices D nominated false) (F.nominatedVertices D nominated true) q :=
    ⟨F.originalEnd D.cuts, keep_end, F.terminal D held nominated deleted, _, C,
      L.own, L.fixed_contact,
      fun {_ _} ha hb _ hp hpD I => F.classify_piece D held nominated deleted h hNom ha hb hp hpD I⟩
  have hq : 2 ≤ q := by
    have ht := Set.ncard_le_ncard (show nominated ⊆ Set.univ from Set.subset_univ _)
    simpa [hNomSize] using ht
  have hBudget : (F.forbiddenPreliminary D held deleted).ncard ≤ 5 := by
    have hU := Set.ncard_union_le deleted (D.contact F.middle '' held)
    have hC : (D.contact F.middle '' held).ncard ≤ held.ncard := Set.ncard_image_le
    change (deleted ∪ D.contact F.middle '' held).ncard ≤ 5
    omega
  have ncard (s : Bool) : (F.nominatedVertices D nominated s).ncard = 2 := by
    change (D.contact (F.inside s) '' nominated).ncard = 2
    rw [(D.contact_injective (F.inside s)).injOn.ncard_image, hNomSize]
  exact R.linkage hG hq hBudget (ncard false).ge (ncard true).ge
    (F.nominated_disjoint_preliminary D held nominated deleted h hNom hDeleted false)
    (F.nominated_disjoint_preliminary D held nominated deleted h hNom hDeleted true)

end ReturnFrame
end Paper2
