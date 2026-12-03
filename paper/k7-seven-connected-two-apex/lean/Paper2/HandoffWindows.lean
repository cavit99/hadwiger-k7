module

public import Paper2.HandoffSchedule
public import Paper2.RailTwists

@[expose] public section

namespace Paper2.Handoff

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}
variable {D : RailDecomp G q (n + 1)} {F : ReturnFrame q (n + 1)}

/-- The rail vertices a routed path must avoid internally in its slab. -/
def slabReserved (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a ≤ b)
    (detours : Set (Fin q)) : Set V :=
  ⋃ r : {r : Fin q // r ∉ detours}, walkVertices (D.route hab r.val)

/-- A connection may route along designated detour rails. All other
rail vertices are permitted only at its two ends. -/
def SlabLink (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a ≤ b)
    (detours : Set (Fin q)) (r s : Fin q) : Prop :=
  ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧
    x ∈ (D.route hab r).support ∧ y ∈ (D.route hab s).support ∧
    walkVertices p ⊆ D.cuts.slab a b ∧
    ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ slabReserved D hab detours

namespace SectionSchedule

variable (S : SectionSchedule F) (D)

/-- A slab with no moving portal vertex at either inner cut can avoid
the return support even when some protected rails occur in its interior. -/
theorem avoids_return (hom : D.Homogeneous) (i : Fin 15) {x : V}
    (hx : x ∈ D.cuts.slab (S.left i) (S.right i)) (hs : x ∉ D.stationaryVertices)
    {held nominated : Set (Fin q)} {deleted : Set V}
    (hoff : ∀ r ∉ held, x ∉ (D.route (S.width i).le r).support) :
    x ∉ F.retainedVertices D held nominated deleted := by
  intro h
  have houter : x ∈ D.cuts.slab (S.left i) (S.right i) \ D.stationaryVertices := ⟨hx, hs⟩
  rcases h.1 with (hl | hr) | hm
  · exact Set.disjoint_left.1
      (RailDecomp.slabs_inter_disjoint_off_stationary hom (a := F.innerLeft) (S.innerLeft i))
      ⟨⟨D.cuts.right_anti (S.innerLeft i).le hx.1, hl⟩, hs⟩ houter
  · exact Set.disjoint_left.1
      (RailDecomp.slabs_inter_disjoint_off_stationary hom (d := F.innerRight) (S.innerRight i))
      houter ⟨⟨hr, D.cuts.left_mono (S.innerRight i).le hx.2⟩, hs⟩
  · obtain ⟨r, hr, hm⟩ := Set.mem_iUnion₂.1 hm
    apply hoff r hr
    change x ∈ ({z | z ∈ (D.route (S.width i).le r).support} : Set V)
    rw [← D.route_support_restrict F.middleOrder (S.width i).le
      (S.innerLeft i).le (S.innerRight i).le]
    exact ⟨hm, hx⟩

variable {D} (ρ : Fin 2 ↪ Fin q)
variable (detours : Set (Fin q))

def reserved (i : Fin 15) : Set V :=
  slabReserved D (S.width i).le detours

abbrev HasLink (i : Fin 15) (r s : Fin q) : Prop :=
  SlabLink D (S.width i).le detours r s

theorem hasLink_of_bridge {i : Fin 15} {r s : Fin q}
    (h : D.BridgeAdjacent (S.width i).le r s) : S.HasLink (D := D) detours i r s := by
  obtain ⟨_, x, y, p, hp, hx, hy, hslab, hoff⟩ := h
  refine ⟨x, y, p, hp, hx, hy, fun z => hslab z, fun z hz h₀ h₁ hr => ?_⟩
  obtain ⟨k, hk⟩ := mem_iUnion.1 hr
  exact hoff z hz h₀ h₁ k.val hk

/-- Two bridge paths meeting a designated detour rail can be joined
along that rail in the same window. -/
theorem _root_.Paper2.Handoff.SlabLink.via_rail {a b : Fin (n + 1)} {h : a ≤ b}
    {r t s : Fin q} (ht : t ∈ detours)
    (first : D.BridgeAdjacent h r t) (second : D.BridgeAdjacent h t s) :
    SlabLink D h detours r s := by
  classical
  obtain ⟨_, x, y, p, _, hx, hy, hpIn, hpOff⟩ := first
  obtain ⟨_, u, v, p', _, hu, hv, hp'In, hp'Off⟩ := second
  let R := walkVertices (D.route h t)
  have con : (G.induce R).Connected := (D.route h t).connected_induce_support
  obtain ⟨path⟩ := con.preconnected ⟨y, hy⟩ ⟨u, hu⟩
  let mid := path.map (Embedding.induce R).toHom
  let w := (p.append mid).append p'
  have hm (z : V) (hz : z ∈ mid.support) : z ∈ R := by
    change z ∈ (path.map (Embedding.induce R).toHom).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨z, _, rfl⟩ := List.mem_map.1 hz
    exact z.2
  have hcase {z : V} (hz : z ∈ w.bypass.support) :
      z ∈ p.support ∨ z ∈ R ∨ z ∈ p'.support := by
    rcases (Walk.mem_support_append_iff _ _).1 (w.support_bypass_subset_support hz) with ha | ha
    · exact ((Walk.mem_support_append_iff _ _).1 ha).elim Or.inl (fun hb => Or.inr (Or.inl (hm _ hb)))
    · exact Or.inr (Or.inr ha)
  refine ⟨x, v, w.bypass, w.bypass_isPath, hx, hv, ?_, ?_⟩
  · intro z hz
    rcases hcase hz with hp | hp | hp
    · exact hpIn z hp
    · exact D.route_in_slab h t hp
    · exact hp'In z hp
  · intro z hz hx' hv' hr
    obtain ⟨j, hj⟩ := mem_iUnion.1 hr
    have dis := D.route_disjoint h h (fun he : t = j.val => j.property (he ▸ ht))
    rcases hcase hz with hp | hp | hp
    · exact hpOff z hp hx' (fun he => Set.disjoint_left.1 dis (he.symm ▸ hy) hj) j.val hj
    · exact Set.disjoint_left.1 dis hp hj
    · exact hp'Off z hp (fun he => Set.disjoint_left.1 dis (he.symm ▸ hu) hj) hv' j.val hj

theorem hasLink_via_rail {i : Fin 15} {r t s : Fin q} (ht : t ∈ detours)
    (first : D.BridgeAdjacent (S.width i).le r t)
    (second : D.BridgeAdjacent (S.width i).le t s) : S.HasLink (D := D) detours i r s :=
  SlabLink.via_rail detours ht first second

/-- The actual order and support data of twists in the odd windows. -/
abbrev LocalGates :=
  ∀ i : Fin 7, D.OrderedTwist (S.width (gateWindow i)).le (ρ 0) (ρ 1)
    (S.reserved (D := D) detours (gateWindow i))

variable {detours} (W : S.LocalGates (D := D) ρ detours)

def earlyFoot (i : Fin 7) : Fin 2 → V :=
  Fin.cases (W i).earlyX (fun _ => (W i).earlyY)

def lateFoot (i : Fin 7) : Fin 2 → V :=
  Fin.cases (W i).lateX (fun _ => (W i).lateY)

theorem foot_order (i : Fin 7) (r : Fin 2) :
   ∃ a b, a < b ∧ b ≤ (D.route (S.width (gateWindow i)).le (ρ r)).length ∧
    (D.route (S.width (gateWindow i)).le (ρ r)).getVert a = S.earlyFoot ρ W i r ∧
    (D.route (S.width (gateWindow i)).le (ρ r)).getVert b = S.lateFoot ρ W i r := by
  fin_cases r
  · exact (W i).x_order
  · exact (W i).y_order

theorem early_on_rail (i : Fin 7) (r : Fin 2) :
    S.earlyFoot ρ W i r ∈ walkVertices (D.route (S.width (gateWindow i)).le (ρ r)) := by
  obtain ⟨a, _, _, _, h, _⟩ := S.foot_order ρ W i r
  exact h ▸ (D.route (S.width (gateWindow i)).le (ρ r)).getVert_mem_support a

theorem late_on_rail (i : Fin 7) (r : Fin 2) :
    S.lateFoot ρ W i r ∈ walkVertices (D.route (S.width (gateWindow i)).le (ρ r)) := by
  obtain ⟨_, b, _, _, _, h⟩ := S.foot_order ρ W i r
  exact h ▸ (D.route (S.width (gateWindow i)).le (ρ r)).getVert_mem_support b

noncomputable def middlePosition (r : Fin 2) (x : V) : ℕ :=
  D.vertexPosition (ρ r) x - D.position (ρ r) F.innerLeft

theorem middlePosition_on_rail {r : Fin 2} {i : Fin 15} {x : V}
    (hx : x ∈ walkVertices (D.route (S.width i).le (ρ r))) :
    middlePosition (D := D) (F := F) ρ r x ≤ (D.route F.middleOrder (ρ r)).length ∧
      (D.route F.middleOrder (ρ r)).getVert (middlePosition (D := D) (F := F) ρ r x) = x := by
  have hm := D.route_support_mono F.middleOrder (S.width i).le (S.innerLeft i).le (S.innerRight i).le (ρ r) hx
  obtain ⟨ha, hb, he⟩ := D.vertexPosition_bounds F.middleOrder (ρ r) hm
  have h := Nat.sub_le_sub_right hb (D.position (ρ r) F.innerLeft)
  refine ⟨D.route_length F.middleOrder (ρ r) ▸ h, ?_⟩
  rw [middlePosition, D.route_getVert F.middleOrder (ρ r) h, Nat.add_sub_of_le ha, he]

theorem middlePosition_lt_of_separated (hom : D.Homogeneous) {r : Fin 2}
    (moving : ¬ D.Stationary (ρ r)) {i j : Fin 15} (hij : i < j)
    {x y : V} (hx : x ∈ walkVertices (D.route (S.width i).le (ρ r)))
    (hy : y ∈ walkVertices (D.route (S.width j).le (ρ r))) :
    middlePosition (D := D) (F := F) ρ r x < middlePosition (D := D) (F := F) ρ r y := by
  classical
  obtain ⟨hxa, hxb, _⟩ := D.vertexPosition_bounds (S.width i).le (ρ r) hx
  obtain ⟨hya, _, _⟩ := D.vertexPosition_bounds (S.width j).le (ρ r) hy
  have hgap := S.separated hij
  have hstrict : D.position (ρ r) (S.right i) < D.position (ρ r) (S.left j) := by
    apply lt_of_le_of_ne (D.ordered (ρ r) hgap.le)
    intro he
    exact RailDecomp.neq_of_not_stationary hom hgap moving
      ((D.getVert_position (ρ r) (S.right i)).symm.trans
        ((congrArg (D.rail (ρ r)).walk.getVert he).trans (D.getVert_position (ρ r) (S.left j))))
  have hleft : D.position (ρ r) F.innerLeft ≤ D.vertexPosition (ρ r) x :=
    (D.ordered (ρ r) (S.innerLeft i).le).trans hxa
  have hlt := hxb.trans_lt (hstrict.trans_le hya)
  change D.vertexPosition (ρ r) x - D.position (ρ r) F.innerLeft <
    D.vertexPosition (ρ r) y - D.position (ρ r) F.innerLeft
  omega

theorem middlePosition_lt (hom : D.Homogeneous) (moving : ∀ r, ¬ D.Stationary (ρ r))
    (i : Fin 7) (r : Fin 2) :
    middlePosition (D := D) (F := F) ρ r (S.earlyFoot ρ W i r) <
      middlePosition (D := D) (F := F) ρ r (S.lateFoot ρ W i r) := by
  let hab := (S.width (gateWindow i)).le
  have hadv : ∀ j, D.contact (S.left (gateWindow i)) (ρ j) ≠
      D.contact (S.right (gateWindow i)) (ρ j) :=
    fun j => RailDecomp.neq_of_not_stationary hom (S.width (gateWindow i)) (moving j)
  have h := (D.before_iff_vertexPosition hab ρ ρ.injective hadv r
    (S.early_on_rail ρ W i r) (S.late_on_rail ρ W i r)).mp (S.foot_order ρ W i r)
  have hm := D.route_support_mono F.middleOrder hab (S.innerLeft _).le (S.innerRight _).le
    (ρ r) (S.early_on_rail ρ W i r)
  have hleft := (D.vertexPosition_bounds F.middleOrder (ρ r) hm).1
  change D.vertexPosition (ρ r) (S.earlyFoot ρ W i r) - D.position (ρ r) F.innerLeft <
    D.vertexPosition (ρ r) (S.lateFoot ρ W i r) - D.position (ρ r) F.innerLeft
  omega

noncomputable def gatePositions (hom : D.Homogeneous) (moving : ∀ r, ¬ D.Stationary (ρ r)) :
    GatePositions G where
  first := D.contact F.innerLeft ∘ ρ
  last := D.contact F.innerRight ∘ ρ
  rail := fun r => D.route F.middleOrder (ρ r)
  path := fun r => D.route_isPath F.middleOrder (ρ r)
  disjoint := fun _ _ h => D.route_disjoint F.middleOrder F.middleOrder (fun he => h (ρ.injective he))
  early := fun i r => middlePosition (D := D) (F := F) ρ r (S.earlyFoot ρ W i r)
  late := fun i r => middlePosition (D := D) (F := F) ρ r (S.lateFoot ρ W i r)
  contacts_order := S.middlePosition_lt ρ W hom moving
  contacts_le := fun i r => (S.middlePosition_on_rail ρ (S.late_on_rail ρ W i r)).1
  separated := fun {i j} h r => S.middlePosition_lt_of_separated ρ hom (moving r)
    (show 2 * i.val + 1 < 2 * j.val + 1 by change i.val < j.val at h; omega)
    (S.late_on_rail ρ W i r) (S.early_on_rail ρ W j r)

/-- A vertex on the rail in an even window is in the corresponding model
port. This makes the actual rung and hub contacts independent of where
each twist meets the rails inside its odd window. -/
theorem mem_contact_port (hom : D.Homogeneous) (moving : ∀ r, ¬ D.Stationary (ρ r))
    {hub : Set V} (i : Fin 8) (r : Fin 2) {x : V}
    (hx : x ∈ walkVertices (D.route (S.width (contactWindow i)).le (ρ r))) :
    x ∈ (S.gatePositions ρ W hom moving).ports.region hub (port i r) := by
  let P := S.gatePositions ρ W hom moving
  let t := middlePosition (D := D) (F := F) ρ r x
  have ht := S.middlePosition_on_rail ρ hx
  have hlo : P.lo i r ≤ t := by
    unfold GatePositions.lo
    split
    · rename_i h
      let j : Fin 7 := ⟨i.val - 1, by have := i.isLt; omega⟩
      have hji : gateWindow j < contactWindow i := show 2 * (i.val - 1) + 1 < 2 * i.val by omega
      exact (S.middlePosition_lt_of_separated ρ hom (moving r) hji (S.early_on_rail ρ W j r) hx)
    · exact Nat.zero_le _
  have hhi : t ≤ P.hi i r := by
    unfold GatePositions.hi
    split
    · rename_i h
      let j : Fin 7 := ⟨i.val, h⟩
      exact (S.middlePosition_lt_of_separated ρ hom (moving r)
        (show contactWindow i < gateWindow j from Nat.lt_succ_self _)
        hx (S.early_on_rail ρ W j r)).le
    · exact ht.1
  exact ht.2 ▸ P.mem_port i r hlo hhi

end SectionSchedule


namespace SectionSchedule

variable (S : SectionSchedule F) (ρ : Fin 2 ↪ Fin q) {detours : Set (Fin q)}

/-- For a crossing routed through other protected moving rails, its
interior misses every rail outside the set of detours. -/
theorem clean_window_interior {i : Fin 15} {x : V}
    (hoff : x ∉ S.reserved (D := D) detours i)
    (hmove : detours ⊆ D.movingRails) :
    x ∉ D.stationaryVertices := by
  rintro ⟨r, hr, rfl⟩
  exact hoff (mem_iUnion.2 ⟨⟨r, fun h => hmove h hr⟩,
    (hr (S.left i)) ▸ (D.route (S.width i).le r).start_mem_support⟩)

private theorem window_avoids_middle {i : Fin 15} {x : V}
    (hx : x ∈ D.cuts.slab (S.left i) (S.right i)) (hoff : x ∉ S.reserved (D := D) detours i)
    {r : Fin q} (hr : r ∉ detours) :
    x ∉ F.middleRail D r := by
  intro h
  apply hoff
  apply mem_iUnion.2
  refine ⟨⟨r, hr⟩, ?_⟩
  change x ∈ ({z | z ∈ (D.route (S.width i).le r).support} : Set V)
  rw [← D.route_support_restrict F.middleOrder (S.width i).le (S.innerLeft i).le (S.innerRight i).le]
  exact ⟨h, hx⟩

private theorem window_area (hom : D.Homogeneous) {i : Fin 15} {x : V}
    (hx : x ∈ D.cuts.slab (S.left i) (S.right i))
    (hoff : x ∉ S.reserved (D := D) detours i)
    {held nominated : Set (Fin q)} {deleted : Set V}
    (hdet : detours ⊆ held) (hmoving : held ⊆ D.movingRails) :
    x ∈ (D.cuts.slab (S.left i) (S.right i) \ D.stationaryVertices) \
      F.retainedVertices D held nominated deleted := by
  have hstat := S.clean_window_interior hoff (hdet.trans hmoving)
  refine ⟨⟨hx, hstat⟩, S.avoids_return D hom i hx hstat ?_⟩
  intro r hr h
  apply hoff
  exact mem_iUnion.2 ⟨⟨r, fun hd => hr (hdet hd)⟩, h⟩

/-- Applies the three handoffs to actual slab paths on two named rails,
using the globally routed collar returns. The intermediate crossings
may use only other protected moving rails as detours. -/
theorem hasK7Minor_of_gates [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (W : S.LocalGates (D := D) ρ detours)
    {held : Set (Fin q)} {deleted : Set V} (hHeld : held ⊆ D.movingRails)
    (hSelected : range ρ ⊆ held) (hDeleted : deleted ⊆ D.stationaryVertices)
    (budget : deleted.ncard + held.ncard + 2 ≤ 7)
    (hDetour : detours ⊆ held) (hSeparate : Disjoint (range ρ) detours)
    (hubLabel : Fin q) (hubNew : hubLabel ∉ range ρ) (hubOff : hubLabel ∉ detours)
    (hubSafe : hubLabel ∈ held ∨ F.middleRail D hubLabel ⊆ deleted)
    (rung : ∀ i : Fin 3, S.HasLink (D := D) detours (contactWindow (rungZone i)) (ρ 0) (ρ 1))
    (spoke : ∀ i : Fin 6, S.HasLink (D := D) detours (contactWindow (spokeZone i)) (ρ 0) hubLabel) :
    HasK7Minor G := by
  classical
  let nominated := range ρ
  let retained := F.retainedVertices D held nominated deleted
  let hub := F.middleRail D hubLabel
  let moving (r : Fin 2) : ¬ D.Stationary (ρ r) := hHeld (hSelected ⟨r, rfl⟩)
  let P := S.gatePositions ρ W hom moving
  obtain ⟨R⟩ := twoReturns_of_frame D F hG hom ρ hHeld hSelected hDeleted budget
  have hEnds : F.nominatedVertices D nominated false ∪ F.nominatedVertices D nominated true =
      range P.first ∪ range P.last := by
    simp [ReturnFrame.nominatedVertices, ReturnFrame.inside, P, gatePositions, nominated, range_comp]
  have hHubDis (r : Fin 2) : Disjoint (walkVertices (P.rail r)) hub :=
    D.route_disjoint F.middleOrder F.middleOrder (fun h => hubNew ⟨r, h⟩)
  have hRetained (r : Fin 2) (x : V) (hx : x ∈ (R.path r).support)
      (hf : x ≠ P.first r) (hl : x ≠ P.last (returnSide R.crossed r)) :
      x ∉ hub ∪ ⋃ t, walkVertices (P.rail t) := by
    have hm : x ∈ retained := R.in_retained r hx
    have he : x ∉ range P.first ∪ range P.last := R.avoids_ports r hx hf hl
    have blocked (k : Fin q) (hk : k ∈ held) (hxk : x ∈ F.middleRail D k) : False :=
      hm.2 (Or.inr ⟨mem_iUnion₂.2 ⟨k, hk, hxk⟩, fun hz => he (hEnds ▸ hz)⟩)
    rintro (hh | hx')
    · exact hubSafe.elim (fun hk => blocked hubLabel hk hh) (fun hsub => hm.2 (Or.inl (hsub hh)))
    · obtain ⟨t, h⟩ := mem_iUnion.1 hx'
      exact blocked (ρ t) (hSelected ⟨t, rfl⟩) h
  have avoidModel {i : Fin 15} {x : V} (hx : x ∈ D.cuts.slab (S.left i) (S.right i))
      (hoff : x ∉ S.reserved (D := D) detours i) :
      x ∉ hub ∪ ⋃ t, walkVertices (P.rail t) := by
    rintro (hh | hx')
    · exact S.window_avoids_middle hx hoff hubOff hh
    · obtain ⟨t, h⟩ := mem_iUnion.1 hx'
      exact S.window_avoids_middle hx hoff (fun hd => Set.disjoint_left.1 hSeparate ⟨t, rfl⟩ hd) h
  have early (i : Fin 7) (r : Fin 2) :
      (P.rail r).getVert (P.early i r) = S.earlyFoot ρ W i r :=
    (S.middlePosition_on_rail ρ (S.early_on_rail ρ W i r)).2
  have late (i : Fin 7) (r : Fin 2) :
      (P.rail r).getVert (P.late i r) = S.lateFoot ρ W i r :=
    (S.middlePosition_on_rail ρ (S.late_on_rail ρ W i r)).2
  let area (i : Fin 16) : Set V :=
    if hi : i.val < 15 then
      let j : Fin 15 := ⟨i.val, hi⟩
      (D.cuts.slab (S.left j) (S.right j) \ D.stationaryVertices) \ retained
    else retained
  have area_even (i : Fin 8) :
      area ⟨2 * i.val, by have := i.isLt; omega⟩ =
        (D.cuts.slab (S.left (contactWindow i)) (S.right (contactWindow i)) \
          D.stationaryVertices) \ retained := by
    simp [area, contactWindow, show 2 * i.val < 15 by have := i.isLt; omega]
  have area_odd (i : Fin 7) :
      area ⟨2 * i.val + 1, by have := i.isLt; omega⟩ =
        (D.cuts.slab (S.left (gateWindow i)) (S.right (gateWindow i)) \
          D.stationaryVertices) \ retained := by
    simp [area, gateWindow, show 2 * i.val + 1 < 15 by have := i.isLt; omega]
  have harea : Pairwise fun i j => Disjoint (area i) (area j) := by
    intro i j hne
    by_cases hi : i.val < 15 <;> by_cases hj : j.val < 15
    · rw [show area i = _ from dite_eq_left hi, show area j = _ from dite_eq_left hj]
      exact (S.disjoint_windows D hom (fun h => hne (Fin.ext (congrArg (Fin.val : Fin 15 → ℕ) h)))).mono
        sdiff_subset sdiff_subset
    · rw [show area i = _ from dite_eq_left hi, show area j = retained from dite_eq_right hj]
      exact disjoint_sdiff_left
    · rw [show area i = retained from dite_eq_right hi, show area j = _ from dite_eq_left hj]
      exact disjoint_sdiff_right
    · exact (hne (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim
  -- Construct the local connections together with their support bounds.
  let block (i : Fin 15) := (D.cuts.slab (S.left i) (S.right i) \ D.stationaryVertices) \ retained
  have hGates (i : Fin 7) :
      ∃ C : CrossedPaths G (hub ∪ ⋃ r, walkVertices (P.rail r))
          ((P.rail 0).getVert (P.early i 0)) ((P.rail 0).getVert (P.late i 0))
          ((P.rail 1).getVert (P.early i 1)) ((P.rail 1).getVert (P.late i 1)),
        ∀ r, (P.crossConnector hub i C r).interior ⊆ block (gateWindow i) := by
    let T := W i
    let p := T.paths.forward.copy (early i 0).symm (late i 1).symm
    let t := T.paths.backward.copy (late i 0).symm (early i 1).symm
    have hp : p.support = T.paths.forward.support := Walk.support_copy ..
    have ht : t.support = T.paths.backward.support := Walk.support_copy ..
    let C : CrossedPaths G (hub ∪ ⋃ r, walkVertices (P.rail r)) _ _ _ _ := {
      forward := p
      backward := t
      forward_isPath := (Walk.isPath_copy T.paths.forward (early i 0).symm
        (late i 1).symm).mpr T.paths.forward_isPath
      backward_isPath := (Walk.isPath_copy T.paths.backward (late i 0).symm
        (early i 1).symm).mpr T.paths.backward_isPath
      disjoint := by simpa only [hp, ht] using T.paths.disjoint
      forward_clean := by
        intro x hx h
        rw [hp] at hx
        by_contra! hn
        exact avoidModel (T.forward_in_slab hx)
          (fun hm => (T.paths.forward_clean x hx hm).elim
            (fun he => hn.1 (he.trans (early i 0).symm)) (fun he => hn.2 (he.trans (late i 1).symm))) h
      backward_clean := by
        intro x hx h
        rw [ht] at hx
        by_contra! hn
        exact avoidModel (T.backward_in_slab hx)
          (fun hm => (T.paths.backward_clean x hx hm).elim
            (fun he => hn.1 (he.trans (late i 0).symm)) (fun he => hn.2 (he.trans (early i 1).symm))) h }
    refine ⟨C, fun r x hx => ?_⟩
    fin_cases r
    · obtain ⟨hx, h₀, h₁⟩ := hx
      change x ∈ p.support at hx
      rw [hp] at hx
      exact S.window_area hom (T.forward_in_slab hx)
        (fun h => (T.paths.forward_clean x hx h).elim
          (fun he => h₀ (he.trans (early i 0).symm)) (fun he => h₁ (he.trans (late i 1).symm))) hDetour hHeld
    · obtain ⟨hx, h₀, h₁⟩ := hx
      change x ∈ t.reverse.support at hx
      rw [Walk.support_reverse, List.mem_reverse, ht] at hx
      exact S.window_area hom (T.backward_in_slab hx)
        (fun h => (T.paths.backward_clean x hx h).elim
          (fun he => h₁ (he.trans (late i 0).symm)) (fun he => h₀ (he.trans (early i 1).symm))) hDetour hHeld
  have hConnector (i : Fin 8) (j : Fin q) {B : Set V}
      (ends : walkVertices (D.route (S.width (contactWindow i)).le j) ⊆ B)
      (link : S.HasLink (D := D) detours (contactWindow i) (ρ 0) j) :
      ∃ C : ConnectingPath G (P.ports.region hub (port i 0)) B,
        C.interior ⊆ block (contactWindow i) ∧
        Disjoint C.interior (hub ∪ ⋃ r, walkVertices (P.rail r)) := by
    obtain ⟨x, y, p, hp, hx, hy, hslab, off⟩ := link
    refine ⟨⟨x, y, S.mem_contact_port ρ W hom moving i 0 hx, ends hy, p, hp⟩, ?_, ?_⟩
    · rintro z ⟨hz, h₀, h₁⟩
      exact S.window_area hom (hslab hz) (off z hz h₀ h₁) hDetour hHeld
    · exact Set.disjoint_left.2 (fun z ⟨hz, h₀, h₁⟩ => avoidModel (hslab hz) (off z hz h₀ h₁))
  choose C hC using hGates
  have hRung (i : Fin 3) :
      ∃ C : ConnectingPath G (P.ports.region hub (port (rungZone i) 0))
          (P.ports.region hub (port (rungZone i) 1)),
        C.interior ⊆ block (contactWindow (rungZone i)) ∧
        Disjoint C.interior (hub ∪ ⋃ r, walkVertices (P.rail r)) :=
    hConnector (rungZone i) (ρ 1) (fun _ => S.mem_contact_port ρ W hom moving (rungZone i) 1) (rung i)
  choose U hU huClean using hRung
  have hSpoke (i : Fin 6) :
      ∃ C : ConnectingPath G (P.ports.region hub (port (spokeZone i) 0)) (P.ports.region hub 16),
        C.interior ⊆ block (contactWindow (spokeZone i)) ∧
        Disjoint C.interior (hub ∪ ⋃ r, walkVertices (P.rail r)) :=
    hConnector (spokeZone i) hubLabel (D.route_support_mono F.middleOrder (S.width _).le
      (S.innerLeft _).le (S.innerRight _).le hubLabel) (spoke i)
  choose H hH hhClean using hSpoke
  let routes : GateRouting P hub R.crossed := {
    hubConnected := (D.route F.middleOrder hubLabel).connected_induce_support
    hubDisjoint := hHubDis
    gate := C
    rung := U
    spoke := H
    returns := R.path
    returnPaths := R.isPath
    returnDisjoint := R.disjoint
    returnClean := hRetained
    rungClean := huClean
    spokeClean := hhClean }
  apply routes.hasK7Minor area harea
  intro e
  rcases e with ⟨i, r⟩ | i | i | r
  · change (P.crossConnector hub i (C i) r).interior ⊆ area ⟨2 * i.val + 1, _⟩
    rw [area_odd]
    exact hC i r
  · change (U i).interior ⊆ area (ConnectorIndex.block (.inr (.inl i)))
    have he : ConnectorIndex.block (.inr (.inl i)) =
        ⟨2 * (rungZone i).val, by have := (rungZone i).isLt; omega⟩ :=
      Fin.ext (by change 4 * i.val = 2 * (2 * i.val); omega)
    rw [he, area_even]
    exact hU i
  · change (H i).interior ⊆ area ⟨2 * (spokeZone i).val, _⟩
    rw [area_even]
    exact hH i
  · intro x hx
    change x ∈ retained
    exact R.in_retained r hx.1

end SectionSchedule

end Paper2.Handoff
