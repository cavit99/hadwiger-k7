module

public import Paper2.GroupedPathMarks
public import Paper2.MarkedRungs
public import Paper2.LadderRails
public import Paper2.TwistedPinwheel

/-! An off-side ladder whose rungs are chosen in separated slabs. -/

@[expose] public section

namespace Paper2.OffsidePinwheel

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}

structure SlabRung (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) (ρ : Fin 2 ↪ Fin q) (detours : Set (Fin q) := ∅) where
  foot : Fin 2 → V
  walk : G.Walk (foot 0) (foot 1)
  path : walk.IsPath
  foot_mem : ∀ i, foot i ∈ walkVertices (D.route hab (ρ i))
  in_slab : walkVertices walk ⊆ D.cuts.slab a b
  clean : ∀ z ∈ walkVertices walk, z ≠ foot 0 → z ≠ foot 1 →
    ∀ r ∉ detours, z ∉ walkVertices (D.route hab r)

namespace SlabRung

theorem avoids_stationary {a b : Fin (n + 1)} {hab : a ≤ b} {ρ : Fin 2 ↪ Fin q}
    {detours : Set (Fin q)} (R : SlabRung D hab ρ detours) (moving : ∀ r, ¬ D.Stationary (ρ r))
    (detours_moving : detours ⊆ D.movingRails) :
    Disjoint (walkVertices R.walk) D.stationaryVertices := by
  apply Set.disjoint_left.mpr
  intro z hz hs
  by_cases h₀ : z = R.foot 0
  · subst z
    exact Set.disjoint_left.mp (D.route_avoids_stationary hab (moving 0)) (R.foot_mem 0) hs
  by_cases h₁ : z = R.foot 1
  · subst z
    exact Set.disjoint_left.mp (D.route_avoids_stationary hab (moving 1)) (R.foot_mem 1) hs
  obtain ⟨r, hr, rfl⟩ := hs
  exact R.clean _ hz h₀ h₁ r (fun he => detours_moving he hr) ((hr a) ▸ (D.route hab r).start_mem_support)

theorem exists_of_adjacent {a b : Fin (n + 1)} {hab : a ≤ b} {ρ : Fin 2 ↪ Fin q}
    (h : D.BridgeAdjacent hab (ρ 0) (ρ 1)) (detours : Set (Fin q) := ∅) :
    Nonempty (SlabRung D hab ρ detours) := by
  obtain ⟨_, x, y, p, hp, hx, hy, hslab, hoff⟩ := h
  refine ⟨⟨fun i : Fin 2 => if i.val = 0 then x else y, p, hp, ?_, fun _ hz => hslab _ hz, fun z hz h₀ h₁ r _ => hoff z hz h₀ h₁ r⟩⟩
  intro i
  fin_cases i
  · exact hx
  · exact hy

end SlabRung

/-- A literal common-neighbour witness attached to one rung, with its
connector wholly off the slab's rails. -/
structure SlabMark {a b : Fin (n + 1)} {hab : a ≤ b} {ρ : Fin 2 ↪ Fin q}
    {detours : Set (Fin q)} (R : SlabRung D hab ρ detours) (hubs : Fin 2 ↪ V) where
  common : V
  mark : V
  mark_mem : mark ∈ walkVertices R.walk
  mark_left : mark ≠ R.foot 0
  mark_right : mark ≠ R.foot 1
  adjacent : ∀ i, G.Adj (hubs i) common
  connector : G.Walk common mark
  path : connector.IsPath
  in_slab : walkVertices connector ⊆ D.cuts.slab a b
  off_rails : ∀ z ∈ walkVertices connector, ∀ r ∉ detours, z ∉ walkVertices (D.route hab r)
  meets : ∀ z ∈ walkVertices connector, z ≠ mark → z ∉ walkVertices R.walk

theorem SlabMark.avoids_stationary {a b : Fin (n + 1)} {hab : a ≤ b} {ρ : Fin 2 ↪ Fin q}
    {detours : Set (Fin q)} {R : SlabRung D hab ρ detours} {hubs : Fin 2 ↪ V} (M : SlabMark R hubs)
    (detours_moving : detours ⊆ D.movingRails) :
    Disjoint (walkVertices M.connector) D.stationaryVertices := by
  apply Set.disjoint_left.mpr
  rintro z hz ⟨r, hs, rfl⟩
  exact M.off_rails _ hz r (fun he => detours_moving he hs) ((hs a) ▸ (D.route hab r).start_mem_support)

/-- A marked bridge between adjacent ordered rails supplies a rung and
a connector from the common neighbour to its genuine interior. -/
theorem SlabMark.exists_from_bridge {a b : Fin (n + 1)} {hab : a ≤ b}
    (ρ : Fin 2 ↪ Fin q) (C : D.SlabBridge hab)
    (h₀ : C.attaches (ρ 0)) (h₁ : C.attaches (ρ 1)) {w : V}
    (hw : w ∈ Subtype.val '' C.supp) (hubs : Fin 2 ↪ V) (adj : ∀ i, G.Adj (hubs i) w) :
    ∃ R : SlabRung D hab ρ, Nonempty (SlabMark R hubs) := by
  obtain ⟨u, hu, rfl⟩ := hw
  obtain ⟨x, y, z, p, c, hx, hy, hp, hc, hz, hzx, hzy, hpin, hcin, hmeet⟩ :=
    C.marked_rung hab (ρ.injective.ne (by decide)) h₀ h₁ u hu
  have off (v : V) (hv : v ∈ Subtype.val '' C.supp) : v ∈ D.slabOffRails hab := by
    obtain ⟨v, _, rfl⟩ := hv
    exact v.property
  let R : SlabRung D hab ρ := {
    foot := fun i : Fin 2 => if i.val = 0 then x else y
    walk := p
    path := hp
    foot_mem := by intro i; fin_cases i; exact hx; exact hy
    in_slab := by
      intro v hv
      by_cases h : v = x
      · exact h.symm ▸ D.route_in_slab hab (ρ 0) hx
      by_cases h' : v = y
      · exact h'.symm ▸ D.route_in_slab hab (ρ 1) hy
      exact (off v (hpin v hv h h')).1
    clean := fun v hv h h' r _ => D.outside_on_rail hab (off v (hpin v hv h h')) r }
  exact ⟨R, ⟨u.val, z, hz, hzx, hzy, adj, c, hc, fun v hv => (off v (hcin v hv)).1,
    fun v hv r _ => D.outside_on_rail hab (off v (hcin v hv)) r, hmeet⟩⟩


private theorem position_strict {r : Fin q} (hom : D.Homogeneous) (moving : ¬ D.Stationary r)
    {a b : Fin (n + 1)} (h : a < b) : D.position r a < D.position r b := by
  classical
  refine lt_of_le_of_ne (D.ordered r h.le) (fun he => ?_)
  apply RailDecomp.neq_of_not_stationary hom h moving
  rw [← D.getVert_position r a, ← D.getVert_position r b, he]

/-- The feet of the rungs occur in their prescribed order on both
retained rails, strictly between the inside collar contacts. -/
theorem exists_ordered_rims (hom : D.Homogeneous) (F : ReturnFrame q (n + 1))
    (ρ : Fin 2 ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (a b : Fin 104 → Fin (n + 1)) (width : ∀ i, a i ≤ b i)
    (ha : ∀ i, F.innerLeft < a i) (hb : ∀ i, b i < F.innerRight)
    (gap : ∀ ⦃i j⦄, i < j → b i < a j)
    {detours : Set (Fin q)} (R : ∀ i, SlabRung D (width i) ρ detours) :
    ∃ P : OrderedRims G,
      (∀ s, P.near s = D.contact F.innerLeft (ρ s)) ∧
      (∀ s, P.far s = D.contact F.innerRight (ρ s)) ∧
      (∀ s, walkVertices (P.rail s) = F.middleRail D (ρ s)) ∧
      (∀ i s, P.vertex (.inl (s, i)) = (R i).foot s) := by
  classical
  let rail (s : Fin 2) := D.route F.middleOrder (ρ s)
  let position (s : Fin 2) (i : Fin 104) :=
    D.vertexPosition (ρ s) ((R i).foot s) - D.position (ρ s) F.innerLeft
  have footBounds (s : Fin 2) (i : Fin 104) :=
    D.vertexPosition_bounds (width i) (ρ s) ((R i).foot_mem s)
  have before (s : Fin 2) (i : Fin 104) : 0 < position s i := by
    have h := (position_strict hom (moving s) (ha i)).trans_le (footBounds s i).1
    unfold position
    omega
  have after (s : Fin 2) (i : Fin 104) : position s i < (rail s).length := by
    have hp := position_strict hom (moving s) (hb i)
    have h := (footBounds s i).2.1.trans_lt hp
    have h' := (position_strict hom (moving s) (ha i)).trans_le (footBounds s i).1
    rw [RailDecomp.route_length]
    unfold position
    omega
  have order (s : Fin 2) : StrictMono (position s) := by
    intro i j h
    have hp := position_strict hom (moving s) (gap h)
    have h₁ := (footBounds s i).2.1
    have h₂ := (footBounds s j).1
    have h₃ := (position_strict hom (moving s) (ha i)).trans_le (footBounds s i).1
    unfold position
    omega
  let pos (s : Fin 2) (j : Fin 106) : ℕ :=
    if h : j.val = 0 then 0 else if h' : j.val = 105 then (rail s).length
      else position s ⟨j.val - 1, by have := j.isLt; omega⟩
  have pos_zero (s : Fin 2) : pos s 0 = 0 := by simp [pos]
  have pos_last (s : Fin 2) : pos s (Fin.last 105) = (rail s).length := by simp [pos]
  have pos_step (s : Fin 2) (j : Fin 104) : pos s j.castSucc.succ = position s j := by
    have h₀ : ¬ j.val + 1 = 0 := by omega
    have h₁ : ¬ j.val + 1 = 105 := by have := j.isLt; omega
    change (if h : j.val + 1 = 0 then 0 else if h' : j.val + 1 = 105 then (rail s).length
      else position s ⟨j.val + 1 - 1, _⟩) = _
    rw [dite_eq_right h₀, dite_eq_right h₁]
    congr 1
  have every (j : Fin 106) : j = 0 ∨ j = Fin.last 105 ∨ ∃ i : Fin 104, j = i.castSucc.succ := by
    by_cases h₀ : j.val = 0
    · exact Or.inl (Fin.ext h₀)
    by_cases h₁ : j.val = 105
    · exact Or.inr (Or.inl (Fin.ext h₁))
    have hj := j.isLt
    exact Or.inr (Or.inr ⟨⟨j.val - 1, by omega⟩, Fin.ext (show j.val = j.val - 1 + 1 by omega)⟩)
  have pos_order (s : Fin 2) : StrictMono (pos s) := by
    intro i j h
    rcases every i with rfl | rfl | ⟨i, rfl⟩
    · rcases every j with rfl | rfl | ⟨j, rfl⟩
      · exact (lt_irrefl _ h).elim
      · rw [pos_zero, pos_last]
        exact (before s 0).trans (after s 0)
      · rw [pos_zero, pos_step]
        exact before s j
    · exact (not_lt_of_ge (Fin.le_last _) h).elim
    · rcases every j with rfl | rfl | ⟨j, rfl⟩
      · exact ((Fin.not_lt_zero _) h).elim
      · rw [pos_step, pos_last]
        exact after s i
      · rw [pos_step, pos_step]
        exact order s (show i.val < j.val by change i.val + 1 < j.val + 1 at h; omega)
  let P : OrderedRims G := {
    near s := D.contact F.innerLeft (ρ s)
    far s := D.contact F.innerRight (ρ s)
    rail := rail
    path s := D.route_isPath F.middleOrder (ρ s)
    disjoint := fun _ _ h => D.route_disjoint _ _ (ρ.injective.ne h)
    pos := pos
    ordered := pos_order
    first := pos_zero
    last := pos_last }
  refine ⟨P, fun _ => rfl, fun _ => rfl, fun _ => rfl, ?_⟩
  intro i s
  change (rail s).getVert (pos s i.castSucc.succ) = (R i).foot s
  rw [pos_step]
  have hm := (footBounds s i).2.1.trans (D.ordered _ (hb i).le)
  have hf := (D.ordered _ (ha i).le).trans (footBounds s i).1
  rw [show rail s = D.route F.middleOrder (ρ s) from rfl,
    D.route_getVert F.middleOrder (ρ s) (Nat.sub_le_sub_right hm _)]
  rw [Nat.add_sub_of_le hf]
  exact (footBounds s i).2.2



private theorem avoids_retained_of_detours (hom : D.Homogeneous) (F : ReturnFrame q (n + 1))
    {a b : Fin (n + 1)} (width : a ≤ b) (ha : F.innerLeft < a) (hb : b < F.innerRight)
    {held nominated : Set (Fin q)} {deleted : Set V} {x : V} (hx : x ∈ D.cuts.slab a b)
    (hs : x ∉ D.stationaryVertices) (off : ∀ r ∉ held, x ∉ walkVertices (D.route width r)) :
    x ∉ F.retainedVertices D held nominated deleted := by
  intro h
  have hslab : x ∈ D.cuts.slab a b \ D.stationaryVertices := ⟨hx, hs⟩
  rcases h.1 with (hl | hr) | hm
  · exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom (a := F.innerLeft) ha)
      ⟨⟨D.cuts.right_anti ha.le hx.1, hl⟩, hs⟩ hslab
  · exact Set.disjoint_left.mp (RailDecomp.slabs_inter_disjoint_off_stationary hom (d := F.innerRight) hb)
      hslab ⟨⟨hr, D.cuts.left_mono hb.le hx.2⟩, hs⟩
  · obtain ⟨r, hr, hm⟩ := Set.mem_iUnion₂.mp hm
    apply off r hr
    change x ∈ ({z | z ∈ (D.route width r).support} : Set V)
    rw [← D.route_support_restrict F.middleOrder width ha.le hb.le]
    exact ⟨hm, hx⟩

/-- Close a 104-rung ladder on the actual rails and route every marked
connector through its own block before applying the two return cases. -/
theorem planar_of_slab_ladder_with_detours [Finite V] (nt : OrdinaryPinwheel.NT2016_10_2)
    (hom : D.Homogeneous) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (F : ReturnFrame q (n + 1)) (ρ : Fin 2 ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (hubs : Fin 2 ↪ V) (hub_stationary : range hubs ⊆ D.stationaryVertices)
    (a b : Fin 104 → Fin (n + 1)) (width : ∀ i, a i ≤ b i)
    (ha : ∀ i, F.innerLeft < a i) (hb : ∀ i, b i < F.innerRight)
    (gap : ∀ ⦃i j⦄, i < j → b i < a j)
    {detours : Set (Fin q)} (hdet : detours ⊆ D.movingRails) (detour_size : detours.ncard ≤ 1)
    (hsep : Disjoint (range ρ) detours) (R : ∀ i, SlabRung D (width i) ρ detours)
    (marks : ∀ i : Fin 52, SlabMark (R (markIndex i)) hubs) :
    IsPlanar (delete G (range hubs)) := by
  classical
  obtain ⟨P, near, far, hrail, feetMatch⟩ := exists_ordered_rims hom F ρ moving a b width ha hb gap R
  have free (i : Fin 104) := (R i).avoids_stationary moving hdet
  have markFree (i : Fin 52) := (marks i).avoids_stationary hdet
  let rung (i : Fin 104) : G.Walk (P.vertex (.inl (0, i))) (P.vertex (.inl (1, i))) :=
    (R i).walk.copy (feetMatch i 0).symm (feetMatch i 1).symm
  have supp (i : Fin 104) : walkVertices (rung i) = walkVertices (R i).walk := by
    simp [walkVertices, rung]
  have hPath (i : Fin 104) : (rung i).IsPath := by simpa [rung] using (R i).path
  have hDisjoint : Pairwise fun i j => Disjoint (walkVertices (rung i)) (walkVertices (rung j)) := by
    have ordered {i j : Fin 104} (h : i < j) :
        Disjoint (walkVertices (rung i)) (walkVertices (rung j)) := by
      rw [supp, supp]
      exact hom.support_disjoint_of_gap (gap h) (R i).in_slab (R j).in_slab (free i) (free j)
    intro i j h
    rcases lt_or_gt_of_ne h with h | h
    · exact ordered h
    · exact (ordered h).symm
  have off {i : Fin 104} {x : V} (hx : x ∈ walkVertices (rung i))
      (h₀ : x ≠ P.vertex (.inl (0, i))) (h₁ : x ≠ P.vertex (.inl (1, i))) (r : Fin q) :
      r ∉ detours → x ∉ F.middleRail D r := by
    rw [supp] at hx
    intro hdet he
    apply (R i).clean x hx (fun h => h₀ (h.trans (feetMatch i 0).symm))
      (fun h => h₁ (h.trans (feetMatch i 1).symm)) r hdet
    change x ∈ ({z | z ∈ (D.route (width i) r).support} : Set V)
    rw [← D.route_support_restrict F.middleOrder (width i) (ha i).le (hb i).le]
    exact ⟨he, (R i).in_slab hx⟩
  have hClean (i : Fin 104) (s : Fin 2) (x : V) (hx : x ∈ (rung i).support)
      (hy : x ∈ (P.rail s).support) :
      x = P.vertex (.inl (0, i)) ∨ x = P.vertex (.inl (1, i)) := by
    by_contra! h
    exact off hx h.1 h.2 (ρ s) (Set.disjoint_left.mp hsep (mem_range_self s)) (hrail s ▸ hy)
  let L := P.openLadder rung hPath hDisjoint hClean
  have path_cases (e : OpenEdge) {x : V} (hx : x ∈ walkVertices (L.path e)) :
      (∃ s, x ∈ walkVertices (P.rail s)) ∨ ∃ i, e = .rung i ∧ x ∈ walkVertices (rung i) := by
    cases e with
    | rung i => exact Or.inr ⟨i, rfl, hx⟩
    | rail s i =>
      have h : ∀ j, OpenEdge.rail s i ≠ .rung j := fun _ h => by cases h
      obtain ⟨a, ha, _, _⟩ := P.step_position (.rail s i) h hx
      exact Or.inl ⟨s, ha ▸ (P.rail _).getVert_mem_support a⟩
    | near s =>
      have h : ∀ j, OpenEdge.near s ≠ .rung j := fun _ h => by cases h
      obtain ⟨a, ha, _, _⟩ := P.step_position (.near s) h hx
      exact Or.inl ⟨s, ha ▸ (P.rail _).getVert_mem_support a⟩
    | far s =>
      have h : ∀ j, OpenEdge.far s ≠ .rung j := fun _ h => by cases h
      obtain ⟨a, ha, _, _⟩ := P.step_position (.far s) h hx
      exact Or.inl ⟨s, ha ▸ (P.rail _).getVert_mem_support a⟩
  let nominated := range ρ
  let held := nominated ∪ detours
  let deleted := range hubs
  have hHeld : held ⊆ D.movingRails := by
    rintro _ (⟨i, rfl⟩ | hr)
    · exact moving i
    · exact hdet hr
  have hn : nominated.ncard = 2 := by rw [Set.ncard_range_of_injective ρ.injective, Nat.card_fin]
  have hheld : held.ncard ≤ 3 := by
    have h := ncard_union_le nominated detours
    change held.ncard ≤ nominated.ncard + detours.ncard at h
    omega
  have hd : deleted.ncard = 2 := by rw [Set.ncard_range_of_injective hubs.injective, Nat.card_fin]
  have budget : deleted.ncard + held.ncard + 2 ≤ 7 := by omega
  have hnear : range L.near = F.nominatedVertices D nominated false := by
    change range (fun s => P.vertex (.inr (s, false))) = _
    simp only [OrderedRims.vertex_near, near, ReturnFrame.nominatedVertices, ReturnFrame.inside, nominated]
    rw [← Set.range_comp]
    rfl
  have hfar : range L.far = F.nominatedVertices D nominated true := by
    change range (fun s => P.vertex (.inr (s, true))) = _
    simp only [OrderedRims.vertex_far, far, ReturnFrame.nominatedVertices, ReturnFrame.inside, nominated]
    rw [← Set.range_comp]
    rfl
  have hcap (e : OpenEdge) :
      walkVertices (L.path e) ∩ F.retainedVertices D held nominated deleted ⊆ range L.far ∪ range L.near := by
    rintro x ⟨hx, hr⟩
    have railTop (s : Fin 2) (hs : x ∈ walkVertices (P.rail s)) :
        x ∈ range L.far ∪ range L.near := by
      by_contra hn
      apply hr.2
      right
      refine ⟨mem_iUnion₂.mpr ⟨ρ s, Or.inl (mem_range_self s), hrail s ▸ hs⟩, ?_⟩
      rw [← hnear, ← hfar]
      exact fun he => hn (he.elim Or.inr Or.inl)
    rcases path_cases e hx with ⟨s, hs⟩ | ⟨i, _, hi⟩
    · exact railTop s hs
    by_cases h₀ : x = P.vertex (.inl (0, i))
    · exact railTop 0 (h₀.symm ▸ P.vertex_mem_rail (.inl (0, i)))
    by_cases h₁ : x = P.vertex (.inl (1, i))
    · exact railTop 1 (h₁.symm ▸ P.vertex_mem_rail (.inl (1, i)))
    have hs := (R i).in_slab (supp i ▸ hi)
    refine (avoids_retained_of_detours hom F (width i) (ha i) (hb i) hs
      (Set.disjoint_left.mp (free i) (supp i ▸ hi)) ?_ hr).elim
    intro r hn hlocal
    exact off hi h₀ h₁ r (fun h => hn (Or.inr h))
      (D.route_support_mono F.middleOrder (width i) (ha i).le (hb i).le r hlocal)
  have index_inj : Function.Injective markIndex := by
    intro i j h
    apply Fin.ext
    have h := congrArg Fin.val h
    change 2 * i.val + 1 = 2 * j.val + 1 at h
    omega
  let M (i : Fin 52) : MarkedContact L hubs i := {
    common := (marks i).common
    mark := (marks i).mark
    mark_mem := by
      change (marks i).mark ∈ walkVertices (rung (markIndex i))
      rw [supp]
      exact (marks i).mark_mem
    mark_near := fun h => (marks i).mark_left (h.trans (feetMatch (markIndex i) 0))
    mark_far := fun h => (marks i).mark_right (h.trans (feetMatch (markIndex i) 1))
    commonAdj := (marks i).adjacent
    connector := (marks i).connector
    isPath := (marks i).path
    avoids := by
      intro e x hx hne hL
      rcases path_cases e hL with ⟨s, hs⟩ | ⟨j, _, hj⟩
      · apply (marks i).off_rails _ hx (ρ s) (Set.disjoint_left.mp hsep (mem_range_self s))
        change x ∈ ({z | z ∈ (D.route (width (markIndex i)) (ρ s)).support} : Set V)
        rw [← D.route_support_restrict F.middleOrder (width _) (ha _).le (hb _).le]
        exact ⟨show x ∈ F.middleRail D (ρ s) from hrail s ▸ hs, (marks i).in_slab hx⟩
      by_cases hj' : j = markIndex i
      · subst j
        exact (marks i).meets _ hx hne (supp _ ▸ hj)
      · have disj : Disjoint (walkVertices (marks i).connector) (walkVertices (R j).walk) := by
          rcases lt_or_gt_of_ne hj' with h | h
          · exact (hom.support_disjoint_of_gap (gap h) (R j).in_slab (marks i).in_slab
              (free j) (markFree i)).symm
          · exact hom.support_disjoint_of_gap (gap h) (marks i).in_slab (R j).in_slab
              (markFree i) (free j)
        exact Set.disjoint_left.mp disj hx (supp j ▸ hj)
    avoids_hubs := (markFree i).mono_right hub_stationary }
  have pairwise : Pairwise fun i j => Disjoint (walkVertices (M i).connector) (walkVertices (M j).connector) := by
    intro i j h
    rcases lt_or_gt_of_ne (index_inj.ne h) with h | h
    · exact hom.support_disjoint_of_gap (gap h) (marks i).in_slab (marks j).in_slab (markFree i) (markFree j)
    · exact (hom.support_disjoint_of_gap (gap h) (marks j).in_slab (marks i).in_slab
        (markFree j) (markFree i)).symm
  have hConnect (i : Fin 52) : Disjoint (walkVertices (M i).connector)
      (F.retainedVertices D held nominated deleted) := by
    apply Set.disjoint_left.mpr
    intro x hx hr
    apply avoids_retained_of_detours hom F (width _) (ha _) (hb _) ((marks i).in_slab hx)
      (Set.disjoint_left.mp (markFree i) hx) _ hr
    intro r hn
    exact (marks i).off_rails x hx r (fun h => hn (Or.inr h))
  have hHubOpen (e : OpenEdge) : Disjoint (range hubs) (walkVertices (L.path e)) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases path_cases e hy with ⟨s, hs⟩ | ⟨i, _, hs⟩
    · exact Set.disjoint_left.mp (D.route_avoids_stationary F.middleOrder (moving s))
        (show x ∈ F.middleRail D (ρ s) from hrail s ▸ hs) (hub_stationary hx)
    · exact Set.disjoint_left.mp (free i) (supp i ▸ hs) (hub_stationary hx)
  exact planar_of_marked_frame D F nt hconn hfree hom hHeld subset_union_left hn
    hub_stationary budget L hnear hfar hcap hubs (subset_refl _) M pairwise hConnect hHubOpen


/-- Interleave one ordinary rung before each of the 52 separated
marked slabs, then apply the exact two-return closure. -/
theorem planar_of_separated_marked_slabs [Finite V] (nt : OrdinaryPinwheel.NT2016_10_2)
    (hom : D.Homogeneous) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (endpoints : Fin 2 ↪ Fin q) (move : ∀ i, ¬ D.Stationary (endpoints i))
    (hubs : Fin 2 ↪ V) (hubstat : range hubs ⊆ D.stationaryVertices)
    {detours : Set (Fin q)} (hdet : detours ⊆ D.movingRails) (detour_size : detours.ncard ≤ 1)
    (hsep : Disjoint (range endpoints) detours)
    (lo hi : Fin 52 → Fin (n + 1)) (hwidth : ∀ j, lo j < hi j)
    (left : ∀ j, 2 * q + 4 ≤ (lo j).val) (right : ∀ j, (hi j).val + (2 * q + 2) ≤ n)
    (separated : ∀ ⦃j k⦄, j < k → (hi j).val + 3 ≤ (lo k).val)
    (marked : ∀ j, ∃ R : SlabRung D (hwidth j).le endpoints detours, Nonempty (SlabMark R hubs))
    (ordinary : ∀ {a b : Fin (n + 1)} (h : a < b), Nonempty (SlabRung D h.le endpoints detours)) :
    IsPlanar (delete G (range hubs)) := by
  classical
  have midWidth : (0 : Fin (n + 1)).val + (4 * q + 4) ≤ (Fin.last n).val := by
    have h₁ := left 0
    have h₂ := right 0
    have h₃ := hwidth 0
    change (lo 0).val < (hi 0).val at h₃
    simp only [Fin.val_zero, Fin.val_last, zero_add]
    omega
  let F : ReturnFrame q (n + 1) := ReturnFrame.ofInterval midWidth
  have hFleft : F.innerLeft.val = 2 * q + 1 := by simp [F, ReturnFrame.ofInterval]
  let rank (j : Fin 104) : Fin 52 := ⟨j.val / 2, by have := j.isLt; omega⟩
  let odd (j : Fin 104) : Prop := j.val % 2 = 1
  have isMark (j : Fin 52) : odd (markIndex j) := by
    change (2 * j.val + 1) % 2 = 1
    omega
  let a (j : Fin 104) : Fin (n + 1) :=
    if odd j then lo (rank j) else
      ⟨(lo (rank j)).val - 2, by have := (lo (rank j)).isLt; omega⟩
  let b (j : Fin 104) : Fin (n + 1) :=
    if odd j then hi (rank j) else
      ⟨(lo (rank j)).val - 1, by have := (lo (rank j)).isLt; omega⟩
  have width (j : Fin 104) : a j < b j := by
    by_cases h : odd j
    · simpa [a, b, h] using hwidth (rank j)
    · simp only [a, b, ite_eq_right h]
      change (lo (rank j)).val - 2 < (lo (rank j)).val - 1
      have := left (rank j)
      omega
  have ha (j : Fin 104) : F.innerLeft < a j := by
    have hl := left (rank j)
    by_cases h : odd j <;> simp only [a, h, ite_true, ite_false]
    · change F.innerLeft.val < (lo (rank j)).val
      omega
    · change F.innerLeft.val < (lo (rank j)).val - 2
      omega
  have hb (j : Fin 104) : b j < F.innerRight := by
    have h₁ := right (rank j)
    have h₂ := hwidth (rank j)
    change (lo (rank j)).val < (hi (rank j)).val at h₂
    by_cases h : odd j <;> simp only [b, h, ite_true, ite_false]
    · change (hi (rank j)).val < n - (2 * q + 1)
      omega
    · change (lo (rank j)).val - 1 < n - (2 * q + 1)
      omega
  have gap {j k : Fin 104} (h : j < k) : b j < a k := by
    have hj : j.val < k.val := h
    by_cases hSame : rank j = rank k
    · have heq := congrArg Fin.val hSame
      change j.val / 2 = k.val / 2 at heq
      have hj' : ¬ odd j := by unfold odd; omega
      have hk' : odd k := by unfold odd; omega
      simp only [b, a, hj', hk', ite_true, ite_false, hSame]
      change (lo (rank k)).val - 1 < (lo (rank k)).val
      have := left (rank k)
      omega
    · have hrk : rank j < rank k := by
        have hs : j.val / 2 ≠ k.val / 2 := fun h => hSame (Fin.ext h)
        change j.val / 2 < k.val / 2
        omega
      have hsep := separated hrk
      have hwidthj := hwidth (rank j)
      change (lo (rank j)).val < (hi (rank j)).val at hwidthj
      have hl : (b j).val ≤ (hi (rank j)).val := by
        by_cases h : odd j <;> simp only [b, h, ite_true, ite_false]
        · exact le_rfl
        · omega
      have hr : (lo (rank k)).val - 2 ≤ (a k).val := by
        by_cases h : odd k <;> simp only [a, h, ite_true, ite_false]
        · exact Nat.sub_le _ _
        · exact le_rfl
      change (b j).val < (a k).val
      omega
  have choices (j : Fin 104) : ∃ R : SlabRung D (width j).le endpoints detours,
      odd j → Nonempty (SlabMark R hubs) := by
    by_cases h : odd j
    · obtain ⟨R, M⟩ := marked (rank j)
      have hl : a j = lo (rank j) := by simp [a, h]
      have hr : b j = hi (rank j) := by simp [b, h]
      have transfer {c d c' d' : Fin (n + 1)} (he : c = c') (hf : d = d') (h₁ : c ≤ d) (h₂ : c' ≤ d')
          (R : SlabRung D h₁ endpoints detours) (M : Nonempty (SlabMark R hubs)) :
          ∃ N : SlabRung D h₂ endpoints detours, odd j → Nonempty (SlabMark N hubs) := by
        subst c'
        subst d'
        exact ⟨R, fun _ => M⟩
      exact transfer hl.symm hr.symm _ (width j).le R M
    · obtain ⟨R⟩ := ordinary (width j)
      exact ⟨R, fun e => (h e).elim⟩
  choose R hR using choices
  exact planar_of_slab_ladder_with_detours nt hom hconn hfree F endpoints move hubs hubstat a b
    (fun j => (width j).le) ha hb (fun {_ _} h => gap h) hdet detour_size hsep R
    (fun i => (hR (markIndex i) (isMark i)).some)

/-- Separated common-neighbour marks of bridge type give the complete
off-side pinwheel conclusion on the grouped rails. -/
theorem two_apex_of_bridge_marks [Finite V] (nt : OrdinaryPinwheel.NT2016_10_2)
    (hom : D.Homogeneous) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    {t B : ℕ} (ht : 2 ≤ t) (ρ : Fin t ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (i : Fin t) (u v : Fin q) (lo hi : Fin B → Fin (n + 1)) (active : Finset (Fin B))
    (hcard : 52 ≤ active.card)
    (hwidth : ∀ k : Fin B, lo k < hi k)
    (left : ∀ k ∈ active, 2 * q + 4 ≤ (lo k).val)
    (right : ∀ k ∈ active, (hi k).val + (2 * q + 2) ≤ n)
    (separated : ∀ ⦃j k⦄, j < k → (hi j).val + 3 ≤ (lo k).val)
    (realizes : ∀ k ∈ active, PathBlockMark.realized D (hwidth k) ρ ht (.inl (1, i, u, v))) :
    IsTwoApex G := by
  classical
  let pick : Fin 52 ↪o Fin B := (Fin.castLEOrderEmb hcard).trans (active.orderEmbOfFin rfl)
  have hpick (j : Fin 52) : pick j ∈ active := active.orderEmbOfFin_mem rfl (Fin.castLE hcard j)
  have hw : ∀ j : Fin 52, ∃ x : V, u ≠ v ∧ D.Stationary u ∧ D.Stationary v ∧
      G.Adj x (D.contact 0 u) ∧ G.Adj x (D.contact 0 v) ∧
      ∃ s : Fin t, SectionRailBoundary.railLinearNext i s ∧
        ∃ C : D.SlabBridge (hwidth (pick j)).le, x ∈ Subtype.val '' C.supp ∧
          C.attaches (ρ i) ∧ C.attaches (ρ s) := by
    intro j
    obtain ⟨x, _, _, huv, hu, hv, hxu, hxv, hC⟩ := realizes (pick j) (hpick j)
    exact ⟨x, huv, hu, hv, hxu, hxv, hC⟩
  obtain ⟨x₀, huv, hu, hv, _, _, s, hs, C₀, _, hC₁, hC₂⟩ := hw 0
  have his : i ≠ s := fun he => by change i.val + 1 = s.val at hs; rw [← he] at hs; omega
  let endpoints : Fin 2 ↪ Fin q :=
    ⟨fun j => if j.val = 0 then ρ i else ρ s, by
      intro a b h
      fin_cases a <;> fin_cases b <;> try rfl
      · exact (his (ρ.injective h)).elim
      · exact (his (ρ.injective h.symm)).elim⟩
  have move (j : Fin 2) : ¬ D.Stationary (endpoints j) := by
    fin_cases j
    · exact moving i
    · exact moving s
  let labels : Fin 2 ↪ Fin q :=
    ⟨fun j => if j.val = 0 then u else v, by
      intro a b h
      fin_cases a <;> fin_cases b <;> try rfl
      · exact (huv h).elim
      · exact (huv h.symm).elim⟩
  let hubs : Fin 2 ↪ V := labels.trans ⟨D.contact 0, D.contact_injective 0⟩
  have hubstat : range hubs ⊆ D.stationaryVertices := by
    rintro _ ⟨j, rfl⟩
    fin_cases j
    · exact ⟨u, hu, rfl⟩
    · exact ⟨v, hv, rfl⟩
  obtain ⟨j, _, _, hj⟩ := (D.bridgeAdjacent_iff_exists_fine (hwidth (pick 0))).mp
    (C₀.bridgeAdjacent hC₁ hC₂ (ρ.injective.ne his))
  have marked (k : Fin 52) : ∃ R : SlabRung D (hwidth (pick k)).le endpoints, Nonempty (SlabMark R hubs) := by
    obtain ⟨x, _, _, _, hadj₀, hadj₁, s', hs', C, hx, hattach, hC⟩ := hw k
    have he : s' = s := Fin.ext (hs'.symm.trans hs)
    subst s'
    have adj (j : Fin 2) : G.Adj (hubs j) x := by
      fin_cases j
      · exact hadj₀.symm
      · exact hadj₁.symm
    exact SlabMark.exists_from_bridge endpoints C hattach hC hx hubs adj
  have plan := planar_of_separated_marked_slabs nt hom hconn hfree endpoints move hubs hubstat
    (empty_subset _) (by simp) (by simp) (lo ∘ pick) (hi ∘ pick) (fun k => hwidth (pick k))
    (fun k => left (pick k) (hpick k)) (fun k => right (pick k) (hpick k))
    (fun {_ _} h => separated (pick.strictMono h)) marked
    (fun {_ _} h => SlabRung.exists_of_adjacent (hom.bridgeAdjacent_in_slab h j hj))
  exact ⟨range hubs, by rw [Set.ncard_range_of_injective hubs.injective, Nat.card_fin], plan⟩

end Paper2.OffsidePinwheel

namespace Paper2.GroupedRailSections

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n m g t w : ℕ}

/-- Close the bridge type returned by `repeated_path_mark` using the
unused sections on both sides of the selected blocks. -/
theorem two_apex_of_frequent_bridge_mark [Finite V] (D : GroupedRailSections G q n m g)
    (nt : OrdinaryPinwheel.NT2016_10_2) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hq : q ≤ w) (ht : 2 ≤ t) (ρ : Fin t ↪ Fin q)
    (moving : ∀ i, ¬ D.fine.Stationary (ρ i)) (start : ℕ)
    (hfit : start + cleanSectionCount w ≤ m) (i : Fin t) (u v : Fin q)
    (lo hi : Fin (pathBlockCount w) → Fin (m + 1)) (active : Finset (Fin (pathBlockCount w)))
    (freq : pathBlockFrequency w < active.card)
    (bounds : ∀ j, start + 1 + sectionGroupSize w ≤ (lo j).val ∧
      (hi j).val + sectionGroupSize w + 1 ≤ start + cleanSectionCount w)
    (width : ∀ j, (hi j).val = (lo j).val + pathBlockLength t)
    (gap : ∀ ⦃j k⦄, j < k → (hi j).val + pathBlockLength t ≤ (lo k).val)
    (marked : ∀ j ∈ active, ∀ h : lo j < hi j,
      PathBlockMark.realized D.grouped h ρ ht (.inl (1, i, u, v))) :
    IsTwoApex G := by
  have hg : 2 * q + 4 ≤ sectionGroupSize w := by
    unfold sectionGroupSize
    have hpow : w + 2 ≤ (w + 2) ^ 2 := Nat.le_self_pow (by decide) _
    omega
  have hlen : 3 ≤ pathBlockLength t := by unfold pathBlockLength; omega
  have hwidth (j : Fin (pathBlockCount w)) : lo j < hi j := by
    change (lo j).val < (hi j).val
    rw [width j]
    omega
  have hcard : 52 ≤ active.card := by
    have hb : 10 ^ 4 ≤ pathBlockFrequency w :=
      Nat.le_mul_of_pos_right _ (by positivity)
    omega
  have hmove (r : Fin t) : ¬ D.grouped.Stationary (ρ r) := by
    have j : Fin (pathBlockCount w) := ⟨0, by unfold pathBlockCount; omega⟩
    exact D.grouped_moving (hwidth j) (moving r)
  exact OffsidePinwheel.two_apex_of_bridge_marks nt D.grouped_homogeneous hconn hfree ht ρ hmove
    i u v lo hi active hcard hwidth
    (fun j _ => by have := (bounds j).1; omega)
    (fun j _ => by have := (bounds j).2; omega)
    (fun {_ _} h => by have := gap h; omega)
    (fun j hj => marked j hj (hwidth j))

end Paper2.GroupedRailSections
