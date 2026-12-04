module

public import Paper2.OffsideBlockLadder
public import Paper2.HandoffWindows

/-! Marked rungs through a protected internal rail. -/

@[expose] public section

namespace Paper2.OffsidePinwheel

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}

private theorem append_at_common_end {x y z : V} {p : G.Walk x y} {s : G.Walk y z}
    (hp : p.IsPath) (hs : s.IsPath)
    (inter : ∀ a ∈ p.support, a ∈ s.support → a = y) : (p.append s).IsPath := by
  rw [Walk.isPath_append]
  refine ⟨hp, hs.tail, ?_⟩
  intro a ha ha'
  have he := inter a ha (List.mem_of_mem_tail ha')
  have hd := hs.support_nodup
  rw [← s.cons_tail_support] at hd
  exact (List.nodup_cons.mp hd).1 (he ▸ ha')

private theorem subpath_through {x y z r s : V} (p : G.Walk x y) (hp : p.IsPath)
    {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) (_hc : c ≤ p.length)
    (h₁ : p.getVert a = r) (h₂ : p.getVert b = z) (h₃ : p.getVert c = s) :
    ∃ q : G.Walk r s, q.IsPath ∧ z ∈ q.support ∧ q.support ⊆ p.support := by
  let Q := (p.drop a).take (c - a)
  have hEnd : (p.drop a).getVert (c - a) = s := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le (hab.trans hbc), h₃]
  let W := Q.copy h₁ hEnd
  refine ⟨W, by simpa only [W, Q, Walk.isPath_copy] using (hp.drop a).take (c - a), ?_, ?_⟩
  · simp only [W, Walk.support_copy]
    have h := Q.getVert_mem_support (b - a)
    have hget : Q.getVert (b - a) = z := by
      change ((p.drop a).take (c - a)).getVert (b - a) = z
      rw [Walk.take_getVert, Walk.drop_getVert, Nat.min_eq_right (Nat.sub_le_sub_right hbc _),
        Nat.add_sub_of_le hab, h₂]
    exact hget ▸ h
  · intro u hu
    simp only [W, Walk.support_copy] at hu
    obtain ⟨i, hi, hiLen⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    change ((p.drop a).take (c - a)).getVert i = u at hi
    rw [Walk.take_getVert, Walk.drop_getVert] at hi
    exact hi ▸ p.getVert_mem_support _

/-- A mark on the middle rail is on the literal concatenation of an
early bridge, a middle-rail subpath through the mark, and a late bridge. -/
theorem SlabMark.exists_from_internal_rail (hom : D.Homogeneous)
    {a b c d : Fin (n + 1)} (hab : a < b) (hbc : b < c) (hcd : c < d)
    (ρ : Fin 2 ↪ Fin q) (r : Fin q) (hnot : r ∉ range ρ)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (mr : ¬ D.Stationary r)
    (first : D.BridgeAdjacent hab.le (ρ 0) r)
    (last : D.BridgeAdjacent hcd.le r (ρ 1)) {x : V}
    (hx : x ∈ walkVertices (D.route hbc.le r)) (hxb : x ≠ D.contact b r) (hxc : x ≠ D.contact c r)
    (hubs : Fin 2 ↪ V) (adj : ∀ i, G.Adj (hubs i) x) :
    ∃ R : SlabRung D (hab.trans (hbc.trans hcd)).le ρ {r}, Nonempty (SlabMark R hubs) := by
  classical
  obtain ⟨_, f, u, p, hp, hf, hu, hpIn, hpOff⟩ := first
  obtain ⟨_, v, l, s, hs, hv, hl, hsIn, hsOff⟩ := last
  have full := (hab.trans (hbc.trans hcd)).le
  let rail := D.route full r
  let pos (z : V) := D.vertexPosition r z - D.position r a
  have hup := D.vertexPosition_bounds hab.le r hu
  have hvp := D.vertexPosition_bounds hcd.le r hv
  have hxp := D.vertexPosition_bounds hbc.le r hx
  have hb_lt : D.position r b < D.vertexPosition r x := by
    refine hxp.1.lt_of_ne fun he => hxb ?_
    exact hxp.2.2.symm.trans ((congrArg (D.rail r).walk.getVert he.symm).trans (D.getVert_position r b))
  have hc_lt : D.vertexPosition r x < D.position r c := by
    refine hxp.2.1.lt_of_ne fun he => hxc ?_
    exact hxp.2.2.symm.trans ((congrArg (D.rail r).walk.getVert he).trans (D.getVert_position r c))
  have atpos {z : V} (hz : z ∈ walkVertices rail) :
      pos z ≤ rail.length ∧ rail.getVert (pos z) = z := by
    obtain ⟨h₁, h₂, h₃⟩ := D.vertexPosition_bounds full r hz
    have hl := Nat.sub_le_sub_right h₂ (D.position r a)
    exact ⟨D.route_length full r ▸ hl,
      by
        rw [show rail = D.route full r from rfl, D.route_getVert full r hl]
        exact (congrArg (D.rail r).walk.getVert (Nat.add_sub_of_le h₁)).trans h₃⟩
  have use_u := atpos (D.route_support_mono full hab.le le_rfl (hbc.trans hcd).le r hu)
  have use_v := atpos (D.route_support_mono full hcd.le (hab.trans hbc).le le_rfl r hv)
  have use_x := atpos (D.route_support_mono full hbc.le hab.le hcd.le r hx)
  have order_ux : pos u ≤ pos x := Nat.sub_le_sub_right (hup.2.1.trans hb_lt.le) _
  have order_xv : pos x ≤ pos v := Nat.sub_le_sub_right (hc_lt.le.trans hvp.1) _
  obtain ⟨mid, hmid, hxmid, mid_rail⟩ := subpath_through rail (D.route_isPath full r) order_ux order_xv
    use_v.1 use_u.2 use_x.2 use_v.2
  have hR (j : Fin 2) : ρ j ≠ r := fun h => hnot ⟨j, h⟩
  have hnoLeft : f ∉ walkVertices rail :=
    Set.disjoint_left.mp (D.route_disjoint hab.le full (hR 0)) hf
  have hnoRight : l ∉ walkVertices rail :=
    Set.disjoint_left.mp (D.route_disjoint hcd.le full (hR 1)) hl
  have restrict {u v : Fin (n + 1)} (hu : u ≤ v) (hLo : a ≤ u) (hHi : v ≤ d)
      {z : V} (hz : z ∈ D.cuts.slab u v) {s : Fin q} (he : z ∈ walkVertices (D.route full s)) :
      z ∈ walkVertices (D.route hu s) := by
    change z ∈ ({w | w ∈ (D.route hu s).support} : Set V)
    rw [← D.route_support_restrict full hu hLo hHi]
    exact ⟨he, hz⟩
  have meet_p (z : V) (hz : z ∈ p.support) (hm : z ∈ mid.support) : z = u := by
    by_contra hn
    exact hpOff z hz (fun h => hnoLeft (h ▸ mid_rail hm)) hn r
      (restrict hab.le le_rfl (hbc.trans hcd).le (hpIn z hz) (mid_rail hm))
  have meet_s (z : V) (hz : z ∈ mid.support) (hm : z ∈ s.support) : z = v := by
    by_contra hn
    exact hsOff z hm hn (fun h => hnoRight (h ▸ mid_rail hz)) r
      (restrict hcd.le (hab.trans hbc).le le_rfl (hsIn z hm) (mid_rail hz))
  have safe {a b : Fin (n + 1)} {hab : a ≤ b} {f l : V} (p : G.Walk f l) {r s : Fin q}
      (hr : ¬ D.Stationary r) (hs : ¬ D.Stationary s)
      (hf : f ∈ walkVertices (D.route hab r)) (hl : l ∈ walkVertices (D.route hab s))
      (clean : ∀ z ∈ p.support, z ≠ f → z ≠ l → ∀ r, z ∉ walkVertices (D.route hab r)) :
      Disjoint (walkVertices p) D.stationaryVertices := by
    apply Set.disjoint_left.mpr
    intro z hz hstat
    by_cases h : z = f
    · subst z
      exact Set.disjoint_left.mp (D.route_avoids_stationary hab hr) hf hstat
    by_cases h' : z = l
    · subst z
      exact Set.disjoint_left.mp (D.route_avoids_stationary hab hs) hl hstat
    obtain ⟨r, hR, rfl⟩ := hstat
    exact clean _ hz h h' r ((hR a) ▸ (D.route hab r).start_mem_support)
  have disj := hom.support_disjoint_of_gap hbc hpIn hsIn (safe p (moving 0) mr hf hu hpOff)
    (safe s mr (moving 1) hv hl hsOff)
  have longPath : ((p.append mid).append s).IsPath := by
    apply append_at_common_end (append_at_common_end hp hmid meet_p) hs
    intro z hz hz'
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · exact (Set.disjoint_left.mp disj h hz').elim
    · exact meet_s z h hz'
  have all_cases {z : V} (hz : z ∈ ((p.append mid).append s).support) :
      z ∈ p.support ∨ z ∈ mid.support ∨ z ∈ s.support := by
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hz
    exact hz.elim (fun h => h.elim Or.inl (fun h => Or.inr (Or.inl h))) (fun h => Or.inr (Or.inr h))
  have off {z : V} {j : Fin q} (hj : j ∉ ({r} : Set (Fin q))) (hz : z ∈ walkVertices rail) :
      z ∉ walkVertices (D.route full j) :=
    fun h => Set.disjoint_left.mp (D.route_disjoint full full (fun e => hj (mem_singleton_iff.mpr e.symm))) hz h
  let R : SlabRung D full ρ {r} := {
    foot := fun i => if i.val = 0 then f else l
    walk := (p.append mid).append s
    path := longPath
    foot_mem := by
      intro j
      fin_cases j
      · exact D.route_support_mono full hab.le le_rfl (hbc.trans hcd).le _ hf
      · exact D.route_support_mono full hcd.le (hab.trans hbc).le le_rfl _ hl
    in_slab := by
      intro z hz
      rcases all_cases hz with h | h | h
      · exact D.cuts.slab_mono le_rfl (hbc.trans hcd).le (hpIn z h)
      · exact D.route_in_slab full r (mid_rail h)
      · exact D.cuts.slab_mono (hab.trans hbc).le le_rfl (hsIn z h)
    clean := by
      intro z hz h₀ h₁ j hj hrail
      rcases all_cases hz with h | h | h
      · exact hpOff z h h₀ (fun e => off hj (e.symm ▸ D.route_support_mono full hab.le le_rfl
          (hbc.trans hcd).le r hu) hrail) j
          (restrict hab.le le_rfl (hbc.trans hcd).le (hpIn z h) hrail)
      · exact off hj (mid_rail h) hrail
      · exact hsOff z h (fun e => off hj (e.symm ▸ D.route_support_mono full hcd.le
          (hab.trans hbc).le le_rfl r hv) hrail) h₁ j
          (restrict hcd.le (hab.trans hbc).le le_rfl (hsIn z h) hrail) }
  have hxrail : x ∈ walkVertices rail := mid_rail hxmid
  refine ⟨R, ⟨{
    common := x
    mark := x
    mark_mem := (Walk.mem_support_append_iff _ _).mpr (Or.inl
      ((Walk.mem_support_append_iff _ _).mpr (Or.inr hxmid)))
    mark_left := fun h => by change x = f at h; exact hnoLeft (h ▸ hxrail)
    mark_right := fun h => by change x = l at h; exact hnoRight (h ▸ hxrail)
    adjacent := adj
    connector := .nil
    path := Walk.IsPath.nil
    in_slab := fun w hw => (List.mem_singleton.mp hw).symm ▸ D.route_in_slab full r hxrail
    off_rails := fun w hw j hj => off hj ((List.mem_singleton.mp hw).symm ▸ hxrail)
    meets := fun w hw he => (he (List.mem_singleton.mp hw)).elim }⟩⟩


/-- Close the off-side case when all common neighbours are on one
fixed internal rail of the path component. -/
theorem two_apex_of_internal_marks [Finite V] (nt : OrdinaryPinwheel.NT2016_10_2)
    (hom : D.Homogeneous) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    {t B : ℕ} (ht : 2 ≤ t) (ρ : Fin t ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (j₀ : Fin n) (next : ∀ r s, SectionRailBoundary.railLinearNext r s →
      D.BridgeAdjacent j₀.castSucc_le_succ (ρ r) (ρ s))
    (i : Fin t) (u v : Fin q) (lo hi : Fin B → Fin (n + 1)) (active : Finset (Fin B))
    (hcard : 52 ≤ active.card)
    (hwidth : ∀ k : Fin B, lo k < hi k)
    (left : ∀ k ∈ active, 2 * q + 5 ≤ (lo k).val)
    (right : ∀ k ∈ active, (hi k).val + (2 * q + 3) ≤ n)
    (separated : ∀ ⦃j k⦄, j < k → (hi j).val + 5 ≤ (lo k).val)
    (realizes : ∀ k ∈ active, PathBlockMark.realized D (hwidth k) ρ ht (.inl (0, i, u, v))) :
    IsTwoApex G := by
  classical
  let pick : Fin 52 ↪o Fin B := (Fin.castLEOrderEmb hcard).trans (active.orderEmbOfFin rfl)
  have hpick (j : Fin 52) : pick j ∈ active := active.orderEmbOfFin_mem rfl (Fin.castLE hcard j)
  have actual (j : Fin 52) : ∃ x : V, u ≠ v ∧ D.Stationary u ∧ D.Stationary v ∧
      G.Adj x (D.contact 0 u) ∧ G.Adj x (D.contact 0 v) ∧
      x ∈ walkVertices (D.route (hwidth (pick j)).le (ρ i)) ∧
      x ≠ D.contact (lo (pick j)) (ρ i) ∧ x ≠ D.contact (hi (pick j)) (ρ i) ∧
      (∀ s : Fin 2, i ≠ SectionRailBoundary.sideRail ht s) := by
    obtain ⟨x, _, hp, huv, hu, hv, hx₀, hx₁, hloc⟩ := realizes (pick j) (hpick j)
    simp only [Fin.val_zero, ite_true] at hloc
    exact ⟨x, huv, hu, hv, hx₀, hx₁, hloc.1,
      fun he => hp (Or.inl ⟨i, he.symm⟩), fun he => hp (Or.inr ⟨i, he.symm⟩), hloc.2⟩
  obtain ⟨_, huv, hu, hv, _, _, _, _, _, hside⟩ := actual 0
  have hlow : 0 < i.val := by
    by_contra! he
    apply hside 0
    exact Fin.ext (by simpa only [SectionRailBoundary.sideRail, Fin.val_zero, ite_true] using (show i.val = 0 by omega))
  have hhigh : i.val + 1 < t := by
    by_contra! he
    apply hside 1
    have := i.isLt
    exact Fin.ext (by change i.val = t - 1; omega)
  let prev : Fin t := ⟨i.val - 1, by have := i.isLt; omega⟩
  let post : Fin t := ⟨i.val + 1, hhigh⟩
  have hprev : prev.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
  have hpost : i.val + 1 = post.val := rfl
  have hne : prev ≠ post := fun h => by have := congrArg Fin.val h; change i.val - 1 = i.val + 1 at this; omega
  let endpoints : Fin 2 ↪ Fin q :=
    ⟨fun j => if j.val = 0 then ρ prev else ρ post, by
      intro a b h
      fin_cases a <;> fin_cases b <;> try rfl
      · exact (hne (ρ.injective h)).elim
      · exact (hne (ρ.injective h.symm)).elim⟩
  have move (j : Fin 2) : ¬ D.Stationary (endpoints j) := by
    fin_cases j
    · exact moving prev
    · exact moving post
  have hs : ρ i ∉ range endpoints := by
    rintro ⟨j, h⟩
    fin_cases j
    · have he : ρ prev = ρ i := h
      have hh := congrArg Fin.val (ρ.injective he)
      omega
    · have he : ρ post = ρ i := h
      have hh := congrArg Fin.val (ρ.injective he)
      omega
  let detours : Set (Fin q) := {ρ i}
  have hdet : detours ⊆ D.movingRails := by rintro _ rfl; exact moving i
  have hdet_size : detours.ncard ≤ 1 := by simp [detours]
  have hsep : Disjoint (range endpoints) detours := by
    apply Set.disjoint_left.mpr
    rintro _ hz rfl
    exact hs hz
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
  let before (j : Fin 52) : Fin (n + 1) := ⟨(lo (pick j)).val - 1, by have := (lo (pick j)).isLt; omega⟩
  let after (j : Fin 52) : Fin (n + 1) := ⟨(hi (pick j)).val + 1, by have := right (pick j) (hpick j); omega⟩
  have hb (j : Fin 52) : before j < lo (pick j) := by
    have := left (pick j) (hpick j)
    change (lo (pick j)).val - 1 < (lo (pick j)).val
    omega
  have ha (j : Fin 52) : hi (pick j) < after j := Nat.lt_succ_self _
  have h₁ := next prev i hprev
  have h₂ := next i post hpost
  have marked (j : Fin 52) :
      ∃ R : SlabRung D ((hb j).trans ((hwidth (pick j)).trans (ha j))).le endpoints detours,
        Nonempty (SlabMark R hubs) := by
    obtain ⟨x, _, _, _, hx₀, hx₁, hx, hxl, hxr, _⟩ := actual j
    have adj (s : Fin 2) : G.Adj (hubs s) x := by
      fin_cases s
      · exact hx₀.symm
      · exact hx₁.symm
    exact SlabMark.exists_from_internal_rail hom (hb j) (hwidth (pick j)) (ha j) endpoints (ρ i) hs
      move (moving i) (hom.bridgeAdjacent_in_slab (hb j) j₀ h₁)
      (hom.bridgeAdjacent_in_slab (ha j) j₀ h₂) hx hxl hxr hubs adj
  have ordinary {a b : Fin (n + 1)} (h : a < b) : Nonempty (SlabRung D h.le endpoints detours) := by
    obtain ⟨x, y, p, hp, hx, hy, hslab, hclean⟩ := Handoff.SlabLink.via_rail detours
      (show ρ i ∈ detours from rfl) (hom.bridgeAdjacent_in_slab h j₀ h₁) (hom.bridgeAdjacent_in_slab h j₀ h₂)
    refine ⟨⟨fun i => if i.val = 0 then x else y, p, hp, ?_, hslab, ?_⟩⟩
    · intro i
      fin_cases i
      · exact hx
      · exact hy
    · exact fun z hz h₀ h₁ r hr h => hclean z hz h₀ h₁ (mem_iUnion.mpr ⟨⟨r, hr⟩, h⟩)
  have plan := planar_of_separated_marked_slabs nt hom hconn hfree endpoints move hubs hubstat
    hdet hdet_size hsep before after (fun j => (hb j).trans ((hwidth (pick j)).trans (ha j)))
    (fun j => by
      have := left (pick j) (hpick j)
      change 2 * q + 4 ≤ (lo (pick j)).val - 1
      omega)
    (fun j => by
      have := right (pick j) (hpick j)
      change (hi (pick j)).val + 1 + (2 * q + 2) ≤ n
      omega)
    (fun {j k} h => by
      have := separated (pick.strictMono h)
      change (hi (pick j)).val + 1 + 3 ≤ (lo (pick k)).val - 1
      omega)
    marked (fun {_ _} h => ordinary h)
  exact ⟨range hubs, by rw [Set.ncard_range_of_injective hubs.injective, Nat.card_fin], plan⟩

end Paper2.OffsidePinwheel

namespace Paper2.GroupedRailSections

open SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n m g t w : ℕ}

/-- Close either literal stationary-pair output of the path-block
pigeonhole, with its actual rails, caps and returns. -/
theorem two_apex_of_frequent_pair_mark [Finite V] (D : GroupedRailSections G q n m g)
    (nt : OrdinaryPinwheel.NT2016_10_2) (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (hq : q ≤ w) (ht : 2 ≤ t) (ρ : Fin t ↪ Fin q)
    (moving : ∀ i, ¬ D.fine.Stationary (ρ i))
    (j₀ : Fin n) (next : ∀ r s, SectionRailBoundary.railLinearNext r s →
      D.fine.BridgeAdjacent j₀.castSucc_le_succ (ρ r) (ρ s)) (start : ℕ)
    (hfit : start + cleanSectionCount w ≤ m) (tag : Fin 2) (i : Fin t) (u v : Fin q)
    (lo hi : Fin (pathBlockCount w) → Fin (m + 1)) (active : Finset (Fin (pathBlockCount w)))
    (freq : pathBlockFrequency w < active.card)
    (bounds : ∀ j, start + 1 + sectionGroupSize w ≤ (lo j).val ∧
      (hi j).val + sectionGroupSize w + 1 ≤ start + cleanSectionCount w)
    (width : ∀ j, (hi j).val = (lo j).val + pathBlockLength t)
    (gap : ∀ ⦃j k⦄, j < k → (hi j).val + pathBlockLength t ≤ (lo k).val)
    (marked : ∀ j ∈ active, ∀ h : lo j < hi j,
      PathBlockMark.realized D.grouped h ρ ht (.inl (tag, i, u, v))) :
    IsTwoApex G := by
  fin_cases tag
  · have hg : 2 * q + 5 ≤ sectionGroupSize w := by
      unfold sectionGroupSize
      have hpow : w + 2 ≤ (w + 2) ^ 2 := Nat.le_self_pow (by decide) _
      omega
    have hlen : 5 ≤ pathBlockLength t := by unfold pathBlockLength; omega
    have hwidth (j : Fin (pathBlockCount w)) : lo j < hi j := by
      change (lo j).val < (hi j).val
      rw [width j]
      omega
    have hcard : 52 ≤ active.card := by
      have hb : 10 ^ 4 ≤ pathBlockFrequency w := Nat.le_mul_of_pos_right _ (by positivity)
      omega
    let k : Fin (pathBlockCount w) := ⟨0, by unfold pathBlockCount; omega⟩
    have hm : 0 < m := by
      have h := hwidth k
      have hb := (hi k).isLt
      change (lo k).val < (hi k).val at h
      omega
    let p : Fin m := ⟨0, hm⟩
    have rec_adj (r s : Fin t) (h : SectionRailBoundary.railLinearNext r s) :
        D.grouped.BridgeAdjacent p.castSucc_le_succ (ρ r) (ρ s) :=
      D.homogeneous.bridgeAdjacent_in_slab (D.increasing p.castSucc_lt_succ) j₀ (next r s h)
    exact OffsidePinwheel.two_apex_of_internal_marks nt D.grouped_homogeneous hconn hfree ht ρ
      (fun r => D.grouped_moving (hwidth k) (moving r)) p rec_adj i u v lo hi active hcard hwidth
      (fun j _ => by have := (bounds j).1; omega)
      (fun j _ => by have := (bounds j).2; omega)
      (fun {_ _} h => by have := gap h; omega)
      (fun j hj => marked j hj (hwidth j))
  · exact D.two_apex_of_frequent_bridge_mark nt hconn hfree hq ht ρ moving start hfit i u v
      lo hi active freq bounds width (fun {_ _} h => gap h) marked

end Paper2.GroupedRailSections
