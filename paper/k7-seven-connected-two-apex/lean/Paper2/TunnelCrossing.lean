module

public import Paper2.HandoffOccurrences

@[expose] public section

namespace Paper2.Handoff

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private def railInterval {u v : V} (p : G.Walk u v) {i j : ℕ} (h : i ≤ j) :
    G.Walk (p.getVert i) (p.getVert j) :=
  ((p.drop i).take (j - i)).copy rfl (by rw [Walk.drop_getVert, Nat.add_sub_of_le h])

private theorem railInterval_positions {u v : V} {p : G.Walk u v} {i j : ℕ} (h : i ≤ j)
    {x : V} (hx : x ∈ (railInterval p h).support) :
    ∃ k, i ≤ k ∧ k ≤ j ∧ p.getVert k = x := by
  rw [railInterval, Walk.support_copy] at hx
  obtain ⟨k, hk, _⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.take_getVert, Walk.drop_getVert] at hk
  exact ⟨i + min (j - i) k, Nat.le_add_right _ _,
    (Nat.add_le_add_left (Nat.min_le_left _ _) _).trans_eq (Nat.add_sub_of_le h), hk⟩

private theorem rail_interval_link {u v : V} (p : G.Walk u v) (i j : ℕ) :
    ∃ w : G.Walk (p.getVert i) (p.getVert j), ∀ x ∈ w.support,
      ∃ k, min i j ≤ k ∧ k ≤ max i j ∧ p.getVert k = x := by
  rcases le_total i j with h | h
  · refine ⟨railInterval p h, fun x hx => ?_⟩
    simpa [min_eq_left h, max_eq_right h] using railInterval_positions h hx
  · refine ⟨(railInterval p h).reverse, fun x hx => ?_⟩
    rw [Walk.support_reverse, List.mem_reverse] at hx
    simpa [min_eq_right h, max_eq_left h] using railInterval_positions h hx

variable {q n : ℕ} {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)}

/-- A tunnel by name of the middle rail and its two target rails. All
three paths are contained in the actual slab and avoid all rail
interiors, even when the tunnel comes from a selected carrier. -/
structure NamedTunnel (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) (r t s : Fin q) where
  left : V
  right : V
  near : V
  far : V
  x : V
  y : V
  arch : G.Walk left right
  toX : G.Walk near x
  toY : G.Walk far y
  left_on : left ∈ (D.route hab t).support
  right_on : right ∈ (D.route hab t).support
  near_on : near ∈ (D.route hab t).support
  far_on : far ∈ (D.route hab t).support
  x_on : x ∈ (D.route hab r).support
  y_on : y ∈ (D.route hab s).support
  near_inside : D.vertexPosition t left < D.vertexPosition t near ∧
    D.vertexPosition t near < D.vertexPosition t right
  far_inside : D.vertexPosition t left < D.vertexPosition t far ∧
    D.vertexPosition t far < D.vertexPosition t right
  arch_in : walkVertices arch ⊆ D.cuts.slab a b
  x_in : walkVertices toX ⊆ D.cuts.slab a b
  y_in : walkVertices toY ⊆ D.cuts.slab a b
  arch_only : ∀ z ∈ arch.support, z ∈ D.slabRails hab → z = left ∨ z = right
  x_only : ∀ z ∈ toX.support, z ∈ D.slabRails hab → z = near ∨ z = x
  y_only : ∀ z ∈ toY.support, z ∈ D.slabRails hab → z = far ∨ z = y
  arch_x : Disjoint (walkVertices arch) (walkVertices toX)
  arch_y : Disjoint (walkVertices arch) (walkVertices toY)

/-- Restrict the drawing lemma's tunnel to its actual three paths and
read the order on the full middle rail. -/
noncomputable def NamedTunnel.ofBoundary {k : ℕ} (hom : D.Homogeneous) (hab : a < b)
    (ρ : Fin k → Fin q) (inj : Function.Injective ρ) (moving : ∀ i, ¬ D.Stationary (ρ i))
    {r t s : Fin k} (P : (hom.boundary ρ inj moving hab).RailPath t t)
    (Q : (hom.boundary ρ inj moving hab).RailPath t r)
    (T : (hom.boundary ρ inj moving hab).RailPath t s)
    (hq₀ : (hom.boundary ρ inj moving hab).Before t P.start Q.start)
    (hq₁ : (hom.boundary ρ inj moving hab).Before t Q.start P.finish)
    (ht₀ : (hom.boundary ρ inj moving hab).Before t P.start T.start)
    (ht₁ : (hom.boundary ρ inj moving hab).Before t T.start P.finish)
    (hpq : Disjoint (walkVertices P.walk) (walkVertices Q.walk))
    (hpt : Disjoint (walkVertices P.walk) (walkVertices T.walk)) :
    NamedTunnel D hab.le (ρ r) (ρ t) (ρ s) := by
  let R := hom.boundary ρ inj moving hab
  have advances := fun i => RailDecomp.neq_of_not_stationary hom hab (moving i)
  have clean {i j} (H : R.RailPath i j) (z : V) (hz : z ∈ H.walk.support)
      (hr : z ∈ D.slabRails hab.le) : z = H.start ∨ z = H.finish := by
    by_contra! hn
    obtain ⟨l, hl⟩ := D.rail_mem_of_advancingSection hab.le ρ (H.in_section hz) hr
    exact H.off_rails hz hn.1 hn.2 (mem_iUnion.2 ⟨l, hl⟩)
  have inSlab {i j} (H : R.RailPath i j) :=
    H.in_section.trans (D.advancingSectionVertices_within hab.le ρ)
  exact ⟨P.start, P.finish, Q.start, T.start, Q.finish, T.finish, P.walk, Q.walk, T.walk,
    P.start_rail, P.finish_rail, Q.start_rail, T.start_rail, Q.finish_rail, T.finish_rail,
    ⟨(D.before_iff_vertexPosition hab.le ρ inj advances t P.start_rail Q.start_rail).mp hq₀,
      (D.before_iff_vertexPosition hab.le ρ inj advances t Q.start_rail P.finish_rail).mp hq₁⟩,
    ⟨(D.before_iff_vertexPosition hab.le ρ inj advances t P.start_rail T.start_rail).mp ht₀,
      (D.before_iff_vertexPosition hab.le ρ inj advances t T.start_rail P.finish_rail).mp ht₁⟩,
    inSlab P, inSlab Q, inSlab T, clean P, clean Q, clean T, hpq, hpt⟩


/-- Use the first and last spoke sections for the outer crossing.
In the middle section, its rail passage uses the arch while the
inner crossing uses the interior of the bypassed interval. -/
theorem orderedTwist_of_spaced_tunnel (hom : D.Homogeneous)
    {a₀ b₀ a₁ b₁ a₂ b₂ : Fin (n + 1)}
    (h₀ : a₀ ≤ b₀) (h₁ : a₁ ≤ b₁) (h₂ : a₂ ≤ b₂)
    (h₀₁ : b₀ < a₁) (h₁₂ : b₁ < a₂)
    {r t s : Fin q} (hr : ¬ D.Stationary r) (ht : ¬ D.Stationary t) (hs : ¬ D.Stationary s)
    (hrt : r ≠ t) (hst : s ≠ t)
    (first : D.BridgeAdjacent h₀ r t) (middle : NamedTunnel D h₁ r t s)
    (last : D.BridgeAdjacent h₂ t s) :
    let hab := h₀.trans (h₀₁.le.trans (h₁.trans (h₁₂.le.trans h₂)))
    Nonempty (D.OrderedTwist hab r s (⋃ k : {k : Fin q // k ≠ t}, walkVertices (D.route hab k.val))) := by
  classical
  let hab := h₀.trans (h₀₁.le.trans (h₁.trans (h₁₂.le.trans h₂)))
  let hleft := h₀.trans h₀₁.le
  let hright := h₁₂.le.trans h₂
  let R := ⋃ k : {k : Fin q // k ≠ t}, walkVertices (D.route hab k.val)
  obtain ⟨_, x, z, p, _, hx, hz, hpIn, hpOff⟩ := first
  obtain ⟨_, z', y, p', _, hz', hy, hp'In, hp'Off⟩ := last
  let T := middle
  let C := (D.rail t).walk
  let pos := D.vertexPosition t
  have bounds {c d : Fin (n + 1)} (hcd : c ≤ d) {x : V}
      (hx : x ∈ (D.route hcd t).support) :
      D.position t c ≤ pos x ∧ pos x ≤ D.position t d ∧ C.getVert (pos x) = x :=
    D.vertexPosition_bounds hcd t hx
  have order {c d e f : Fin (n + 1)} (hcd : c ≤ d) (hef : e ≤ f) (hde : d < e)
      {x y : V} (hx : x ∈ (D.route hcd t).support) (hy : y ∈ (D.route hef t).support) :
      pos x < pos y := by
    have hc : D.position t d < D.position t e := by
      apply lt_of_le_of_ne (D.ordered t hde.le)
      intro he
      exact RailDecomp.neq_of_not_stationary hom hde ht
        ((D.getVert_position t d).symm.trans ((congrArg C.getVert he).trans (D.getVert_position t e)))
    exact (bounds hcd hx).2.1.trans_lt (hc.trans_le (bounds hef hy).1)
  have hpre := order h₀ h₁ h₀₁ hz T.left_on
  have hpost := order h₁ h₂ h₁₂ T.right_on hz'
  let pre := (railInterval C hpre.le).copy (bounds h₀ hz).2.2 (bounds h₁ T.left_on).2.2
  let post := (railInterval C hpost.le).copy (bounds h₁ T.right_on).2.2 (bounds h₂ hz').2.2
  obtain ⟨w, hw⟩ := rail_interval_link C (pos T.near) (pos T.far)
  let core := w.copy (bounds h₁ T.near_on).2.2 (bounds h₁ T.far_on).2.2
  let outer := (((p.append pre).append T.arch).append post).append p'
  let inner := (T.toX.reverse.append core).append T.toY
  have railScope {c d : Fin (n + 1)} (hcd : c ≤ d) {j : ℕ} {v : V}
      (hL : D.position t c ≤ j) (hR : j ≤ D.position t d) (hv : C.getVert j = v) :
      v ∈ (D.route hcd t).support :=
    hv ▸ D.mem_route_of_position hcd t hL hR
  have headScope {v : V} (hv : v ∈ pre.support) :
      v ∈ (D.route hab t).support ∧ ∃ j ≤ pos T.left, C.getVert j = v := by
    rw [Walk.support_copy] at hv
    obtain ⟨j, hL, hR, hv⟩ := railInterval_positions hpre.le hv
    exact ⟨railScope hab ((bounds h₀ hz).1.trans hL)
      (hR.trans ((bounds h₁ T.left_on).2.1.trans (D.ordered t hright))) hv, j, hR, hv⟩
  have tailScope {v : V} (hv : v ∈ post.support) :
      v ∈ (D.route hab t).support ∧ ∃ j, pos T.right ≤ j ∧ j ≤ pos z' ∧ C.getVert j = v := by
    rw [Walk.support_copy] at hv
    obtain ⟨j, hL, hR, hv⟩ := railInterval_positions hpost.le hv
    exact ⟨railScope hab (((D.ordered t hleft).trans (bounds h₁ T.right_on).1).trans hL)
      (hR.trans (bounds h₂ hz').2.1) hv, j, hL, hR, hv⟩
  have coreScope {v : V} (hv : v ∈ core.support) :
      v ∈ (D.route h₁ t).support ∧ ∃ j, pos T.left < j ∧ j < pos T.right ∧ C.getVert j = v := by
    rw [Walk.support_copy] at hv
    obtain ⟨j, hL, hR, he⟩ := hw v hv
    refine ⟨railScope h₁ ((le_min (bounds h₁ T.near_on).1 (bounds h₁ T.far_on).1).trans hL)
      (hR.trans (max_le (bounds h₁ T.near_on).2.1 (bounds h₁ T.far_on).2.1)) he, j,
      (lt_min T.near_inside.1 T.far_inside.1).trans_le hL,
      hR.trans_lt (max_lt T.near_inside.2 T.far_inside.2), he⟩
  have xMem (v : V) (hv : v ∈ inner.bypass.support) :
      v ∈ T.toX.support ∨ v ∈ core.support ∨ v ∈ T.toY.support := by
    have hv' := inner.support_bypass_subset_support hv
    simpa only [inner, Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse, or_assoc] using hv'
  have outMem (v : V) (hv : v ∈ outer.bypass.support) :
      v ∈ p.support ∨ v ∈ pre.support ∨ v ∈ T.arch.support ∨ v ∈ post.support ∨ v ∈ p'.support := by
    have hv' := outer.support_bypass_subset_support hv
    simpa only [outer, Walk.mem_support_append_iff, or_assoc] using hv'
  have insideInner {v : V} (hv : v ∈ inner.bypass.support) : v ∈ D.cuts.slab a₁ b₁ :=
    (xMem v hv).elim (fun h => T.x_in h) (fun h => h.elim
      (fun h => D.route_in_slab h₁ t (coreScope h).1) (fun h => T.y_in h))
  have avoidCentre {v : V} (hv : v ∈ (D.route hab t).support) : v ∉ R := by
    intro hR
    obtain ⟨k, hk⟩ := mem_iUnion.1 hR
    exact Set.disjoint_left.1 (D.route_disjoint hab hab k.property.symm) hv hk
  have restrict {c d : Fin (n + 1)} (hcd : c ≤ d) (ha : a₀ ≤ c) (hb : d ≤ b₂)
      {v : V} (hv : v ∈ D.cuts.slab c d) (hr : v ∈ R) : v ∈ D.slabRails hcd := by
    obtain ⟨k, hk⟩ := mem_iUnion.1 hr
    refine mem_iUnion.2 ⟨k.val, ?_⟩
    change v ∈ ({v | v ∈ (D.route hcd k.val).support} : Set V)
    rw [← D.route_support_restrict hab hcd ha hb]
    exact ⟨hk, hv⟩
  have innerCentre {v : V} (hv : v ∈ inner.bypass.support) (htv : v ∈ (D.route hab t).support) :
      pos T.left < pos v ∧ pos v < pos T.right := by
    have loc : v ∈ (D.route h₁ t).support := by
      change v ∈ ({v | v ∈ (D.route h₁ t).support} : Set V)
      rw [← D.route_support_restrict hab h₁ hleft hright]
      exact ⟨htv, insideInner hv⟩
    have all : v ∈ D.slabRails h₁ := mem_iUnion.2 ⟨t, loc⟩
    rcases xMem v hv with h | h | h
    · rcases T.x_only v h all with he | he
      · exact he.symm ▸ T.near_inside
      · exact (Set.disjoint_left.1 (D.route_disjoint h₁ h₁ hrt.symm) loc (he ▸ T.x_on)).elim
    · obtain ⟨j, hl, hu, he⟩ := (coreScope h).2
      have hj : j ≤ C.length := (hu.le.trans (bounds h₁ T.right_on).2.1).trans (D.position_le_length t b₁)
      have hvpos : pos v ≤ C.length := (bounds h₁ loc).2.1.trans (D.position_le_length t b₁)
      have eq := (D.rail t).isPath.getVert_injOn hj hvpos (he.trans (bounds h₁ loc).2.2.symm)
      exact ⟨eq ▸ hl, eq ▸ hu⟩
    · rcases T.y_only v h all with he | he
      · exact he.symm ▸ T.far_inside
      · exact (Set.disjoint_left.1 (D.route_disjoint h₁ h₁ hst.symm) loc (he ▸ T.y_on)).elim
  have insideInnerOff {v : V} (hv : v ∈ inner.bypass.support) : v ∉ D.stationaryVertices := by
    intro hstat
    have hrAll : v ∈ D.slabRails h₁ :=
      D.slabRails_contains_portal h₁ le_rfl h₁ (D.stationaryVertices_in_portal a₁ hstat)
    rcases xMem v hv with h | h | h
    · rcases T.x_only v h hrAll with eq | eq
      · exact Set.disjoint_left.1 (D.route_avoids_stationary h₁ ht) (eq ▸ T.near_on) hstat
      · exact Set.disjoint_left.1 (D.route_avoids_stationary h₁ hr) (eq ▸ T.x_on) hstat
    · exact Set.disjoint_left.1 (D.route_avoids_stationary h₁ ht) (coreScope h).1 hstat
    · rcases T.y_only v h hrAll with eq | eq
      · exact Set.disjoint_left.1 (D.route_avoids_stationary h₁ ht) (eq ▸ T.far_on) hstat
      · exact Set.disjoint_left.1 (D.route_avoids_stationary h₁ hs) (eq ▸ T.y_on) hstat
  have avoidsOuter {v : V} (hv : v ∈ outer.bypass.support) (hi : v ∈ inner.bypass.support) : False := by
    have hm : v ∈ D.cuts.slab a₁ b₁ \ D.stationaryVertices := ⟨insideInner hi, insideInnerOff hi⟩
    rcases outMem v hv with h | h | h | h | h
    · exact Set.disjoint_left.1 (RailDecomp.slabs_inter_disjoint_off_stationary hom h₀₁)
        ⟨hpIn v h, hm.2⟩ hm
    · obtain ⟨hrail, j, hj, he⟩ := headScope h
      have hvpos := (bounds hab hrail).2
      have hj' := (hj.trans (bounds h₁ T.left_on).2.1).trans (D.position_le_length t b₁)
      have eq := (D.rail t).isPath.getVert_injOn hj' (hvpos.1.trans (D.position_le_length t b₂))
        (he.trans hvpos.2.symm)
      exact (innerCentre hi hrail).1.not_ge (eq ▸ hj)
    · rcases xMem v hi with hx | hx | hx
      · exact Set.disjoint_left.1 T.arch_x h hx
      · have hc := coreScope hx
        have hb := D.route_support_mono hab h₁ hleft hright t hc.1
        rcases T.arch_only v h (mem_iUnion.2 ⟨t, hc.1⟩) with eq | eq
        · exact (innerCentre hi hb).1.ne (congrArg pos eq).symm
        · exact (innerCentre hi hb).2.ne (congrArg pos eq)
      · exact Set.disjoint_left.1 T.arch_y h hx
    · obtain ⟨hrail, j, hj, hjz, he⟩ := tailScope h
      have hvpos := (bounds hab hrail).2
      have hj' := (hjz.trans (bounds h₂ hz').2.1).trans (D.position_le_length t b₂)
      have eq := (D.rail t).isPath.getVert_injOn hj' (hvpos.1.trans (D.position_le_length t b₂))
        (he.trans hvpos.2.symm)
      exact (innerCentre hi hrail).2.not_ge (eq ▸ hj)
    · exact Set.disjoint_left.1 (RailDecomp.slabs_inter_disjoint_off_stationary hom h₁₂)
        hm ⟨hp'In v h, hm.2⟩
  refine ⟨⟨x, T.x, T.y, y, ⟨outer.bypass, inner.bypass, outer.bypass_isPath, inner.bypass_isPath,
      Set.disjoint_left.2 (fun v => avoidsOuter), ?_, ?_⟩, ?_, ?_, ?_, ?_⟩⟩
  · intro v hv hR
    rcases outMem v hv with h | h | h | h | h
    · by_cases hx' : v = x
      · exact Or.inl hx'
      · by_cases hz' : v = z
        · exact (avoidCentre (hz'.symm ▸ D.route_support_mono hab h₀ le_rfl
            (h₀₁.le.trans (h₁.trans hright)) t hz) hR).elim
        · obtain ⟨k, hk⟩ := mem_iUnion.1
            (restrict h₀ le_rfl (h₀₁.le.trans (h₁.trans hright)) (hpIn v h) hR)
          exact (hpOff v h hx' hz' k hk).elim
    · exact (avoidCentre (headScope h).1 hR).elim
    · have hs := restrict h₁ hleft hright (T.arch_in h) hR
      have hm (v : V) (hv : v ∈ (D.route h₁ t).support) :=
        D.route_support_mono hab h₁ hleft hright t hv
      exact ((T.arch_only v h hs).elim
        (fun he => avoidCentre (he.symm ▸ hm _ T.left_on) hR)
        (fun he => avoidCentre (he.symm ▸ hm _ T.right_on) hR)).elim
    · exact (avoidCentre (tailScope h).1 hR).elim
    · by_cases hy' : v = y
      · exact Or.inr hy'
      · by_cases hz'' : v = z'
        · exact (avoidCentre (hz''.symm ▸ D.route_support_mono hab h₂
            (hleft.trans (h₁.trans h₁₂.le)) le_rfl t hz') hR).elim
        · obtain ⟨k, hk⟩ := mem_iUnion.1
            (restrict h₂ (hleft.trans (h₁.trans h₁₂.le)) le_rfl (hp'In v h) hR)
          exact (hp'Off v h hz'' hy' k hk).elim
  · intro v hv hR
    rcases xMem v hv with h | h | h
    · rcases T.x_only v h (restrict h₁ hleft hright (T.x_in h) hR) with he | he
      · exact (avoidCentre (he.symm ▸ D.route_support_mono hab h₁ hleft hright t T.near_on) hR).elim
      · exact Or.inl he
    · exact (avoidCentre (D.route_support_mono hab h₁ hleft hright t (coreScope h).1) hR).elim
    · rcases T.y_only v h (restrict h₁ hleft hright (T.y_in h) hR) with he | he
      · exact (avoidCentre (he.symm ▸ D.route_support_mono hab h₁ hleft hright t T.far_on) hR).elim
      · exact Or.inr he
  · intro v hv
    rcases outMem v hv with h | h | h | h | h
    · exact D.cuts.slab_mono le_rfl (h₀₁.le.trans (h₁.trans hright)) (hpIn v h)
    · exact D.route_in_slab hab t (headScope h).1
    · exact D.cuts.slab_mono hleft hright (T.arch_in h)
    · exact D.route_in_slab hab t (tailScope h).1
    · exact D.cuts.slab_mono (hleft.trans (h₁.trans h₁₂.le)) le_rfl (hp'In v h)
  · exact fun _ hv => D.cuts.slab_mono hleft hright (insideInner hv)
  · exact RailDecomp.route_order_in_separated_slabs hom hab h₀ h₁ le_rfl h₀₁ hright hr hx T.x_on
  · exact RailDecomp.route_order_in_separated_slabs hom hab h₁ h₂ hleft h₁₂ le_rfl hs T.y_on hy


namespace NamedTunnel

variable {hab : a ≤ b} {r t s : Fin q}

def swap (T : NamedTunnel D hab r t s) : NamedTunnel D hab s t r where
  left := T.left
  right := T.right
  near := T.far
  far := T.near
  x := T.y
  y := T.x
  arch := T.arch
  toX := T.toY
  toY := T.toX
  left_on := T.left_on
  right_on := T.right_on
  near_on := T.far_on
  far_on := T.near_on
  x_on := T.y_on
  y_on := T.x_on
  near_inside := T.far_inside
  far_inside := T.near_inside
  arch_in := T.arch_in
  x_in := T.y_in
  y_in := T.x_in
  arch_only := T.arch_only
  x_only := T.y_only
  y_only := T.x_only
  arch_x := T.arch_y
  arch_y := T.arch_x

theorem first_bridge (T : NamedTunnel D hab r t s) (h : t ≠ r) : D.BridgeAdjacent hab t r := by
  classical
  exact ⟨h, T.near, T.x, T.toX.bypass, T.toX.bypass_isPath, T.near_on, T.x_on,
    fun _ hz => T.x_in (T.toX.support_bypass_subset_support hz),
    fun z hz hn hx k hk =>
      (T.x_only z (T.toX.support_bypass_subset_support hz) (mem_iUnion.2 ⟨k, hk⟩)).elim hn hx⟩

theorem second_bridge (T : NamedTunnel D hab r t s) (h : t ≠ s) : D.BridgeAdjacent hab t s :=
  T.swap.first_bridge h

end NamedTunnel

/-- A recurring tunnel gives the three-handoff minor with the two
outer rails as rims. The centre rail may also relay the hub contacts. -/
theorem recurring_tunnel_hasK7Minor [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (ρ : Fin 2 ↪ Fin q) (moving : ∀ r, ¬ D.Stationary (ρ r))
    {t hub : Fin q} (ht : t ∉ range ρ) (tMoving : ¬ D.Stationary t)
    (hHub : hub ∉ insert t (range ρ)) (j : Fin n)
    (hubAdj : D.BridgeAdjacent j.castSucc_le_succ (ρ 0) hub ∨
      D.BridgeAdjacent j.castSucc_le_succ t hub)
    (bad : Finset (Fin n)) (hbad : 1000 * (q + 2) < bad.card)
    (tunnel : ∀ i ∈ bad, Nonempty (NamedTunnel D i.castSucc_le_succ (ρ 0) t (ρ 1))) :
    HasK7Minor G := by
  classical
  obtain ⟨F, ⟨M⟩⟩ := spacedOccurrences_of_large hbad
  let S := M.schedule
  have hne (r : Fin 2) : t ≠ ρ r := fun he => ht ⟨r, he.symm⟩
  let T (i : Fin 15) (k : Fin 3) := (tunnel (M.pick i k) (M.section_mem i k)).some
  have gates : S.LocalGates (D := D) ρ {t} := fun i => by
    let i₀ := M.pick (gateWindow i) 0
    let i₁ := M.pick (gateWindow i) 1
    let i₂ := M.pick (gateWindow i) 2
    have h₀₁ : i₀.succ < i₁.castSucc := M.section_separated (gateWindow i) (by decide)
    have h₁₂ : i₁.succ < i₂.castSucc := M.section_separated (gateWindow i) (by decide)
    let W := (orderedTwist_of_spaced_tunnel hom i₀.castSucc_le_succ i₁.castSucc_le_succ
      i₂.castSucc_le_succ h₀₁ h₁₂ (moving 0) tMoving (moving 1) (hne 0).symm (hne 1).symm
      (D.bridgeAdjacent_symm _ ((T (gateWindow i) 0).first_bridge (hne 0))) (T (gateWindow i) 1)
      ((T (gateWindow i) 2).second_bridge (hne 1))).some
    exact W.extend le_rfl le_rfl (fun z hz => by
      obtain ⟨r, hr⟩ := mem_iUnion.1 hz.1
      exact mem_iUnion.2 ⟨⟨r.val, r.property⟩, hr⟩)
  let i₀ := M.pick 0 0
  have tx := (T 0 0).first_bridge (hne 0)
  have ty := (T 0 0).second_bridge (hne 1)
  have toT (i : Fin 15) := hom.bridgeAdjacent_in_slab (S.width i) i₀ (D.bridgeAdjacent_symm _ tx)
  have rung (i : Fin 3) : S.HasLink (D := D) {t} (contactWindow (rungZone i)) (ρ 0) (ρ 1) :=
    S.hasLink_via_rail {t} (mem_singleton _)
      (toT _) (hom.bridgeAdjacent_in_slab (S.width _) i₀ ty)
  have spoke (i : Fin 6) : S.HasLink (D := D) {t} (contactWindow (spokeZone i)) (ρ 0) hub := by
    rcases hubAdj with h | h
    · exact S.hasLink_of_bridge {t} (hom.bridgeAdjacent_in_slab (S.width _) j h)
    · exact S.hasLink_via_rail {t} (mem_singleton _) (toT _)
        (hom.bridgeAdjacent_in_slab (S.width _) j h)
  have hcard : (range ρ).ncard = 2 := by rw [ncard_range_of_injective ρ.injective, Nat.card_fin]
  have hsize : (insert t (range ρ)).ncard ≤ 4 := (Set.ncard_insert_le _ _).trans (by omega)
  have hSep : Disjoint (range ρ) {t} := disjoint_singleton_right.mpr ht
  have hActive : insert t (range ρ) ⊆ D.movingRails :=
    insert_subset tMoving (by rintro _ ⟨r, rfl⟩; exact moving r)
  exact S.hasK7Minor_of_external_hub_links hom hG ρ hsize hActive
    (subset_insert _ _) (singleton_subset_iff.mpr (mem_insert _ _)) hSep gates hHub rung spoke

/-- On a homogeneous chain, every named triple of advancing rails obeys
the paper's occurrence bound for tunnels. -/
theorem recurring_tunnel_bound [Finite V] (hom : D.Homogeneous) (hG : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (hq : 7 ≤ q) (σ : Fin 3 ↪ Fin q) (moving : ∀ r, ¬ D.Stationary (σ r))
    (bad : Finset (Fin n))
    (tunnel : ∀ i ∈ bad, Nonempty (NamedTunnel D i.castSucc_le_succ (σ 0) (σ 2) (σ 1))) :
    bad.card ≤ 1000 * (q + 2) := by
  classical
  by_contra! hbad
  obtain ⟨j, _⟩ := Finset.card_pos.mp (by omega : 0 < bad.card)
  have hn : bad.card ≤ n := by simpa using Finset.card_le_univ bad
  obtain ⟨r, hub, hHub, hAdj⟩ :=
    hom.outside_neighbour hG hq (by omega) (k := 3) (by decide) (by decide) σ moving j
  let ρ : Fin 2 ↪ Fin q :=
    ⟨fun r => σ (r.castAdd 1), σ.injective.comp (Fin.castAdd_injective 2 1)⟩
  let τ := Fin.revPerm (n := 2)
  let ρ' := τ.toEmbedding.trans ρ
  have hρ : range ρ ⊆ range σ := by
    rintro _ ⟨s, rfl⟩
    exact ⟨s.castAdd 1, rfl⟩
  have hRange : range ρ' = range ρ := by
    ext x
    constructor
    · rintro ⟨s, hs⟩
      exact ⟨τ s, hs⟩
    · rintro ⟨s, hs⟩
      exact ⟨τ.symm s, (congrArg ρ (τ.apply_symm_apply s)).trans hs⟩
  have ht : σ 2 ∉ range ρ := by
    rintro ⟨s, hs⟩
    have he := congrArg (Fin.val : Fin 3 → ℕ) (σ.injective hs)
    have := s.isLt
    simp only [Fin.val_castAdd] at he
    omega
  have hHub' : hub ∉ insert (σ 2) (range ρ) := fun h =>
    hHub (insert_subset (mem_range_self _) hρ h)
  fin_cases r
  · exact hfree (recurring_tunnel_hasK7Minor hom hG ρ (fun r => moving (r.castAdd 1))
      ht (moving 2) hHub' j (Or.inl hAdj) bad hbad tunnel)
  · exact hfree (recurring_tunnel_hasK7Minor hom hG ρ' (fun r => moving ((τ r).castAdd 1))
      (fun h => ht (hRange ▸ h)) (moving 2) (fun h => hHub' (hRange ▸ h))
      j (Or.inl hAdj) bad hbad (fun i hi => ⟨(tunnel i hi).some.swap⟩))
  · exact hfree (recurring_tunnel_hasK7Minor hom hG ρ (fun r => moving (r.castAdd 1))
      ht (moving 2) hHub' j (Or.inr hAdj) bad hbad tunnel)

end Paper2.Handoff
