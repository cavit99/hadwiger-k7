module

public import Paper2.BridgeEscape
public import Paper2.HandoffStationary
public import Paper2.SectionCounts

/-! The endpoint-allowing separator in Theorem 5.7. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {t : ℕ}

/-- Two portals of a section, joined by disjoint advancing rails. The
section includes the interiors of the bridges assigned to the component. -/
structure SectionRailBoundary (G : SimpleGraph V) (t : ℕ) where
  vertices : Set V
  left : Fin t → V
  right : Fin t → V
  walk : ∀ i, G.Walk (left i) (right i)
  path : ∀ i, (walk i).IsPath
  advances : ∀ i, left i ≠ right i
  disjoint : Pairwise fun i j => Disjoint (walkVertices (walk i)) (walkVertices (walk j))
  within : ∀ i, walkVertices (walk i) ⊆ vertices

namespace SectionRailBoundary

variable (R : SectionRailBoundary G t)

def rail (i : Fin t) : Set V := walkVertices (R.walk i)

def rails : Set V := ⋃ i, R.rail i

def leftPortal : Set V := range R.left

def rightPortal : Set V := range R.right

def portals : Set V := R.leftPortal ∪ R.rightPortal

theorem left_mem_rail (i : Fin t) : R.left i ∈ R.rail i := (R.walk i).start_mem_support

theorem right_mem_rail (i : Fin t) : R.right i ∈ R.rail i := (R.walk i).end_mem_support

theorem rail_subset_rails (i : Fin t) : R.rail i ⊆ R.rails := subset_iUnion R.rail i

theorem portals_subset_rails : R.portals ⊆ R.rails := by
  rintro x (⟨i, rfl⟩ | ⟨i, rfl⟩)
  · exact R.rail_subset_rails i (R.left_mem_rail i)
  · exact R.rail_subset_rails i (R.right_mem_rail i)

theorem rails_subset_vertices : R.rails ⊆ R.vertices :=
  iUnion_subset R.within

theorem portals_subset_vertices : R.portals ⊆ R.vertices :=
  R.portals_subset_rails.trans R.rails_subset_vertices

theorem leftPortal_subset_vertices : R.leftPortal ⊆ R.vertices :=
  subset_union_left.trans R.portals_subset_vertices

theorem rightPortal_subset_vertices : R.rightPortal ⊆ R.vertices :=
  subset_union_right.trans R.portals_subset_vertices

theorem left_mem_portal (i : Fin t) : R.left i ∈ R.portals := Or.inl ⟨i, rfl⟩

theorem right_mem_portal (i : Fin t) : R.right i ∈ R.portals := Or.inr ⟨i, rfl⟩

private theorem endpoint_same_rail {i j : Fin t}
    {x : V} (hi : x ∈ R.rail i) (hj : x ∈ R.rail j) : i = j := by
  by_contra hn
  exact (Set.disjoint_left.mp (R.disjoint hn)) hi hj

theorem left_injective : Function.Injective R.left := by
  intro i j h
  exact R.endpoint_same_rail (R.left_mem_rail i) (h.symm ▸ R.left_mem_rail j)

theorem right_injective : Function.Injective R.right := by
  intro i j h
  exact R.endpoint_same_rail (R.right_mem_rail i) (h.symm ▸ R.right_mem_rail j)

theorem disjoint_portals : Disjoint R.leftPortal R.rightPortal := by
  apply Set.disjoint_left.2
  rintro _ ⟨i, rfl⟩ ⟨j, hj⟩
  have he := R.endpoint_same_rail (R.left_mem_rail i) (hj ▸ R.right_mem_rail j)
  exact R.advances i (he ▸ hj.symm)

theorem ncard_portals [Finite V] : R.portals.ncard = 2 * t := by
  rw [portals, Set.ncard_union_eq R.disjoint_portals]
  have hl : R.leftPortal.ncard = t := by
    rw [leftPortal, Set.ncard_range_of_injective R.left_injective, Nat.card_fin]
  have hr : R.rightPortal.ncard = t := by
    rw [rightPortal, Set.ncard_range_of_injective R.right_injective, Nat.card_fin]
  omega

theorem rail_leftPortal {i : Fin t} {x : V}
    (hx : x ∈ R.rail i) (hl : x ∈ R.leftPortal) : x = R.left i := by
  obtain ⟨j, rfl⟩ := hl
  rw [R.endpoint_same_rail (R.left_mem_rail j) hx]

theorem rail_rightPortal {i : Fin t} {x : V}
    (hx : x ∈ R.rail i) (hr : x ∈ R.rightPortal) : x = R.right i := by
  obtain ⟨j, rfl⟩ := hr
  rw [R.endpoint_same_rail (R.right_mem_rail j) hx]

end SectionRailBoundary

/-- The open neighbourhood of a vertex set, excluding vertices in the set. -/
def sectionNeighbours (G : SimpleGraph V) (K : Set V) : Set V :=
  {x | x ∉ K ∧ ∃ y ∈ K, G.Adj y x}

/-- Actual neighbourhood closure for an interior section component. A
bridge component is formed in the graph induced off all its rails. -/
structure SectionBridgeBoundary (R : SectionRailBoundary G t) where
  stationary : Set V
  outside : Disjoint R.vertices stationary
  closed : ∀ ⦃x y⦄, x ∈ R.vertices → x ∉ R.portals → G.Adj x y →
    y ∈ R.vertices ∪ stationary
  two_rails : ∀ B : (G.induce (R.vertices \ R.rails)).ConnectedComponent,
    ∃ i j : Fin t, i ≠ j ∧
      ∀ ⦃y : ↥(R.vertices \ R.rails)⦄ ⦃x : V⦄, y ∈ B.supp → x ∈ R.rails →
        G.Adj y.val x → x ∈ R.rail i ∪ R.rail j

/-- Component isolated in the section after deleting `Z`. The portal
avoidance applies to the component itself, allowing `Z` to hit the portals. -/
structure SectionPocket (R : SectionRailBoundary G t) (Z : Set V) where
  vertices : Set V
  within : vertices ⊆ R.vertices
  connected : (G.induce vertices).Connected
  avoids_cut : Disjoint vertices Z
  avoids_portals : Disjoint vertices R.portals
  closed : ∀ ⦃x y⦄, x ∈ vertices → y ∈ R.vertices → G.Adj x y →
    y ∈ vertices ∪ Z

namespace SectionPocket

variable {R : SectionRailBoundary G t} {Z : Set V}
variable (K : SectionPocket R Z)

theorem nonempty : K.vertices.Nonempty := by
  obtain ⟨x⟩ := K.connected.nonempty
  exact ⟨x.val, x.property⟩

theorem neighbours_subset (B : SectionBridgeBoundary R) :
    sectionNeighbours G K.vertices ⊆ Z ∪ B.stationary := by
  rintro y ⟨hyn, x, hx, ha⟩
  rcases B.closed (K.within hx) (Set.disjoint_left.mp K.avoids_portals hx) ha with hy | hy
  · exact Or.inl ((K.closed hx hy ha).resolve_left hyn)
  · exact Or.inr hy

theorem saturated [Finite V] (hG : IsSevenConnected G) (ht : 2 ≤ t)
    (B : SectionBridgeBoundary R) (hZ : Z ⊆ R.vertices) (hsize : Z.ncard ≤ 3)
    (hstationary : B.stationary.ncard ≤ 4) :
    sectionNeighbours G K.vertices = Z ∪ B.stationary ∧
      Z.ncard = 3 ∧ B.stationary.ncard = 4 := by
  let N := sectionNeighbours G K.vertices
  let other := (K.vertices ∪ N)ᶜ
  have hn := K.neighbours_subset B
  have hfar : other.Nonempty := by
    have hnot : ¬ R.portals ⊆ Z := by
      intro h
      have hc := Set.ncard_le_ncard h
      rw [R.ncard_portals] at hc
      omega
    obtain ⟨v, hv, hz⟩ := Set.not_subset.mp hnot
    refine ⟨v, ?_⟩
    rintro (hk | hN)
    · exact Set.disjoint_left.mp K.avoids_portals hk hv
    · rcases hn hN with hc | hs
      · exact hz hc
      · exact Set.disjoint_left.mp B.outside (R.portals_subset_vertices hv) hs
  have sep : (K.vertices ∪ other)ᶜ ⊆ N := by
    intro v hv
    by_contra hvN
    exact hv (Or.inr (by rintro (hk | hn); exact hv (Or.inl hk); exact hvN hn))
  have lower := hG.2 K.vertices other K.nonempty hfar
    (Set.disjoint_left.mpr (fun _ hk ho => ho (Or.inl hk))) (by
      intro x hx y hy hxy
      exact hy (Or.inr ⟨fun hk => hy (Or.inl hk), x, hx, hxy⟩))
  exact saturated_section_cut (lower.trans (Set.ncard_le_ncard sep)) hn
    (B.outside.mono_left hZ) hsize hstationary

end SectionPocket


private theorem take_vertex_position {u v : V} (p : G.Walk u v) {a : ℕ} {x : V}
    (hx : x ∈ walkVertices (p.take a)) :
    ∃ k, k ≤ a ∧ k ≤ p.length ∧ p.getVert k = x := by
  obtain ⟨k, he, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.take_length] at hk
  rw [Walk.take_getVert, min_eq_right (Nat.le_trans hk (Nat.min_le_left ..))] at he
  exact ⟨k, hk.trans (Nat.min_le_left ..), hk.trans (Nat.min_le_right ..), he⟩

private theorem drop_vertex_position {u v : V} (p : G.Walk u v) {a : ℕ}
    (ha : a ≤ p.length) {x : V} (hx : x ∈ walkVertices (p.drop a).reverse) :
    ∃ k, a ≤ k ∧ k ≤ p.length ∧ p.getVert k = x := by
  change x ∈ (p.drop a).reverse.support at hx
  rw [Walk.support_reverse, List.mem_reverse] at hx
  obtain ⟨k, he, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.drop_length] at hk
  rw [Walk.drop_getVert] at he
  exact ⟨a + k, by omega, by omega, he⟩

namespace SectionPocket

variable {R : SectionRailBoundary G t} {Z : Set V}
variable (K : SectionPocket R Z)

/-- Stop on each side just before the first entry into the pocket.
Both stops exist even if the corresponding portal endpoint is in the cut. -/
theorem rail_neighbour_arms (i : Fin t) (hi : (K.vertices ∩ R.rail i).Nonempty) :
    ∃ a b : ℕ, a < b ∧ b ≤ (R.walk i).length ∧
      (R.walk i).getVert a ∈ sectionNeighbours G K.vertices ∧
      (R.walk i).getVert b ∈ sectionNeighbours G K.vertices ∧
      Disjoint (walkVertices ((R.walk i).take a)) K.vertices ∧
      Disjoint (walkVertices ((R.walk i).drop b).reverse) K.vertices := by
  classical
  let p := R.walk i
  obtain ⟨x, hKx, hrail⟩ := hi
  obtain ⟨n, hn, hlen⟩ := Walk.mem_support_iff_exists_getVert.mp hrail
  have hhit : ∃ k, p.getVert k ∈ K.vertices := ⟨n, hn.symm ▸ hKx⟩
  let first := Nat.find hhit
  let last := Nat.findGreatest (fun k => p.getVert k ∈ K.vertices) p.length
  have hfirst : p.getVert first ∈ K.vertices := Nat.find_spec hhit
  have hlast : p.getVert last ∈ K.vertices := Nat.findGreatest_spec (P := fun k => p.getVert k ∈ K.vertices) hlen (hn.symm ▸ hKx)
  have hfpos : 0 < first := by
    by_contra! h
    have he : first = 0 := by omega
    have hk : R.left i ∈ K.vertices := by simpa [he, p] using hfirst
    exact Set.disjoint_left.mp K.avoids_portals hk (R.left_mem_portal i)
  have hlastle : last ≤ p.length := Nat.findGreatest_le _
  have hlastlt : last < p.length := by
    by_contra! h
    have he : last = p.length := by omega
    have hk : R.right i ∈ K.vertices := by simpa [he, p] using hlast
    exact Set.disjoint_left.mp K.avoids_portals hk (R.right_mem_portal i)
  have hfll : first ≤ last := Nat.find_min' hhit hlast
  change ∃ a b : ℕ, a < b ∧ b ≤ p.length ∧ _ at ⊢
  have hleftAvoid (k : ℕ) (hk : k ≤ first - 1) : p.getVert k ∉ K.vertices :=
    Nat.find_min hhit (show k < first by omega)
  have hrightAvoid (k : ℕ) (hk : last + 1 ≤ k) (hlen : k ≤ p.length) :
      p.getVert k ∉ K.vertices := Nat.findGreatest_is_greatest (show last < k by omega) hlen
  have hedgel := p.adj_getVert_succ (i := first - 1) (by omega)
  rw [show first - 1 + 1 = first by omega] at hedgel
  refine ⟨first - 1, last + 1, by omega, by omega,
    ⟨hleftAvoid _ le_rfl, p.getVert first, hfirst, hedgel.symm⟩,
    ⟨hrightAvoid _ le_rfl (by omega), p.getVert last, hlast,
      p.adj_getVert_succ hlastlt⟩, ?_, ?_⟩
  · apply Set.disjoint_left.mpr
    intro y hy hyK
    obtain ⟨k, hk, _, rfl⟩ := take_vertex_position p hy
    exact hleftAvoid k hk hyK
  · apply Set.disjoint_left.mpr
    intro y hy hyK
    obtain ⟨k, hk, hlen, rfl⟩ := drop_vertex_position p (by omega) hy
    exact hrightAvoid k hk hlen hyK

private theorem neighbour_of_pocket_rail_mem_cut {i : Fin t} {x : V}
    (hx : x ∈ R.rail i) (hn : x ∈ sectionNeighbours G K.vertices) : x ∈ Z := by
  obtain ⟨hnK, y, hyK, ha⟩ := hn
  exact (K.closed hyK (R.within i hx) ha).resolve_left hnK

private theorem rail_cut_card [Finite V] {i : Fin t}
    (hi : (K.vertices ∩ R.rail i).Nonempty) : 2 ≤ (Z ∩ R.rail i).ncard := by
  obtain ⟨a, b, hab, hb, haN, hbN, _, _⟩ := K.rail_neighbour_arms i hi
  let p := R.walk i
  have hne : p.getVert a ≠ p.getVert b :=
    fun he => hab.ne ((R.path i).getVert_injOn (hab.le.trans hb) hb he)
  have hsubset : ({p.getVert a, p.getVert b} : Set V) ⊆ Z ∩ R.rail i := by
    have put {k} (hk : p.getVert k ∈ sectionNeighbours G K.vertices) :
        p.getVert k ∈ Z ∩ R.rail i :=
      ⟨K.neighbour_of_pocket_rail_mem_cut (p.getVert_mem_support k) hk, p.getVert_mem_support k⟩
    intro x hx
    rcases hx with hx | hx
    · exact (Set.mem_singleton_iff.mp hx) ▸ put haN
    · exact (Set.mem_singleton_iff.mp hx) ▸ put hbN
  simpa [Set.ncard_pair hne] using (Set.ncard_le_ncard hsubset)

theorem at_most_one_rail [Finite V] (hZ : Z.ncard ≤ 3) {i j : Fin t}
    (hi : (K.vertices ∩ R.rail i).Nonempty) (hj : (K.vertices ∩ R.rail j).Nonempty) :
    i = j := by
  by_contra hn
  have hu : (Z ∩ R.rail i) ∪ (Z ∩ R.rail j) ⊆ Z :=
    Set.union_subset Set.inter_subset_left Set.inter_subset_left
  have hsize := Set.ncard_le_ncard hu
  have hd : Disjoint (Z ∩ R.rail i) (Z ∩ R.rail j) :=
    (R.disjoint hn).mono Set.inter_subset_right Set.inter_subset_right
  rw [Set.ncard_union_eq hd] at hsize
  have hci := K.rail_cut_card hi
  have hcj := K.rail_cut_card hj
  omega

end SectionPocket

/-- The two escape walks from the same rail's portal vertices. The
second rail is untouched and has no vertex in the pocket. -/
structure SectionPocketEscapes (R : SectionRailBoundary G t) {Z : Set V}
    (K : SectionPocket R Z) (i j : Fin t) where
  different : i ≠ j
  leftEnd : V
  rightEnd : V
  leftWalk : G.Walk (R.left i) leftEnd
  rightWalk : G.Walk (R.right i) rightEnd
  left_contact : leftEnd ∈ sectionNeighbours G K.vertices
  right_contact : rightEnd ∈ sectionNeighbours G K.vertices
  left_inside : walkVertices leftWalk ⊆ R.vertices
  right_inside : walkVertices rightWalk ⊆ R.vertices
  separated : Disjoint (walkVertices leftWalk) (walkVertices rightWalk)
  left_avoids_pocket : Disjoint (walkVertices leftWalk) K.vertices
  right_avoids_pocket : Disjoint (walkVertices rightWalk) K.vertices
  reserve_avoids_pocket : Disjoint (R.rail j) K.vertices
  left_avoids_reserve : Disjoint (walkVertices leftWalk) (R.rail j)
  right_avoids_reserve : Disjoint (walkVertices rightWalk) (R.rail j)
  left_avoids_opposite_portal : Disjoint (walkVertices leftWalk) R.rightPortal
  right_avoids_opposite_portal : Disjoint (walkVertices rightWalk) R.leftPortal

namespace SectionPocket

variable {R : SectionRailBoundary G t} {Z : Set V}
variable (K : SectionPocket R Z)

private theorem take_avoids_right_portal (i : Fin t) {a : ℕ} (ha : a < (R.walk i).length) :
    Disjoint (walkVertices ((R.walk i).take a)) R.rightPortal := by
  apply Set.disjoint_left.mpr
  intro x hx hR
  obtain ⟨k, hk, hklen, rfl⟩ := take_vertex_position (R.walk i) hx
  have he := R.rail_rightPortal ((R.walk i).getVert_mem_support k) hR
  exact Nat.ne_of_lt (hk.trans_lt ha) (((R.path i).getVert_eq_end_iff hklen).mp he)

private theorem drop_avoids_left_portal (i : Fin t) {b : ℕ}
    (hb : 0 < b) (hlen : b ≤ (R.walk i).length) :
    Disjoint (walkVertices ((R.walk i).drop b).reverse) R.leftPortal := by
  apply Set.disjoint_left.mpr
  intro x hx hL
  obtain ⟨k, hk, hklen, rfl⟩ := drop_vertex_position (R.walk i) hlen hx
  have he := R.rail_leftPortal ((R.walk i).getVert_mem_support k) hL
  exact Nat.ne_of_gt (hb.trans_le hk) (((R.path i).getVert_eq_start_iff hklen).mp he)

/-- The rail case of the endpoint-allowing section separator. -/
theorem escapes_of_meets_rail [Finite V] (hcut : Z.ncard ≤ 3) {i j : Fin t}
    (hi : (K.vertices ∩ R.rail i).Nonempty) (hij : i ≠ j) :
    Nonempty (SectionPocketEscapes R K i j) := by
  obtain ⟨a, b, hab, hbl, haN, hbN, haK, hbK⟩ := K.rail_neighbour_arms i hi
  let p := R.walk i
  have haR : walkVertices (p.take a) ⊆ R.rail i := by
    intro x hx
    obtain ⟨k, _, _, rfl⟩ := take_vertex_position p hx
    exact p.getVert_mem_support k
  have hbR : walkVertices (p.drop b).reverse ⊆ R.rail i := by
    intro x hx
    obtain ⟨k, _, _, rfl⟩ := drop_vertex_position p hbl hx
    exact p.getVert_mem_support k
  exact ⟨{
    different := hij
    leftEnd := p.getVert a
    rightEnd := p.getVert b
    leftWalk := p.take a
    rightWalk := (p.drop b).reverse
    left_contact := haN
    right_contact := hbN
    left_inside := haR.trans (R.within i)
    right_inside := hbR.trans (R.within i)
    separated := opposite_rail_arms_disjoint (R.path i) hab hbl
    left_avoids_pocket := haK
    right_avoids_pocket := hbK
    reserve_avoids_pocket := Set.disjoint_left.mpr (fun _ hj hk =>
      hij (K.at_most_one_rail hcut hi ⟨_, hk, hj⟩))
    left_avoids_reserve := (R.disjoint hij).mono_left haR
    right_avoids_reserve := (R.disjoint hij).mono_left hbR
    left_avoids_opposite_portal := take_avoids_right_portal (R := R) i (hab.trans_le hbl)
    right_avoids_opposite_portal := drop_avoids_left_portal (R := R) i (by omega) hbl }⟩

end SectionPocket


private theorem first_contact_paths [Finite V] (hG : IsSevenConnected G)
    {U K X S : Set V} (hK : K.Nonempty) (hinside : K ⊆ U \ X) (hbound : S.ncard ≤ 4)
    (houtside : 3 ≤ ((U \ X) ∪ S)ᶜ.ncard)
    (hclosed : ∀ ⦃u v⦄, u ∈ U \ X → G.Adj u v → v ∈ U ∪ S) :
    ∃ P : Fin 3 → PathFromTo G (sectionNeighbours G K) X,
      (Pairwise fun i j => Disjoint (walkVertices (P i).walk) (walkVertices (P j).walk)) ∧
      ∀ i, walkVertices (P i).walk ⊆ U \ K ∧
        ∀ ⦃x⦄, x ∈ walkVertices (P i).walk → x ∈ X → x = (P i).last := by
  classical
  obtain ⟨paths, hd⟩ := three_escape_paths hG hK hinside hbound houtside hclosed
  let H := G.induce (U \ K)
  let f : H →g G := ⟨Subtype.val, fun h => h⟩
  have hit (i : Fin 3) : ∃ k, ((paths i).walk.getVert k).val ∈ X := by
    refine ⟨(paths i).walk.length, ?_⟩
    rw [(paths i).walk.getVert_length]
    exact (paths i).last_mem
  let pos (i : Fin 3) := Nat.find (hit i)
  let Q (i : Fin 3) := (paths i).walk.take (pos i)
  have hpos (i : Fin 3) : pos i ≤ (paths i).walk.length := by
    apply Nat.find_min' (hit i)
    rw [(paths i).walk.getVert_length]
    exact (paths i).last_mem
  let P (i : Fin 3) : PathFromTo G (sectionNeighbours G K) X := {
    first := (paths i).first.val
    last := ((paths i).walk.getVert (pos i)).val
    walk := (Q i).map f
    isPath := ((paths i).isPath.take _).map Subtype.val_injective
    first_mem := ⟨(paths i).first.property.2, (paths i).first_mem⟩
    last_mem := Nat.find_spec (hit i) }
  have translate {i : Fin 3} {x : V} (hx : x ∈ walkVertices (P i).walk) :
      ∃ y ∈ walkVertices (Q i), y.val = x := by
    change x ∈ ((Q i).map f).support at hx
    rw [Walk.support_map] at hx
    exact List.mem_map.mp hx
  have incl {i : Fin 3} {x : ↥(U \ K)} (hx : x ∈ walkVertices (Q i)) :
      x ∈ walkVertices (paths i).walk := by
    obtain ⟨k, _, _, rfl⟩ := take_vertex_position (paths i).walk hx
    exact (paths i).walk.getVert_mem_support k
  refine ⟨P, ?_, ?_⟩
  · intro i j hij
    apply Set.disjoint_left.mpr
    intro x hxi hxj
    obtain ⟨yi, hi, rfl⟩ := translate hxi
    obtain ⟨yj, hj, he⟩ := translate hxj
    have hsub : yj = yi := Subtype.ext he
    exact Set.disjoint_left.mp (hd hij) (incl hi) (hsub ▸ incl hj)
  · intro i
    refine ⟨fun _ hx => ?_, fun x hx hX => ?_⟩
    · obtain ⟨y, _, rfl⟩ := translate hx
      exact y.property
    · obtain ⟨y, hy, rfl⟩ := translate hx
      obtain ⟨k, hk, _, rfl⟩ := take_vertex_position (paths i).walk hy
      have hmin := Nat.find_min' (hit i) hX
      have he : k = pos i := le_antisymm hk hmin
      simp [P, he]

namespace SectionPocket

variable {R : SectionRailBoundary G t} {Z : Set V}
variable (K : SectionPocket R Z)

/-- A connected pocket off all rail vertices belongs to one component of
the section induced off the rails. -/
theorem contained_in_bridge (h : Disjoint K.vertices R.rails) :
    ∃ B : (G.induce (R.vertices \ R.rails)).ConnectedComponent,
      K.vertices ⊆ Subtype.val '' B.supp := by
  obtain ⟨x, hx⟩ := K.nonempty
  let D := R.vertices \ R.rails
  have hsub : K.vertices ⊆ D :=
    fun _ hz => ⟨K.within hz, Set.disjoint_left.mp h hz⟩
  let x' : D := ⟨x, hsub hx⟩
  refine ⟨(G.induce D).connectedComponentMk x', ?_⟩
  intro y hy
  let y' : D := ⟨y, hsub hy⟩
  refine ⟨y', ?_, rfl⟩
  exact ConnectedComponent.sound
    ((K.connected.preconnected ⟨y, hy⟩ ⟨x, hx⟩).map (G.induceHomOfLE hsub).toHom)

private theorem append_support {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkVertices (p.append q) = walkVertices p ∪ walkVertices q := by
  ext x
  exact Walk.mem_support_append_iff p q


private theorem build_bridge_escapes {i j : Fin t} {X : Set V} (hij : i ≠ j)
    (hK : Disjoint K.vertices R.rails)
    (L M : PathFromTo G (sectionNeighbours G K.vertices) X)
    (hL : L.last ∈ R.rail i) (hM : M.last ∈ R.rail i)
    (hdisj : Disjoint (walkVertices L.walk) (walkVertices M.walk))
    (hLsub : walkVertices L.walk ⊆ R.vertices \ K.vertices)
    (hMsub : walkVertices M.walk ⊆ R.vertices \ K.vertices)
    (hLone : ∀ ⦃x⦄, x ∈ walkVertices L.walk → x ∈ R.rails → x = L.last)
    (hMone : ∀ ⦃x⦄, x ∈ walkVertices M.walk → x ∈ R.rails → x = M.last)
    {a b : ℕ} (ha : (R.walk i).getVert a = L.last) (hb : (R.walk i).getVert b = M.last)
    (hab : a < b) (hbl : b ≤ (R.walk i).length) :
    Nonempty (SectionPocketEscapes R K i j) := by
  let p := R.walk i
  let armL := p.take a
  let armR := (p.drop b).reverse
  let routeL := armL.append (L.walk.reverse.copy ha.symm rfl)
  let routeR := armR.append (M.walk.reverse.copy hb.symm rfl)
  have leftSupport : walkVertices routeL = walkVertices armL ∪ walkVertices L.walk := by
    rw [append_support]
    congr 1
    ext x
    simp [walkVertices, Walk.support_copy]
  have rightSupport : walkVertices routeR = walkVertices armR ∪ walkVertices M.walk := by
    rw [append_support]
    congr 1
    ext x
    simp [walkVertices, Walk.support_copy]
  have hLrail : walkVertices armL ⊆ R.rail i := by
    intro x hx
    obtain ⟨k, _, _, rfl⟩ := take_vertex_position p hx
    exact p.getVert_mem_support k
  have hMrail : walkVertices armR ⊆ R.rail i := by
    intro x hx
    obtain ⟨k, _, _, rfl⟩ := drop_vertex_position p hbl hx
    exact p.getVert_mem_support k
  have harms := opposite_rail_arms_disjoint (R.path i) hab hbl
  have hLop : Disjoint (walkVertices armL) R.rightPortal :=
    take_avoids_right_portal (R := R) i (hab.trans_le hbl)
  have hMop : Disjoint (walkVertices armR) R.leftPortal :=
    drop_avoids_left_portal (R := R) i (by omega) hbl
  have hLl : L.last ∈ walkVertices armL := ha ▸ armL.end_mem_support
  have hMr : M.last ∈ walkVertices armR := hb ▸ armR.end_mem_support
  have hcrossR : Disjoint (walkVertices armL) (walkVertices M.walk) := by
    apply Set.disjoint_left.mpr
    intro x hxl hxm
    exact Set.disjoint_left.mp harms hxl (hMone hxm (R.rail_subset_rails i (hLrail hxl)) ▸ hMr)
  have hcrossL : Disjoint (walkVertices L.walk) (walkVertices armR) := by
    apply Set.disjoint_left.mpr
    intro x hxl hxm
    exact Set.disjoint_left.mp harms
      (hLone hxl (R.rail_subset_rails i (hMrail hxm)) ▸ hLl) hxm
  have avoidsRail (Q : PathFromTo G (sectionNeighbours G K.vertices) X)
      (hQ : Q.last ∈ R.rail i)
      (hone : ∀ ⦃x⦄, x ∈ walkVertices Q.walk → x ∈ R.rails → x = Q.last) :
      Disjoint (walkVertices Q.walk) (R.rail j) := by
    apply Set.disjoint_left.mpr
    intro x hx hj
    exact Set.disjoint_left.mp (R.disjoint hij) hQ (hone hx (R.rail_subset_rails j hj) ▸ hj)
  have avoidsOpposite
      (Q : PathFromTo G (sectionNeighbours G K.vertices) X)
      {P : Set V} (hP : P ⊆ R.rails) (hlast : Q.last ∉ P)
      (hone : ∀ ⦃x⦄, x ∈ walkVertices Q.walk → x ∈ R.rails → x = Q.last) :
      Disjoint (walkVertices Q.walk) P := by
    apply Set.disjoint_left.mpr
    intro x hx hp
    exact hlast (hone hx (hP hp) ▸ hp)
  refine ⟨{
    different := hij
    leftEnd := L.first
    rightEnd := M.first
    leftWalk := routeL
    rightWalk := routeR
    left_contact := L.first_mem
    right_contact := M.first_mem
    left_inside := by
      rw [leftSupport]
      exact Set.union_subset (hLrail.trans (R.within i)) (hLsub.trans Set.sdiff_subset)
    right_inside := by
      rw [rightSupport]
      exact Set.union_subset (hMrail.trans (R.within i)) (hMsub.trans Set.sdiff_subset)
    separated := by
      rw [leftSupport, rightSupport]
      exact (harms.union_right hcrossR).union_left (hcrossL.union_right hdisj)
    left_avoids_pocket := by
      rw [leftSupport]
      exact (hK.symm.mono_left (hLrail.trans (R.rail_subset_rails i))).union_left
        (Set.disjoint_left.mpr (fun _ hx => (hLsub hx).2))
    right_avoids_pocket := by
      rw [rightSupport]
      exact (hK.symm.mono_left (hMrail.trans (R.rail_subset_rails i))).union_left
        (Set.disjoint_left.mpr (fun _ hx => (hMsub hx).2))
    reserve_avoids_pocket := hK.symm.mono_left (R.rail_subset_rails j)
    left_avoids_reserve := by
      rw [leftSupport]
      exact ((R.disjoint hij).mono_left hLrail).union_left (avoidsRail L hL hLone)
    right_avoids_reserve := by
      rw [rightSupport]
      exact ((R.disjoint hij).mono_left hMrail).union_left (avoidsRail M hM hMone)
    left_avoids_opposite_portal := by
      rw [leftSupport]
      exact hLop.union_left
        (avoidsOpposite L (Set.subset_union_right.trans R.portals_subset_rails)
          (Set.disjoint_left.mp hLop hLl) hLone)
    right_avoids_opposite_portal := by
      rw [rightSupport]
      exact hMop.union_left
        (avoidsOpposite M (Set.subset_union_left.trans R.portals_subset_rails)
          (Set.disjoint_left.mp hMop hMr) hMone) }⟩

end SectionPocket


namespace SectionPocket

variable {R : SectionRailBoundary G t} {Z : Set V}
variable (K : SectionPocket R Z)

/-- The off-rail case of the endpoint-allowing section separator.
Menger's paths stop at first rail contact, allowing singleton escapes. -/
theorem escapes_of_inside_bridge [Finite V] (hG : IsSevenConnected G) (ht : 2 ≤ t)
    (B : SectionBridgeBoundary R) (hS : B.stationary.ncard ≤ 4)
    (hK : Disjoint K.vertices R.rails) : ∃ i j, Nonempty (SectionPocketEscapes R K i j) := by
  classical
  obtain ⟨off, hKoff⟩ := K.contained_in_bridge hK
  obtain ⟨i, j, hij, hattach⟩ := B.two_rails off
  let interior : Set V := Subtype.val '' off.supp
  let X := R.rail i ∪ R.rail j
  let U := interior ∪ X
  have hXrail : X ⊆ R.rails :=
    union_subset (R.rail_subset_rails i) (R.rail_subset_rails j)
  have insideOff : interior ⊆ R.vertices \ R.rails := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property
  have hKinside : K.vertices ⊆ U \ X :=
    fun _ hx => ⟨Or.inl (hKoff hx), fun h => Set.disjoint_left.mp hK hx (hXrail h)⟩
  have diffOff : U \ X ⊆ interior := fun _ hx => hx.1.resolve_right hx.2
  have hclosed {u v : V} (hu : u ∈ U \ X) (ha : G.Adj u v) : v ∈ U ∪ B.stationary := by
    have huint := diffOff hu
    have huoff := insideOff huint
    rcases B.closed huoff.1 (fun hp => huoff.2 (R.portals_subset_rails hp)) ha with hv | hv
    · obtain ⟨u', hu', rfl⟩ := huint
      by_cases hvr : v ∈ R.rails
      · exact Or.inl (Or.inr (hattach hu' hvr ha))
      · let v' : ↥(R.vertices \ R.rails) := ⟨v, hv, hvr⟩
        exact Or.inl (Or.inl ⟨v', off.mem_supp_of_adj_mem_supp hu' ha, rfl⟩)
    · exact Or.inr hv
  have hfar : 3 ≤ ((U \ X) ∪ B.stationary)ᶜ.ncard := by
    have h : R.portals ⊆ ((U \ X) ∪ B.stationary)ᶜ := by
      intro v hv
      rintro (hU | hstat)
      · exact (insideOff (diffOff hU)).2 (R.portals_subset_rails hv)
      · exact Set.disjoint_left.mp B.outside (R.portals_subset_vertices hv) hstat
    have hm := Set.ncard_le_ncard h
    rw [R.ncard_portals] at hm
    omega
  obtain ⟨P, hP, hPQ⟩ := first_contact_paths hG K.nonempty hKinside hS hfar (fun _ _ => hclosed)
  have hU : U ⊆ R.vertices :=
    union_subset (insideOff.trans Set.sdiff_subset) (hXrail.trans R.rails_subset_vertices)
  have hsub (k : Fin 3) : walkVertices (P k).walk ⊆ R.vertices \ K.vertices :=
    fun x hx => ⟨hU ((hPQ k).1 hx).1, ((hPQ k).1 hx).2⟩
  have hone (k : Fin 3) {x : V} (hx : x ∈ walkVertices (P k).walk) (hr : x ∈ R.rails) :
      x = (P k).last :=
    (hPQ k).2 hx ((((hPQ k).1 hx).1).resolve_left (fun h => (insideOff h).2 hr))
  obtain ⟨m, n, hmn, hends⟩ := two_exits_one_rail P hP
  have hmne : m ≠ n := fun h => hmn (congrArg (fun k => (P k).last) h)
  have route {r s : Fin t} (hrs : r ≠ s)
      (hm : (P m).last ∈ R.rail r) (hn : (P n).last ∈ R.rail r) :
      Nonempty (SectionPocketEscapes R K r s) := by
    obtain ⟨a, ha, hal⟩ := Walk.mem_support_iff_exists_getVert.mp hm
    obtain ⟨b, hb, hbl⟩ := Walk.mem_support_iff_exists_getVert.mp hn
    have hne : a ≠ b := fun he => hmn (ha.symm.trans (he ▸ hb))
    rcases lt_or_gt_of_ne hne with hab | hba
    · exact K.build_bridge_escapes hrs hK (P m) (P n) hm hn (hP hmne)
        (hsub m) (hsub n) (fun _ => hone m) (fun _ => hone n) ha hb hab hbl
    · exact K.build_bridge_escapes hrs hK (P n) (P m) hn hm (hP hmne).symm
        (hsub n) (hsub m) (fun _ => hone n) (fun _ => hone m) hb ha hba hal
  rcases hends with h | h
  · exact ⟨i, j, route hij h.1 h.2⟩
  · exact ⟨j, i, route hij.symm h.1 h.2⟩

/-- Both cases of the escape argument in Theorem 5.7. -/
theorem escapes [Finite V] (hG : IsSevenConnected G) (ht : 2 ≤ t)
    (B : SectionBridgeBoundary R) (hS : B.stationary.ncard ≤ 4) (hcut : Z.ncard ≤ 3) :
    ∃ i j, Nonempty (SectionPocketEscapes R K i j) := by
  classical
  by_cases h : Disjoint K.vertices R.rails
  · exact K.escapes_of_inside_bridge hG ht B hS h
  · rw [Set.disjoint_left] at h
    push Not at h
    obtain ⟨x, hx, hxr⟩ := h
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hxr
    have hj : ∃ j : Fin t, i ≠ j := by
      let a : Fin t := ⟨0, by omega⟩
      let b : Fin t := ⟨1, by omega⟩
      by_cases hia : i = a
      · exact ⟨b, fun h => Nat.zero_ne_one (congrArg Fin.val (hia.symm.trans h))⟩
      · exact ⟨a, hia⟩
    obtain ⟨j, hij⟩ := hj
    exact ⟨i, j, K.escapes_of_meets_rail hcut ⟨x, hx, hi⟩ hij⟩

end SectionPocket


/-- Consecutive stationary blocks can each be absorbed into one root.
The last stationary root needs no block. -/
structure StationaryBlocks (G : SimpleGraph V) (s : ℕ) where
  root : Fin (s + 1) ↪ V
  block : Fin s → Set V
  connected : ∀ i, (G.induce (block i)).Connected
  disjoint : Pairwise fun i j => Disjoint (block i) (block j)
  avoids_roots : ∀ i j, root j ∉ block i
  sees : ∀ i j, ∃ x ∈ block i, G.Adj (root j) x

namespace StationaryBlocks

variable {s : ℕ} (S : StationaryBlocks G s)

def bag (i : Fin (s + 1)) : Set V :=
  {S.root i} ∪ {x | ∃ j : Fin s, j.castSucc = i ∧ x ∈ S.block j}

theorem root_mem (i : Fin (s + 1)) : S.root i ∈ S.bag i := Or.inl rfl

theorem connected_bag (i : Fin (s + 1)) : (G.induce (S.bag i)).Connected := by
  apply (connected_iff_exists_forall_reachable (G := G.induce (S.bag i))).mpr
  refine ⟨⟨S.root i, S.root_mem i⟩, ?_⟩
  rintro ⟨x, hx | ⟨j, hj, hx⟩⟩
  · have he : (⟨x, Or.inl hx⟩ : ↥(S.bag i)) = ⟨S.root i, S.root_mem i⟩ :=
      Subtype.ext (Set.mem_singleton_iff.mp hx)
    exact he ▸ Reachable.rfl
  · obtain ⟨y, hy, hadj⟩ := S.sees j i
    let f := G.induceHomOfLE (show S.block j ⊆ S.bag i from fun _ hz => Or.inr ⟨j, hj, hz⟩)
    have h : (G.induce (S.bag i)).Adj ⟨S.root i, S.root_mem i⟩ (f ⟨y, hy⟩) := hadj
    exact h.reachable.trans (((S.connected j).preconnected ⟨y, hy⟩ ⟨x, hx⟩).map f.toHom)

theorem disjoint_bags : Pairwise fun i j => Disjoint (S.bag i) (S.bag j) := by
  intro i j hij
  apply Set.disjoint_left.mpr
  rintro x (hi | ⟨k, hk, hi⟩) (hj | ⟨l, hl, hj⟩)
  · exact hij (S.root.injective (hi.symm.trans hj))
  · exact S.avoids_roots l i (hi ▸ hj)
  · exact S.avoids_roots k j (hj ▸ hi)
  · have hkl : k ≠ l := fun h => hij (hk.symm.trans ((congrArg Fin.castSucc h).trans hl))
    exact Set.disjoint_left.mp (S.disjoint hkl) hi hj

private theorem contact_of_lt {i j : Fin (s + 1)} (h : i < j) :
    ∃ x ∈ S.bag i, ∃ y ∈ S.bag j, G.Adj x y := by
  let k : Fin s := ⟨i.val, Nat.lt_of_lt_of_le h (Nat.le_of_lt_succ j.isLt)⟩
  obtain ⟨x, hx, hxy⟩ := S.sees k j
  exact ⟨x, Or.inr ⟨k, Fin.ext rfl, hx⟩, S.root j, S.root_mem j, hxy.symm⟩

def model : MinorModel (clique (s + 1)) G where
  bag := S.bag
  connected := connected_bag S
  disjoint := disjoint_bags S
  contact := by
    intro i j h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · exact S.contact_of_lt hlt
    · obtain ⟨y, hy, x, hx, he⟩ := S.contact_of_lt hgt
      exact ⟨x, hx, y, hy, he.symm⟩

end StationaryBlocks

/-- Join two disjoint clique models using all their cross contacts. -/
def MinorModel.joinCliques {s t : ℕ} (L : MinorModel (clique s) G) (M : MinorModel (clique t) G)
    (hdisj : ∀ i j, Disjoint (L.bag i) (M.bag j))
    (hcontact : ∀ i j, ∃ x ∈ L.bag i, ∃ y ∈ M.bag j, G.Adj x y) :
    MinorModel (clique (s + t)) G := by
  let base : MinorModel (⊤ : SimpleGraph (Fin s ⊕ Fin t)) G := {
    bag := Sum.elim L.bag M.bag
    connected i := by
      rcases i with i | i
      · exact L.connected i
      · exact M.connected i
    disjoint := by
      intro i j hij
      rcases i with i | i <;> rcases j with j | j
      · exact L.disjoint (fun h => hij (congrArg Sum.inl h))
      · exact hdisj i j
      · exact (hdisj j i).symm
      · exact M.disjoint (fun h => hij (congrArg Sum.inr h))
    contact := by
      intro i j h
      rcases i with i | i <;> rcases j with j | j
      · exact L.contact (fun he => h (congrArg Sum.inl he))
      · exact hcontact i j
      · obtain ⟨y, hy, x, hx, he⟩ := hcontact j i
        exact ⟨x, hx, y, hy, he.symm⟩
      · exact M.contact (fun he => h (congrArg Sum.inr he)) }
  let e : Fin (s + t) ≃ Fin s ⊕ Fin t := finSumFinEquiv.symm
  let f : clique (s + t) →g (⊤ : SimpleGraph (Fin s ⊕ Fin t)) :=
    ⟨e, fun h he => h (e.injective he)⟩
  exact (MinorModel.ofHom f e.injective).comp base

theorem StationaryBlocks.complete {s t : ℕ} (S : StationaryBlocks G s)
    (C : MinorModel (clique t) G)
    (hdisj : ∀ i j, Disjoint (S.block i) (C.bag j))
    (hroots : ∀ i j, S.root i ∉ C.bag j)
    (hsees : ∀ i j, ∃ x ∈ C.bag j, G.Adj (S.root i) x) :
    IsMinor (clique (s + 1 + t)) G := by
  apply Nonempty.intro
  apply S.model.joinCliques C
  · intro i j
    apply Set.disjoint_left.mpr
    rintro x (hx | ⟨k, _, hx⟩) hy
    · exact hroots i j (hx ▸ hy)
    · exact Set.disjoint_left.mp (hdisj k j) hx hy
  · intro i j
    obtain ⟨y, hy, h⟩ := hsees i j
    exact ⟨S.root i, S.root_mem i, y, hy, h⟩


/-- The five blocks of the proof, in sections immediately before and
after the pocket. A flank can meet the section only in its own portal.
The three reserve blocks complete the clique on the four stationaries. -/
structure SectionFlanks (R : SectionRailBoundary G t) (S : Set V) where
  left : Set V
  right : Set V
  reserve : Fin 3 → Set V
  left_connected : (G.induce left).Connected
  right_connected : (G.induce right).Connected
  reserve_connected : ∀ k, (G.induce (reserve k)).Connected
  left_portal : R.leftPortal ⊆ left
  right_portal : R.rightPortal ⊆ right
  left_meets : left ∩ R.vertices ⊆ R.leftPortal
  right_meets : right ∩ R.vertices ⊆ R.rightPortal
  separated : Disjoint left right
  reserve_disjoint : Pairwise fun i j => Disjoint (reserve i) (reserve j)
  reserve_avoids : ∀ k, Disjoint (reserve k) ((R.vertices ∪ left) ∪ right)
  stationary_avoids : Disjoint (left ∪ right ∪ ⋃ k, reserve k) S
  left_sees : ∀ s ∈ S, ∃ x ∈ left, G.Adj s x
  right_sees : ∀ s ∈ S, ∃ x ∈ right, G.Adj s x
  reserve_sees : ∀ k s, s ∈ S → ∃ x ∈ reserve k, G.Adj s x

private theorem contact_symm {A B : Set V}
    (h : ∃ x ∈ A, ∃ y ∈ B, G.Adj x y) : ∃ x ∈ B, ∃ y ∈ A, G.Adj x y := by
  obtain ⟨x, hx, y, hy, he⟩ := h
  exact ⟨y, hy, x, hx, he.symm⟩

private def triangleOnSets (A B C : Set V)
    (ha : (G.induce A).Connected) (hb : (G.induce B).Connected) (hc : (G.induce C).Connected)
    (hab : Disjoint A B) (hac : Disjoint A C) (hbc : Disjoint B C)
    (eab : ∃ x ∈ A, ∃ y ∈ B, G.Adj x y)
    (eac : ∃ x ∈ A, ∃ y ∈ C, G.Adj x y)
    (ebc : ∃ x ∈ B, ∃ y ∈ C, G.Adj x y) : MinorModel (clique 3) G where
  bag := ![A, B, C]
  connected i := by
    fin_cases i
    · exact ha
    · exact hb
    · exact hc
  disjoint := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (h rfl).elim
      | exact hab
      | exact hab.symm
      | exact hac
      | exact hac.symm
      | exact hbc
      | exact hbc.symm
  contact := by
    intro i j h
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (h rfl).elim
      | exact eab
      | exact contact_symm eab
      | exact eac
      | exact contact_symm eac
      | exact ebc
      | exact contact_symm ebc

namespace SectionPocket

variable {R : SectionRailBoundary G t} {Z : Set V}
variable (K : SectionPocket R Z)

private theorem disjoint_across_flank {A B P : Set V}
    (hin : B ⊆ R.vertices) (hmeet : A ∩ R.vertices ⊆ P)
    (hd : Disjoint B P) : Disjoint A B :=
  Set.disjoint_left.mpr (fun _ ha hb => Set.disjoint_left.mp hd hb (hmeet ⟨ha, hin hb⟩))

/-- Assemble the K₇ model using both escapes and the second rail. Its
right endpoint belongs to the right bag, so that rail's last edge supplies
the left--right contact. -/
theorem hasK7Minor_of_escapes {i j : Fin t} (E : SectionPocketEscapes R K i j)
    (B : SectionBridgeBoundary R) (F : SectionFlanks R B.stationary)
    (root : Fin 4 ↪ V) (hroot : ∀ k, root k ∈ B.stationary)
    (hN : sectionNeighbours G K.vertices = Z ∪ B.stationary) : HasK7Minor G := by
  let p := R.walk j
  let T := walkVertices p.dropLast
  let X := walkVertices E.leftWalk
  let Y := walkVertices E.rightWalk
  let L := (F.left ∪ X) ∪ T
  let M := F.right ∪ Y
  have hTsub : T ⊆ R.rail j := by
    intro x hx
    obtain ⟨n, _, _, rfl⟩ := take_vertex_position p hx
    exact p.getVert_mem_support n
  have hTin : T ⊆ R.vertices := hTsub.trans (R.within j)
  have hpnil : ¬ p.Nil := fun h => R.advances j ((Walk.exists_nil_iff).mp ⟨p, h⟩)
  have hTavoid : Disjoint T R.rightPortal := by
    apply take_avoids_right_portal (R := R) j
    have hp := Walk.not_nil_iff_lt_length.mp hpnil
    change p.length - 1 < p.length
    omega
  have hLconn : (G.induce L).Connected := by
    apply SimpleGraph.induce_union_connected
    · exact (SimpleGraph.induce_union_connected F.left_connected.preconnected
        E.leftWalk.connected_induce_support.preconnected
        ⟨R.left i, F.left_portal ⟨i, rfl⟩, E.leftWalk.start_mem_support⟩).preconnected
    · exact p.dropLast.connected_induce_support.preconnected
    · exact ⟨R.left j, Or.inl (F.left_portal ⟨j, rfl⟩), p.dropLast.start_mem_support⟩
  have hMconn : (G.induce M).Connected :=
    SimpleGraph.induce_union_connected F.right_connected.preconnected
        E.rightWalk.connected_induce_support.preconnected
        ⟨R.right i, F.right_portal ⟨i, rfl⟩, E.rightWalk.start_mem_support⟩
  have leftK : Disjoint L K.vertices :=
    ((disjoint_across_flank K.within F.left_meets
        (K.avoids_portals.mono_right Set.subset_union_left)).union_left E.left_avoids_pocket).union_left
      (E.reserve_avoids_pocket.mono_left hTsub)
  have rightK : Disjoint M K.vertices :=
    (disjoint_across_flank K.within F.right_meets
      (K.avoids_portals.mono_right Set.subset_union_right)).union_left E.right_avoids_pocket
  have leftRight : Disjoint L M := by
    have h1 := disjoint_across_flank E.right_inside F.left_meets E.right_avoids_opposite_portal
    have h2 := (disjoint_across_flank E.left_inside F.right_meets E.left_avoids_opposite_portal).symm
    have h3 := (disjoint_across_flank hTin F.right_meets hTavoid).symm
    exact ((F.separated.union_right h1).union_left (h2.union_right E.separated)).union_left
      (h3.union_right (E.right_avoids_reserve.symm.mono_left hTsub))
  have eLK : ∃ x ∈ L, ∃ y ∈ K.vertices, G.Adj x y := by
    obtain ⟨_, y, hy, hya⟩ := E.left_contact
    exact ⟨E.leftEnd, Or.inl (Or.inr E.leftWalk.end_mem_support), y, hy, hya.symm⟩
  have eRK : ∃ x ∈ M, ∃ y ∈ K.vertices, G.Adj x y := by
    obtain ⟨_, y, hy, hya⟩ := E.right_contact
    exact ⟨E.rightEnd, Or.inr E.rightWalk.end_mem_support, y, hy, hya.symm⟩
  have eLR : ∃ x ∈ L, ∃ y ∈ M, G.Adj x y :=
    ⟨p.penultimate, Or.inr p.dropLast.end_mem_support, R.right j,
      Or.inl (F.right_portal ⟨j, rfl⟩), p.adj_penultimate hpnil⟩
  let C := triangleOnSets L K.vertices M hLconn K.connected hMconn
    leftK leftRight rightK.symm eLK eLR (contact_symm eRK)
  let A : StationaryBlocks G 3 := {
    root := root
    block := F.reserve
    connected := F.reserve_connected
    disjoint := F.reserve_disjoint
    avoids_roots := fun k i hx => Set.disjoint_left.mp F.stationary_avoids
      (Or.inr (mem_iUnion.mpr ⟨k, hx⟩)) (hroot i)
    sees := fun k i => F.reserve_sees k (root i) (hroot i) }
  have hCL : L ⊆ (R.vertices ∪ F.left) ∪ F.right := by
    rintro x ((hx | hx) | hx)
    · exact Or.inl (Or.inr hx)
    · exact Or.inl (Or.inl (E.left_inside hx))
    · exact Or.inl (Or.inl (hTin hx))
  have hCK : K.vertices ⊆ (R.vertices ∪ F.left) ∪ F.right :=
    K.within.trans (subset_union_left.trans subset_union_left)
  have hCR : M ⊆ (R.vertices ∪ F.left) ∪ F.right := by
    rintro x (hx | hx)
    · exact Or.inr hx
    · exact Or.inl (Or.inl (E.right_inside hx))
  have hS : Disjoint ((R.vertices ∪ F.left) ∪ F.right) B.stationary := by
    refine (B.outside.union_left ?_).union_left ?_
    · exact F.stationary_avoids.mono_left (subset_union_left.trans subset_union_left)
    · exact F.stationary_avoids.mono_left (subset_union_right.trans subset_union_left)
  apply A.complete C
  · intro k a
    fin_cases a
    · exact (F.reserve_avoids k).mono_right hCL
    · exact (F.reserve_avoids k).mono_right hCK
    · exact (F.reserve_avoids k).mono_right hCR
  · intro k a ha
    fin_cases a
    · exact Set.disjoint_left.mp hS (hCL ha) (hroot k)
    · exact Set.disjoint_left.mp hS (hCK ha) (hroot k)
    · exact Set.disjoint_left.mp hS (hCR ha) (hroot k)
  · intro k a
    fin_cases a
    · obtain ⟨x, hx, he⟩ := F.left_sees (root k) (hroot k)
      exact ⟨x, Or.inl (Or.inl hx), he⟩
    · have hn : root k ∈ sectionNeighbours G K.vertices := hN.symm ▸ (Or.inr (hroot k))
      obtain ⟨_, x, hx, he⟩ := hn
      exact ⟨x, hx, he.symm⟩
    · obtain ⟨x, hx, he⟩ := F.right_sees (root k) (hroot k)
      exact ⟨x, Or.inl hx, he⟩

/-- No cut of at most three vertices can isolate a section pocket.
Endpoints are allowed in the cut. -/

theorem no_small_cut [Finite V] (P : SectionPocket R Z) (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (ht : 2 ≤ t) (B : SectionBridgeBoundary R) (hS : B.stationary.ncard ≤ 4)
    (F : SectionFlanks R B.stationary) (hZ : Z ⊆ R.vertices) (hcut : Z.ncard ≤ 3) : False := by
  obtain ⟨hN, _, hS4⟩ := P.saturated hG ht B hZ hcut hS
  obtain ⟨i, j, ⟨E⟩⟩ := P.escapes hG ht B hS hcut
  classical
  let _ := Fintype.ofFinite ↥B.stationary
  have hcard : Fintype.card ↥B.stationary = Fintype.card (Fin 4) := by
    rw [Set.fintypeCard_eq_ncard, Fintype.card_fin, hS4]
  let e := (Fintype.equivOfCardEq hcard).symm
  let root : Fin 4 ↪ V := e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩
  exact hfree (P.hasK7Minor_of_escapes E B F root (fun k => (e k).property) hN)

end SectionPocket


/-- Pass from the actual component of a section after deletion to the
host-graph pocket used in the cut argument. -/
def SectionPocket.ofComponent {R : SectionRailBoundary G t} {Z : Set V}
    (C : (G.induce (R.vertices \ Z)).ConnectedComponent)
    (hportal : Disjoint (Subtype.val '' C.supp) R.portals) : SectionPocket R Z where
  vertices := Subtype.val '' C.supp
  within := by
    rintro _ ⟨v, _, rfl⟩
    exact v.property.1
  connected := by
    let f : C.toSimpleGraph →g G.induce (Subtype.val '' C.supp) :=
      ⟨fun x => ⟨x.val.val, x.val, x.property, rfl⟩, fun h => h⟩
    refine C.connected_toSimpleGraph.map f ?_
    rintro ⟨x, y, hy, rfl⟩
    exact ⟨⟨y, hy⟩, rfl⟩
  avoids_cut := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨v, _, rfl⟩
    exact v.property.2
  avoids_portals := hportal
  closed := by
    rintro x y ⟨u, hu, rfl⟩ hy hxy
    by_cases hyZ : y ∈ Z
    · exact Or.inr hyZ
    · let v : ↥(R.vertices \ Z) := ⟨y, hy, hyZ⟩
      exact Or.inl ⟨v, C.mem_supp_of_adj_mem_supp hu hxy, rfl⟩

/-- The endpoint-allowing separation hypothesis for the section drawing
theorems. Every component left by a cut of size at most three meets a portal. -/
theorem SectionBridgeBoundary.component_meets_portal [Finite V]
    {R : SectionRailBoundary G t} (B : SectionBridgeBoundary R)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (ht : 2 ≤ t)
    (hS : B.stationary.ncard ≤ 4) (F : SectionFlanks R B.stationary)
    {Z : Set V} (hZ : Z ⊆ R.vertices) (hcut : Z.ncard ≤ 3)
    (C : (G.induce (R.vertices \ Z)).ConnectedComponent) :
    ∃ v ∈ C.supp, v.val ∈ R.portals := by
  by_contra! hn
  have hd : Disjoint (Subtype.val '' C.supp) R.portals := by
    apply Set.disjoint_left.mpr
    rintro _ ⟨v, hv, rfl⟩
    exact hn v hv
  exact (SectionPocket.ofComponent C hd).no_small_cut hG hfree ht B hS F hZ hcut

/-- Connected, nonstationary blocks that each touch every stationary
vertex of the designated rail set. -/
structure StationarySight (G : SimpleGraph V) (S : Set V) (m : ℕ) where
  block : Fin m → Set V
  connected : ∀ i, (G.induce (block i)).Connected
  disjoint : Pairwise fun i j => Disjoint (block i) (block j)
  avoids : ∀ i, Disjoint (block i) S
  sees : ∀ i s, s ∈ S → ∃ x ∈ block i, G.Adj s x

private theorem exists_embedding_in_set [Finite V] {S : Set V} {n : ℕ} (h : n ≤ S.ncard) :
    ∃ root : Fin n ↪ V, ∀ i, root i ∈ S := by
  classical
  obtain ⟨A, hsub, hcard⟩ := Set.exists_subset_card_eq h
  let _ := Fintype.ofFinite ↥A
  have hn : Fintype.card ↥A = Fintype.card (Fin n) := by
    rw [Set.fintypeCard_eq_ncard, Fintype.card_fin, hcard]
  let e := (Fintype.equivOfCardEq hn).symm
  exact ⟨e.toEmbedding.trans ⟨Subtype.val, Subtype.val_injective⟩, fun i => hsub (e i).property⟩

namespace StationarySight

variable {S : Set V} {m : ℕ} (A : StationarySight G S m)

def reserve {n : ℕ} (root : Fin (n + 1) ↪ V) (hroot : ∀ i, root i ∈ S)
    (b : Fin n ↪ Fin m) : StationaryBlocks G n where
  root := root
  block := A.block ∘ b
  connected := fun i => A.connected (b i)
  disjoint := fun _ _ h => A.disjoint (fun he => h (b.injective he))
  avoids_roots := fun i j h => Set.disjoint_left.mp (A.avoids (b i)) h (hroot j)
  sees := fun i j => A.sees (b i) (root j) (hroot j)

/-- The stationary-neighbour bound for a whole advancing component. Four
reserved blocks suffice for the stationary clique. The last two remain
distinct and the given edge joins the moving bags. -/
theorem whole_component_bound [Finite V] (A : StationarySight G S 6)
    (hfree : ¬ HasK7Minor G)
    (hjoin : ∃ x ∈ A.block 4, ∃ y ∈ A.block 5, G.Adj x y) :
    S.ncard ≤ 4 := by
  by_contra! hs
  obtain ⟨root, hroot⟩ := exists_embedding_in_set (S := S) hs
  let b : Fin 4 ↪ Fin 6 := ⟨Fin.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun j : Fin 6 => j.val) h)⟩
  let C : MinorModel (clique 2) G := {
    bag := ![A.block 4, A.block 5]
    connected := by
      intro i
      fin_cases i
      · exact A.connected 4
      · exact A.connected 5
    disjoint := by
      intro i j h
      fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · exact A.disjoint (show (4 : Fin 6) ≠ 5 by decide)
      · exact A.disjoint (show (5 : Fin 6) ≠ 4 by decide)
      · exact (h rfl).elim
    contact := by
      intro i j h
      fin_cases i <;> fin_cases j
      · exact (h rfl).elim
      · exact hjoin
      · exact contact_symm hjoin
      · exact (h rfl).elim }
  apply hfree
  apply (A.reserve root hroot b).complete C
  · intro i j
    have hi := i.isLt
    fin_cases j
    · exact A.disjoint (show b i ≠ 4 from fun he => by
        have hv := congrArg Fin.val he
        change i.val = 4 at hv
        omega)
    · exact A.disjoint (show b i ≠ 5 from fun he => by
        have hv := congrArg Fin.val he
        change i.val = 5 at hv
        omega)
  · intro i j h
    fin_cases j
    · exact Set.disjoint_left.mp (A.avoids 4) h (hroot i)
    · exact Set.disjoint_left.mp (A.avoids 5) h (hroot i)
  · intro i j
    fin_cases j
    · exact A.sees 4 (root i) (hroot i)
    · exact A.sees 5 (root i) (hroot i)

/-- The stationary-neighbour bound for a proper connected subset of an
advancing component. The bypass reaches the final block from the first
using the neighbouring rail outside the subset. It is already stopped at
its first hit of the final block. -/
theorem proper_subset_bound [Finite V] (A : StationarySight G S 6)
    (hfree : ¬ HasK7Minor G)
    (edge34 : ∃ x ∈ A.block 3, ∃ y ∈ A.block 4, G.Adj x y)
    (edge45 : ∃ x ∈ A.block 4, ∃ y ∈ A.block 5, G.Adj x y)
    {u v : V} (p : G.Walk u v) (hu : u ∈ A.block 3) (hv : v ∈ A.block 5)
    (havoid : Disjoint (walkVertices p.dropLast)
      (S ∪ A.block 4 ∪ A.block 5 ∪ ⋃ i : Fin 3, A.block (i.castLE (by decide)))) :
    S.ncard ≤ 3 := by
  by_contra! hs
  obtain ⟨root, hroot⟩ := exists_embedding_in_set (S := S) hs
  let b : Fin 3 ↪ Fin 6 := ⟨Fin.castLE (by decide), fun _ _ h => Fin.ext (congrArg (fun j : Fin 6 => j.val) h)⟩
  let T := walkVertices p.dropLast
  let X := A.block 3 ∪ T
  have hp : ¬ p.Nil := fun h =>
    Set.disjoint_left.mp (A.disjoint (show (3 : Fin 6) ≠ 5 by decide)) hu (h.eq.symm ▸ hv)
  have xconn : (G.induce X).Connected :=
    SimpleGraph.induce_union_connected (A.connected 3).preconnected
      p.dropLast.connected_induce_support.preconnected ⟨u, hu, p.dropLast.start_mem_support⟩
  have d34 : Disjoint X (A.block 4) :=
    (A.disjoint (show (3 : Fin 6) ≠ 4 by decide)).union_left
      (havoid.mono_right (fun _ hx => Or.inl (Or.inl (Or.inr hx))))
  have d35 : Disjoint X (A.block 5) :=
    (A.disjoint (show (3 : Fin 6) ≠ 5 by decide)).union_left
      (havoid.mono_right (fun _ hx => Or.inl (Or.inr hx)))
  have e34 : ∃ x ∈ X, ∃ y ∈ A.block 4, G.Adj x y := by
    obtain ⟨x, hx, y, hy, hxy⟩ := edge34
    exact ⟨x, Or.inl hx, y, hy, hxy⟩
  have e35 : ∃ x ∈ X, ∃ y ∈ A.block 5, G.Adj x y :=
    ⟨p.penultimate, Or.inr p.dropLast.end_mem_support, v, hv, p.adj_penultimate hp⟩
  let C := triangleOnSets X (A.block 4) (A.block 5)
    xconn (A.connected 4) (A.connected 5) d34 d35
    (A.disjoint (show (4 : Fin 6) ≠ 5 by decide)) e34 e35 edge45
  have avoidX : Disjoint X S :=
    (A.avoids 3).union_left (havoid.mono_right (fun _ hx => Or.inl (Or.inl (Or.inl hx))))
  have hne (i : Fin 3) {a : Fin 6} (ha : 3 ≤ a.val) : b i ≠ a := by
    intro he
    have hv := congrArg Fin.val he
    change i.val = a.val at hv
    have := i.isLt
    omega
  apply hfree
  apply (A.reserve root hroot b).complete C
  · intro i j
    fin_cases j
    · exact (A.disjoint (hne i (show 3 ≤ (3 : Fin 6).val by decide))).union_right
        (havoid.symm.mono_left (fun _ hx => Or.inr (mem_iUnion.mpr ⟨i, hx⟩)))
    · exact A.disjoint (hne i (show 3 ≤ (4 : Fin 6).val by decide))
    · exact A.disjoint (hne i (show 3 ≤ (5 : Fin 6).val by decide))
  · intro i j h
    fin_cases j
    · exact Set.disjoint_left.mp avoidX h (hroot i)
    · exact Set.disjoint_left.mp (A.avoids 4) h (hroot i)
    · exact Set.disjoint_left.mp (A.avoids 5) h (hroot i)
  · intro i j
    fin_cases j
    · obtain ⟨x, hx, he⟩ := A.sees 3 (root i) (hroot i)
      exact ⟨x, Or.inl hx, he⟩
    · exact A.sees 4 (root i) (hroot i)
    · exact A.sees 5 (root i) (hroot i)

end StationarySight

end Paper2
