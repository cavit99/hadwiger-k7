module

public import Paper2.SectionBlocks
public import Paper2.SectionSeparator

/-! Section carriers of advancing components in the homogeneous rails. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {q n k : ℕ}

namespace RailDecomp

variable (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a ≤ b)

def slabRails : Set V := ⋃ i : Fin q, walkVertices (D.route hab i)

def slabOffRails : Set V := D.cuts.slab a b \ D.slabRails hab

abbrev SlabBridge := (G.induce (D.slabOffRails hab)).ConnectedComponent

def SlabBridge.attaches {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)}
    {hab : a ≤ b} (C : D.SlabBridge hab) (r : Fin q) : Prop :=
  ∃ x ∈ walkVertices (D.route hab r), ∃ u ∈ C.supp, G.Adj u.val x

theorem slabRails_contains_portal {j : Fin (n + 1)} (ha : a ≤ j) (hb : j ≤ b) :
    D.cuts.decomposition.portal j ⊆ D.slabRails hab := by
  intro x hx
  obtain ⟨r, rfl⟩ := D.covers_portal j x hx
  exact mem_iUnion.mpr ⟨r, D.contact_mem_route ha hb r⟩

theorem outside_on_rail {x : V} (hx : x ∈ D.slabOffRails hab) (r : Fin q) :
    x ∉ walkVertices (D.route hab r) :=
  fun h => hx.2 (mem_iUnion.mpr ⟨r, h⟩)

/-- Two attachments of one off-rail component give a recorded adjacency
between their distinct rail labels. -/
theorem SlabBridge.bridgeAdjacent {D : RailDecomp G q (n + 1)}
    {a b : Fin (n + 1)} {hab : a ≤ b} {C : D.SlabBridge hab} {r s : Fin q}
    (hr : C.attaches r) (hs : C.attaches s) (hne : r ≠ s) :
    D.BridgeAdjacent hab r s := by
  classical
  obtain ⟨x, hx, u, hu, huAdj⟩ := hr
  obtain ⟨y, hy, v, hv, hvAdj⟩ := hs
  obtain ⟨w⟩ := C.reachable_of_mem_supp hu hv
  let incl : G.induce (D.slabOffRails hab) →g G := ⟨Subtype.val, fun h => h⟩
  let W := Walk.cons huAdj.symm ((w.map incl).concat hvAdj)
  have supp (z : V) (hz : z ∈ W.support) : z = x ∨ z = y ∨ z ∈ D.slabOffRails hab := by
    change z ∈ (Walk.cons huAdj.symm ((w.map incl).concat hvAdj)).support at hz
    rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append] at hz
    rcases hz with hz | hz | hz
    · exact Or.inl hz
    · rw [Walk.support_map] at hz
      obtain ⟨i, _, rfl⟩ := List.mem_map.mp hz
      exact Or.inr (Or.inr i.property)
    · exact Or.inr (Or.inl (List.mem_singleton.mp hz))
  refine ⟨hne, x, y, W.toPath.val, W.toPath.property, hx, hy, ?_, ?_⟩
  · intro z hz
    rcases supp z (W.support_toPath_subset_support hz) with rfl | rfl | h
    · exact D.route_in_slab hab r hx
    · exact D.route_in_slab hab s hy
    · exact h.1
  · intro z hz hzx hzy t
    have hoff := ((supp z (W.support_toPath_subset_support hz)).resolve_left hzx).resolve_left hzy
    exact D.outside_on_rail hab hoff t

/-- An edge between two moving or stationary rail vertices is itself a
bridge whenever the rail labels are distinct. -/
theorem bridgeAdjacent_of_rail_edge {r s : Fin q} (hrs : r ≠ s) {x y : V}
    (hx : x ∈ walkVertices (D.route hab r)) (hy : y ∈ walkVertices (D.route hab s))
    (h : G.Adj x y) : D.BridgeAdjacent hab r s := by
  refine ⟨hrs, x, y, h.toWalk, h.isPath_toWalk, hx, hy, ?_, ?_⟩
  · intro z hz
    change z ∈ [x, y] at hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact D.route_in_slab hab r hx
    · obtain rfl := List.mem_singleton.mp hz
      exact D.route_in_slab hab s hy
  · intro z hz hzx hzy
    change z ∈ [x, y] at hz
    exact False.elim ((List.mem_cons.mp hz).elim hzx (fun hr => hzy (List.mem_singleton.mp hr)))

variable (ρ : Fin k → Fin q)

/-- The moving component comprises its rail segments and precisely the
off-rail bridge components attaching to those segments. -/
def advancingSectionVertices : Set V :=
  (⋃ i, walkVertices (D.route hab (ρ i))) ∪
    ⋃ (C : D.SlabBridge hab) (_ : ∃ i, C.attaches (ρ i)), Subtype.val '' C.supp

/-- Stationary vertices attached to a chosen moving rail through an
actual bridge of the complete slab rail system. -/
def advancingSectionStationary : Set V :=
  {x | ∃ r : Fin q, D.Stationary r ∧ D.contact 0 r = x ∧
    ∃ i : Fin k, D.BridgeAdjacent hab (ρ i) r}

theorem advancingSectionStationary_subset :
    D.advancingSectionStationary hab ρ ⊆ D.stationaryVertices := by
  rintro x ⟨r, hr, rfl, _⟩
  exact ⟨r, hr, rfl⟩

theorem advancingSectionVertices_within :
    D.advancingSectionVertices hab ρ ⊆ D.cuts.slab a b := by
  rintro x (hx | hx)
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact D.route_in_slab hab (ρ i) hi
  · obtain ⟨C, hC⟩ := mem_iUnion.mp hx
    obtain ⟨_, y, _, rfl⟩ := mem_iUnion.mp hC
    exact y.property.1

theorem rail_in_advancingSection (i : Fin k) :
    walkVertices (D.route hab (ρ i)) ⊆ D.advancingSectionVertices hab ρ :=
  fun _ hx => Or.inl (mem_iUnion.mpr ⟨i, hx⟩)

theorem bridge_in_advancingSection {C : D.SlabBridge hab} (hC : ∃ i, C.attaches (ρ i)) :
    Subtype.val '' C.supp ⊆ D.advancingSectionVertices hab ρ :=
  fun _ hx => Or.inr (mem_iUnion.mpr ⟨C, mem_iUnion.mpr ⟨hC, hx⟩⟩)

noncomputable def asSectionRailBoundary (hρ : Function.Injective ρ)
    (hadv : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i)) : SectionRailBoundary G k where
  vertices := D.advancingSectionVertices hab ρ
  left i := D.contact a (ρ i)
  right i := D.contact b (ρ i)
  walk i := D.route hab (ρ i)
  path i := D.route_isPath hab (ρ i)
  advances := hadv
  disjoint := fun _ _ h => D.route_disjoint hab hab (fun he => h (hρ he))
  within := D.rail_in_advancingSection hab ρ

theorem advancingSectionVertices_avoids_stationary
    (hρ : ∀ i, ¬ D.Stationary (ρ i)) :
    Disjoint (D.advancingSectionVertices hab ρ) D.stationaryVertices := by
  apply Set.disjoint_left.mpr
  rintro x (hx | hx) hs
  · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Set.disjoint_left.mp (D.route_avoids_stationary hab (hρ i)) hi hs
  · obtain ⟨C, hC⟩ := mem_iUnion.mp hx
    obtain ⟨_, y, _, rfl⟩ := mem_iUnion.mp hC
    have hp := D.stationaryVertices_in_portal a hs
    exact y.property.2 (D.slabRails_contains_portal hab le_rfl hab hp)

theorem rail_mem_of_advancingSection {x : V}
    (hx : x ∈ D.advancingSectionVertices hab ρ) (hrail : x ∈ D.slabRails hab) :
    ∃ i, x ∈ walkVertices (D.route hab (ρ i)) := by
  rcases hx with h | h
  · exact mem_iUnion.mp h
  · obtain ⟨C, hC⟩ := mem_iUnion.mp h
    obtain ⟨_, y, _, rfl⟩ := mem_iUnion.mp hC
    exact (y.property.2 hrail).elim

/-- Neighbourhood closure for a non-portal vertex of an advancing
component, proved by passage from literal edges to bridge records. -/
theorem advancingSection_closed (hρ : Function.Injective ρ)
    (hadv : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hclose : ∀ i r, D.BridgeAdjacent hab (ρ i) r → r ∈ range ρ ∨ D.Stationary r) :
    ∀ ⦃x y⦄, x ∈ D.advancingSectionVertices hab ρ →
      x ∉ (D.asSectionRailBoundary hab ρ hρ hadv).portals → G.Adj x y →
      y ∈ D.advancingSectionVertices hab ρ ∪ D.advancingSectionStationary hab ρ := by
  intro x y hx hxP hxy
  let R := D.asSectionRailBoundary hab ρ hρ hadv
  have hxslab := D.advancingSectionVertices_within hab ρ hx
  have ha : x ∉ D.cuts.decomposition.portal a := by
    intro hxA
    obtain ⟨i, hi⟩ := D.rail_mem_of_advancingSection hab ρ hx
      (D.slabRails_contains_portal hab le_rfl hab hxA)
    have he := D.contact_unique a (ρ i) x (D.route_support hab (ρ i) hi) hxA
    exact hxP (Or.inl ⟨i, he.symm⟩)
  have hb : x ∉ D.cuts.decomposition.portal b := by
    intro hxB
    obtain ⟨i, hi⟩ := D.rail_mem_of_advancingSection hab ρ hx
      (D.slabRails_contains_portal hab hab le_rfl hxB)
    have he := D.contact_unique b (ρ i) x (D.route_support hab (ρ i) hi) hxB
    exact hxP (Or.inr ⟨i, he.symm⟩)
  have hyslab := D.cuts.slab_contains_neighbour hxslab ha hb hxy
  have railFromAdj {r i} (hy : y ∈ walkVertices (D.route hab r))
      (hbr : D.BridgeAdjacent hab (ρ i) r) :
      y ∈ D.advancingSectionVertices hab ρ ∪ D.advancingSectionStationary hab ρ := by
    rcases hclose i r hbr with ⟨j, rfl⟩ | hstat
    · exact Or.inl (D.rail_in_advancingSection hab ρ j hy)
    · have he : y = D.contact 0 r := by
        have hs := D.stationary_route_support hab hstat
        change y ∈ {x | x ∈ (D.route hab r).support} at hy
        rw [hs] at hy
        exact hy
      exact Or.inr ⟨r, hstat, he.symm, i, hbr⟩
  by_cases hy : y ∈ D.slabRails hab
  · obtain ⟨r, hr⟩ := mem_iUnion.mp hy
    by_cases hrρ : r ∈ range ρ
    · obtain ⟨i, rfl⟩ := hrρ
      exact Or.inl (D.rail_in_advancingSection hab ρ i hr)
    · have hne (i : Fin k) : ρ i ≠ r := fun he => hrρ ⟨i, he⟩
      rcases hx with hx | hx
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        exact railFromAdj hr (D.bridgeAdjacent_of_rail_edge hab (hne i) hi hr hxy)
      · obtain ⟨C, hC⟩ := mem_iUnion.mp hx
        obtain ⟨hatt, u, hu, rfl⟩ := mem_iUnion.mp hC
        obtain ⟨i, hi⟩ := hatt
        exact railFromAdj hr (SlabBridge.bridgeAdjacent (C := C) hi ⟨y, hr, u, hu, hxy⟩ (hne i))
  · let v : ↥(D.slabOffRails hab) := ⟨y, hyslab, hy⟩
    rcases hx with hx | hx
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      let C := (G.induce (D.slabOffRails hab)).connectedComponentMk v
      have hv : v ∈ C.supp := ConnectedComponent.connectedComponentMk_mem
      exact Or.inl (D.bridge_in_advancingSection hab ρ ⟨i, x, hi, v, hv, hxy.symm⟩ ⟨v, hv, rfl⟩)
    · obtain ⟨C, hC⟩ := mem_iUnion.mp hx
      obtain ⟨hatt, u, hu, rfl⟩ := mem_iUnion.mp hC
      exact Or.inl (D.bridge_in_advancingSection hab ρ hatt ⟨v, C.mem_supp_of_adj_mem_supp hu hxy, rfl⟩)

section Boundary


/-- The actual section graph and its bridge boundary. The only
structural inputs are closure of the selected moving rail labels and the
two-attachment conclusion for bridges of the common decomposition. -/
noncomputable def asSectionBridgeBoundary (hρ : Function.Injective ρ)
    (hmoving : ∀ i, ¬ D.Stationary (ρ i))
    (hadv : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hclose : ∀ i r, D.BridgeAdjacent hab (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    (htwo : ∀ C : D.SlabBridge hab, (∃ i, C.attaches (ρ i)) →
      ∃ i j : Fin k, i ≠ j ∧ ∀ r : Fin k, C.attaches (ρ r) → r = i ∨ r = j) :
    SectionBridgeBoundary (D.asSectionRailBoundary hab ρ hρ hadv) where
  stationary := D.advancingSectionStationary hab ρ
  outside := (D.advancingSectionVertices_avoids_stationary hab ρ hmoving).mono_right
    (D.advancingSectionStationary_subset hab ρ)
  closed := fun _ _ hx hp he => D.advancingSection_closed hab ρ hρ hadv hclose hx hp he
  two_rails := by
    intro C
    let R := D.asSectionRailBoundary hab ρ hρ hadv
    have hsub : R.vertices \ R.rails ⊆ D.slabOffRails hab := by
      intro x hx
      refine ⟨D.advancingSectionVertices_within hab ρ hx.1, fun hr => ?_⟩
      obtain ⟨i, hi⟩ := D.rail_mem_of_advancingSection hab ρ hx.1 hr
      exact hx.2 (mem_iUnion.mpr ⟨i, hi⟩)
    let f := (G.induceHomOfLE hsub).toHom
    let B : D.SlabBridge hab := C.map f
    have image (v : ↥(R.vertices \ R.rails)) (hv : v ∈ C.supp) :
        f v ∈ B.supp := by
      change _ = C.map f
      rw [← ConnectedComponent.map_mk]
      exact congrArg (ConnectedComponent.map f) hv
    have hatt : ∃ i, B.attaches (ρ i) := by
      obtain ⟨v, hv⟩ := C.nonempty_supp
      have hcarrier : v.val ∈ D.advancingSectionVertices hab ρ := v.property.1
      rcases hcarrier with hvrail | hvbridge
      · exact (v.property.2 hvrail).elim
      · obtain ⟨C', hC'⟩ := mem_iUnion.mp hvbridge
        obtain ⟨hatt, u, hu, he⟩ := mem_iUnion.mp hC'
        have he' : u = f v := Subtype.ext he
        have hcommon : u ∈ B.supp := he' ▸ image v hv
        have hsame := ConnectedComponent.eq_of_common_vertex hu hcommon
        exact hsame ▸ hatt
    obtain ⟨i, j, hij, hit⟩ := htwo B hatt
    refine ⟨i, j, hij, ?_⟩
    intro u x hu hx hux
    obtain ⟨r, hr⟩ := mem_iUnion.mp hx
    rcases hit r ⟨x, hr, f u, image u hu, hux⟩ with rfl | rfl
    · exact Or.inl hr
    · exact Or.inr hr

end Boundary



/-- The left intersection of the advancing carrier with the complete
decomposition portal consists of the selected rail's left endpoints. -/
theorem advancingSection_inter_left (hρ : Function.Injective ρ)
    (hadv : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i)) :
    D.advancingSectionVertices hab ρ ∩ D.cuts.decomposition.portal a ⊆
      (D.asSectionRailBoundary hab ρ hρ hadv).leftPortal := by
  rintro x ⟨hx, hp⟩
  obtain ⟨i, hi⟩ := D.rail_mem_of_advancingSection hab ρ hx
    (D.slabRails_contains_portal hab le_rfl hab hp)
  exact ⟨i, (D.contact_unique a (ρ i) x (D.route_support hab (ρ i) hi) hp).symm⟩

/-- The corresponding statement at the right portal. -/
theorem advancingSection_inter_right (hρ : Function.Injective ρ)
    (hadv : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i)) :
    D.advancingSectionVertices hab ρ ∩ D.cuts.decomposition.portal b ⊆
      (D.asSectionRailBoundary hab ρ hρ hadv).rightPortal := by
  rintro x ⟨hx, hp⟩
  obtain ⟨i, hi⟩ := D.rail_mem_of_advancingSection hab ρ hx
    (D.slabRails_contains_portal hab hab le_rfl hp)
  exact ⟨i, (D.contact_unique b (ρ i) x (D.route_support hab (ρ i) hi) hp).symm⟩

/-- The stationary neighbours of selected rails can be read from any one
fine section. -/
theorem advancingSectionStationary_eq_fine (hD : D.Homogeneous) (hlt : a < b)
    (j : Fin n) :
    D.advancingSectionStationary hab ρ =
      D.advancingSectionStationary (show j.castSucc ≤ j.succ from Nat.le_succ _) ρ := by
  ext x
  refine ⟨?_, ?_⟩
  · rintro ⟨r, hr, he, i, hb⟩
    obtain ⟨l, _, _, hb⟩ := (D.bridgeAdjacent_iff_exists_fine hlt).mp hb
    exact ⟨r, hr, he, i, (hD.bridgeAdjacent l j (ρ i) r).mp hb⟩
  · rintro ⟨r, hr, he, i, hb⟩
    exact ⟨r, hr, he, i, hD.bridgeAdjacent_in_slab hlt j hb⟩

/-- A moving rail with at most four stationary neighbours must have a
moving neighbour. Two sections supply an interior rail vertex even when
both sections have one-edge rail segments. -/
theorem Homogeneous.exists_moving_neighbour [Finite V]
    {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous) (hG : IsSevenConnected G)
    (hq : 7 ≤ q) (hn : 2 ≤ n) (j : Fin n) {r : Fin q} (hr : ¬ D.Stationary r)
    (hS : (D.advancingSectionStationary
      (show j.castSucc ≤ j.succ from Nat.le_succ _) (fun _ : Fin 1 => r)).ncard ≤ 4) :
    ∃ s : Fin q, ¬ D.Stationary s ∧
      D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) r s := by
  classical
  by_contra! hnone
  let a : Fin (n + 1) := 0
  let c : Fin (n + 1) := ⟨1, by omega⟩
  let b : Fin (n + 1) := ⟨2, by omega⟩
  have hac : a < c := show (0 : ℕ) < 1 by decide
  have hcb : c < b := show (1 : ℕ) < 2 by decide
  have hab := hac.trans hcb
  let ρ : Fin 1 → Fin q := fun _ => r
  have hρ : Function.Injective ρ := fun _ _ _ => Subsingleton.elim _ _
  have hadv (i : Fin 1) : D.contact a (ρ i) ≠ D.contact b (ρ i) :=
    neq_of_not_stationary hD hab hr
  let R := D.asSectionRailBoundary hab.le ρ hρ hadv
  let S := D.advancingSectionStationary hab.le ρ
  let K := R.vertices \ R.portals
  have hSn : S.ncard ≤ 4 := by
    change (D.advancingSectionStationary hab.le ρ).ncard ≤ 4
    rw [D.advancingSectionStationary_eq_fine hab.le ρ hD hab j]
    exact hS
  have hclose : ∀ i s, D.BridgeAdjacent hab.le (ρ i) s → s ∈ range ρ ∨ D.Stationary s := by
    intro i s hadj
    apply Or.inr
    by_contra hn
    obtain ⟨l, _, _, hb⟩ := (D.bridgeAdjacent_iff_exists_fine hab).mp hadj
    exact hnone s hn ((hD.bridgeAdjacent l j r s).mp hb)
  have hK : K.Nonempty := by
    refine ⟨D.contact c r, D.rail_in_advancingSection hab.le ρ 0
      (D.contact_mem_route hac.le hcb.le r), ?_⟩
    rintro (⟨i, hi⟩ | ⟨i, hi⟩)
    · exact neq_of_not_stationary hD hac hr hi
    · exact neq_of_not_stationary hD hcb hr hi.symm
  let other := (K ∪ (R.portals ∪ S))ᶜ
  have hfar : other.Nonempty := by
    have hnot : ¬ D.cuts.decomposition.portal a ⊆ R.portals ∪ S := by
      intro h
      have hlow := Set.ncard_le_ncard h
      have hup := Set.ncard_union_le R.portals S
      rw [D.portal_ncard a] at hlow
      rw [R.ncard_portals] at hup
      omega
    obtain ⟨x, hx, hn⟩ := Set.not_subset.mp hnot
    refine ⟨x, ?_⟩
    rintro (hk | hps)
    · exact hk.2 (Or.inl (D.advancingSection_inter_left hab.le ρ hρ hadv ⟨hk.1, hx⟩))
    · exact hn hps
  have hsep : (K ∪ other)ᶜ ⊆ R.portals ∪ S := by
    intro x hx
    by_contra hn
    exact hx (Or.inr (by rintro (hk | hps); exact hx (Or.inl hk); exact hn hps))
  have hlo := hG.2 K other hK hfar
    (Set.disjoint_left.mpr (fun _ hx hy => hy (Or.inl hx))) (by
      intro x hx y hy hxy
      rcases D.advancingSection_closed hab.le ρ hρ hadv hclose hx.1 hx.2 hxy with hv | hv
      · by_cases hp : y ∈ R.portals
        · exact hy (Or.inr (Or.inl hp))
        · exact hy (Or.inl ⟨hv, hp⟩)
      · exact hy (Or.inr (Or.inr hv)))
  have hcard := hlo.trans ((Set.ncard_le_ncard hsep).trans (Set.ncard_union_le R.portals S))
  rw [R.ncard_portals] at hcard
  omega



/-- Stationary-free supports in slabs separated by a nonempty gap are
disjoint. -/
theorem Homogeneous.support_disjoint_of_gap {D : RailDecomp G q (n + 1)}
    (hD : D.Homogeneous) {a b c d : Fin (n + 1)} (hgap : b < c) {A B : Set V}
    (hA : A ⊆ D.cuts.slab a b) (hB : B ⊆ D.cuts.slab c d)
    (hAS : Disjoint A D.stationaryVertices) (hBS : Disjoint B D.stationaryVertices) :
    Disjoint A B :=
  (slabs_inter_disjoint_off_stationary hD hgap).mono
    (show A ⊆ D.cuts.slab a b \ D.stationaryVertices from
      fun _ hx => ⟨hA hx, Set.disjoint_left.mp hAS hx⟩)
    (show B ⊆ D.cuts.slab c d \ D.stationaryVertices from
      fun _ hx => ⟨hB hx, Set.disjoint_left.mp hBS hx⟩)

/-- Put the three stationary reserve blocks and the two side blocks
in actual intervals of the homogeneous rail decomposition. The last
interval on the left and the right interval touch the middle slab at
its corresponding portals. -/
theorem Homogeneous.section_flanks {D : RailDecomp G q (n + 1)} (hD : D.Homogeneous)
    {a b d : Fin (n + 1)} (hab : a < b) (hbd : b < d)
    (ρ : Fin k → Fin q) (hρ : Function.Injective ρ) (hmoving : ∀ i, ¬ D.Stationary (ρ i))
    (J : SimpleGraph (Fin k)) (hJ : J.Connected) (j : Fin n)
    (hJadj : ∀ ⦃r s⦄, J.Adj r s →
      D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ r) (ρ s))
    (lo hi : Fin 4 → Fin (n + 1)) (hlen : ∀ i, lo i < hi i)
    (hgap : ∀ {i l : Fin 4}, i < l → hi i < lo l) (hend : hi 3 = a) :
    Nonempty (SectionFlanks
      (D.asSectionRailBoundary hab.le ρ hρ (fun i => neq_of_not_stationary hD hab (hmoving i)))
      (D.advancingSectionStationary hab.le ρ)) := by
  classical
  let hadv := fun i => neq_of_not_stationary hD hab (hmoving i)
  let R := D.asSectionRailBoundary hab.le ρ hρ hadv
  let S := D.advancingSectionStationary hab.le ρ
  have hS : S ⊆ D.stationaryVertices := D.advancingSectionStationary_subset hab.le ρ
  have hit (x : V) (hx : x ∈ S) : ∃ (i : Fin k) (r : Fin q),
      D.Stationary r ∧ D.contact 0 r = x ∧
      D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) (ρ i) r := by
    change x ∈ D.advancingSectionStationary hab.le ρ at hx
    rw [D.advancingSectionStationary_eq_fine hab.le ρ hD hab j] at hx
    obtain ⟨r, hr, he, i, he'⟩ := hx
    exact ⟨i, r, hr, he, he'⟩
  have blockExists (i : Fin 4) :=
    hD.connected_sight_block (hlen i) j ρ J hJ hmoving (fun _ _ h => hJadj h) hit
  choose box hbox harea hcontains havoids hsees using blockExists
  obtain ⟨Y, hY, hYarea, hYcontains, hYavoids, hYsees⟩ :=
    hD.connected_sight_block hbd j ρ J hJ hmoving (fun _ _ h => hJadj h) hit
  have hleftArea : box 3 ⊆ D.cuts.slab (lo 3) a := by rw [← hend]; exact harea 3
  have hRarea : R.vertices ⊆ D.cuts.slab a b := D.advancingSectionVertices_within hab.le ρ
  have hRavoid : Disjoint R.vertices D.stationaryVertices :=
    D.advancingSectionVertices_avoids_stationary hab.le ρ hmoving
  have hpreceding (i : Fin 3) : i.castSucc < (3 : Fin 4) := i.isLt
  refine ⟨{
    left := box 3
    right := Y
    reserve := fun i => box i.castSucc
    left_connected := hbox 3
    right_connected := hY
    reserve_connected := fun i => hbox i.castSucc
    left_portal := ?_
    right_portal := ?_
    left_meets := ?_
    right_meets := ?_
    separated := hD.support_disjoint_of_gap hab hleftArea hYarea (havoids 3) hYavoids
    reserve_disjoint := ?_
    reserve_avoids := ?_
    stationary_avoids := ?_
    left_sees := hsees 3
    right_sees := hYsees
    reserve_sees := fun i => hsees i.castSucc }⟩
  · rintro x ⟨i, rfl⟩
    have hp := hcontains 3 i ((D.route (hlen 3).le (ρ i)).end_mem_support)
    simpa only [R, asSectionRailBoundary, hend] using hp
  · rintro x ⟨i, rfl⟩
    exact hYcontains i (D.route hbd.le (ρ i)).start_mem_support
  · rintro x ⟨hx, hxR⟩
    have hp : x ∈ D.cuts.decomposition.portal a :=
      D.cuts.decomposition_portal a ▸ ⟨(hleftArea hx).2, (hRarea hxR).1⟩
    exact D.advancingSection_inter_left hab.le ρ hρ hadv ⟨hxR, hp⟩
  · rintro x ⟨hx, hxR⟩
    have hp : x ∈ D.cuts.decomposition.portal b :=
      D.cuts.decomposition_portal b ▸ ⟨(hRarea hxR).2, (hYarea hx).1⟩
    exact D.advancingSection_inter_right hab.le ρ hρ hadv ⟨hxR, hp⟩
  · intro i l hne
    have hdisj {i l : Fin 3} (h : i < l) : Disjoint (box i.castSucc) (box l.castSucc) :=
      hD.support_disjoint_of_gap (hgap (show i.castSucc < l.castSucc from h))
        (harea _) (harea _) (havoids _) (havoids _)
    exact (lt_or_gt_of_ne hne).elim hdisj (fun h => (hdisj h).symm)
  · intro i
    have hg := hgap (hpreceding i)
    have hla : lo 3 < a := hend ▸ hlen 3
    exact ((hD.support_disjoint_of_gap (hg.trans hla) (harea _) hRarea (havoids _) hRavoid).union_right
      (hD.support_disjoint_of_gap hg (harea _) (harea 3) (havoids _) (havoids 3))).union_right
      (hD.support_disjoint_of_gap ((hg.trans hla).trans hab) (harea _) hYarea (havoids _) hYavoids)
  · apply Set.disjoint_left.mpr
    intro x hx hxS
    rcases hx with (hx | hx) | hx
    · exact Set.disjoint_left.mp (havoids 3) hx (hS hxS)
    · exact Set.disjoint_left.mp hYavoids hx (hS hxS)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact Set.disjoint_left.mp (havoids i.castSucc) hi (hS hxS)

end RailDecomp

end Paper2
