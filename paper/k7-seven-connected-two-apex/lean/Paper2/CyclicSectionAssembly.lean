module

public import Paper2.CylindricalPortion

/-! Assembly of consecutive advancing sections in the ambient graph. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ}

namespace RailDecomp

/-- Closure within a slab also applies to an edge incident with a portal.
The adjacent vertex is assumed to lie in the same slab. -/
theorem advancingSection_closed_in_slab
    (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)}
    (hab : a ≤ b) (ρ : Fin t → Fin q)
    (hclose : ∀ i r, D.BridgeAdjacent hab (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    {x y : V} (hx : x ∈ D.advancingSectionVertices hab ρ) (hyslab : y ∈ D.cuts.slab a b)
    (hxy : G.Adj x y) :
    y ∈ D.advancingSectionVertices hab ρ ∪ D.advancingSectionStationary hab ρ := by
  have railFromAdj {r i} (hy : y ∈ walkVertices (D.route hab r))
      (hbr : D.BridgeAdjacent hab (ρ i) r) :
      y ∈ D.advancingSectionVertices hab ρ ∪ D.advancingSectionStationary hab ρ := by
    rcases hclose i r hbr with ⟨j, rfl⟩ | hstat
    · exact Or.inl (D.rail_in_advancingSection hab ρ j hy)
    · have he : y = D.contact 0 r := by
        change y ∈ {x | x ∈ (D.route hab r).support} at hy
        rw [D.stationary_route_support hab hstat] at hy
        exact hy
      exact Or.inr ⟨r, hstat, he.symm, i, hbr⟩
  by_cases hy : y ∈ D.slabRails hab
  · obtain ⟨r, hr⟩ := mem_iUnion.mp hy
    by_cases hrρ : r ∈ range ρ
    · obtain ⟨i, rfl⟩ := hrρ
      exact Or.inl (D.rail_in_advancingSection hab ρ i hr)
    · have hne (i : Fin t) : ρ i ≠ r := fun he => hrρ ⟨i, he⟩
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

end RailDecomp

namespace AdvancingSections

variable (D : RailDecomp G q (n + 1)) (ρ : Fin t → Fin q)

def endpoints (j : Fin (n + 1)) : Set V := range fun i => D.contact j (ρ i)

def carrier (i : Fin n) : Set V :=
  D.advancingSectionVertices (show i.castSucc ≤ i.succ from Nat.le_succ _) ρ

theorem carrier_slab (i : Fin n) : carrier D ρ i ⊆ D.cuts.slab i.castSucc i.succ :=
  D.advancingSectionVertices_within _ ρ

theorem left_subset (i : Fin n) : endpoints D ρ i.castSucc ⊆ carrier D ρ i := by
  rintro x ⟨r, rfl⟩
  exact D.rail_in_advancingSection _ ρ r
    (D.contact_mem_route le_rfl (show i.castSucc ≤ i.succ from Nat.le_succ _) (ρ r))

theorem right_subset (i : Fin n) : endpoints D ρ i.succ ⊆ carrier D ρ i := by
  rintro x ⟨r, rfl⟩
  exact D.rail_in_advancingSection _ ρ r
    (D.contact_mem_route (show i.castSucc ≤ i.succ from Nat.le_succ _) le_rfl (ρ r))

theorem carrier_portal {i : Fin n} {j : Fin (n + 1)}
    (ha : i.castSucc ≤ j) (hb : j ≤ i.succ) {x : V}
    (hx : x ∈ carrier D ρ i) (hp : x ∈ D.cuts.decomposition.portal j) :
    x ∈ endpoints D ρ j := by
  obtain ⟨r, hr⟩ := D.rail_mem_of_advancingSection _ ρ hx
    (D.slabRails_contains_portal _ ha hb hp)
  exact ⟨r, (D.contact_unique j (ρ r) x (D.route_support _ (ρ r) hr) hp).symm⟩

variable {D ρ} (hD : D.Homogeneous) (hmoving : ∀ i, ¬ D.Stationary (ρ i))

include hD hmoving in
theorem endpoints_disjoint {a b : Fin (n + 1)} (hab : a ≠ b) :
    Disjoint (endpoints D ρ a) (endpoints D ρ b) := by
  apply Set.disjoint_left.mpr
  rintro x ⟨r, rfl⟩ ⟨s, he⟩
  have hrs : ρ r = ρ s := by
    by_contra hne
    have hs := (D.contact_mem b (ρ s)).1
    change D.contact b (ρ s) = D.contact a (ρ r) at he
    rw [he] at hs
    exact Set.disjoint_left.mp (D.disjoint hne) (D.contact_mem a (ρ r)).1 hs
  rcases lt_or_gt_of_ne hab with h | h
  · exact D.neq_of_not_stationary hD h (hmoving r) (he.symm.trans (congrArg (D.contact b) hrs).symm)
  · exact D.neq_of_not_stationary hD h (hmoving r) ((congrArg (D.contact b) hrs).trans he)

include hD hmoving in
theorem carrier_avoids_other_slab {i j : Fin n} (h : i.succ < j.castSucc) :
    Disjoint (carrier D ρ i) (D.cuts.slab j.castSucc j.succ \ D.stationaryVertices) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp (D.slabs_inter_disjoint_off_stationary hD h)
    ⟨carrier_slab D ρ i hx,
      Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary _ ρ hmoving) hx⟩ hy

include hD hmoving in
theorem carrier_of_slab {i j : Fin n} {x : V}
    (hx : x ∈ carrier D ρ i) (hj : x ∈ D.cuts.slab j.castSucc j.succ) :
    x ∈ carrier D ρ j := by
  have hxs := carrier_slab D ρ i hx
  have hstat := Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary _ ρ hmoving) hx
  rcases lt_trichotomy i j with h | rfl | h
  · have hle : i.succ ≤ j.castSucc := h
    rcases hle.eq_or_lt with he | hgap
    · have hp : x ∈ D.cuts.decomposition.portal i.succ := by
        rw [D.cuts.decomposition_portal]
        exact ⟨hxs.2, he ▸ hj.1⟩
      exact left_subset D ρ j (he ▸ carrier_portal D ρ (Nat.le_succ _) le_rfl hx hp)
    · exact (Set.disjoint_left.mp (carrier_avoids_other_slab hD hmoving hgap) hx ⟨hj, hstat⟩).elim
  · exact hx
  · have hle : j.succ ≤ i.castSucc := h
    rcases hle.eq_or_lt with he | hgap
    · have hp : x ∈ D.cuts.decomposition.portal i.castSucc := by
        rw [D.cuts.decomposition_portal]
        exact ⟨he ▸ hj.2, hxs.1⟩
      exact right_subset D ρ j (he.symm ▸ carrier_portal D ρ le_rfl (Nat.le_succ _) hx hp)
    · exact (Set.disjoint_left.mp (D.slabs_inter_disjoint_off_stationary hD hgap)
        ⟨hj, hstat⟩ ⟨hxs, hstat⟩).elim

theorem carrier_inter_consecutive {i j : Fin n} (he : i.succ = j.castSucc) :
    carrier D ρ i ∩ carrier D ρ j = endpoints D ρ i.succ := by
  ext x
  constructor
  · intro hx
    have hp : x ∈ D.cuts.decomposition.portal i.succ := by
      rw [D.cuts.decomposition_portal]
      exact ⟨(carrier_slab D ρ i hx.1).2, he ▸ (carrier_slab D ρ j hx.2).1⟩
    exact carrier_portal D ρ (Nat.le_succ _) le_rfl hx.1 hp
  · intro hx
    exact ⟨right_subset D ρ i hx, left_subset D ρ j (he ▸ hx)⟩

include hD hmoving in
theorem carrier_disjoint_of_gap {i j : Fin n} (h : i.succ < j.castSucc) :
    Disjoint (carrier D ρ i) (carrier D ρ j) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  exact Set.disjoint_left.mp (carrier_avoids_other_slab hD hmoving h) hx
    ⟨carrier_slab D ρ j hy,
      Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary _ ρ hmoving) hy⟩

/-- A portal edge shared by two sections belongs to the section on its left. -/
def layer (D : RailDecomp G q (n + 1)) (ρ : Fin t → Fin q) (i : Fin n) : G.Subgraph where
  verts := carrier D ρ i
  Adj x y := G.Adj x y ∧ x ∈ carrier D ρ i ∧ y ∈ carrier D ρ i ∧
    ¬ (0 < i.val ∧ x ∈ endpoints D ρ i.castSucc ∧ y ∈ endpoints D ρ i.castSucc)
  adj_sub h := h.1
  edge_vert h := h.2.1
  symm.symm _ _ h := ⟨h.1.symm, h.2.2.1, h.2.1, fun hx => h.2.2.2 ⟨hx.1, hx.2.2, hx.2.1⟩⟩

include hD hmoving in
theorem layer_edge_owner {i j : Fin n} {x y : V}
    (hi : (layer D ρ i).Adj x y) (hj : (layer D ρ j).Adj x y) : i = j := by
  have ordered {i j : Fin n} (h : i < j) (hi : (layer D ρ i).Adj x y)
      (hj : (layer D ρ j).Adj x y) : False := by
    have hle : i.succ ≤ j.castSucc := h
    rcases hle.eq_or_lt with he | hgap
    · have hx : x ∈ endpoints D ρ i.succ := carrier_inter_consecutive he ▸ ⟨hi.2.1, hj.2.1⟩
      have hy : y ∈ endpoints D ρ i.succ := carrier_inter_consecutive he ▸ ⟨hi.2.2.1, hj.2.2.1⟩
      exact hj.2.2.2 ⟨Nat.zero_lt_of_lt h, he ▸ hx, he ▸ hy⟩
    · exact Set.disjoint_left.mp (carrier_disjoint_of_gap hD hmoving hgap) hi.2.1 hj.2.1
  rcases lt_trichotomy i j with h | h | h
  · exact (ordered h hi hj).elim
  · exact h
  · exact (ordered h hj hi).elim

include hD hmoving in
theorem edge_of_common_carrier {i : Fin n} {x y : V}
    (hx : x ∈ carrier D ρ i) (hy : y ∈ carrier D ρ i) (hxy : G.Adj x y) :
    ∃ j : Fin n, (layer D ρ j).Adj x y := by
  by_cases h : 0 < i.val ∧ x ∈ endpoints D ρ i.castSucc ∧ y ∈ endpoints D ρ i.castSucc
  · let j : Fin n := ⟨i.val - 1, by have := i.isLt; omega⟩
    have he : j.succ = i.castSucc := Fin.ext (by change i.val - 1 + 1 = i.val; have := h.1; omega)
    refine ⟨j, hxy, right_subset D ρ j (he.symm ▸ h.2.1),
      right_subset D ρ j (he.symm ▸ h.2.2), fun h' => ?_⟩
    exact Set.disjoint_left.mp (endpoints_disjoint hD hmoving
      (show j.castSucc ≠ j.succ from ne_of_lt (Nat.lt_succ_self _)))
      h'.2.1 (he.symm ▸ h.2.1)
  · exact ⟨i, hxy, hx, hy, h⟩

def ends (D : RailDecomp G q (n + 1)) (ρ : Fin t → Fin q) : Set V :=
  endpoints D ρ 0 ∪ endpoints D ρ (Fin.last n)

def exterior (D : RailDecomp G q (n + 1)) (ρ : Fin t → Fin q) (S : Set V) : G.Subgraph :=
  (⊤ : G.Subgraph).induce (Sᶜ \ ((⋃ i, carrier D ρ i) \ ends D ρ))

include hD hmoving in
theorem layer_belongs_to_exterior_or_core (hn : 0 < n) {S : Set V}
    (hS : S ⊆ D.stationaryVertices)
    (hclose : ∀ (i : Fin n) r s,
      D.BridgeAdjacent (show i.castSucc ≤ i.succ from Nat.le_succ _) (ρ r) s →
        s ∈ range ρ ∨ D.Stationary s)
    (hcover : ∀ (i : Fin n),
      D.advancingSectionStationary (show i.castSucc ≤ i.succ from Nat.le_succ _) ρ ⊆ S) :
    (⨆ i, layer D ρ i) ⊔ exterior D ρ S = (⊤ : G.Subgraph).induce Sᶜ := by
  classical
  have hcore {x : V} (hx : x ∈ ⋃ i, carrier D ρ i) : x ∉ S := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact fun hs => Set.disjoint_left.mp (D.advancingSectionVertices_avoids_stationary _ ρ hmoving)
      hi (hS hs)
  have hnear {x : V} (hx : x ∈ ⋃ i, carrier D ρ i) :
      x ∈ D.cuts.slab 0 (Fin.last n) := by
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact D.cuts.slab_mono (Fin.zero_le _) (Fin.le_last _) (carrier_slab D ρ i hi)
  have hfirst {x : V} (hx : x ∈ ⋃ i, carrier D ρ i)
      (hp : x ∈ D.cuts.decomposition.portal 0) : x ∈ ends D ρ := by
    let j : Fin n := ⟨0, hn⟩
    have h := hnear hx
    have hxs : x ∈ D.cuts.slab j.castSucc j.succ := by
      rw [D.cuts.decomposition_portal] at hp
      exact ⟨h.1, D.cuts.left_mono (Fin.zero_le _) hp.1⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Or.inl (carrier_portal D ρ le_rfl (Nat.le_succ _)
      (carrier_of_slab hD hmoving hi hxs) hp)
  have hlast {x : V} (hx : x ∈ ⋃ i, carrier D ρ i)
      (hp : x ∈ D.cuts.decomposition.portal (Fin.last n)) : x ∈ ends D ρ := by
    let j : Fin n := ⟨n - 1, by omega⟩
    have hj : j.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
    have h := hnear hx
    have hxs : x ∈ D.cuts.slab j.castSucc j.succ := by
      rw [D.cuts.decomposition_portal] at hp
      exact ⟨D.cuts.right_anti (Fin.le_last _) hp.2, hj ▸ h.2⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx
    exact Or.inr (hj ▸ carrier_portal D ρ (Nat.le_succ _) le_rfl
      (carrier_of_slab hD hmoving hi hxs) (hj.symm ▸ hp))
  have assign {x y : V} (hx : x ∈ (⋃ i, carrier D ρ i) \ ends D ρ)
      (hy : y ∉ S) (he : G.Adj x y) : ∃ i, (layer D ρ i).Adj x y := by
    have hs := hnear hx.1
    have hys := D.cuts.slab_contains_neighbour hs
      (fun hp => hx.2 (hfirst hx.1 hp)) (fun hp => hx.2 (hlast hx.1 hp)) he
    have hlong : (0 : Fin (n + 1)) < Fin.last n := hn
    obtain ⟨j, _, _, hxj, hyj⟩ := D.cuts.edge_in_fine_slab hlong hs hys he
    obtain ⟨i, hi⟩ := mem_iUnion.mp hx.1
    have hxj' := carrier_of_slab hD hmoving hi hxj
    have hyj' := D.advancingSection_closed_in_slab _ ρ (hclose j) hxj' hyj he
    exact edge_of_common_carrier hD hmoving hxj' (hyj'.resolve_right fun h => hy (hcover j h)) he
  apply Subgraph.ext
  · ext x
    simp only [Subgraph.verts_sup, Subgraph.verts_iSup, layer, exterior, Subgraph.induce_verts]
    change (x ∈ (⋃ i, carrier D ρ i) ∨ x ∉ S ∧ x ∉ (⋃ i, carrier D ρ i) \ ends D ρ)
      ↔ x ∉ S
    exact ⟨fun h => h.elim hcore And.left, fun h => by
      by_cases hc : x ∈ ⋃ i, carrier D ρ i
      · exact Or.inl hc
      · exact Or.inr ⟨h, fun hx => hc hx.1⟩⟩
  · funext x y
    apply propext
    simp only [Subgraph.sup_adj, Subgraph.iSup_adj, exterior, Subgraph.induce_adj, Subgraph.top_adj]
    change ((∃ i, (layer D ρ i).Adj x y) ∨
      (x ∉ S ∧ x ∉ (⋃ i, carrier D ρ i) \ ends D ρ) ∧
        (y ∉ S ∧ y ∉ (⋃ i, carrier D ρ i) \ ends D ρ) ∧ G.Adj x y) ↔ x ∉ S ∧ y ∉ S ∧ G.Adj x y
    constructor
    · rintro (⟨i, hi⟩ | ⟨hx, hy, he⟩)
      · exact ⟨hcore (mem_iUnion.mpr ⟨i, hi.2.1⟩), hcore (mem_iUnion.mpr ⟨i, hi.2.2.1⟩), hi.1⟩
      · exact ⟨hx.1, hy.1, he⟩
    · rintro ⟨hx, hy, he⟩
      by_cases hx' : x ∈ (⋃ i, carrier D ρ i) \ ends D ρ
      · exact Or.inl (assign hx' hy he)
      by_cases hy' : y ∈ (⋃ i, carrier D ρ i) \ ends D ρ
      · obtain ⟨i, hi⟩ := assign hy' hx he.symm
        exact Or.inl ⟨i, hi.symm⟩
      exact Or.inr ⟨⟨hx, hx'⟩, ⟨hy, hy'⟩, he⟩

theorem exterior_inter (hn : 0 < n) (hmoving : ∀ i, ¬ D.Stationary (ρ i))
    {S : Set V} (hS : S ⊆ D.stationaryVertices) :
    (⨆ i, layer D ρ i).verts ∩ (exterior D ρ S).verts = ends D ρ := by
  classical
  have hsub : ends D ρ ⊆ ⋃ i, carrier D ρ i := by
    rintro x (hx | hx)
    · let j : Fin n := ⟨0, hn⟩
      exact mem_iUnion.mpr ⟨j, left_subset D ρ j hx⟩
    · let j : Fin n := ⟨n - 1, by omega⟩
      have hj : j.succ = Fin.last n := Fin.ext (by change n - 1 + 1 = n; omega)
      exact mem_iUnion.mpr ⟨j, right_subset D ρ j (hj.symm ▸ hx)⟩
  ext x
  simp only [Subgraph.verts_iSup, layer, exterior, Subgraph.induce_verts]
  change (x ∈ (⋃ i, carrier D ρ i) ∧ x ∉ S ∧ x ∉ (⋃ i, carrier D ρ i) \ ends D ρ) ↔ x ∈ ends D ρ
  constructor
  · rintro ⟨h, _, he⟩
    by_contra hn
    exact he ⟨h, hn⟩
  · intro hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hsub hx)
    exact ⟨hsub hx, fun hs => Set.disjoint_left.mp
      (D.advancingSectionVertices_avoids_stationary _ ρ hmoving) hi (hS hs), fun hn => hn.2 hx⟩

end AdvancingSections

end Paper2
