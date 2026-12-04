module

public import Paper2.ClawDrawing

/-! Bridge stability of the actual augmented claw pages. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set SectionRailBoundary ClawAugmentation

variable {V : Type} {G : SimpleGraph V} {m q n : ℕ}
variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a < b}

namespace SectionRailBoundary

theorem same_rail_edge_used_of_stable {k : ℕ} (R : SectionRailBoundary G k)
    (stable : R.inducedLinkage.StableBridges) {i : Fin k} {x y : V}
    (hx : x ∈ R.rail i) (hy : y ∈ R.rail i) (e : G.Adj x y) :
    s(x,y) ∈ (R.walk i).edgeSet := by
  by_contra he
  let u : R.vertices := ⟨x, R.within i hx⟩
  let v : R.vertices := ⟨y, R.within i hy⟩
  have hu := (R.induced_rail_iff i u).mpr hx
  have hv := (R.induced_rail_iff i v).mpr hy
  have unused (j : Fin k) : s(u,v) ∉ (R.inducedLinkage.path j).edgeSet := by
    intro h
    have h' := (R.induced_edge_iff j u v).mp h
    have hx' := (R.walk j).fst_mem_support_of_mem_edges h'
    by_cases hji : j = i
    · exact he (hji ▸ h')
    · exact Set.disjoint_left.mp (R.disjoint hji) hx' hx
  let B : R.inducedLinkage.Bridge := .edge u v e
    (R.inducedLinkage.rail_subset i hu) (R.inducedLinkage.rail_subset i hv) unused
  exact stable i B ⟨u, Or.inl rfl⟩ (by
    rintro z (rfl | hz)
    · exact hu
    · obtain rfl := Set.mem_singleton_iff.mp hz
      exact hv)

end SectionRailBoundary

namespace ClawAugmentation

theorem dummy_edge_used (G : SimpleGraph V) (f : Fin m ↪ V)
    (k : ℕ) (hk : k ≤ m) {d e : Fin (m + 1)} (hde : d.val + 1 = e.val)
    (he : e.val ≤ k) : s(Sum.inr d, Sum.inr e) ∈ (dummyWalk G f k hk).edgeSet := by
  induction k with
  | zero => omega
  | succ k ih =>
    rw [dummyWalk, Walk.edgeSet_concat]
    rcases Nat.lt_or_eq_of_le he with lt | heq
    · exact Or.inr (ih (Nat.le_of_succ_le hk) (Nat.le_of_lt_succ lt))
    · have eqd : d = ⟨k, by omega⟩ := Fin.ext (by change d.val = k; omega)
      have eqe : e = ⟨k + 1, by omega⟩ := Fin.ext heq
      exact Or.inl (by rw [eqd, eqe])

end ClawAugmentation

namespace IsolatedRailClaw

variable (C : IsolatedRailClaw D hab) (i : Fin 3) (f : Fin m ↪ V) (hm : 0 < m)

local notation "R" => C.augmentedBoundary i f hm

theorem offRail_of_augmentedOffRail {x : V ⊕ Fin (m + 1)} (hx : x ∈ (R).vertices \ (R).rails) :
    ∃ y ∈ C.page i, y ∈ D.slabOffRails hab.le ∧ Sum.inl y = x := by
  cases x with
  | inr d =>
    have hd : Sum.inr d ∈ (R).rail 0 := by
      change Sum.inr d ∈ walkVertices (dummyWalk G f m le_rfl)
      rw [dummyWalk_vertices]
      exact mem_range_self d
    exact (hx.2 ((R).rail_subset_rails 0 hd)).elim
  | inl y =>
    have hpage := (C.real_mem_augmentedBoundary i f hm).mp hx.1
    refine ⟨y, hpage, ⟨D.advancingSectionVertices_within hab.le C.label (C.page_subset_carrier i hpage), ?_⟩, rfl⟩
    intro hrail
    rcases hpage with (hs | hl) | ho
    · exact hx.2 ((R).rail_subset_rails 1 ((C.augmented_spine i f hm).symm ▸ mem_image_of_mem _ hs))
    · exact hx.2 ((R).rail_subset_rails 2 ((C.augmented_leaf i f hm).symm ▸ mem_image_of_mem _ hl))
    · obtain ⟨B, hB⟩ := mem_iUnion.mp ho
      obtain ⟨_, v, _, rfl⟩ := mem_iUnion.mp hB
      exact v.property.2 hrail

theorem augmented_offRail_of_offRail {x : V} (hx : x ∈ D.slabOffRails hab.le) :
    Sum.inl x ∉ (R).rails := by
  intro hr
  obtain ⟨j, hj⟩ := mem_iUnion.mp hr
  revert hj
  refine Fin.cases (fun hj => ?_) (fun j hj => ?_) j
  · change Sum.inl x ∈ walkVertices (dummyWalk G f m le_rfl) at hj
    rw [dummyWalk_vertices] at hj
    obtain ⟨d, he⟩ := hj
    cases he
  · obtain ⟨v, hv, he⟩ := C.augmented_real_rail i f hm j ▸ hj
    exact D.outside_on_rail hab.le hx (C.realLabel i j) (Sum.inl_injective he ▸ hv)

theorem bridge_attached_to_page_leaf_of_mem {x : D.slabOffRails hab.le} (hx : x.val ∈ C.page i) :
    RailDecomp.SlabBridge.attaches (hab := hab.le)
      ((G.induce (D.slabOffRails hab.le)).connectedComponentMk x) (C.label i.succ) := by
  rcases hx with (hs | hl) | ho
  · exact (D.outside_on_rail hab.le x.property (C.label 0) hs).elim
  · exact (D.outside_on_rail hab.le x.property (C.label i.succ) hl).elim
  · obtain ⟨B, hB⟩ := mem_iUnion.mp ho
    obtain ⟨hatt, v, hv, he⟩ := mem_iUnion.mp hB
    have he' : v = x := Subtype.ext he
    have hB' : (G.induce (D.slabOffRails hab.le)).connectedComponentMk x = B := he' ▸ hv
    exact hB'.symm ▸ hatt

theorem leaf_bridge_has_spine (stable : C.hostBoundary.inducedLinkage.StableBridges)
    (B : D.SlabBridge hab.le) (hB : B.attaches (C.label i.succ)) : B.attaches (C.label 0) := by
  obtain ⟨r, hr, hatt⟩ := C.bridge_has_other_attachment stable B i.succ hB
  revert hr hatt
  refine Fin.cases (fun _ h => h) (fun r hn h => ?_) r
  have hir : i ≠ r := fun h => hn (congrArg Fin.succ h.symm)
  exact (C.independent hir (RailDecomp.SlabBridge.bridgeAdjacent hB h
    (fun e => hir (Fin.succ_injective _ (C.label.injective e))))).elim

theorem augmented_same_rail_edge_used (stable : C.hostBoundary.inducedLinkage.StableBridges)
    {j : Fin 3} {x y : V ⊕ Fin (m + 1)} (hx : x ∈ (R).rail j) (hy : y ∈ (R).rail j)
    (e : (graph G f).Adj x y) : s(x,y) ∈ ((R).walk j).edgeSet := by
  revert hx hy
  refine Fin.cases (fun hx hy => ?_) (fun j hx hy => ?_) j
  · change x ∈ walkVertices (dummyWalk G f m le_rfl) at hx
    change y ∈ walkVertices (dummyWalk G f m le_rfl) at hy
    rw [dummyWalk_vertices] at hx hy
    obtain ⟨d, rfl⟩ := hx
    obtain ⟨d', rfl⟩ := hy
    change d.val + 1 = d'.val ∨ d'.val + 1 = d.val at e
    rcases e with e | e
    · exact dummy_edge_used G f m le_rfl e (Nat.le_of_lt_succ d'.isLt)
    · rw [Sym2.eq_swap]
      exact dummy_edge_used G f m le_rfl e (Nat.le_of_lt_succ d.isLt)
  · obtain ⟨u, hu, rfl⟩ := C.augmented_real_rail i f hm j ▸ hx
    obtain ⟨v, hv, rfl⟩ := C.augmented_real_rail i f hm j ▸ hy
    have he : G.Adj u v := e
    have used := C.hostBoundary.same_rail_edge_used_of_stable stable hu hv he
    change s(Sum.inl u, Sum.inl v) ∈ ((D.route hab.le (C.realLabel i j)).map (realHom G f)).edgeSet
    rw [Walk.edgeSet_map]
    exact ⟨s(u,v), used, rfl⟩

theorem augmented_stable (hostStable : C.hostBoundary.inducedLinkage.StableBridges) :
    (R).inducedLinkage.StableBridges := by
  classical
  intro j B nonempty contained
  cases B with
  | edge x y e hx hy unused =>
    have hxr := ((R).induced_rail_iff j x).mp (contained (Or.inl rfl))
    have hyr := ((R).induced_rail_iff j y).mp (contained (Or.inr rfl))
    exact unused j (((R).induced_edge_iff j x y).mpr (C.augmented_same_rail_edge_used i f hm hostStable hxr hyr e))
  | component S hS =>
    obtain ⟨r, ⟨u, hu, huAdj⟩, _⟩ := nonempty
    have real (x : S) := C.offRail_of_augmentedOffRail i f hm
      ⟨x.val.property, fun h => hS.subset x.property (((R).induced_vertices_iff x.val).mpr h)⟩
    choose val page off eq using real
    let F : ((graph G f).induce (R).vertices).induce S →g G.induce (D.slabOffRails hab.le) :=
      ⟨fun x => ⟨val x, off x⟩, fun {x y} h => by
        change G.Adj (val x) (val y)
        change (graph G f).Adj x.val.val y.val.val at h
        rw [← eq x, ← eq y] at h
        exact h⟩
    let x₀ : S := ⟨u, hu⟩
    let B : D.SlabBridge hab.le := (G.induce (D.slabOffRails hab.le)).connectedComponentMk (F x₀)
    have hB : B.attaches (C.label i.succ) :=
      C.bridge_attached_to_page_leaf_of_mem i (x := F x₀) (page x₀)
    let aug (x : B.supp) : (R).vertices :=
      ⟨Sum.inl x.val.val, (C.real_mem_augmentedBoundary i f hm).mpr (C.mem_offRail_page hB x.property)⟩
    have avoid (x : B.supp) : aug x ∉ (R).inducedLinkage.vertices :=
      fun h => C.augmented_offRail_of_offRail i f hm x.val.property (((R).induced_vertices_iff _).mp h)
    have az : aug ⟨F x₀, ConnectedComponent.connectedComponentMk_mem⟩ = u := Subtype.ext (eq x₀)
    have back (x : B.supp) : aug x ∈ S := by
      let hom : B.toSimpleGraph →g (graph G f).induce (R).vertices := ⟨aug, fun h => h⟩
      have step {v w : B.supp} (p : B.toSimpleGraph.Walk v w) : aug v ∈ S → aug w ∈ S := by
        induction p with
        | nil => exact id
        | cons e p ih =>
          intro hu
          exact ih (hS.closed hu (avoid _) (hom.map_adj e))
      obtain ⟨p⟩ := B.connected_toSimpleGraph.preconnected
        (⟨F x₀, ConnectedComponent.connectedComponentMk_mem⟩ : B.supp) x
      exact step p (az.symm ▸ hu)
    have attach (j : Fin 2) (h : B.attaches (C.realLabel i j)) :
        ∃ x ∈ ((RailLinkage.Bridge.component S hS :
            (R).inducedLinkage.Bridge).attachments), x ∈ (R).inducedLinkage.rail j.succ := by
      obtain ⟨x, hx, v, hv, he⟩ := h
      have xr : Sum.inl x ∈ (R).rail j.succ := (C.augmented_real_rail i f hm j).symm ▸ mem_image_of_mem _ hx
      let u : (R).vertices := ⟨Sum.inl x, (R).within j.succ xr⟩
      have hu := ((R).induced_rail_iff j.succ u).mpr xr
      exact ⟨u, ⟨⟨aug ⟨v,hv⟩, back ⟨v,hv⟩, he⟩, (R).inducedLinkage.rail_subset _ hu⟩, hu⟩
    obtain ⟨u, hu, hu₁⟩ := attach 0 (C.leaf_bridge_has_spine i hostStable B hB)
    obtain ⟨v, hv, hv₂⟩ := attach 1 hB
    have e₁ : j = 1 := by
      by_contra h
      exact Set.disjoint_left.mp ((R).inducedLinkage.disjoint h) (contained hu) hu₁
    have e₂ : j = 2 := by
      by_contra h
      exact Set.disjoint_left.mp ((R).inducedLinkage.disjoint h) (contained hv) hv₂
    exact (by decide : (1 : Fin 3) ≠ 2) (e₁.symm.trans e₂)

/-- Draw the augmented real page using the genuine published strip lemma
and exclusions about the original four rails. -/
theorem draw_page [Finite V] (input : KNTWbdtw_2_3) (hG : IsSevenConnected G)
    (hmarks : range f = C.marks i)
    (horder : ∀ ⦃j k : Fin m⦄, j < k → (R).Before 1 (.inl (f j)) (.inl (f k)))
    (stable : C.hostBoundary.inducedLinkage.StableBridges)
    (noRealTwist : ∀ P Q : C.hostBoundary.RailPath 0 i.succ,
      Disjoint (walkVertices P.walk) (walkVertices Q.walk) →
      C.hostBoundary.Before 0 P.start Q.start → C.hostBoundary.Before i.succ Q.finish P.finish → False)
    (noTunnel : ∀ j : Fin 3, i ≠ j → ¬ C.hostBoundary.HasTunnel (clawTunnelOrder j i)) :
    Nonempty (R).DiscDrawing :=
  C.draw_augmentedPage i f hm input hG hmarks horder
    (C.augmented_stable i f hm stable) stable noRealTwist noTunnel

end IsolatedRailClaw

end Paper2
