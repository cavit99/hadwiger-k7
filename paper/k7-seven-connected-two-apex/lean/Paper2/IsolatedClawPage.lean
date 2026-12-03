module

public import Paper2.ClawPage
public import Paper2.SectionLocality

/-! The real pages of an isolated four-rail claw, with their augmented
three-rail drawings. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {q n : ℕ}
variable {D : RailDecomp G q (n + 1)} {a b : Fin (n + 1)} {hab : a < b}

/-- Rail (0) is the spine. The three leaves have no adjacency to one
another, and the four labels have no outside neighbour, including
stationary labels. -/
structure IsolatedRailClaw (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a < b) where
  label : Fin 4 ↪ Fin q
  advancing : ∀ i, D.contact a (label i) ≠ D.contact b (label i)
  isolated : ∀ i r, D.BridgeAdjacent hab.le (label i) r → r ∈ range label
  independent : ∀ ⦃i j : Fin 3⦄, i ≠ j → ¬ D.BridgeAdjacent hab.le (label i.succ) (label j.succ)

namespace IsolatedRailClaw

variable (C : IsolatedRailClaw D hab)

abbrev spine : Set V := walkVertices (D.route hab.le (C.label 0))

abbrev leaf (i : Fin 3) : Set V := walkVertices (D.route hab.le (C.label i.succ))

abbrev carrier : Set V := D.advancingSectionVertices hab.le C.label

noncomputable abbrev hostBoundary : SectionRailBoundary G 4 :=
  D.asSectionRailBoundary hab.le C.label C.label.injective C.advancing

/-- The shared spine, the indicated leaf, and all off-rail components
attached to that leaf. Stability ensures that each such component also
attaches to the spine. -/
def page (i : Fin 3) : Set V :=
  C.spine ∪ C.leaf i ∪ ⋃ (B : D.SlabBridge hab.le) (_ : B.attaches (C.label i.succ)), Subtype.val '' B.supp

/-- The spine vertices with an edge to a vertex in another page beyond
the common spine. -/
def marks (i : Fin 3) : Set V :=
  {x | x ∈ C.spine ∧ ∃ y ∈ C.carrier, y ∉ C.page i ∧ G.Adj x y}

theorem spine_subset_page (i : Fin 3) : C.spine ⊆ C.page i :=
  subset_union_left.trans subset_union_left

theorem leaf_subset_page (i : Fin 3) : C.leaf i ⊆ C.page i :=
  subset_union_right.trans subset_union_left

theorem page_subset_carrier (i : Fin 3) : C.page i ⊆ C.carrier := by
  rintro x ((hs | hl) | ho)
  · exact D.rail_in_advancingSection hab.le C.label 0 hs
  · exact D.rail_in_advancingSection hab.le C.label i.succ hl
  · obtain ⟨B, hB⟩ := mem_iUnion.mp ho
    obtain ⟨hatt, hx⟩ := mem_iUnion.mp hB
    exact D.bridge_in_advancingSection hab.le C.label ⟨i.succ, hatt⟩ hx

theorem mem_offRail_page {i : Fin 3} {B : D.SlabBridge hab.le} (hB : B.attaches (C.label i.succ))
    {v : D.slabOffRails hab.le} (hv : v ∈ B.supp) : v.val ∈ C.page i :=
  Or.inr (mem_iUnion.mpr ⟨B, mem_iUnion.mpr ⟨hB, v, hv, rfl⟩⟩)

theorem leaf_outside_page {i j : Fin 3} (hij : i ≠ j) {x : V} (hx : x ∈ C.leaf j) :
    x ∉ C.page i := by
  rintro ((hs | hl) | ho)
  · exact Set.disjoint_left.mp
      (D.route_disjoint hab.le hab.le (fun h => Fin.succ_ne_zero j (C.label.injective h))) hx hs
  · exact Set.disjoint_left.mp (D.route_disjoint hab.le hab.le
      (fun h => hij (Fin.succ_injective _ (C.label.injective h).symm))) hx hl
  · obtain ⟨_, hB⟩ := mem_iUnion.mp ho
    obtain ⟨_, v, _, rfl⟩ := mem_iUnion.mp hB
    exact D.outside_on_rail hab.le v.property (C.label j.succ) hx

theorem page_contains_neighbour_of_not_spine {i : Fin 3} {x y : V}
    (hx : x ∈ C.page i) (hxs : x ∉ C.spine) (hy : y ∈ C.carrier) (hxy : G.Adj x y) :
    y ∈ C.page i := by
  rcases hx with (hs | hl) | ho
  · exact (hxs hs).elim
  · rcases hy with hr | ho
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hr
      refine Fin.cases (fun h => C.spine_subset_page i h) (fun j hj => ?_) j hj
      by_cases he : i = j
      · exact C.leaf_subset_page i (he.symm ▸ hj)
      · exact (C.independent he
          (D.bridgeAdjacent_of_rail_edge hab.le (fun eq =>
            he (Fin.succ_injective _ (C.label.injective eq))) hl hj hxy)).elim
    · obtain ⟨B, hB⟩ := mem_iUnion.mp ho
      obtain ⟨_, v, hv, rfl⟩ := mem_iUnion.mp hB
      exact C.mem_offRail_page ⟨x, hl, v, hv, hxy.symm⟩ hv
  · obtain ⟨B, hB⟩ := mem_iUnion.mp ho
    obtain ⟨hatt, u, hu, rfl⟩ := mem_iUnion.mp hB
    rcases hy with hr | hy
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hr
      refine Fin.cases (fun h => C.spine_subset_page i h) (fun j hj => ?_) j hj
      by_cases he : i = j
      · exact C.leaf_subset_page i (he.symm ▸ hj)
      · exact (C.independent he (RailDecomp.SlabBridge.bridgeAdjacent hatt ⟨y, hj, u, hu, hxy⟩ (fun eq =>
          he (Fin.succ_injective _ (C.label.injective eq))))).elim
    · obtain ⟨_, hB'⟩ := mem_iUnion.mp hy
      obtain ⟨_, v, _, rfl⟩ := mem_iUnion.mp hB'
      exact C.mem_offRail_page hatt (B.mem_supp_of_adj_mem_supp hu hxy)

theorem page_contains_neighbour {i : Fin 3} {x y : V} (hx : x ∈ C.page i)
    (hla : ∀ j : Fin 4, x ≠ D.contact a (C.label j))
    (hlb : ∀ j : Fin 4, x ≠ D.contact b (C.label j))
    (hm : x ∉ C.marks i) (hxy : G.Adj x y) : y ∈ C.page i := by
  have hy := D.advancingSection_closed hab.le C.label C.label.injective C.advancing
    (fun j r hr => Or.inl (C.isolated j r hr)) (C.page_subset_carrier i hx)
    (fun h => h.elim (fun ⟨j, hj⟩ => hla j hj.symm) (fun ⟨j, hj⟩ => hlb j hj.symm)) hxy
  have hy' : y ∈ C.carrier := hy.resolve_right (by
    rintro ⟨r, hrs, _, j, hj⟩
    obtain ⟨l, rfl⟩ := C.isolated j r hj
    exact C.advancing l ((hrs a).trans (hrs b).symm))
  by_cases hs : x ∈ C.spine
  · by_contra hn
    exact hm ⟨hs, y, hy', hn, hxy⟩
  · exact C.page_contains_neighbour_of_not_spine hx hs hy' hxy

theorem page_other_endpoints {i : Fin 3} {x : V} (hx : x ∈ C.page i)
    {e : Fin (n + 1)} (ha : a ≤ e) (hb : e ≤ b) {j : Fin 3}
    (h : x = D.contact e (C.label j.succ)) : i = j := by
  by_contra hij
  apply C.leaf_outside_page hij _ hx
  exact h.symm ▸ D.contact_mem_route ha hb (C.label j.succ)

/-- The spine contact of a bridge to a different leaf is an actual
exit mark. The first edge of the bridge witnesses the exit. -/
theorem mark_of_bridge_path {i j : Fin 3} (hij : i ≠ j) {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hu : u ∈ C.spine) (hv : v ∈ C.leaf j)
    (hslab : walkVertices p ⊆ D.cuts.slab a b)
    (hoff : ∀ ⦃x⦄, x ∈ walkVertices p → x ≠ u → x ≠ v → x ∉ D.slabRails hab.le) :
    u ∈ C.marks i := by
  have hvs : v ∉ C.spine := fun h => C.leaf_outside_page hij hv (C.spine_subset_page i h)
  have hlen : 0 < p.length := Walk.not_nil_iff_lt_length.mp (fun h => hvs (h.eq ▸ hu))
  have hcar := D.support_in_advancing_section C.label hab.le p hp (r := 0) (s := j.succ) hu hv hslab hoff
  refine ⟨hu, p.getVert 1, hcar (p.getVert_mem_support 1), ?_, ?_⟩
  · intro h
    have go (k : ℕ) (hk : 0 < k) (hkl : k ≤ p.length) : p.getVert k ∈ C.page i := by
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk0 : k = 0
        · simpa [hk0] using h
        · have hkl' : k < p.length := by omega
          have hs : p.getVert k ∉ C.spine := by
            intro hmem
            have hnu : p.getVert k ≠ u := fun he => hk0 ((hp.getVert_eq_start_iff hkl'.le).mp he)
            have hnv : p.getVert k ≠ v := fun he => hkl'.ne ((hp.getVert_eq_end_iff hkl'.le).mp he)
            exact hoff (p.getVert_mem_support k) hnu hnv (mem_iUnion.mpr ⟨C.label 0, hmem⟩)
          exact C.page_contains_neighbour_of_not_spine (ih (Nat.pos_of_ne_zero hk0) hkl'.le) hs
            (hcar (p.getVert_mem_support (k + 1))) (p.adj_getVert_succ hkl')
    exact C.leaf_outside_page hij hv (p.getVert_length ▸ go p.length hlen le_rfl)
  · simpa using p.adj_getVert_succ (i := 0) hlen

theorem marks_nonempty_of_bridge {i j : Fin 3} (hij : i ≠ j)
    (h : D.BridgeAdjacent hab.le (C.label 0) (C.label j.succ)) : (C.marks i).Nonempty := by
  obtain ⟨_, u, v, p, hp, hu, hv, hslab, hoff⟩ := h
  exact ⟨u, C.mark_of_bridge_path hij p hp hu hv hslab
    (fun {x} hx hu hv hrail => by
      obtain ⟨r, hr⟩ := mem_iUnion.mp hrail
      exact hoff _ hx hu hv r hr)⟩

/-- A stable bridge of the host carrier that meets a rail also meets
some other rail of the same carrier. -/
theorem bridge_has_other_attachment
    (stable : C.hostBoundary.inducedLinkage.StableBridges)
    (B : D.SlabBridge hab.le) (i : Fin 4) (hi : B.attaches (C.label i)) :
    ∃ j : Fin 4, j ≠ i ∧ B.attaches (C.label j) := by
  classical
  let R := C.hostBoundary
  let toHost (x : B.supp) : R.vertices :=
    ⟨x.val.val, D.bridge_in_advancingSection hab.le C.label ⟨i, hi⟩ ⟨x.val, x.property, rfl⟩⟩
  let image := range toHost
  have excludes (u : R.vertices) (hu : u ∈ image) : u ∉ R.inducedLinkage.vertices := by
    rintro h
    obtain ⟨x, rfl⟩ := hu
    obtain ⟨r, hr⟩ := mem_iUnion.mp ((R.induced_vertices_iff _).mp h)
    exact D.outside_on_rail hab.le x.val.property (C.label r) hr
  have hcomp : ComponentOn (G.induce R.vertices) R.inducedLinkage.verticesᶜ image := by
    refine ⟨fun u hu => excludes u hu, ?_, ?_⟩
    · let f : B.toSimpleGraph →g (G.induce R.vertices).induce image :=
        ⟨fun x => ⟨toHost x, mem_range_self x⟩, fun h => h⟩
      apply B.connected_toSimpleGraph.map f
      rintro ⟨_, x, rfl⟩
      exact ⟨x, rfl⟩
    · rintro _ v ⟨x, rfl⟩ hv he
      have hv' : v.val ∈ D.slabOffRails hab.le := by
        refine ⟨D.advancingSectionVertices_within hab.le C.label v.property, ?_⟩
        intro hrail
        obtain ⟨j, hj⟩ := D.rail_mem_of_advancingSection hab.le C.label v.property hrail
        exact hv ((R.induced_vertices_iff v).mpr (mem_iUnion.mpr ⟨j, hj⟩))
      let y : D.slabOffRails hab.le := ⟨v.val, hv'⟩
      exact ⟨⟨y, B.mem_supp_of_adj_mem_supp x.property he⟩, Subtype.ext rfl⟩
  let E : R.inducedLinkage.Bridge := .component image hcomp
  have nonempty : E.attachments.Nonempty := by
    obtain ⟨x, hx, u, hu, he⟩ := hi
    let x' : R.vertices := ⟨x, R.within i hx⟩
    let z : B.supp := ⟨u, hu⟩
    refine ⟨x', ?_⟩
    change x' ∈ railNeighbours (G.induce R.vertices) image ∩ R.inducedLinkage.vertices
    exact ⟨⟨toHost z, mem_range_self (f := toHost) z, he⟩,
      (R.induced_vertices_iff x').mpr (mem_iUnion.mpr ⟨i, hx⟩)⟩
  by_contra! hn
  apply stable i E nonempty
  rintro x ⟨⟨_, ⟨u, rfl⟩, he⟩, hx⟩
  obtain ⟨j, hj⟩ := mem_iUnion.mp ((R.induced_vertices_iff x).mp hx)
  have e : j = i := by
    by_contra hne
    exact hn j hne ⟨x.val, hj, u.val, u.property, he⟩
  exact (R.induced_rail_iff i x).mpr (e ▸ hj)

theorem spine_bridge_has_leaf (stable : C.hostBoundary.inducedLinkage.StableBridges)
    (B : D.SlabBridge hab.le) (hB : B.attaches (C.label 0)) :
    ∃ j : Fin 3, B.attaches (C.label j.succ) := by
  obtain ⟨j, hne, hj⟩ := C.bridge_has_other_attachment stable B 0 hB
  revert hne hj
  exact Fin.cases (fun h => (h rfl).elim) (fun j _ hj => ⟨j, hj⟩) j

/-- Each mark supplies a real bridge path in a different page.
Only its spine end lies on the first page. -/
theorem exit_path_of_mark {i : Fin 3} {u : V} (hu : u ∈ C.marks i)
    (spineBridge : ∀ B : D.SlabBridge hab.le, B.attaches (C.label 0) →
      ∃ j : Fin 3, B.attaches (C.label j.succ)) :
    ∃ (j : Fin 3) (_ : i ≠ j) (P : C.hostBoundary.RailPath 0 j.succ),
      P.start = u ∧ ∀ ⦃x⦄, x ∈ walkVertices P.walk → x ∈ C.page i → x = u := by
  classical
  obtain ⟨hus, y, hy, hyo, e⟩ := hu
  have hr (j : Fin 3) (v : V) (hv : v ∈ C.leaf j) : v ≠ u := by
    intro h
    exact Set.disjoint_left.mp
      (D.route_disjoint hab.le hab.le (fun h => Fin.succ_ne_zero j (C.label.injective h))) hv
      (h.symm ▸ hus)
  rcases hy with hy | hy
  · obtain ⟨j, hy⟩ := mem_iUnion.mp hy
    revert hy
    refine Fin.cases (fun hs => ?_) (fun j hl => ?_) j
    · exact (hyo (C.spine_subset_page i hs)).elim
    · have hij : i ≠ j := fun h => hyo (C.leaf_subset_page i (h.symm ▸ hl))
      have ends {x : V} (hx : x ∈ walkVertices e.toWalk) : x = u ∨ x = y := by
        change x ∈ [u, y] at hx
        simpa using hx
      let P : C.hostBoundary.RailPath 0 j.succ := {
        start := u
        finish := y
        walk := e.toWalk
        path := e.isPath_toWalk
        nontrivial := (hr j y hl).symm
        start_rail := hus
        finish_rail := hl
        in_section := fun x hx => (ends hx).elim
          (fun h => h.symm ▸ D.rail_in_advancingSection hab.le C.label 0 hus)
          (fun h => h.symm ▸ D.rail_in_advancingSection hab.le C.label j.succ hl)
        off_rails := fun _ hx h₁ h₂ => ((ends hx).elim h₁ h₂).elim }
      exact ⟨j, hij, P, rfl, fun _ hx hm => (ends hx).elim id (fun h => (hyo (h ▸ hm)).elim)⟩
  · obtain ⟨B, hB⟩ := mem_iUnion.mp hy
    obtain ⟨_, z, hz, rfl⟩ := mem_iUnion.mp hB
    have notAttach : ¬ B.attaches (C.label i.succ) :=
      fun h => hyo (C.mem_offRail_page h hz)
    obtain ⟨j, hj⟩ := spineBridge B ⟨u, hus, z, hz, e.symm⟩
    have hij : i ≠ j := fun h => notAttach (h.symm ▸ hj)
    obtain ⟨v, hv, w, hw, e'⟩ := hj
    obtain ⟨p⟩ := B.reachable_of_mem_supp hz hw
    let incl : G.induce (D.slabOffRails hab.le) →g G := ⟨Subtype.val, fun h => h⟩
    let W := Walk.cons e ((p.map incl).concat e')
    have ends {x : V} (hx : x ∈ walkVertices W.toPath.val) :
        x = u ∨ x = v ∨ x ∈ Subtype.val '' B.supp := by
      have hm := W.support_toPath_subset_support hx
      change x ∈ (Walk.cons e ((p.map incl).concat e')).support at hm
      rw [Walk.support_cons, List.mem_cons, Walk.support_concat, List.mem_append] at hm
      rcases hm with hm | hm | hm
      · exact Or.inl hm
      · rw [Walk.support_map] at hm
        obtain ⟨r, hmem, rfl⟩ := List.mem_map.mp hm
        have he : r ∈ B.supp := by
          rw [ConnectedComponent.mem_supp_iff] at hz ⊢
          exact (ConnectedComponent.sound (p.takeUntil r hmem).reachable).symm.trans hz
        exact Or.inr (Or.inr ⟨r, he, rfl⟩)
      · exact Or.inr (Or.inl (List.mem_singleton.mp hm))
    have outside {x : V} (hx : x ∈ Subtype.val '' B.supp) : x ∉ C.page i := by
      obtain ⟨t, ht, rfl⟩ := hx
      rintro ((hs | hl) | ho)
      · exact D.outside_on_rail hab.le t.property (C.label 0) hs
      · exact D.outside_on_rail hab.le t.property (C.label i.succ) hl
      · obtain ⟨B', hB'⟩ := mem_iUnion.mp ho
        obtain ⟨hatt, r, hr, he⟩ := mem_iUnion.mp hB'
        have he' : r = t := Subtype.ext he
        have hsame : B = B' := ConnectedComponent.eq_of_common_vertex ht (he' ▸ hr)
        exact notAttach (hsame.symm ▸ hatt)
    let P : C.hostBoundary.RailPath 0 j.succ := {
      start := u
      finish := v
      walk := W.toPath.val
      path := W.toPath.property
      nontrivial := (hr j v hv).symm
      start_rail := hus
      finish_rail := hv
      in_section := by
        intro x hx
        rcases ends hx with rfl | rfl | h
        · exact D.rail_in_advancingSection hab.le C.label 0 hus
        · exact D.rail_in_advancingSection hab.le C.label j.succ hv
        · exact D.bridge_in_advancingSection hab.le C.label ⟨0, u, hus, z, hz, e.symm⟩ h
      off_rails := by
        intro x hx hu hv hrail
        rcases (ends hx).resolve_left hu |>.resolve_left hv with ⟨r, _, rfl⟩
        obtain ⟨k, hk⟩ := mem_iUnion.mp hrail
        exact D.outside_on_rail hab.le r.property (C.label k) hk }
    refine ⟨j, hij, P, rfl, fun x hx hpage => ?_⟩
    rcases ends hx with h | rfl | h
    · exact h
    · exact (C.leaf_outside_page hij hv hpage).elim
    · exact (outside h hpage).elim

end IsolatedRailClaw

end Paper2
