module

public import Paper2.CapCrossRouting
public import Paper2.PathRailRouting
public import Paper2.GroupedPathMarks

/-! Actual six-column cap grids in a path of advancing rails. -/

@[expose] public section

namespace Paper2.CapModels

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n r : ℕ}
variable {D : RailDecomp G q (n + 1)}

/-- The six ordered columns and a separately placed transverse section
for each neighbouring row pair within each column. -/
structure ColumnSections (n r : ℕ) where
  left : Fin 6 → Fin (n + 1)
  right : Fin 6 → Fin (n + 1)
  positive : ∀ c, left c < right c
  separated : ∀ ⦃c d⦄, c < d → right c < left d
  slot : Cell r → Fin n
  inside : ∀ x, left x.2 ≤ (slot x).castSucc ∧ (slot x).succ ≤ right x.2
  slots_separated : ∀ ⦃i j c⦄, i < j → (slot (i,c)).succ < (slot (j,c)).castSucc

def grid (r : ℕ) : SimpleGraph (Cell r) := .fromRel gridNext

namespace ColumnSections

variable (C : ColumnSections n r) (rail : Fin r ↪ Fin q)

abbrev start := C.left 0
abbrev finish := C.right 5

theorem left_le_start (c : Fin 6) : C.start ≤ C.left c := by
  by_cases h : c = 0
  · exact h ▸ le_rfl
  · exact ((C.positive 0).trans (C.separated (Fin.pos_of_ne_zero h))).le

theorem right_le_finish (c : Fin 6) : C.right c ≤ C.finish := by
  by_cases h : c = 5
  · exact h ▸ le_rfl
  · have hle : c ≤ (5 : Fin 6) := Fin.le_last c
    exact ((C.separated (lt_of_le_of_ne hle h)).trans (C.positive 5)).le

theorem bounds : C.start ≤ C.finish :=
  (C.positive 0).le.trans (C.right_le_finish 0)

/-- The initial region of a cell is the actual rail segment of that
row between the two cuts of its column. -/
abbrev region (x : Cell r) : Set V := walkVertices (D.route (C.positive x.2).le (rail x.1))

theorem region_subset (x : Cell r) : C.region (D := D) rail x ⊆
    walkVertices (D.route C.bounds (rail x.1)) :=
  D.route_support_mono C.bounds (C.positive x.2).le (C.left_le_start x.2) (C.right_le_finish x.2) (rail x.1)

theorem regions_disjoint (hom : D.Homogeneous) (moving : ∀ j, ¬ D.Stationary (rail j)) :
    Pairwise (fun i j => Disjoint (C.region (D := D) rail i) (C.region (D := D) rail j)) := by
  intro x y hxy
  by_cases hr : x.1 = y.1
  · have hc : x.2 ≠ y.2 := fun h => hxy (Prod.ext hr h)
    have hx := PathRailShifts.Routing.route_inside D (C.positive x.2).le (moving x.1)
    have hy := PathRailShifts.Routing.route_inside D (C.positive y.2).le (moving y.1)
    rcases lt_or_gt_of_ne hc with h | h
    · exact (RailDecomp.slabs_inter_disjoint_off_stationary hom (C.separated h)).mono hx hy
    · exact (RailDecomp.slabs_inter_disjoint_off_stationary hom (C.separated h)).symm.mono hx hy
  · exact D.route_disjoint _ _ (fun h => hr (rail.injective h))

private theorem horizontal (moving : ∀ j, ¬ D.Stationary (rail j))
    {x y : Cell r} (hr : x.1 = y.1) (hn : x.2.val + 1 = y.2.val) :
    ∃ P : ConnectingPath G (C.region (D := D) rail x) (C.region (D := D) rail y),
      P.interior ⊆ D.cuts.slab (C.right x.2) (C.left y.2) \ D.stationaryVertices ∧
      P.interior ⊆ walkVertices (D.route C.bounds (rail x.1)) ∧
      ∀ z, Disjoint P.interior (C.region (D := D) rail z) := by
  have hxy : x.2 < y.2 := by change x.2.val < y.2.val; omega
  have h := (C.separated hxy).le
  let p := D.route h (rail x.1)
  have hy : D.contact (C.left y.2) (rail x.1) ∈ C.region (D := D) rail y :=
    hr.symm ▸ (D.route (C.positive y.2).le (rail y.1)).start_mem_support
  let P : ConnectingPath G (C.region (D := D) rail x) (C.region (D := D) rail y) :=
    ⟨_, _, (D.route (C.positive x.2).le _).end_mem_support, hy, p, D.route_isPath h _⟩
  refine ⟨P, fun _ hz => PathRailShifts.Routing.route_inside D h (moving x.1) hz.1,
    fun _ hz => D.route_support_mono C.bounds h
      ((C.left_le_start x.2).trans (C.positive x.2).le) ((C.positive y.2).le.trans (C.right_le_finish y.2))
      (rail x.1) hz.1, ?_⟩
  intro z
  apply Set.disjoint_left.mpr
  intro u hu huz
  by_cases hr' : x.1 = z.1
  swap
  · exact Set.disjoint_left.mp (D.route_disjoint h (C.positive z.2).le (rail.injective.ne hr')) hu.1 huz
  have hp := D.route_in_slab h (rail x.1) hu.1
  have hz := D.route_in_slab (C.positive z.2).le (rail z.1) huz
  by_cases hzEarly : z.2 ≤ x.2
  · have hc : C.right z.2 ≤ C.right x.2 := by
      rcases hzEarly.eq_or_lt with eq | he
      · rw [eq]
      · exact (C.separated he).le.trans (C.positive x.2).le
    have hPortal : u ∈ D.cuts.decomposition.portal (C.right x.2) :=
      D.cuts.decomposition_portal _ ▸ ⟨D.cuts.left_mono hc hz.2,hp.1⟩
    exact hu.2.1 (D.contact_unique _ _ u (D.route_support h _ hu.1) hPortal)
  · have hzLate : y.2 ≤ z.2 := by
      change y.2.val ≤ z.2.val
      change ¬ z.2.val ≤ x.2.val at hzEarly
      omega
    have hc : C.left y.2 ≤ C.left z.2 := by
      rcases hzLate.eq_or_lt with eq | he
      · rw [eq]
      · exact (C.positive y.2).le.trans (C.separated he).le
    have hPortal : u ∈ D.cuts.decomposition.portal (C.left y.2) :=
      D.cuts.decomposition_portal _ ▸ ⟨hp.2,D.cuts.right_anti hc hz.1⟩
    exact hu.2.2 (D.contact_unique _ _ u (D.route_support h _ hu.1) hPortal)

private theorem vertical (hom : D.Homogeneous)
    (ref : Fin n) (adjacent : ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent ref.castSucc_le_succ (rail i) (rail j))
    {x y : Cell r} (hc : x.2 = y.2) (hn : x.1.val + 1 = y.1.val) :
    ∃ P : ConnectingPath G (C.region (D := D) rail x) (C.region (D := D) rail y),
      P.interior ⊆ D.cuts.slab (C.slot x).castSucc (C.slot x).succ \ D.stationaryVertices ∧
      (∀ j : Fin q, Disjoint P.interior (walkVertices (D.route C.bounds j))) ∧
      walkVertices P.walk ⊆ D.advancingSectionVertices C.bounds rail ∧
      ∀ z, Disjoint P.interior (C.region (D := D) rail z) := by
  let sec := C.slot x
  have side : C.left x.2 ≤ sec.castSucc ∧ sec.succ ≤ C.right x.2 := C.inside x
  have e := (hom.bridgeAdjacent ref sec (rail x.1) (rail y.1)).mp (adjacent _ _ hn)
  obtain ⟨_,u,v,p,hp,hu,hv,within,off⟩ := e
  have left : u ∈ C.region (D := D) rail x := D.route_support_mono _ _ side.1 side.2 _ hu
  have right : v ∈ C.region (D := D) rail y := by
    have h₁ : C.left y.2 ≤ sec.castSucc := hc ▸ side.1
    have h₂ : sec.succ ≤ C.right y.2 := hc ▸ side.2
    exact D.route_support_mono _ _ h₁ h₂ _ hv
  let P : ConnectingPath G (C.region (D := D) rail x) (C.region (D := D) rail y) := ⟨u,v,left,right,p,hp⟩
  have medL := (C.left_le_start x.2).trans side.1
  have medR := side.2.trans (C.right_le_finish x.2)
  have dis (j : Fin q) : Disjoint P.interior (walkVertices (D.route C.bounds j)) := by
    apply Set.disjoint_left.mpr
    intro z hz h
    have mem : z ∈ {v | v ∈ (D.route sec.castSucc_le_succ j).support} := by
      rw [← D.route_support_restrict C.bounds sec.castSucc_le_succ medL medR j]
      exact ⟨h,within _ hz.1⟩
    exact off _ hz.1 hz.2.1 hz.2.2 _ mem
  refine ⟨P, ?_, dis, ?_, fun z => (dis (rail z.1)).mono Set.Subset.rfl (C.region_subset rail z)⟩
  · intro z hz
    exact ⟨within _ hz.1, fun h =>
      D.portal_avoided_of_off_rails sec.castSucc_le_succ le_rfl sec.castSucc_le_succ
        (off _ hz.1 hz.2.1 hz.2.2) (D.stationaryVertices_in_portal sec.castSucc h)⟩
  · apply (PathRailShifts.component_mono rail C.bounds sec.castSucc_le_succ medL medR).trans'
    apply D.support_in_advancing_section rail sec.castSucc_le_succ p hp (r := x.1) (s := y.1) hu hv
      (fun _ h => within _ h)
    intro z hz h₁ h₂ h
    obtain ⟨j,hj⟩ := mem_iUnion.mp h
    exact off _ hz h₁ h₂ j hj

private def reverseLink {A B : Set V} (P : ConnectingPath G A B) : ConnectingPath G B A :=
  ⟨P.finish,P.start,P.finish_mem,P.start_mem,P.walk.reverse,P.isPath.reverse⟩

private theorem reverseLink_interior {A B : Set V} (P : ConnectingPath G A B) :
    (reverseLink P).interior = P.interior := by
  ext x
  simp [reverseLink, ConnectingPath.interior, Walk.support_reverse, and_comm]

private def horizontalPlacement (A : Set V) (x y : Cell r) : Prop :=
  x.1 = y.1 ∧ x.2.val + 1 = y.2.val ∧
    A ⊆ D.cuts.slab (C.right x.2) (C.left y.2) \ D.stationaryVertices ∧
    A ⊆ walkVertices (D.route C.bounds (rail x.1))

private def verticalPlacement (A : Set V) (x y : Cell r) : Prop :=
  x.2 = y.2 ∧ x.1.val + 1 = y.1.val ∧
    A ⊆ D.cuts.slab (C.slot x).castSucc (C.slot x).succ \ D.stationaryVertices ∧
    ∀ j : Fin q, Disjoint A (walkVertices (D.route C.bounds j))

private theorem routed_edge (hom : D.Homogeneous) (moving : ∀ j, ¬ D.Stationary (rail j))
    (ref : Fin n) (adjacent : ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent ref.castSucc_le_succ (rail i) (rail j))
    {x y : Cell r} (he : (grid r).Adj x y) :
    ∃ P : ConnectingPath G (C.region (D := D) rail x) (C.region (D := D) rail y),
      P.interior ⊆ D.advancingSectionVertices C.bounds rail ∧
      (∀ c, Disjoint P.interior (C.region (D := D) rail c)) ∧
      ∃ u v, s(x,y) = s(u,v) ∧
        (C.horizontalPlacement (D := D) rail P.interior u v ∨ C.verticalPlacement (D := D) P.interior u v) := by
  have oriented (x y : Cell r) (h : gridNext x y) :
      ∃ P : ConnectingPath G (C.region (D := D) rail x) (C.region (D := D) rail y),
        P.interior ⊆ D.advancingSectionVertices C.bounds rail ∧
        (∀ c, Disjoint P.interior (C.region (D := D) rail c)) ∧
        (C.horizontalPlacement (D := D) rail P.interior x y ∨ C.verticalPlacement (D := D) P.interior x y) := by
    rcases h with ⟨hr,hn⟩ | ⟨hc,hn⟩
    · obtain ⟨P,h₁,h₂,hc⟩ := C.horizontal rail moving hr hn
      refine ⟨P,h₂.trans (D.rail_in_advancingSection C.bounds rail x.1),hc,Or.inl ⟨hr,hn,h₁,h₂⟩⟩
    · obtain ⟨P,h₁,h₂,h₃,hc'⟩ := C.vertical rail hom ref adjacent hc hn
      exact ⟨P, fun _ h => h₃ h.1,hc',Or.inr ⟨hc,hn,h₁,h₂⟩⟩
  have h : x ≠ y ∧ (gridNext x y ∨ gridNext y x) := he
  rcases h.2 with h | h
  · obtain ⟨P,h₁,h₂,h₃⟩ := oriented x y h
    exact ⟨P,h₁,h₂,x,y,rfl,h₃⟩
  · obtain ⟨P,h₁,h₂,h₃⟩ := oriented y x h
    refine ⟨reverseLink P, ?_, ?_, y,x,Sym2.eq_swap,?_⟩
    · rwa [reverseLink_interior]
    · rwa [reverseLink_interior]
    · rwa [reverseLink_interior]

private theorem horizontal_gap {x y u v : Cell r} {A B : Set V}
    (hom : D.Homogeneous) (hA : C.horizontalPlacement (D := D) rail A x y)
    (hB : C.horizontalPlacement (D := D) rail B u v) (hne : s(x,y) ≠ s(u,v)) :
    Disjoint A B := by
  by_cases hr : x.1 = u.1
  swap
  · exact (D.route_disjoint C.bounds C.bounds (rail.injective.ne hr)).mono hA.2.2.2 hB.2.2.2
  have une : x.2 ≠ u.2 := by
    intro hc
    have hx : x = u := Prod.ext hr hc
    have hy : y = v := Prod.ext (hA.1.symm.trans (hr.trans hB.1))
      (Fin.ext (by have h := congrArg Fin.val hc; have := hA.2.1; have := hB.2.1; omega))
    exact hne (hx ▸ hy ▸ rfl)
  have gap {x y u : Cell r} (hnext : x.2.val + 1 = y.2.val) (hc : x.2 < u.2) :
      C.left y.2 < C.right u.2 := by
    have hle : y.2 ≤ u.2 := by
      change x.2.val < u.2.val at hc
      change y.2.val ≤ u.2.val
      omega
    rcases hle.eq_or_lt with he | ht
    · exact he.symm ▸ C.positive u.2
    · exact (C.positive y.2).trans ((C.separated ht).trans (C.positive u.2))
  rcases lt_or_gt_of_ne une with h | h
  · exact (RailDecomp.slabs_inter_disjoint_off_stationary hom (gap hA.2.1 h)).mono hA.2.2.1 hB.2.2.1
  · exact (RailDecomp.slabs_inter_disjoint_off_stationary hom (gap hB.2.1 h)).symm.mono hA.2.2.1 hB.2.2.1

private theorem vertical_gap {x y u v : Cell r} {A B : Set V}
    (hom : D.Homogeneous) (hA : C.verticalPlacement (D := D) A x y)
    (hB : C.verticalPlacement (D := D) B u v) (hne : s(x,y) ≠ s(u,v)) :
    Disjoint A B := by
  by_cases hc : x.2 = u.2
  · have hrow : x.1 ≠ u.1 := by
      intro hrow
      have hx : x = u := Prod.ext hrow hc
      have hy : y = v := Prod.ext
        (Fin.ext (by have h := congrArg Fin.val hrow; have := hA.2.1; have := hB.2.1; omega))
        (hA.1.symm.trans (hc.trans hB.1))
      exact hne (hx ▸ hy ▸ rfl)
    have ordered {x u : Cell r} (hc : x.2 = u.2) (h : x.1 < u.1) :
        (C.slot x).succ < (C.slot u).castSucc := by
      have he : (u.1,x.2) = u := Prod.ext rfl hc
      have h' := C.slots_separated (c := x.2) h
      rwa [he] at h'
    rcases lt_or_gt_of_ne hrow with h | h
    · exact (RailDecomp.slabs_inter_disjoint_off_stationary hom (ordered hc h)).mono hA.2.2.1 hB.2.2.1
    · exact (RailDecomp.slabs_inter_disjoint_off_stationary hom (ordered hc.symm h)).symm.mono hA.2.2.1 hB.2.2.1
  · have ordered {x u : Cell r} (h : x.2 < u.2) :
        (C.slot x).succ < (C.slot u).castSucc :=
      (C.inside x).2.trans_lt ((C.separated h).trans_le (C.inside u).1)
    rcases lt_or_gt_of_ne hc with h | h
    · exact (RailDecomp.slabs_inter_disjoint_off_stationary hom (ordered h)).mono hA.2.2.1 hB.2.2.1
    · exact (RailDecomp.slabs_inter_disjoint_off_stationary hom (ordered h)).symm.mono hA.2.2.1 hB.2.2.1

/-- Build the full rectangular grid minor on the actual rail windows.
Its regions retain the complete marked rail segments, and the routed
additions stay in the same advancing component. -/
theorem model (hom : D.Homogeneous) (moving : ∀ j, ¬ D.Stationary (rail j))
    (ref : Fin n) (adjacent : ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent ref.castSucc_le_succ (rail i) (rail j)) :
    ∃ M : MinorModel (grid r) G, (∀ c, C.region (D := D) rail c ⊆ M.bag c) ∧
      ∀ c, M.bag c ⊆ D.advancingSectionVertices C.bounds rail := by
  classical
  let rank := Fintype.equivFin (Cell r)
  let : LinearOrder (Cell r) := LinearOrder.lift' rank rank.injective
  let P := fun x y (h : (grid r).Adj x y) => (C.routed_edge rail hom moving ref adjacent h).choose
  let R : RoutedModel (grid r) G := {
    region := C.region rail
    connected := fun c => (D.route (C.positive c.2).le (rail c.1)).connected_induce_support
    disjoint := C.regions_disjoint rail hom moving
    path := by intro x y _ h; exact P x y h
    clean := by
      intro _ _ _ h c
      exact (C.routed_edge rail hom moving ref adjacent h).choose_spec.2.1 c
    independent := by
      intro i j k l hij hkl h h' hn
      obtain ⟨x,y,hxy,ha⟩ := (C.routed_edge rail hom moving ref adjacent h).choose_spec.2.2
      obtain ⟨u,v,huv,hb⟩ := (C.routed_edge rail hom moving ref adjacent h').choose_spec.2.2
      have ne : s(x,y) ≠ s(u,v) := by
        intro eq
        rcases Sym2.eq_iff.mp (hxy.trans (eq.trans huv.symm)) with ⟨he,_⟩ | ⟨he,he'⟩
        · exact hn he
        · have fwd : rank i < rank j := hij
          have other : rank k < rank l := hkl
          exact (not_lt_of_ge fwd.le) (he ▸ he' ▸ other)
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact C.horizontal_gap rail hom ha hb ne
      · exact (hb.2.2.2 (rail x.1)).symm.mono ha.2.2.2 Set.Subset.rfl
      · exact (ha.2.2.2 (rail u.1)).mono Set.Subset.rfl hb.2.2.2
      · exact C.vertical_gap hom ha hb ne }
  refine ⟨R.toMinorModel, fun _ => Set.subset_union_left, ?_⟩
  rintro c x (hx | ⟨j, _, h, hx⟩)
  · exact D.rail_in_advancingSection C.bounds rail c.1 (C.region_subset rail c hx)
  · exact (C.routed_edge rail hom moving ref adjacent h).choose_spec.1 hx

end ColumnSections

/-- Select twelve separated marked blocks in increasing order. Each
successive pair supplies one column's two literal neighbours. The
unused gap between the paired blocks supplies the transverse slots. -/
theorem select_marked_columns {B : ℕ} (rail : Fin r ↪ Fin q) (row : Fin r)
    (hom : D.Homogeneous) (moving : ∀ i, ¬ D.Stationary (rail i))
    (active : Finset (Fin B)) (hsize : 12 ≤ active.card)
    (lower upper : Fin B → Fin (n + 1)) (width : ∀ i, lower i < upper i)
    (gap : ∀ i j, i < j → (upper i).val + 2 * r + 1 ≤ (lower j).val)
    (A : Fin 3 ↪ V)
    (mark : ∀ i ∈ active, ∃ v ∈ walkVertices (D.route (width i).le (rail row)), ∀ j, G.Adj v (A j)) :
    ∃ C : ColumnSections n r,
      (∃ i ∈ active, C.start = lower i) ∧ (∃ i ∈ active, C.finish = upper i) ∧
      ∀ c : Fin 6, ∃ m : Fin 2 ↪ V,
        ∀ i, m i ∈ C.region (D := D) rail (row,c) ∧ ∀ j, G.Adj (m i) (A j) := by
  classical
  let ord := active.orderEmbOfCardLe hsize
  let idx (c : Fin 6) (k : Fin 2) : Fin 12 :=
    ⟨2*c.val+k.val, by have := c.isLt; have := k.isLt; omega⟩
  let pick (c : Fin 6) (k : Fin 2) := ord (idx c k)
  have hmem (c : Fin 6) (k : Fin 2) : pick c k ∈ active :=
    active.orderEmbOfCardLe_mem hsize _
  have within_pair (c : Fin 6) : pick c 0 < pick c 1 := by
    apply ord.strictMono
    change 2 * c.val + 0 < 2 * c.val + 1
    omega
  have across {c d : Fin 6} (h : c < d) : pick c 1 < pick d 0 := by
    apply ord.strictMono
    change 2 * c.val + 1 < 2 * d.val + 0
    change c.val < d.val at h
    omega
  let slot (x : Cell r) : Fin n := ⟨(upper (pick x.2 0)).val + 2*x.1.val, by
    have h := gap _ _ (within_pair x.2)
    have hr := x.1.isLt
    have hmax := (lower (pick x.2 1)).isLt
    omega⟩
  let C : ColumnSections n r := {
    left := fun c => lower (pick c 0)
    right := fun c => upper (pick c 1)
    positive := fun c => (width (pick c 0)).trans
      ((show upper (pick c 0) ≤ lower (pick c 1) from
        Nat.le_trans (by omega) (gap _ _ (within_pair c))).trans_lt (width (pick c 1)))
    separated := by
      intro c d h
      have he := gap _ _ (across h)
      change (upper (pick c 1)).val < (lower (pick d 0)).val
      omega
    slot := slot
    inside := by
      intro x
      have h := gap _ _ (within_pair x.2)
      have hr := x.1.isLt
      have h₀ := width (pick x.2 0)
      have h₁ := width (pick x.2 1)
      constructor
      · change (lower (pick x.2 0)).val ≤ (upper (pick x.2 0)).val + 2*x.1.val
        change (lower (pick x.2 0)).val < (upper (pick x.2 0)).val at h₀
        omega
      · change (upper (pick x.2 0)).val + 2*x.1.val + 1 ≤ (upper (pick x.2 1)).val
        change (lower (pick x.2 1)).val < (upper (pick x.2 1)).val at h₁
        omega
    slots_separated := by
      intro i j c h
      change i.val < j.val at h
      change (upper (pick c 0)).val + 2*i.val + 1 < (upper (pick c 0)).val + 2*j.val
      omega }
  refine ⟨C, ⟨pick 0 0,hmem 0 0,rfl⟩, ⟨pick 5 1,hmem 5 1,rfl⟩, ?_⟩
  intro c
  choose points loc adj using fun k : Fin 2 => mark (pick c k) (hmem c k)
  have between : upper (pick c 0) < lower (pick c 1) := by
    have h := gap _ _ (within_pair c)
    change (upper (pick c 0)).val < (lower (pick c 1)).val
    omega
  have distinct : points 0 ≠ points 1 := by
    intro he
    have disj := RailDecomp.slabs_inter_disjoint_off_stationary hom (a := lower (pick c 0))
      (d := upper (pick c 1)) between
    exact Set.disjoint_left.mp disj
      (PathRailShifts.Routing.route_inside D _ (moving row) (loc 0))
      (he.symm ▸ PathRailShifts.Routing.route_inside D _ (moving row) (loc 1))
  have inject : Function.Injective points := by
    intro i j h
    fin_cases i <;> fin_cases j
    · rfl
    · exact (distinct h).elim
    · exact (distinct h.symm).elim
    · rfl
  refine ⟨⟨points,inject⟩, fun i => ⟨?_, adj i⟩⟩
  fin_cases i
  · exact D.route_support_mono (C.positive c).le _ le_rfl
      ((between.trans (width (pick c 1))).le) (rail row) (loc 0)
  · exact D.route_support_mono (C.positive c).le _ ((width (pick c 0)).trans between).le
      le_rfl (rail row) (loc 1)

/-- The actual grid with its retained common neighbours, ready for a
cross whose four ends are routed to the nominated boundary cells. -/
theorem marked_cells_from_blocks {T : Template r} {B : ℕ}
    (rail : Fin r ↪ Fin q) (hom : D.Homogeneous) (moving : ∀ i, ¬ D.Stationary (rail i))
    (ref : Fin n)
    (adjacent : ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent ref.castSucc_le_succ (rail i) (rail j))
    (active : Finset (Fin B)) (hsize : 12 ≤ active.card)
    (lower upper : Fin B → Fin (n + 1)) (width : ∀ i, lower i < upper i)
    (gap : ∀ i j, i < j → (upper i).val + 2 * r + 1 ≤ (lower j).val)
    (A : Fin 3 ↪ V) (hA : ∀ i, A i ∈ D.stationaryVertices)
    (mark : ∀ i ∈ active, ∃ v ∈ walkVertices (D.route (width i).le (rail T.bottom)), ∀ j, G.Adj v (A j)) :
    ∃ (C : ColumnSections n r) (M : MarkedCells G T), M.stationary = A ∧
      (∃ i ∈ active, C.start = lower i) ∧ (∃ i ∈ active, C.finish = upper i) ∧
      (∀ c, C.region (D := D) rail c ⊆ M.cell c) ∧
      ∀ c, M.cell c ⊆ D.advancingSectionVertices C.bounds rail := by
  classical
  obtain ⟨C, hLeft, hRight, marks⟩ :=
    select_marked_columns rail T.bottom hom moving active hsize lower upper width gap A mark
  obtain ⟨cells,hretained,hCarrier⟩ := C.model rail hom moving ref adjacent
  choose vs hvs using marks
  let M : MarkedCells G T := {
    cell := cells.bag
    connected := cells.connected
    disjoint := cells.disjoint
    gridContact := by
      intro x y _ _ h
      have ne : x ≠ y := by
        intro he
        subst y
        rcases h with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
      exact cells.contact (show (grid r).Adj x y from ⟨ne,Or.inl h⟩)
    stationary := A
    outside := fun i c h => Set.disjoint_left.mp
      (D.advancingSectionVertices_avoids_stationary C.bounds rail moving) (hCarrier c h) (hA i)
    common := by
      rintro ⟨j,c⟩ rfl
      exact ⟨vs c 0, hretained _ (hvs c 0).1, (hvs c 0).2⟩
    reserve := vs T.reserveColumn
    reserve_mem := fun i => hretained _ (hvs T.reserveColumn i).1
    reserve_common := fun i => (hvs T.reserveColumn i).2 }
  exact ⟨C,M,rfl,hLeft,hRight,hretained,hCarrier⟩

/-- The template numbers its chosen lowest rails from top to bottom. -/
def bottomRows {t : ℕ} (ρ : Fin t ↪ Fin q) (hr : r ≤ t) : Fin r ↪ Fin q where
  toFun i := ρ (i.rev.castLE hr)
  inj' := fun _i _j h => Fin.rev_injective (Fin.ext (congrArg (Fin.val : Fin t → ℕ) (ρ.injective h)))

theorem bottomRows_stationary {t : ℕ} (ρ : Fin t ↪ Fin q) (hr : r ≤ t)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (i : Fin r) :
    ¬ D.Stationary (bottomRows ρ hr i) :=
  moving (i.rev.castLE hr)

theorem bottomRows_adjacent {t : ℕ} (ρ : Fin t ↪ Fin q) (hr : r ≤ t) (ref : Fin n)
    (adjacent : ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent ref.castSucc_le_succ (ρ i) (ρ j))
    (i j : Fin r) (h : i.val + 1 = j.val) :
    D.BridgeAdjacent ref.castSucc_le_succ (bottomRows ρ hr i) (bottomRows ρ hr j) := by
  apply D.bridgeAdjacent_symm _
  apply adjacent
  change j.rev.val + 1 = i.rev.val
  rw [Fin.val_rev, Fin.val_rev]
  have := i.isLt
  have := j.isLt
  omega

def markedTriple (u v w : Fin q) : Fin 3 → Fin q :=
  Fin.cases u (Fin.cases v (fun _ => w))

/-- Form the literal cap cells from the extreme-rail triple output of
the degree-five block and pigeonhole arguments. -/
theorem marked_cells_from_repeated_triple {T : Template r} {B t : ℕ}
    (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t) (hr : r ≤ t) (side : Fin 2)
    (hbottom : bottomRows ρ hr T.bottom = ρ (SectionRailBoundary.sideRail ht side))
    (hom : D.Homogeneous) (moving : ∀ i, ¬ D.Stationary (ρ i))
    (ref : Fin n)
    (adjacent : ∀ i j, i.val + 1 = j.val → D.BridgeAdjacent ref.castSucc_le_succ (ρ i) (ρ j))
    (active : Finset (Fin B)) (hsize : 12 ≤ active.card)
    (lower upper : Fin B → Fin (n + 1)) (width : ∀ i, lower i < upper i)
    (gap : ∀ i j, i < j → (upper i).val + pathBlockLength t ≤ (lower j).val)
    (u v w : Fin q)
    (marks : ∀ i ∈ active, PathBlockMark.realized D (width i) ρ ht (.inr (side,u,v,w))) :
    ∃ (C : ColumnSections n r) (M : MarkedCells G T),
      (∀ i, M.stationary i = D.contact 0 (markedTriple u v w i)) ∧
      (∃ i ∈ active, C.start = lower i) ∧ (∃ i ∈ active, C.finish = upper i) ∧
      (∀ c, C.region (D := D) (bottomRows ρ hr) c ⊆ M.cell c) ∧
      ∀ c, M.cell c ⊆ D.advancingSectionVertices C.bounds (bottomRows ρ hr) := by
  classical
  obtain ⟨i, hi⟩ := Finset.card_pos.mp ((by decide : 0 < 12).trans_le hsize)
  obtain ⟨_,_,_,hne₁,hne₂,hne₃,hs₁,hs₂,hs₃,_⟩ := marks i hi
  let tags : Fin 3 ↪ Fin q := ⟨markedTriple u v w, by
    intro j k h
    fin_cases j <;> fin_cases k <;> first
    | rfl
    | exact (hne₁ h).elim
    | exact (hne₂ h).elim
    | exact (hne₃ h).elim
    | exact (hne₁ h.symm).elim
    | exact (hne₂ h.symm).elim
    | exact (hne₃ h.symm).elim⟩
  let A : Fin 3 ↪ V := ⟨D.contact 0 ∘ tags, (D.contact_injective 0).comp tags.injective⟩
  have hA (j : Fin 3) : A j ∈ D.stationaryVertices := by
    refine ⟨tags j, ?_, rfl⟩
    fin_cases j
    · exact hs₁
    · exact hs₂
    · exact hs₃
  have width' : 2*r + 1 ≤ pathBlockLength t := by
    unfold pathBlockLength
    omega
  have gap' (i j : Fin B) (h : i < j) : (upper i).val + 2*r + 1 ≤ (lower j).val := by
    have h' := gap i j h
    omega
  have mark (i : Fin B) (hi : i ∈ active) :
      ∃ z ∈ walkVertices (D.route (width i).le (bottomRows ρ hr T.bottom)), ∀ j, G.Adj z (A j) := by
    obtain ⟨z,_,_,_,_,_,_,_,_,he₁,he₂,he₃,hz⟩ := marks i hi
    refine ⟨z, ?_, ?_⟩
    · rw [hbottom]
      exact hz
    · intro j
      fin_cases j
      · exact he₁
      · exact he₂
      · exact he₃
  obtain ⟨C,M,hMA,hleft,hright,hcells,hcarrier⟩ :=
    marked_cells_from_blocks (bottomRows ρ hr) hom (bottomRows_stationary ρ hr moving)
      ref (bottomRows_adjacent ρ hr ref adjacent) active hsize lower upper width gap' A hA mark
  refine ⟨C,M,?_,hleft,hright,hcells,hcarrier⟩
  intro j
  rw [hMA]
  rfl

end Paper2.CapModels
