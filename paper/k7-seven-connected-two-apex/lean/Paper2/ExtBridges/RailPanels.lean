module

public import Paper2.CapSociety
import Paper2.ExtBridges.DiscSocieties
import GraphMinor.GM07.Section5b

@[expose] public section

namespace Paper2.ExtBridges

open SimpleGraph Set SectionRailBoundary GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V} {k : ℕ}

private theorem induction_along {A : Set V} {u v : A} (p : (G.induce A).Walk u v)
    {P : V → Prop} (step : ∀ ⦃x y⦄, P x → y ∈ A → G.Adj x y → P y) :
    P u.val → P v.val := by
  induction p with
  | nil => exact id
  | @cons _ y _ e _ ih => exact fun h => ih (step h y.property e)

private theorem rail_unique (R : SectionRailBoundary G k) {i j : Fin k} {v : V}
    (hi : v ∈ R.rail i) (hj : v ∈ R.rail j) : i = j := by
  by_contra h
  exact Set.disjoint_left.mp (R.disjoint h) hi hj

/-- Stability excludes chords of each rail in the induced section graph. -/
theorem rail_edge_of_adj (R : SectionRailBoundary G k) (stable : R.inducedLinkage.StableBridges)
    (i : Fin k) {u v : V} (hu : u ∈ R.rail i) (hv : v ∈ R.rail i) (h : G.Adj u v) :
    s(u, v) ∈ (R.walk i).edgeSet := by
  classical
  let a : R.vertices := ⟨u, R.within i hu⟩
  let b : R.vertices := ⟨v, R.within i hv⟩
  have ha : a ∈ R.inducedLinkage.rail i := (R.induced_rail_iff i a).mpr hu
  have hb : b ∈ R.inducedLinkage.rail i := (R.induced_rail_iff i b).mpr hv
  have hlink : ∃ j, s(a, b) ∈ (R.inducedLinkage.path j).edgeSet := by
    by_contra! hnot
    let B : R.inducedLinkage.Bridge :=
      .edge a b (show (G.induce R.vertices).Adj a b from h)
        (R.inducedLinkage.rail_subset i ha) (R.inducedLinkage.rail_subset i hb) hnot
    apply stable i B ⟨a, Or.inl rfl⟩
    intro x hx
    exact (show x = a ∨ x = b from hx).elim (· ▸ ha) (· ▸ hb)
  obtain ⟨j, hj⟩ := hlink
  have hjRail : u ∈ R.rail j := (R.induced_rail_iff j a).mp
    ((R.inducedLinkage.path j).fst_mem_support_of_mem_edges (Walk.mem_edgeSet.mp hj))
  obtain rfl : i = j := rail_unique R hu hjRail
  exact (R.induced_edge_iff i a b).mp hj

private theorem inducedBridge (R : SectionRailBoundary G k)
    (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent) :
    ComponentOn (G.induce R.vertices) R.inducedLinkage.verticesᶜ
      {v : R.vertices | ∃ w ∈ C.supp, w.val = v.val} := by
  let A : Set R.vertices := {v | ∃ w ∈ C.supp, w.val = v.val}
  refine ⟨?_, ?_, ?_⟩
  · rintro v ⟨w, _, he⟩ hv
    exact w.property.2 (he ▸ (R.induced_vertices_iff v).mp hv)
  · let f : C.toSimpleGraph →g (G.induce R.vertices).induce A :=
      ⟨fun x => ⟨⟨x.val.val, x.val.property.1⟩, x.val, x.property, rfl⟩, fun h => h⟩
    exact C.connected_toSimpleGraph.map f (by
      rintro ⟨v, w, hw, e⟩
      exact ⟨⟨w, hw⟩, Subtype.ext (Subtype.ext e)⟩)
  · rintro u v ⟨x, hx, he⟩ hv huv
    let y : ↥(R.vertices \ R.rails) := ⟨v.val, v.property, fun h => hv ((R.induced_vertices_iff v).mpr h)⟩
    have e : (G.induce (R.vertices \ R.rails)).Adj x y := by
      change G.Adj u.val v.val at huv
      change G.Adj x.val v.val
      rwa [he]
    exact ⟨y, C.mem_supp_of_adj_mem_supp hx e, rfl⟩

/-- An off-rail component that contacts two rails supplies a path between them. -/
theorem railPath_of_offRailAttaches (R : SectionRailBoundary G k)
    {C : (G.induce (R.vertices \ R.rails)).ConnectedComponent} {i j : Fin k}
    (hij : i ≠ j) (hi : R.OffRailAttaches C i) (hj : R.OffRailAttaches C j) :
    Nonempty (R.RailPath i j) := by
  classical
  obtain ⟨a, ha, u, hu, hua⟩ := hi
  obtain ⟨b, hb, v, hv, hvb⟩ := hj
  obtain ⟨p⟩ := C.reachable_of_mem_supp hu hv
  let q : G.Walk u.val v.val :=
    p.map (SimpleGraph.Embedding.induce (R.vertices \ R.rails)).toHom
  let walk := (hua.symm.toWalk.append q).append hvb.toWalk
  have hq {w : V} (hw : w ∈ q.support) : w ∈ R.vertices \ R.rails := by
    change w ∈ (p.map _).support at hw
    rw [Walk.support_map] at hw
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hw
    exact x.property
  have hw {w : V} (h : w ∈ walk.support) : w = a ∨ w = b ∨ w ∈ R.vertices \ R.rails := by
    change w ∈ ((hua.symm.toWalk.append q).append hvb.toWalk).support at h
    rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at h
    simp only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] at h
    rcases h with ((rfl | rfl) | h) | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inr u.property)
    · exact Or.inr (Or.inr (hq h))
    · exact Or.inr (Or.inr v.property)
    · exact Or.inr (Or.inl rfl)
  refine ⟨{
    start := a
    finish := b
    walk := walk.toPath
    path := walk.toPath.property
    nontrivial := fun he => hij (rail_unique R ha (he ▸ hb))
    start_rail := ha
    finish_rail := hb
    in_section := ?_
    off_rails := ?_ }⟩
  · intro z hz
    rcases hw (walk.support_toPath_subset_support hz) with rfl | rfl | h
    · exact R.within i ha
    · exact R.within j hb
    · exact h.1
  · intro z hz hza hzb
    exact ((hw (walk.support_toPath_subset_support hz)).resolve_left hza |>.resolve_left hzb).2

private theorem offRail_has_attachment (R : SectionRailBoundary G k)
    (hconn : R.PortalFourConnected) (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent) :
    ∃ i, R.OffRailAttaches C i := by
  classical
  by_contra! h
  obtain ⟨x, hx⟩ := C.nonempty_supp
  let x₀ : ↥(R.vertices \ (∅ : Set V)) := ⟨x.val, x.property.1, notMem_empty _⟩
  let K := (G.induce (R.vertices \ (∅ : Set V))).connectedComponentMk x₀
  obtain ⟨y, hy, hyP⟩ := hconn ∅ (empty_subset _) (by simp) K
  have hR : (G.induce (R.vertices \ (∅ : Set V))).Reachable x₀ y :=
    ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff K y).mp hy).symm
  let P (v : V) := ∃ w ∈ C.supp, w.val = v
  have hStep ⦃u v⦄ (hu : P u) (hv : v ∈ R.vertices \ (∅ : Set V)) (e : G.Adj u v) : P v := by
    obtain ⟨z, hz, rfl⟩ := hu
    have hOff : v ∉ R.rails := by
      intro hvR
      obtain ⟨i, hvi⟩ := mem_iUnion.mp hvR
      exact h i ⟨v, hvi, z, hz, e⟩
    let w : ↥(R.vertices \ R.rails) := ⟨v, hv.1, hOff⟩
    exact ⟨w, C.mem_supp_of_adj_mem_supp hz
      (show (G.induce (R.vertices \ R.rails)).Adj z w from e), rfl⟩
  obtain ⟨z, _, hz⟩ := induction_along hR.some hStep (show P x.val from ⟨x, hx, rfl⟩)
  exact z.property.2 (hz.symm ▸ R.portals_subset_rails hyP)

private theorem offRail_has_two_attachments (R : SectionRailBoundary G k)
    (hconn : R.PortalFourConnected) (stable : R.inducedLinkage.StableBridges)
    (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent) :
    ∃ i j, i ≠ j ∧ R.OffRailAttaches C i ∧ R.OffRailAttaches C j := by
  classical
  obtain ⟨i, hi⟩ := offRail_has_attachment R hconn C
  let A : Set R.vertices := {v | ∃ w ∈ C.supp, w.val = v.val}
  let B : R.inducedLinkage.Bridge := .component A (inducedBridge R C)
  have hNonempty : B.attachments.Nonempty := by
    obtain ⟨a, ha, u, hu, e⟩ := hi
    let v : R.vertices := ⟨a, R.within i ha⟩
    let w : R.vertices := ⟨u.val, u.property.1⟩
    exact ⟨v, ⟨w, ⟨u, hu, rfl⟩, e⟩, (R.induced_vertices_iff v).mpr (R.rail_subset_rails i ha)⟩
  obtain ⟨v, hvB, hvI⟩ := Set.not_subset.mp (stable i B hNonempty)
  obtain ⟨⟨w, ⟨z, hz, he⟩, hw⟩, hv⟩ :=
    (show v ∈ railNeighbours (G.induce R.vertices) A ∩ R.inducedLinkage.vertices from hvB)
  obtain ⟨j, hj⟩ := mem_iUnion.mp ((R.induced_vertices_iff v).mp hv)
  refine ⟨i, j, fun h => hvI ((R.induced_rail_iff i v).mpr (h.symm ▸ hj)), hi, ?_⟩
  exact ⟨v.val, hj, z, hz, he.symm ▸ hw⟩

/-- In the linear alternative a non-jumping off-rail component belongs to a consecutive
pair of rails. -/
theorem offRail_linear_pair (R : SectionRailBoundary G k)
    (hconn : R.PortalFourConnected) (stable : R.inducedLinkage.StableBridges)
    (noJump : ¬ R.HasJump railLinearNext)
    (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent) :
    ∃ i j, railLinearNext i j ∧ R.OffRailAttaches C i ∧ R.OffRailAttaches C j ∧
      ∀ l, R.OffRailAttaches C l → l = i ∨ l = j := by
  classical
  have next {i j : Fin k} (hi : R.OffRailAttaches C i) (hj : R.OffRailAttaches C j) (hne : i ≠ j) :
      railLinearNext i j ∨ railLinearNext j i := by
    by_contra! h
    exact noJump ⟨i, j, hne, h.1, h.2, railPath_of_offRailAttaches R hne hi hj⟩
  obtain ⟨a, b, hne, ha, hb⟩ := offRail_has_two_attachments R hconn stable C
  have ordered {i j : Fin k} (h : railLinearNext i j) (hi : R.OffRailAttaches C i)
      (hj : R.OffRailAttaches C j) :
      ∀ l, R.OffRailAttaches C l → l = i ∨ l = j := by
    intro l hl
    by_contra! hne
    have h₁ := next hl hi hne.1
    have h₂ := next hl hj hne.2
    unfold railLinearNext at *
    omega
  rcases next ha hb hne with h | h
  · exact ⟨a, b, h, ha, hb, ordered h ha hb⟩
  · exact ⟨b, a, h, hb, ha, ordered h hb ha⟩

/-- In the cyclic alternative the no-triple condition at width three ensures unique
consecutive pairs for all off-rail components. -/
theorem offRail_cyclic_pair (R : SectionRailBoundary G k) (hk : 3 ≤ k)
    (hconn : R.PortalFourConnected) (stable : R.inducedLinkage.StableBridges)
    (noJump : ¬ R.HasJump railCyclicNext) (noTriple : k = 3 → R.NoTripleBridge)
    (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent) :
    ∃ i j, railCyclicNext i j ∧ R.OffRailAttaches C i ∧ R.OffRailAttaches C j ∧
      ∀ l, R.OffRailAttaches C l → l = i ∨ l = j := by
  classical
  have next {i j : Fin k} (hi : R.OffRailAttaches C i) (hj : R.OffRailAttaches C j) (hne : i ≠ j) :
      railCyclicNext i j ∨ railCyclicNext j i := by
    by_contra! h
    exact noJump ⟨i, j, hne, h.1, h.2, railPath_of_offRailAttaches R hne hi hj⟩
  obtain ⟨a, b, hne, ha, hb⟩ := offRail_has_two_attachments R hconn stable C
  have ordered {i j : Fin k} (h : railCyclicNext i j) (hi : R.OffRailAttaches C i)
      (hj : R.OffRailAttaches C j) (hij : i ≠ j) :
      ∀ l, R.OffRailAttaches C l → l = i ∨ l = j := by
    intro l hl
    by_contra! hne
    by_cases hk₃ : k = 3
    · exact noTriple hk₃ C i j l hij hne.1.symm hne.2.symm hi hj hl
    have h₁ := next hl hi hne.1
    have h₂ := next hl hj hne.2
    have hi := i.isLt
    have hj := j.isLt
    have hl := l.isLt
    unfold railCyclicNext railLinearNext at *
    omega
  rcases next ha hb hne with h | h
  · exact ⟨a, b, h, ha, hb, ordered h ha hb hne⟩
  · exact ⟨b, a, h, hb, ha, ordered h hb ha hne.symm⟩

/-- The two rail supports and the components that attach to precisely that pair. -/
def railPanel (R : SectionRailBoundary G k) (i j : Fin k) : Set V :=
  R.rail i ∪ R.rail j ∪
    {v | ∃ (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent),
      R.OffRailAttaches C i ∧ R.OffRailAttaches C j ∧
      (∀ l, R.OffRailAttaches C l → l = i ∨ l = j) ∧
      v ∈ Subtype.val '' C.supp}

theorem railPanel_subset (R : SectionRailBoundary G k) (i j : Fin k) :
    railPanel R i j ⊆ R.vertices := by
  rintro v ((hi | hj) | ⟨_, _, _, _, x, _, rfl⟩)
  · exact R.within i hi
  · exact R.within j hj
  · exact x.property.1

theorem railPanel_rail_iff (R : SectionRailBoundary G k) (i j : Fin k) {v : V}
    (hv : v ∈ railPanel R i j) : v ∈ R.rails ↔ v ∈ R.rail i ∪ R.rail j := by
  refine ⟨fun h => ?_, fun h => (union_subset (R.rail_subset_rails i) (R.rail_subset_rails j)) h⟩
  rcases hv with hv | ⟨_, _, _, _, u, _, rfl⟩
  · exact hv
  · exact (u.property.2 h).elim

private theorem railPanel_closed (R : SectionRailBoundary G k) (i j : Fin k)
    {u v : V} (hu : u ∈ railPanel R i j) (hu' : u ∉ R.rail i ∪ R.rail j)
    (hv : v ∈ R.vertices) (e : G.Adj u v) : v ∈ railPanel R i j := by
  obtain ⟨C, hi, hj, h, w, hw, rfl⟩ := hu.resolve_left hu'
  by_cases hV : v ∈ R.rails
  · obtain ⟨l, hl⟩ := mem_iUnion.mp hV
    rcases h l ⟨v, hl, w, hw, e⟩ with rfl | rfl
    · exact Or.inl (Or.inl hl)
    · exact Or.inl (Or.inr hl)
  · let x : ↥(R.vertices \ R.rails) := ⟨v, hv, hV⟩
    exact Or.inr ⟨C, hi, hj, h, x, C.mem_supp_of_adj_mem_supp hw
      (show (G.induce (R.vertices \ R.rails)).Adj w x from e), rfl⟩

/-- Each two-rail panel inherits relative four-connectivity with both rail supports as
its distinguished boundary. -/
theorem railPanel_fourConnected [Finite V] (R : SectionRailBoundary G k)
    (hconn : R.PortalFourConnected) (i j : Fin k) {m : ℕ}
    (S : DiscSociety (G.induce (railPanel R i j)) m)
    (hS : Subtype.val '' range S.boundary = R.rail i ∪ R.rail j) :
    S.FourConnected := by
  classical
  intro Z hZ C
  by_contra! hn
  let A := railPanel R i j
  let Z₀ : Set V := (Subtype.val : A → V) '' Z
  have hZ₀ : Z₀ ⊆ R.vertices := by
    rintro v ⟨x, _, rfl⟩
    exact railPanel_subset R i j x.property
  have hZ₀card : Z₀.ncard ≤ 3 := (ncard_image_of_injective Z Subtype.val_injective).trans_le hZ
  obtain ⟨x, hx⟩ := C.nonempty_supp
  let x₀ : ↥(R.vertices \ Z₀) := ⟨x.val.val, railPanel_subset R i j x.val.property, by
    rintro ⟨w, hw, he⟩
    exact x.property (Subtype.ext he ▸ hw)⟩
  let K := (G.induce (R.vertices \ Z₀)).connectedComponentMk x₀
  obtain ⟨y, hy, hyP⟩ := hconn Z₀ hZ₀ hZ₀card K
  have hreach : (G.induce (R.vertices \ Z₀)).Reachable x₀ y :=
    ConnectedComponent.exact ((ConnectedComponent.mem_supp_iff K y).mp hy).symm
  let P (v : V) := ∃ u ∈ C.supp, u.val.val = v
  have hAvoid (z : ↥Zᶜ) (hz : z ∈ C.supp) : z.val.val ∉ R.rail i ∪ R.rail j := by
    intro h
    rw [← hS] at h
    obtain ⟨u, hu, huEq⟩ := h
    exact hn z hz (Subtype.ext huEq ▸ hu)
  have hStep ⦃u v⦄ (hu : P u) (hv : v ∈ R.vertices \ Z₀) (e : G.Adj u v) : P v := by
    obtain ⟨w, hw, rfl⟩ := hu
    let q : A := ⟨v, railPanel_closed R i j w.val.property (hAvoid w hw) hv.1 e⟩
    let z : ↥Zᶜ := ⟨q, fun hz => hv.2 ⟨q, hz, rfl⟩⟩
    exact ⟨z, C.mem_supp_of_adj_mem_supp hw (show ((G.induce A).induce Zᶜ).Adj w z from e), rfl⟩
  obtain ⟨z, hz, he⟩ := induction_along hreach.some hStep (show P x.val.val from ⟨x, hx, rfl⟩)
  exact hAvoid z hz ((railPanel_rail_iff R i j z.val.property).mp
    (he ▸ R.portals_subset_rails hyP))

/-- When every off-rail component is assigned to a pair, every section edge is on a panel.
The hypotheses on the ordering isolate the linear and cyclic cases of the same argument. -/
theorem edge_mem_railPanel (R : SectionRailBoundary G k) (next : Fin k → Fin k → Prop)
    (hasNeighbour : ∀ i, ∃ j, next i j ∨ next j i)
    (noJump : ¬ R.HasJump next)
    (assigned : ∀ (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent),
      ∃ i j, next i j ∧ R.OffRailAttaches C i ∧ R.OffRailAttaches C j ∧
        ∀ l, R.OffRailAttaches C l → l = i ∨ l = j)
    {u v : V} (hu : u ∈ R.vertices) (hv : v ∈ R.vertices) (e : G.Adj u v) :
    ∃ i j, next i j ∧ u ∈ railPanel R i j ∧ v ∈ railPanel R i j := by
  classical
  have off {a b : V} (ha : a ∈ R.vertices) (hb : b ∈ R.vertices) (ha' : a ∉ R.rails)
      (h : G.Adj a b) :
      ∃ i j, next i j ∧ a ∈ railPanel R i j ∧ b ∈ railPanel R i j := by
    let w : ↥(R.vertices \ R.rails) := ⟨a, ha, ha'⟩
    let C := (G.induce (R.vertices \ R.rails)).connectedComponentMk w
    obtain ⟨i, j, hn, hi, hj, hOnly⟩ := assigned C
    have hA : a ∈ railPanel R i j :=
      Or.inr ⟨C, hi, hj, hOnly, w, (ConnectedComponent.mem_supp_iff C w).mpr rfl, rfl⟩
    exact ⟨i, j, hn, hA, railPanel_closed R i j hA
      (fun hm => ha' ((union_subset (R.rail_subset_rails i) (R.rail_subset_rails j)) hm)) hb h⟩
  by_cases hu' : u ∈ R.rails
  · by_cases hv' : v ∈ R.rails
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hu'
      obtain ⟨j, hj⟩ := mem_iUnion.mp hv'
      by_cases h : i = j
      · subst j
        obtain ⟨j, hn | hn⟩ := hasNeighbour i
        · exact ⟨i, j, hn, Or.inl (Or.inl hi), Or.inl (Or.inl hj)⟩
        · exact ⟨j, i, hn, Or.inl (Or.inr hi), Or.inl (Or.inr hj)⟩
      · have hn : next i j ∨ next j i := by
          by_contra! hnot
          apply noJump
          refine ⟨i, j, h, hnot.1, hnot.2, ⟨{
            start := u
            finish := v
            walk := e.toWalk
            path := by simp [Walk.isPath_def, e.ne]
            nontrivial := e.ne
            start_rail := hi
            finish_rail := hj
            in_section := ?_
            off_rails := ?_ }⟩⟩
          · intro w hw
            have hw' : w = u ∨ w = v := by simpa [walkVertices, Adj.toWalk] using hw
            exact hw'.elim (· ▸ hu) (· ▸ hv)
          · intro w hw hwu hwv
            have hw' : w = u ∨ w = v := by simpa [walkVertices, Adj.toWalk] using hw
            exact (hw'.elim hwu hwv).elim
        rcases hn with hn | hn
        · exact ⟨i, j, hn, Or.inl (Or.inl hi), Or.inl (Or.inr hj)⟩
        · exact ⟨j, i, hn, Or.inl (Or.inr hi), Or.inl (Or.inl hj)⟩
    · obtain ⟨i, j, hn, hb, ha⟩ := off hv hu hv' e.symm
      exact ⟨i, j, hn, ha, hb⟩
  · exact off hu hv hu' e

/-- The panels for consecutive rails cover the whole section, including
the vertices of its rails. -/
theorem iUnion_railPanel (R : SectionRailBoundary G k) (next : Fin k → Fin k → Prop)
    (hasNeighbour : ∀ i, ∃ j, next i j ∨ next j i)
    (assigned : ∀ (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent),
      ∃ i j, next i j ∧ R.OffRailAttaches C i ∧ R.OffRailAttaches C j ∧
        ∀ l, R.OffRailAttaches C l → l = i ∨ l = j) :
    (⋃ p : {p : Fin k × Fin k // next p.1 p.2}, railPanel R p.val.1 p.val.2) = R.vertices := by
  refine Subset.antisymm ?_ ?_
  · intro u hu
    obtain ⟨p, hp⟩ := mem_iUnion.mp hu
    exact railPanel_subset R p.val.1 p.val.2 hp
  · intro u hu
    by_cases h : u ∈ R.rails
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      obtain ⟨j, hn | hn⟩ := hasNeighbour i
      · exact mem_iUnion.mpr ⟨⟨(i, j), hn⟩, Or.inl (Or.inl hi)⟩
      · exact mem_iUnion.mpr ⟨⟨(j, i), hn⟩, Or.inl (Or.inr hi)⟩
    · let u' : ↥(R.vertices \ R.rails) := ⟨u, hu, h⟩
      let C := (G.induce (R.vertices \ R.rails)).connectedComponentMk u'
      obtain ⟨i, j, hn, hi, hj, hOnly⟩ := assigned C
      exact mem_iUnion.mpr ⟨⟨(i, j), hn⟩, Or.inr
        ⟨C, hi, hj, hOnly, u', (ConnectedComponent.mem_supp_iff C u').mpr rfl, rfl⟩⟩

/-- Different unordered pairs of rails share only vertices of their common rails. -/
theorem railPanel_inter (R : SectionRailBoundary G k) {i j a b : Fin k}
    (hab : a ≠ b) (h : ¬ (i = a ∧ j = b) ∧ ¬ (i = b ∧ j = a)) :
    railPanel R i j ∩ railPanel R a b = (R.rail i ∪ R.rail j) ∩ (R.rail a ∪ R.rail b) := by
  refine Subset.antisymm ?_ (fun _ ⟨hx, hy⟩ => ⟨Or.inl hx, Or.inl hy⟩)
  intro v hv
  suffices hV : v ∈ R.rails from
    ⟨(railPanel_rail_iff R i j hv.1).mp hV, (railPanel_rail_iff R a b hv.2).mp hV⟩
  by_contra hV
  obtain ⟨C, _, _, hc, u, hu, he⟩ :=
    hv.1.resolve_left (fun hh => hV ((union_subset (R.rail_subset_rails i) (R.rail_subset_rails j)) hh))
  obtain ⟨D, ha, hb, _, w, hw, he'⟩ :=
    hv.2.resolve_left (fun hh => hV ((union_subset (R.rail_subset_rails a) (R.rail_subset_rails b)) hh))
  have hCD := ConnectedComponent.eq_of_common_vertex hu ((Subtype.ext (he.trans he'.symm) : u = w).symm ▸ hw)
  rw [← hCD] at ha hb
  rcases hc a ha with rfl | rfl <;> rcases hc b hb with rfl | rfl
  · exact hab rfl
  · exact h.1 ⟨rfl, rfl⟩
  · exact h.2 ⟨rfl, rfl⟩
  · exact hab rfl

/-- The panel's boundary order runs forward on the first rail and backwards on
the second. -/
def railPanelBoundary (R : SectionRailBoundary G k) (i j : Fin k) : List V :=
  (R.walk i).support ++ (R.walk j).support.reverse

theorem mem_railPanelBoundary (R : SectionRailBoundary G k) (i j : Fin k) {v : V} :
    v ∈ railPanelBoundary R i j ↔ v ∈ R.rail i ∪ R.rail j := by
  simp only [railPanelBoundary, List.mem_append, List.mem_reverse]
  rfl

theorem railPanelBoundary_nodup (R : SectionRailBoundary G k) {i j : Fin k} (hij : i ≠ j) :
    (railPanelBoundary R i j).Nodup := by
  refine List.nodup_append'.mpr ⟨(R.path i).support_nodup, List.nodup_reverse.mpr (R.path j).support_nodup, ?_⟩
  intro v hi hj
  exact Set.disjoint_left.mp (R.disjoint hij) hi (List.mem_reverse.mp hj)

def railPanelSociety (R : SectionRailBoundary G k) {i j : Fin k} (hij : i ≠ j) :
    DiscSociety (G.induce (railPanel R i j)) (railPanelBoundary R i j).length where
  boundary :=
    ⟨fun t => ⟨(railPanelBoundary R i j).get t,
        Or.inl ((mem_railPanelBoundary R i j).mp (List.get_mem _ _))⟩,
      fun _ _ h => (List.nodup_iff_injective_get.mp (railPanelBoundary_nodup R hij))
        (congrArg Subtype.val h)⟩

theorem railPanelSociety_range (R : SectionRailBoundary G k) {i j : Fin k} (hij : i ≠ j) :
    Subtype.val '' range (railPanelSociety R hij).boundary = R.rail i ∪ R.rail j := by
  ext v
  rw [← mem_railPanelBoundary]
  constructor
  · rintro ⟨_, ⟨t, rfl⟩, rfl⟩
    exact List.get_mem _ _
  · intro h
    obtain ⟨n, hn, he⟩ := List.mem_iff_getElem.mp h
    exact ⟨_, ⟨⟨n, hn⟩, rfl⟩, he⟩

theorem railPanelSociety_fourConnected [Finite V] (R : SectionRailBoundary G k)
    (hconn : R.PortalFourConnected) {i j : Fin k} (hij : i ≠ j) :
    (railPanelSociety R hij).FourConnected :=
  railPanel_fourConnected R hconn i j _ (railPanelSociety_range R hij)

private def panelLift (R : SectionRailBoundary G k) {i j : Fin k} (hij : i ≠ j)
    {u v : railPanel R i j} (p : (G.induce (railPanel R i j)).Walk u v)
    (hp : p.IsPath) (hneq : u ≠ v) (hu : u.val ∈ R.rail i) (hv : v.val ∈ R.rail j)
    (internal : ∀ x ∈ p.support, x ≠ u → x ≠ v → x ∉ range (railPanelSociety R hij).boundary) :
    R.RailPath i j := by
  let f := (SimpleGraph.Embedding.induce (G := G) (railPanel R i j)).toHom
  have hf : Function.Injective f := Subtype.val_injective
  refine {
    start := u.val
    finish := v.val
    walk := p.map f
    path := (Walk.isPath_map_iff_of_injective hf).mpr hp
    nontrivial := fun he => hneq (Subtype.ext he)
    start_rail := hu
    finish_rail := hv
    in_section := ?_
    off_rails := ?_ }
  · intro x hx
    change x ∈ (p.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨w, _, rfl⟩ := List.mem_map.mp hx
    exact railPanel_subset R i j w.property
  · intro x hx hxu hxv hxR
    change x ∈ (p.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hx
    have hR' := (railPanel_rail_iff R i j w.property).mp (show w.val ∈ R.rails from hxR)
    rw [← railPanelSociety_range R hij] at hR'
    obtain ⟨t, ht, he⟩ := hR'
    exact internal w hw (fun eq => hxu (congrArg Subtype.val eq))
      (fun eq => hxv (congrArg Subtype.val eq)) (Subtype.ext he ▸ ht)

private theorem panel_left_before (R : SectionRailBoundary G k) {i j : Fin k} (hij : i ≠ j)
    {a b : Fin (railPanelBoundary R i j).length} (h : a < b)
    (hb : b.val < (R.walk i).support.length) :
    R.Before i ((railPanelSociety R hij).boundary a).val ((railPanelSociety R hij).boundary b).val := by
  have ha : a.val < (R.walk i).support.length := Nat.lt_trans (show a.val < b.val from h) hb
  have hbl : b.val ≤ (R.walk i).length := by simpa using hb
  have hal : a.val ≤ (R.walk i).length := by simpa using ha
  refine ⟨a.val, b.val, h, hbl, ?_, ?_⟩
  · change (R.walk i).getVert a.val = ((R.walk i).support ++ (R.walk j).support.reverse)[a.val]
    rw [List.getElem_append_left ha, (R.walk i).getVert_eq_support_getElem hal]
  · change (R.walk i).getVert b.val = ((R.walk i).support ++ (R.walk j).support.reverse)[b.val]
    rw [List.getElem_append_left hb, (R.walk i).getVert_eq_support_getElem hbl]

private theorem panel_right_before (R : SectionRailBoundary G k) {i j : Fin k} (hij : i ≠ j)
    {c d : Fin (railPanelBoundary R i j).length} (h : c < d)
    (hc : (R.walk i).support.length ≤ c.val) :
    R.Before j ((railPanelSociety R hij).boundary d).val ((railPanelSociety R hij).boundary c).val := by
  let m := (R.walk i).support.length
  let n := (R.walk j).length
  let a := n - (d.val - m)
  let b := n - (c.val - m)
  have hct : c.val < m + (n + 1) := by simpa [m, n, railPanelBoundary] using c.isLt
  have hdt : d.val < m + (n + 1) := by simpa [m, n, railPanelBoundary] using d.isLt
  have hcd : c.val < d.val := h
  have hm : m ≤ c.val := hc
  have hmd : m ≤ d.val := by omega
  have hab : a < b := by dsimp [a, b]; omega
  have ha : a ≤ n := Nat.sub_le _ _
  have hb : b ≤ n := Nat.sub_le _ _
  refine ⟨a, b, hab, hb, ?_, ?_⟩
  · change (R.walk j).getVert a = ((R.walk i).support ++ (R.walk j).support.reverse)[d.val]
    rw [List.getElem_append_right hmd, List.getElem_reverse,
      (R.walk j).getVert_eq_support_getElem ha]
    apply getElem_congr rfl
    simp [a, n, m]
  · change (R.walk j).getVert b = ((R.walk i).support ++ (R.walk j).support.reverse)[c.val]
    rw [List.getElem_append_right hm, List.getElem_reverse,
      (R.walk j).getVert_eq_support_getElem hb]
    apply getElem_congr rfl
    simp [b, n, m]

/-- A cross with two contacts on each rail of a panel is a twist of those rails. -/
theorem twist_of_panel_cross (R : SectionRailBoundary G k) {i j : Fin k} (hij : i ≠ j)
    {next : Fin k → Fin k → Prop} (hn : next i j)
    {a b c d : Fin (railPanelBoundary R i j).length}
    (hab : a < b) (hbc : b < c) (hcd : c < d)
    (hb : b.val < (R.walk i).support.length) (hc : (R.walk i).support.length ≤ c.val)
    (p : (G.induce (railPanel R i j)).Walk ((railPanelSociety R hij).boundary a)
      ((railPanelSociety R hij).boundary c))
    (q : (G.induce (railPanel R i j)).Walk ((railPanelSociety R hij).boundary b)
      ((railPanelSociety R hij).boundary d))
    (hp : p.IsPath) (hq : q.IsPath) (hdis : Disjoint (walkVertices p) (walkVertices q))
    (hP : ∀ x ∈ p.support, x ≠ (railPanelSociety R hij).boundary a →
      x ≠ (railPanelSociety R hij).boundary c → x ∉ range (railPanelSociety R hij).boundary)
    (hQ : ∀ x ∈ q.support, x ≠ (railPanelSociety R hij).boundary b →
      x ≠ (railPanelSociety R hij).boundary d → x ∉ range (railPanelSociety R hij).boundary) :
    R.HasTwist next := by
  let S := railPanelSociety R hij
  have inLeft (x : Fin (railPanelBoundary R i j).length) (hx : x.val < (R.walk i).support.length) :
      (S.boundary x).val ∈ R.rail i := by
    change ((R.walk i).support ++ (R.walk j).support.reverse)[x.val] ∈ (R.walk i).support
    rw [List.getElem_append_left hx]
    exact List.getElem_mem hx
  have inRight (x : Fin (railPanelBoundary R i j).length) (hx : (R.walk i).support.length ≤ x.val) :
      (S.boundary x).val ∈ R.rail j := by
    change ((R.walk i).support ++ (R.walk j).support.reverse)[x.val] ∈ (R.walk j).support
    rw [List.getElem_append_right hx, ← List.mem_reverse]
    exact List.getElem_mem _
  let P := panelLift R hij p hp (fun h => (hab.trans hbc).ne (S.boundary.injective h))
    (inLeft a (Nat.lt_trans (show a.val < b.val from hab) hb)) (inRight c hc) hP
  let Q := panelLift R hij q hq (fun h => (hbc.trans hcd).ne (S.boundary.injective h))
    (inLeft b hb) (inRight d (hc.trans hcd.le)) hQ
  refine ⟨i, j, hn, P, Q, ?_, panel_left_before R hij hab hb, panel_right_before R hij hcd hc⟩
  apply Set.disjoint_left.mpr
  intro v hv hw
  change v ∈ (p.map (SimpleGraph.Embedding.induce (railPanel R i j)).toHom).support at hv
  change v ∈ (q.map (SimpleGraph.Embedding.induce (railPanel R i j)).toHom).support at hw
  rw [Walk.support_map] at hv hw
  obtain ⟨u, hu, hu'⟩ := List.mem_map.mp hv
  obtain ⟨w, hw, hw'⟩ := List.mem_map.mp hw
  exact Set.disjoint_left.mp hdis hu ((Subtype.ext (hw'.trans hu'.symm) : w = u) ▸ hw)

/-- After excluding twists, a failure of rurality in a panel is witnessed by a
cross with at least three ends on a single rail. -/
theorem railPanel_rural_or_unbalancedCross [Finite V] (R : SectionRailBoundary G k)
    (hconn : R.PortalFourConnected) {i j : Fin k} (hij : i ≠ j)
    {next : Fin k → Fin k → Prop} (hn : next i j) (noTwist : ¬ R.HasTwist next) :
    let S := railPanelSociety R hij
    S.Rural ∨
      ∃ (a b c d : Fin (railPanelBoundary R i j).length)
        (p : (G.induce (railPanel R i j)).Walk (S.boundary a) (S.boundary c))
        (q : (G.induce (railPanel R i j)).Walk (S.boundary b) (S.boundary d)),
        a < b ∧ b < c ∧ c < d ∧ p.IsPath ∧ q.IsPath ∧
        Disjoint (walkVertices p) (walkVertices q) ∧
        (∀ x ∈ p.support, x ≠ S.boundary a → x ≠ S.boundary c → x ∉ range S.boundary) ∧
        (∀ x ∈ q.support, x ≠ S.boundary b → x ≠ S.boundary d → x ∉ range S.boundary) ∧
        (c.val < (R.walk i).support.length ∨ (R.walk i).support.length ≤ b.val) := by
  let S := railPanelSociety R hij
  rcases kntwbdtw_2_5 S (railPanelSociety_fourConnected R hconn hij) with h | h
  · exact Or.inl h
  · obtain ⟨a, b, c, d, p, q, hab, hbc, hcd, hp, hq, hdis, hP, hQ⟩ := h
    refine Or.inr ⟨a, b, c, d, p, q, hab, hbc, hcd, hp, hq, hdis, hP, hQ, ?_⟩
    by_contra! he
    exact noTwist (twist_of_panel_cross R hij hn hab hbc hcd he.2 he.1 p q hp hq hdis hP hQ)

private theorem adj_of_support_pair {a b : V} (p : G.Walk a b) (hne : a ≠ b)
    (h : ∀ v ∈ p.support, v = a ∨ v = b) : G.Adj a b := by
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ v _ e q =>
    have hv := h v (by simp)
    exact (hv.resolve_left e.ne.symm) ▸ e

private theorem no_rail_edge_of_gap (R : SectionRailBoundary G k)
    (stable : R.inducedLinkage.StableBridges) (i : Fin k) {a b : ℕ}
    (hab : a + 1 < b) (hb : b ≤ (R.walk i).length) :
    ¬ G.Adj ((R.walk i).getVert a) ((R.walk i).getVert b) := by
  intro h
  let P := R.walk i
  have hmem := rail_edge_of_adj R stable i (P.getVert_mem_support a) (P.getVert_mem_support b) h
  obtain ⟨n, hn, he⟩ := P.mk_mem_edges_iff_exists.mp (Walk.mem_edgeSet.mp hmem)
  have ha : a ≤ P.length := by change b ≤ P.length at hb; omega
  have hb' : b ≤ P.length := hb
  have hinj := (R.path i).getVert_injOn
  rcases Sym2.eq_iff.mp he with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · have e₁ := hinj hn.le ha h₁
    have e₂ := hinj (Nat.succ_le_of_lt hn) hb' h₂
    omega
  · have e₁ := hinj hn.le hb' h₁
    have e₂ := hinj (Nat.succ_le_of_lt hn) ha h₂
    omega

/-- When the rails cover a section, every cross in a two-rail panel is a
twist. An unbalanced cross would need a rail chord. -/
theorem railPanel_no_cross_of_spanning_rails (R : SectionRailBoundary G k)
    (stable : R.inducedLinkage.StableBridges) (spanning : R.vertices ⊆ R.rails)
    {i j : Fin k} (hij : i ≠ j) {next : Fin k → Fin k → Prop} (hn : next i j)
    (noTwist : ¬ R.HasTwist next) : ¬ (railPanelSociety R hij).HasCross := by
  let S := railPanelSociety R hij
  have onBoundary (v : railPanel R i j) : v ∈ range S.boundary := by
    have hv := (railPanel_rail_iff R i j v.property).mp (spanning (railPanel_subset R i j v.property))
    rw [← railPanelSociety_range R hij] at hv
    obtain ⟨w, hw, he⟩ := hv
    exact (Subtype.ext he : w = v) ▸ hw
  have endsAdjacent {a c : Fin (railPanelBoundary R i j).length} (hac : a < c)
      (p : (G.induce (railPanel R i j)).Walk (S.boundary a) (S.boundary c))
      (hP : ∀ x ∈ p.support, x ≠ S.boundary a → x ≠ S.boundary c → x ∉ range S.boundary) :
      G.Adj (S.boundary a).val (S.boundary c).val := by
    classical
    apply adj_of_support_pair p (fun h => hac.ne (S.boundary.injective h))
    intro x hx
    by_contra! he
    exact hP x hx he.1 he.2 (onBoundary x)
  rintro ⟨a, b, c, d, p, q, hab, hbc, hcd, hp, hq, hdis, hP, hQ⟩
  have hs (v : Fin (railPanelBoundary R i j).length) :
      v.val < (R.walk i).support.length + ((R.walk j).length + 1) := by
    simpa [railPanelBoundary] using v.isLt
  by_cases hc : c.val < (R.walk i).support.length
  · have hla : a.val < (R.walk i).support.length :=
      (show a.val < c.val from hab.trans hbc).trans hc
    have hcl : c.val ≤ (R.walk i).length := by simpa using hc
    have hal : a.val ≤ (R.walk i).length := by simpa using hla
    have he := endsAdjacent (hab.trans hbc) p hP
    change G.Adj ((R.walk i).support ++ (R.walk j).support.reverse)[a.val]
      ((R.walk i).support ++ (R.walk j).support.reverse)[c.val] at he
    rw [List.getElem_append_left hla, List.getElem_append_left hc,
      ← (R.walk i).getVert_eq_support_getElem hal, ← (R.walk i).getVert_eq_support_getElem hcl] at he
    exact no_rail_edge_of_gap R stable i (by change a.val < b.val at hab; change b.val < c.val at hbc; omega) hcl he
  · by_cases hb : b.val < (R.walk i).support.length
    · exact noTwist (twist_of_panel_cross R hij hn hab hbc hcd hb (Nat.le_of_not_lt hc)
        p q hp hq hdis hP hQ)
    · let m := (R.walk i).support.length
      let n := (R.walk j).length
      have hmb : m ≤ b.val := Nat.le_of_not_lt hb
      have hmd : m ≤ d.val := hmb.trans (hbc.trans hcd).le
      let B := n - (b.val - m)
      let D := n - (d.val - m)
      have hB : B ≤ n := Nat.sub_le _ _
      have hD : D ≤ n := Nat.sub_le _ _
      have hbound := hs d
      have hgap : D + 1 < B := by
        change b.val < c.val at hbc
        change c.val < d.val at hcd
        change d.val < m + (n + 1) at hbound
        dsimp only [B, D]
        omega
      have he := endsAdjacent (hbc.trans hcd) q hQ
      change G.Adj ((R.walk i).support ++ (R.walk j).support.reverse)[b.val]
        ((R.walk i).support ++ (R.walk j).support.reverse)[d.val] at he
      rw [List.getElem_append_right hmb, List.getElem_append_right hmd, List.getElem_reverse,
        List.getElem_reverse] at he
      have h' : G.Adj ((R.walk j).getVert B) ((R.walk j).getVert D) := by
        rw [(R.walk j).getVert_eq_support_getElem hB, (R.walk j).getVert_eq_support_getElem hD]
        simpa [B, D, n, m] using he
      exact no_rail_edge_of_gap R stable j hgap hB h'.symm

/-- In width one the relative connectivity and stability hypotheses force the
section graph to be the induced rail itself. -/
theorem vertices_eq_rail_of_width_one (R : SectionRailBoundary G 1)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected) :
    R.vertices = R.rail 0 := by
  refine Subset.antisymm ?_ (fun _ hx => R.within 0 hx)
  intro v hv
  by_contra h
  have hoff : v ∉ R.rails := by
    rintro h'
    obtain ⟨i, hi⟩ := mem_iUnion.mp h'
    exact h (Subsingleton.elim i (0 : Fin 1) ▸ hi)
  let x : ↥(R.vertices \ R.rails) := ⟨v, hv, hoff⟩
  obtain ⟨i, j, hij, _⟩ := offRail_has_two_attachments R hconn stable
    ((G.induce (R.vertices \ R.rails)).connectedComponentMk x)
  exact hij (Subsingleton.elim i j)

/-- The width-one case of KNTW Lemma 2.3. The unique rail can be placed on a
unit-circle arc in its path order. -/
theorem discDrawing_width_one [Finite V] (R : SectionRailBoundary G 1)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected) :
    Nonempty R.DiscDrawing := by
  classical
  let p := R.walk 0
  have hV : R.vertices = R.rail 0 := vertices_eq_rail_of_width_one R stable hconn
  let L := p.support
  have hL : L.Nodup := (R.path 0).support_nodup
  let N : ℝ := L.length
  have hN : 0 < N := by
    dsimp only [N]
    exact_mod_cast (show 0 < L.length by simp [L])
  let idx (x : V) := L.idxOf x
  let pos (n : ℕ) : ℝ := n / N
  have posMono : StrictMono pos := by
    intro a b h
    exact (div_lt_div_iff_of_pos_right hN).mpr (by exact_mod_cast h)
  let t (v : V) : unitInterval := ⟨pos (idx v), div_nonneg (Nat.cast_nonneg _) hN.le,
    (div_le_one hN).mpr (by
      dsimp only [idx, N]
      exact_mod_cast (List.idxOf_le_length (a := v) (l := L)))⟩
  let f (x : unitInterval) : ℂ := Complex.exp (-(x.val : ℂ) * Complex.I)
  have hπ : (1 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
  have hf : Function.Injective f := by
    intro a b he
    have he' : Circle.exp (-a.val) = Circle.exp (-b.val) := by
      apply Subtype.ext
      rw [Circle.coe_exp, Circle.coe_exp]
      simpa only [Complex.ofReal_neg] using he
    have h := Circle.exp_injOn_Icc (a := -1) (b := 0) (by simpa using hπ)
      (show -a.val ∈ Icc (-1 : ℝ) 0 from ⟨by linarith [a.property.2], by linarith [a.property.1]⟩)
      (show -b.val ∈ Icc (-1 : ℝ) 0 from ⟨by linarith [b.property.2], by linarith [b.property.1]⟩) he'
    exact Subtype.ext (neg_injective h)
  have hfCont : Continuous f := by dsimp [f]; fun_prop
  have hfNorm (x : unitInterval) : ‖f x‖ = 1 := by simp [f, Complex.norm_exp]
  have inSupport {v : V} (hv : v ∈ R.vertices) : v ∈ L := by
    change v ∈ R.rail 0
    rwa [← hV]
  have htInj : InjOn t R.vertices := by
    intro u hu v hv he
    have h : idx u = idx v := posMono.injective (congrArg Subtype.val he)
    exact (List.idxOf_inj (inSupport hu)).mp h
  have indexAt {n : ℕ} (hn : n ≤ p.length) : idx (p.getVert n) = n := by
    rw [p.getVert_eq_support_getElem hn]
    exact hL.idxOf_getElem _ _
  have edgeIdx {u v : V} (hu : u ∈ R.vertices) (hv : v ∈ R.vertices) (e : G.Adj u v) :
      ∃ n, (idx u = n ∧ idx v = n + 1) ∨ (idx u = n + 1 ∧ idx v = n) := by
    obtain ⟨n, hn, he⟩ := (p.mk_mem_edges_iff_exists).mp
      (Walk.mem_edgeSet.mp (rail_edge_of_adj R stable 0 (hV ▸ hu) (hV ▸ hv) e))
    have ha := indexAt hn.le
    have hb := indexAt (Nat.succ_le_of_lt hn)
    refine ⟨n, ?_⟩
    rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact Or.inl ⟨ha, hb⟩
    · exact Or.inr ⟨hb, ha⟩
  let interval (u v : V) : Set unitInterval := Icc (min (t u) (t v)) (max (t u) (t v))
  have edgeInterval {u v : V} {n : ℕ}
      (hn : (idx u = n ∧ idx v = n + 1) ∨ (idx u = n + 1 ∧ idx v = n)) {x : unitInterval}
      (hx : x ∈ interval u v) : pos n ≤ x.val ∧ x.val ≤ pos (n + 1) := by
    have hlt : pos n < pos (n + 1) := posMono (Nat.lt_succ_self n)
    change min (pos (idx u)) (pos (idx v)) ≤ x.val ∧ x.val ≤ max (pos (idx u)) (pos (idx v)) at hx
    rcases hn with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · simpa [hu, hv, min_eq_left hlt.le, max_eq_right hlt.le] using hx
    · simpa [hu, hv, min_eq_right hlt.le, max_eq_left hlt.le] using hx
  have intervalEnd {u v : V} {n : ℕ}
      (hn : (idx u = n ∧ idx v = n + 1) ∨ (idx u = n + 1 ∧ idx v = n))
      {x : unitInterval} (hx : x.val = pos n ∨ x.val = pos (n + 1)) : x = t u ∨ x = t v := by
    have eq {w : V} {r : ℕ} (hw : idx w = r) (hr : x.val = pos r) : x = t w :=
      Subtype.ext (hr.trans (congrArg pos hw.symm))
    rcases hn with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact hx.imp (eq hu) (eq hv)
    · exact hx.elim (fun h => Or.inr (eq hv h)) (fun h => Or.inl (eq hu h))
  let E : GraphMinor.HP25.PlaneEmbedding G R.vertices := {
    pt := f ∘ t
    line := fun u v => f '' interval u v
    finite := Set.toFinite _
    injOn := fun _ hu _ hv h => htInj hu hv (hf h)
    line_comm := fun u v => by simp only [interval, min_comm (t u), max_comm (t u)]
    isLine := by
      intro u hu v hv he
      change IsLineWithEnds (f '' interval u v) (f (t u)) (f (t v))
      have hne : t u ≠ t v := fun h => he.ne (htInj hu hv h)
      rcases lt_or_gt_of_ne hne with h | h
      · simpa [interval, min_eq_left h.le, max_eq_right h.le] using
          GraphMinor.GM07.isLineWithEnds_image_Icc_of_injOn hfCont h hf.injOn
      · simpa [interval, min_eq_right h.le, max_eq_left h.le] using
          (GraphMinor.GM07.isLineWithEnds_image_Icc_of_injOn hfCont h hf.injOn).symm
    inter := by
      rintro u hu v hv a ha b hb e e' hne _ ⟨⟨x, hx, rfl⟩, y, hy, hyx⟩
      have hey : y = x := hf hyx
      subst y
      obtain ⟨m, hm⟩ := edgeIdx hu hv e
      obtain ⟨n, hn⟩ := edgeIdx ha hb e'
      have hmn : m ≠ n := by
        intro h
        subst n
        have eq {w z : V} (hw : w ∈ R.vertices) (he : idx w = idx z) : w = z :=
          (List.idxOf_inj (inSupport hw)).mp he
        exact hne (Sym2.eq_iff.mpr (by
          rcases hm with ⟨hu', hv'⟩ | ⟨hu', hv'⟩ <;> rcases hn with ⟨ha', hb'⟩ | ⟨ha', hb'⟩
          · exact Or.inl ⟨eq hu (hu'.trans ha'.symm), eq hv (hv'.trans hb'.symm)⟩
          · exact Or.inr ⟨eq hu (hu'.trans hb'.symm), eq hv (hv'.trans ha'.symm)⟩
          · exact Or.inr ⟨eq hu (hu'.trans hb'.symm), eq hv (hv'.trans ha'.symm)⟩
          · exact Or.inl ⟨eq hu (hu'.trans ha'.symm), eq hv (hv'.trans hb'.symm)⟩))
      have hb₁ := edgeInterval hm hx
      have hb₂ := edgeInterval hn hy
      have meet {r s : ℕ} (hrs : r < s) (hs : pos s ≤ x.val) (hr : x.val ≤ pos (r + 1)) :
          x.val = pos (r + 1) ∧ x.val = pos s := by
        have h := posMono.monotone (Nat.succ_le_of_lt hrs)
        exact ⟨le_antisymm hr (h.trans hs), le_antisymm (hr.trans h) hs⟩
      have hx₁ : x = t u ∨ x = t v := intervalEnd hm (by
        rcases lt_or_gt_of_ne hmn with h | h
        · exact Or.inr (meet h hb₂.1 hb₁.2).1
        · exact Or.inl (meet h hb₁.1 hb₂.2).2)
      have hx₂ : x = t a ∨ x = t b := intervalEnd hn (by
        rcases lt_or_gt_of_ne hmn with h | h
        · exact Or.inl (meet h hb₂.1 hb₁.2).2
        · exact Or.inr (meet h hb₁.1 hb₂.2).1)
      rcases hx₁ with hx₁ | hx₁
      · exact ⟨u, ⟨Or.inl rfl, hx₂.imp (fun h => htInj hu ha (hx₁.symm.trans h))
          (fun h => htInj hu hb (hx₁.symm.trans h))⟩, congrArg f hx₁.symm⟩
      · exact ⟨v, ⟨Or.inr (mem_singleton v), hx₂.imp (fun h => htInj hv ha (hx₁.symm.trans h))
          (fun h => htInj hv hb (hx₁.symm.trans h))⟩, congrArg f hx₁.symm⟩
    avoid := by
      rintro u hu v hv e w hw ⟨x, hx, he⟩
      have he' : x = t w := hf he
      subst x
      obtain ⟨n, hn⟩ := edgeIdx hu hv e
      have bounds := edgeInterval hn hx
      have low := posMono.le_iff_le.mp bounds.1
      have high := posMono.le_iff_le.mp bounds.2
      have hw' : idx w = n ∨ idx w = n + 1 := by omega
      exact (intervalEnd hn (hw'.imp (congrArg pos) (congrArg pos))).imp (htInj hw hu) (htInj hw hv)
  }
  have side (i : Fin 1) : R.railImage E i ⊆ {z : ℂ | ‖z‖ = 1} := by
    rintro z (⟨v, _, rfl⟩ | h)
    · exact hfNorm (t v)
    · obtain ⟨_, x, _, rfl⟩ := mem_iUnion.mp h
      exact hfNorm x
  have first : idx (R.left 0) = 0 := by simpa [p] using indexAt (Nat.zero_le p.length)
  have last : idx (R.right 0) = p.length := by simpa [p] using indexAt (Nat.le_refl p.length)
  have hlen : 0 < p.length := by
    by_contra! h
    have he : p.getVert p.length = p.getVert 0 := by rw [Nat.eq_zero_of_le_zero h]
    exact R.advances 0 (by simpa [p] using he.symm)
  let θ (i : Fin (1 + 1)) : ℝ := pos (idx (R.discBoundary i))
  have d0 : R.discBoundary 0 = R.left 0 := rfl
  have d1 : R.discBoundary 1 = R.right 0 := rfl
  refine ⟨E, ?_, ⟨θ, ?_, ?_, fun i => ?_⟩, fun i _ => side i⟩
  · rintro z (⟨v, _, rfl⟩ | h)
    · exact le_of_eq (hfNorm (t v))
    · simp only [mem_iUnion] at h
      obtain ⟨_, _, _, _, _, x, _, rfl⟩ := h
      exact le_of_eq (hfNorm x)
  · intro i j hij
    fin_cases i <;> fin_cases j
    all_goals first
      | exact (False.elim ((by decide : ¬ ((0 : Fin 2) < 0)) hij))
      | exact (False.elim ((by decide : ¬ ((1 : Fin 2) < 0)) hij))
      | exact (False.elim ((by decide : ¬ ((1 : Fin 2) < 1)) hij))
      | change pos (idx (R.discBoundary 0)) < pos (idx (R.discBoundary 1))
        rw [d0, d1, first, last]
        exact posMono hlen
  · intro i j
    have hi := (t (R.discBoundary i)).property.2
    have hj := (t (R.discBoundary j)).property.1
    change θ i ≤ 1 at hi
    change 0 ≤ θ j at hj
    linarith
  · change f (t (R.discBoundary i)) = (1 : ℝ) * _
    simp [f, t, θ]

end Paper2.ExtBridges
