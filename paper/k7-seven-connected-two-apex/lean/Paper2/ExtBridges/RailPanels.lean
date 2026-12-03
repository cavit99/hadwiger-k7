module

public import Paper2.CapSociety
import Paper2.ExtBridges.DiscSocieties
import GraphMinor.GM07.Section5b
import GraphMinor.HP25.Gap43Core
import GraphMinor.HP25.Lemma33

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

private def panelLift (R : SectionRailBoundary G k) {i j : Fin k} (hij : i ≠ j) {a b : Fin k}
    {u v : railPanel R i j} (p : (G.induce (railPanel R i j)).Walk u v)
    (hp : p.IsPath) (hneq : u ≠ v) (hu : u.val ∈ R.rail a) (hv : v.val ∈ R.rail b)
    (internal : ∀ x ∈ p.support, x ≠ u → x ≠ v → x ∉ range (railPanelSociety R hij).boundary) :
    R.RailPath a b := by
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

/-- The index of a vertex in the support of a rail. -/
noncomputable def railPosition (R : SectionRailBoundary G k) (i : Fin k) (v : V) :
    ℕ := by
  classical
  exact (R.walk i).support.idxOf v

theorem railPosition_getVert (R : SectionRailBoundary G k) (i : Fin k)
    {n : ℕ} (hn : n ≤ (R.walk i).length) :
    railPosition R i ((R.walk i).getVert n) = n := by
  classical
  unfold railPosition
  rw [(R.walk i).getVert_eq_support_getElem hn]
  exact (R.path i).support_nodup.idxOf_getElem n _

theorem getVert_railPosition (R : SectionRailBoundary G k) {i : Fin k} {v : V}
    (hv : v ∈ R.rail i) :
    railPosition R i v ≤ (R.walk i).length ∧ (R.walk i).getVert (railPosition R i v) = v := by
  classical
  change v ∈ (R.walk i).support at hv
  have hn : railPosition R i v ≤ (R.walk i).length := by
    have ht := List.idxOf_lt_length_of_mem hv
    rw [Walk.length_support] at ht
    exact Nat.le_of_lt_succ ht
  refine ⟨hn, ?_⟩
  rw [(R.walk i).getVert_eq_support_getElem hn]
  exact List.getElem_idxOf _

private theorem before_iff_railPosition (R : SectionRailBoundary G k) {i : Fin k}
    {u v : V} (hu : u ∈ R.rail i) (hv : v ∈ R.rail i) :
    R.Before i u v ↔ railPosition R i u < railPosition R i v := by
  constructor
  · rintro ⟨a, b, hab, hb, rfl, rfl⟩
    simpa only [railPosition_getVert R i hb, railPosition_getVert R i (hab.le.trans hb)] using hab
  · intro h
    exact ⟨_, _, h, (getVert_railPosition R hv).1, (getVert_railPosition R hu).2,
      (getVert_railPosition R hv).2⟩

private theorem no_rail_edge_across (R : SectionRailBoundary G k)
    (stable : R.inducedLinkage.StableBridges) {i : Fin k} {a b c : V}
    (ha : a ∈ R.rail i) (hb : b ∈ R.rail i) (hc : c ∈ R.rail i)
    (hab : R.Before i a b) (hbc : R.Before i b c) : ¬ G.Adj a c := by
  have h₁ := (before_iff_railPosition R ha hb).mp hab
  have h₂ := (before_iff_railPosition R hb hc).mp hbc
  obtain ⟨_, h₃⟩ := getVert_railPosition R ha
  obtain ⟨hn, h₄⟩ := getVert_railPosition R hc
  rw [← h₃, ← h₄]
  exact no_rail_edge_of_gap R stable i (by omega) hn

private theorem offRail_path_to_attachment (R : SectionRailBoundary G k) {x : V}
    (hx : x ∈ R.vertices \ R.rails)
    (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent)
    (hxC : (⟨x, hx⟩ : ↥(R.vertices \ R.rails)) ∈ C.supp)
    {j : Fin k} (hj : R.OffRailAttaches C j) :
    ∃ y ∈ R.rail j, ∃ p : G.Walk x y, p.IsPath ∧ walkVertices p ⊆ R.vertices ∧
      ∀ z ∈ p.support, z ≠ y → z ∉ R.rails := by
  classical
  obtain ⟨y, hy, u, hu, e⟩ := hj
  obtain ⟨w⟩ := C.reachable_of_mem_supp hxC hu
  let q : G.Walk x u.val := w.map (SimpleGraph.Embedding.induce (R.vertices \ R.rails)).toHom
  let p := q.append e.toWalk
  have hq : walkVertices q ⊆ R.vertices \ R.rails := by
    intro v hv
    change v ∈ (w.map _).support at hv
    rw [Walk.support_map] at hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact z.property
  refine ⟨y, hy, p.toPath, p.toPath.property, ?_, ?_⟩
  · intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp (p.support_toPath_subset_support hz)
      with h | h
    · exact (hq h).1
    · rcases (show z = u.val ∨ z = y by simpa only [Adj.support_toWalk, List.mem_cons,
        List.not_mem_nil, or_false] using h) with rfl | rfl
      · exact u.property.1
      · exact R.within j hy
  · intro z hz hzy
    rcases (Walk.mem_support_append_iff _ _).mp (p.support_toPath_subset_support hz)
      with h | h
    · exact (hq h).2
    · have he' : z = u.val ∨ z = y := by
        simpa only [Adj.support_toWalk, List.mem_cons, List.not_mem_nil, or_false] using h
      exact (he'.resolve_right hzy).symm ▸ u.property.2

private theorem offRailAttaches_of_walk (R : SectionRailBoundary G k)
    (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent) {j : Fin k} {x y : V}
    (p : G.Walk x y) (hx : x ∈ R.vertices \ R.rails)
    (hxC : (⟨x, hx⟩ : ↥(R.vertices \ R.rails)) ∈ C.supp)
    (hy : y ∈ R.rail j) (hsec : walkVertices p ⊆ R.vertices)
    (hoff : ∀ z ∈ p.support, z ≠ y → z ∉ R.rails) :
    R.OffRailAttaches C j := by
  induction p with
  | nil => exact (hx.2 (R.rail_subset_rails j hy)).elim
  | @cons a b c e q ih =>
    by_cases he : b = c
    · exact ⟨c, hy, ⟨a, hx⟩, hxC, he ▸ e⟩
    · let w : ↥(R.vertices \ R.rails) := ⟨b, hsec (by simp [walkVertices]),
        hoff b (by simp) he⟩
      have hwC := C.mem_supp_of_adj_mem_supp hxC
        (show (G.induce (R.vertices \ R.rails)).Adj ⟨a, hx⟩ w from e)
      exact ih w.property hwC hy (fun v hv =>
        hsec (show v ∈ (Walk.cons e q).support from List.mem_cons.mpr (Or.inr hv)))
        (fun v hv hvc => hoff v (by simp [hv]) hvc)

private theorem railPath_component_attachments (R : SectionRailBoundary G k)
    {i j : Fin k} (P : R.RailPath i j) {x : V} (hpx : x ∈ P.walk.support)
    (hx : x ∈ R.vertices \ R.rails)
    (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent)
    (hxC : (⟨x, hx⟩ : ↥(R.vertices \ R.rails)) ∈ C.supp) :
    R.OffRailAttaches C i ∧ R.OffRailAttaches C j := by
  classical
  have hxa : x ≠ P.start := fun h => hx.2 (h.symm ▸ R.rail_subset_rails i P.start_rail)
  have hxc : x ≠ P.finish := fun h => hx.2 (h.symm ▸ R.rail_subset_rails j P.finish_rail)
  let A := P.walk.takeUntil x hpx
  let B := P.walk.dropUntil x hpx
  have hA : walkVertices A ⊆ walkVertices P.walk := P.walk.support_takeUntil_subset_support hpx
  have hB : walkVertices B ⊆ walkVertices P.walk := P.walk.support_dropUntil_subset_support hpx
  have hs {z : V} (h : z ∈ A.support) (h' : z ∈ B.support) : z = x :=
    GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil P.path hpx h h'
  have hAr : walkVertices A.reverse ⊆ walkVertices P.walk := by
    intro z hz
    change z ∈ A.reverse.support at hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hA hz
  refine ⟨offRailAttaches_of_walk R C A.reverse hx hxC P.start_rail (hAr.trans P.in_section) ?_,
    offRailAttaches_of_walk R C B hx hxC P.finish_rail (hB.trans P.in_section) ?_⟩
  · intro z hz hza
    rw [Walk.support_reverse, List.mem_reverse] at hz
    have hzc : z ≠ P.finish := fun e => hxc ((hs hz (e.symm ▸ B.end_mem_support)).symm.trans e)
    exact P.off_rails (hA hz) hza hzc
  · intro z hz hzc
    have hza : z ≠ P.start := fun e => hxa ((hs (e.symm ▸ A.start_mem_support) hz).symm.trans e)
    exact P.off_rails (hB hz) hza hzc

/-- The part of a tripod from its attachment to the opposite rail. -/
structure PanelLeg (R : SectionRailBoundary G k) (j : Fin k) where
  start : V
  finish : V
  walk : G.Walk start finish
  path : walk.IsPath
  finish_rail : finish ∈ R.rail j
  in_section : walkVertices walk ⊆ R.vertices
  off_rails : ∀ z ∈ walk.support, z ≠ finish → z ∉ R.rails

/-- The tripod from the proof of Lemma 3.2 in Kawarabayashi–Norine–Thomas–Wollan,
*K₆ minors in large 6-connected graphs* (arXiv:1203.2192). The bypass joins
the outer contacts `a,c`, and the middle contact `b` reaches the opposite
rail through the fixed leg. -/
structure PanelTripod (R : SectionRailBoundary G k) (i : Fin k) {j : Fin k}
    (L : PanelLeg R j) where
  a : V
  b : V
  c : V
  joint : V
  bypass : G.Walk a c
  middle : G.Walk b L.start
  connector : G.Walk joint L.start
  a_rail : a ∈ R.rail i
  b_rail : b ∈ R.rail i
  c_rail : c ∈ R.rail i
  ab : R.Before i a b
  bc : R.Before i b c
  joint_mem : joint ∈ bypass.support
  joint_ne_a : joint ≠ a
  joint_ne_c : joint ≠ c
  bypass_path : bypass.IsPath
  middle_path : middle.IsPath
  connector_path : connector.IsPath
  bypass_disjoint_middle : Disjoint (walkVertices bypass) (walkVertices middle)
  connector_meets_bypass : walkVertices connector ∩ walkVertices bypass ⊆ {joint}
  connector_meets_middle : walkVertices connector ∩ walkVertices middle ⊆ {L.start}
  meets_leg : (walkVertices bypass ∪ walkVertices middle ∪ walkVertices connector) ∩
    walkVertices L.walk ⊆ {L.start}
  in_section : walkVertices bypass ∪ walkVertices middle ∪ walkVertices connector ⊆ R.vertices
  off_rails : (walkVertices bypass ∪ walkVertices middle ∪ walkVertices connector) ∩
    R.rails ⊆ {a, b, c, L.start}

private theorem panelTripod_of_connector (R : SectionRailBoundary G k) {i j : Fin k}
    (P : R.RailPath i i) (Q : R.RailPath i j)
    (hab : R.Before i P.start Q.start) (hbc : R.Before i Q.start P.finish)
    (hdis : Disjoint (walkVertices P.walk) (walkVertices Q.walk))
    {t s : V} (ht : t ∈ P.walk.support) (hta : t ≠ P.start) (htc : t ≠ P.finish)
    (hs : s ∈ Q.walk.support) (hsb : s ≠ Q.start)
    (E : G.Walk t s) (hE : E.IsPath) (hEsec : walkVertices E ⊆ R.vertices)
    (hEB : walkVertices E ∩ walkVertices P.walk ⊆ {t})
    (hEM : walkVertices E ∩ walkVertices Q.walk ⊆ {s})
    (hEoff : ∀ z ∈ E.support, z ≠ s → z ∉ R.rails) :
    ∃ L : PanelLeg R j, Nonempty (PanelTripod R i L) := by
  classical
  let q := Q.walk.takeUntil s hs
  let l := Q.walk.dropUntil s hs
  have hq : walkVertices q ⊆ walkVertices Q.walk := Q.walk.support_takeUntil_subset_support hs
  have hl : walkVertices l ⊆ walkVertices Q.walk := Q.walk.support_dropUntil_subset_support hs
  have hs' : Q.start ∉ l.support := fun h =>
    hsb (GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil Q.path hs q.start_mem_support h).symm
  let L : PanelLeg R j := {
    start := s
    finish := Q.finish
    walk := l
    path := Q.path.dropUntil hs
    finish_rail := Q.finish_rail
    in_section := hl.trans Q.in_section
    off_rails := fun z hz hzd =>
      Q.off_rails (hl hz) (fun h => hs' (h ▸ hz)) hzd }
  refine ⟨L, ⟨{
    a := P.start
    b := Q.start
    c := P.finish
    joint := t
    bypass := P.walk
    middle := q
    connector := E
    a_rail := P.start_rail
    b_rail := Q.start_rail
    c_rail := P.finish_rail
    ab := hab
    bc := hbc
    joint_mem := ht
    joint_ne_a := hta
    joint_ne_c := htc
    bypass_path := P.path
    middle_path := Q.path.takeUntil hs
    connector_path := hE
    bypass_disjoint_middle := hdis.mono_right hq
    connector_meets_bypass := hEB
    connector_meets_middle := fun _ h => hEM ⟨h.1, hq h.2⟩
    meets_leg := ?_
    in_section := union_subset (union_subset P.in_section (hq.trans Q.in_section)) hEsec
    off_rails := ?_ }⟩⟩
  · rintro z ⟨(hz | hz) | hz, hlz⟩
    · exact (disjoint_left.mp hdis hz (hl hlz)).elim
    · exact GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil Q.path hs hz hlz
    · exact hEM ⟨hz, hl hlz⟩
  · rintro z ⟨(hz | hz) | hz, hzR⟩
    · by_contra! hn
      exact P.off_rails hz (fun h => hn (Or.inl h)) (fun h => hn (Or.inr (Or.inr (Or.inl h)))) hzR
    · by_contra! hn
      have hzd : z ≠ Q.finish := by
        intro he
        have hzl : z ∈ l.support := he ▸ l.end_mem_support
        exact hn (Or.inr (Or.inr (Or.inr
          (GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil Q.path hs hz hzl))))
      exact Q.off_rails (hq hz) (fun h => hn (Or.inr (Or.inl h))) hzd hzR
    · by_contra! hn
      exact hEoff z hz (fun h => hn (Or.inr (Or.inr (Or.inr h)))) hzR

private def reverseRailPath (R : SectionRailBoundary G k) {i j : Fin k}
    (P : R.RailPath i j) : R.RailPath j i where
  start := P.finish
  finish := P.start
  walk := P.walk.reverse
  path := P.path.reverse
  nontrivial := P.nontrivial.symm
  start_rail := P.finish_rail
  finish_rail := P.start_rail
  in_section := by simpa only [walkVertices, Walk.support_reverse, List.mem_reverse] using P.in_section
  off_rails := by
    intro z hz he₁ he₂
    change z ∈ P.walk.reverse.support at hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact P.off_rails hz he₂ he₁

private theorem twist_of_rail_rungs (R : SectionRailBoundary G k) {i j : Fin k}
    {next : Fin k → Fin k → Prop} (hn : next i j ∨ next j i) (P Q : R.RailPath i j)
    (hdis : Disjoint (walkVertices P.walk) (walkVertices Q.walk))
    (hi : R.Before i P.start Q.start) (hj : R.Before j Q.finish P.finish) :
    R.HasTwist next := by
  rcases hn with h | h
  · exact ⟨i, j, h, P, Q, hdis, hi, hj⟩
  · refine ⟨j, i, h, reverseRailPath R Q, reverseRailPath R P, ?_, hj, hi⟩
    simpa only [reverseRailPath, walkVertices, Walk.support_reverse, List.mem_reverse] using hdis.symm

private noncomputable def rung_of_bypass_prefix (R : SectionRailBoundary G k) {i j : Fin k} (hij : i ≠ j)
    (P : R.RailPath i i) {t y : V} (ht : t ∈ P.walk.support) (htc : t ≠ P.finish)
    (hy : y ∈ R.rail j) (E : G.Walk t y) (hE : E.IsPath) (hEsec : walkVertices E ⊆ R.vertices)
    (hEP : walkVertices E ∩ walkVertices P.walk ⊆ {t})
    (hEoff : ∀ z ∈ E.support, z ≠ y → z ∉ R.rails) : R.RailPath i j := by
  classical
  let p := P.walk.takeUntil t ht
  have hp : walkVertices p ⊆ walkVertices P.walk := P.walk.support_takeUntil_subset_support ht
  refine {
    start := P.start
    finish := y
    walk := p.append E
    path := GraphMinor.HP25.isPath_append_of (P.path.takeUntil ht) hE (fun z hz he => hEP ⟨he, hp hz⟩)
    nontrivial := fun h => hij (rail_unique R P.start_rail (h.symm ▸ hy))
    start_rail := P.start_rail
    finish_rail := hy
    in_section := ?_
    off_rails := ?_ }
  · intro z hz
    exact (Walk.mem_support_append_iff p E).mp hz |>.elim
      (fun h => P.in_section (hp h)) (fun h => hEsec h)
  · intro z hz hza hzy
    rcases (Walk.mem_support_append_iff p E).mp hz with h | h
    · have he : z ≠ P.finish := fun he => htc
        ((GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil P.path ht h
          (show z ∈ (P.walk.dropUntil t ht).support from
            he.symm ▸ (P.walk.dropUntil t ht).end_mem_support)).symm.trans he)
      exact P.off_rails (hp h) hza he
    · exact hEoff z h hzy

private theorem twist_of_bypass_spur (R : SectionRailBoundary G k) {i j : Fin k}
    (hij : i ≠ j) {next : Fin k → Fin k → Prop} (hn : next i j ∨ next j i)
    (P : R.RailPath i i) (Q : R.RailPath i j)
    (hab : R.Before i P.start Q.start) (hbc : R.Before i Q.start P.finish)
    (hPQ : Disjoint (walkVertices P.walk) (walkVertices Q.walk))
    {t y : V} (ht : t ∈ P.walk.support) (hta : t ≠ P.start) (htc : t ≠ P.finish)
    (hy : y ∈ R.rail j) (hyQ : y ≠ Q.finish)
    (E : G.Walk t y) (hE : E.IsPath) (hEsec : walkVertices E ⊆ R.vertices)
    (hEP : walkVertices E ∩ walkVertices P.walk ⊆ {t})
    (hEQ : Disjoint (walkVertices E) (walkVertices Q.walk))
    (hEoff : ∀ z ∈ E.support, z ≠ y → z ∉ R.rails) : R.HasTwist next := by
  classical
  have hlt : R.Before j Q.finish y ∨ R.Before j y Q.finish := by
    have hne : railPosition R j Q.finish ≠ railPosition R j y := by
      intro h
      exact hyQ ((getVert_railPosition R hy).2.symm.trans
        ((congrArg (R.walk j).getVert h.symm).trans (getVert_railPosition R Q.finish_rail).2))
    exact (lt_or_gt_of_ne hne).imp (before_iff_railPosition R Q.finish_rail hy).mpr
      (before_iff_railPosition R hy Q.finish_rail).mpr
  have hRung (B : R.RailPath i i) (htB : t ∈ B.walk.support) (htB' : t ≠ B.finish)
      (hBP : walkVertices B.walk ⊆ walkVertices P.walk) :
      let T := rung_of_bypass_prefix R hij B htB htB' hy
        E hE hEsec (fun _ hu => hEP ⟨hu.1, hBP hu.2⟩) hEoff
      Disjoint (walkVertices T.walk) (walkVertices Q.walk) := by
    intro T
    apply Set.disjoint_left.mpr
    intro u hu huQ
    change u ∈ ((B.walk.takeUntil t htB).append E).support at hu
    rcases (Walk.mem_support_append_iff _ _).mp hu with hu' | hu'
    · exact Set.disjoint_left.mp hPQ (hBP (B.walk.support_takeUntil_subset_support htB hu')) huQ
    · exact Set.disjoint_left.mp hEQ hu' huQ
  rcases hlt with h | h
  · let T := rung_of_bypass_prefix R hij P ht htc hy E hE hEsec hEP hEoff
    exact twist_of_rail_rungs R hn T Q (hRung P ht htc (subset_refl _)) hab h
  · let B := reverseRailPath R P
    have htB : t ∈ B.walk.support := by
      simpa only [B, reverseRailPath, Walk.support_reverse, List.mem_reverse] using ht
    have hBP : walkVertices B.walk ⊆ walkVertices P.walk := by
      simp only [B, reverseRailPath, walkVertices, Walk.support_reverse, List.mem_reverse, subset_refl]
    let T := rung_of_bypass_prefix R hij B htB hta hy E hE hEsec
      (fun _ hu => hEP ⟨hu.1, hBP hu.2⟩) hEoff
    exact twist_of_rail_rungs R hn Q T (hRung B htB hta hBP).symm hbc h

private theorem tripod_or_twist_of_mixed_cross (R : SectionRailBoundary G k) {i j : Fin k}
    (hij : i ≠ j) {next : Fin k → Fin k → Prop} (hn : next i j ∨ next j i)
    (stable : R.inducedLinkage.StableBridges)
    (P : R.RailPath i i) (Q : R.RailPath i j)
    (hab : R.Before i P.start Q.start) (hbc : R.Before i Q.start P.finish)
    (hPpanel : walkVertices P.walk ⊆ railPanel R i j)
    (hdis : Disjoint (walkVertices P.walk) (walkVertices Q.walk)) :
    R.HasTwist next ∨ ∃ L : PanelLeg R j, Nonempty (PanelTripod R i L) := by
  classical
  have hxExists : ∃ x ∈ P.walk.support, x ≠ P.start ∧ x ≠ P.finish := by
    by_contra! h
    exact no_rail_edge_across R stable P.start_rail Q.start_rail P.finish_rail hab hbc
      (adj_of_support_pair P.walk P.nontrivial (fun v hv => by
        by_cases he : v = P.start
        · exact Or.inl he
        · exact Or.inr (h v hv he)))
  obtain ⟨x, hx, hxa, hxc⟩ := hxExists
  have hxOff := P.off_rails hx hxa hxc
  have hxP := (hPpanel hx).resolve_left (fun h => hxOff (h.elim
    (fun hi => R.rail_subset_rails i hi) (fun hj => R.rail_subset_rails j hj)))
  obtain ⟨C, _, hCj, _, w, hw, rfl⟩ := hxP
  obtain ⟨y, hy, F, hFpath, hFsec, hFoff⟩ := offRail_path_to_attachment R w.property C hw hCj
  let D : Set V := walkVertices Q.walk ∪ {y}
  obtain ⟨z, hzD, F', hF', hD, hF'path⟩ :=
    GraphMinor.HP25.exists_first_hit D F (Or.inr rfl)
  obtain ⟨t, ht, E', hE', hP, hE'path⟩ :=
    GraphMinor.HP25.exists_first_hit (walkVertices P.walk) F'.reverse hx
  let E := E'.reverse
  have hsub {u : V} (hu : u ∈ E.support) : u ∈ F.support := by
    have hu' : u ∈ E'.support := by simpa only [E, Walk.support_reverse, List.mem_reverse] using hu
    exact hF' u (by simpa only [Walk.support_reverse, List.mem_reverse] using hE' u hu')
  have hzP : z ∉ P.walk.support := by
    rcases hzD with hz | rfl
    · exact fun hz' => Set.disjoint_left.mp hdis hz' hz
    · intro hyP
      have hyR := R.rail_subset_rails j hy
      by_cases he : z = P.start
      · exact hij (rail_unique R P.start_rail (he ▸ hy))
      by_cases he' : z = P.finish
      · exact hij (rail_unique R P.finish_rail (he' ▸ hy))
      exact P.off_rails hyP he he' hyR
  have hEoff : ∀ u ∈ E.support, u ≠ z → u ∉ R.rails := by
    intro u hu huz
    have hu' : u ∈ E'.support := by simpa only [E, Walk.support_reverse, List.mem_reverse] using hu
    have hu'' : u ∈ F'.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hE' u hu'
    exact hFoff u (hF' u hu'') (fun h => hD u hu'' huz (Or.inr h))
  have htR := hEoff t E.start_mem_support (fun he => hzP (he ▸ ht))
  have hta : t ≠ P.start := fun h => htR (h ▸ R.rail_subset_rails i P.start_rail)
  have htc : t ≠ P.finish := fun h => htR (h ▸ R.rail_subset_rails i P.finish_rail)
  have hEpath := (hE'path ((hF'path hFpath).reverse)).reverse
  have hEsec : walkVertices E ⊆ R.vertices := fun _ hu => hFsec (hsub hu)
  have hEP : walkVertices E ∩ walkVertices P.walk ⊆ {t} := by
    rintro u ⟨huE, huP⟩
    change u ∈ E.support at huE
    by_contra hne
    exact hP u (by simpa only [E, Walk.support_reverse, List.mem_reverse] using huE) hne huP
  have hEQ {u : V} (hu : u ∈ E.support) (huQ : u ∈ Q.walk.support) : u = z := by
    have hu' : u ∈ E'.support := by simpa only [E, Walk.support_reverse, List.mem_reverse] using hu
    have hu'' : u ∈ F'.support := by
      simpa only [Walk.support_reverse, List.mem_reverse] using hE' u hu'
    by_contra hne
    exact hD u hu'' hne (Or.inl huQ)
  by_cases hz : z ∈ Q.walk.support
  · have hzb : z ≠ Q.start := by
      intro he
      apply hFoff z (hF' z F'.end_mem_support) ?_ (he.symm ▸ R.rail_subset_rails i Q.start_rail)
      exact fun h => hij (rail_unique R Q.start_rail ((he.symm.trans h) ▸ hy))
    exact Or.inr (panelTripod_of_connector R P Q hab hbc hdis ht hta htc hz hzb E hEpath hEsec
      hEP (fun _ hu => hEQ hu.1 hu.2) hEoff)
  · have hzy : z = y := hzD.resolve_left hz
    have hne : z ≠ Q.finish := fun h => hz (h.symm ▸ Q.walk.end_mem_support)
    have hd : Disjoint (walkVertices E) (walkVertices Q.walk) :=
      Set.disjoint_left.mpr (fun _ h₁ h₂ => hz (hEQ h₁ h₂ ▸ h₂))
    exact Or.inl (twist_of_bypass_spur R hij hn P Q hab hbc hdis ht hta htc
      (hzy.symm ▸ hy) hne E hEpath hEsec hEP hd hEoff)

private theorem tripod_or_twist_of_four_on_rail (R : SectionRailBoundary G k) {i j : Fin k}
    (hij : i ≠ j) {next : Fin k → Fin k → Prop} (hn : next i j ∨ next j i)
    (stable : R.inducedLinkage.StableBridges) (P Q : R.RailPath i i)
    (hab : R.Before i P.start Q.start) (hbc : R.Before i Q.start P.finish)
    (hcd : R.Before i P.finish Q.finish)
    (hPpanel : walkVertices P.walk ⊆ railPanel R i j)
    (hQpanel : walkVertices Q.walk ⊆ railPanel R i j)
    (hdis : Disjoint (walkVertices P.walk) (walkVertices Q.walk)) :
    R.HasTwist next ∨ ∃ L : PanelLeg R j, Nonempty (PanelTripod R i L) := by
  classical
  have hxExists : ∃ x ∈ P.walk.support, x ≠ P.start ∧ x ≠ P.finish := by
    by_contra! h
    exact no_rail_edge_across R stable P.start_rail Q.start_rail P.finish_rail hab hbc
      (adj_of_support_pair P.walk P.nontrivial (fun v hv => by
        by_cases he : v = P.start
        · exact Or.inl he
        · exact Or.inr (h v hv he)))
  obtain ⟨x, hx, hxa, hxc⟩ := hxExists
  have hxOff := P.off_rails hx hxa hxc
  have hxP := (hPpanel hx).resolve_left (fun h => hxOff (h.elim
    (fun hi => R.rail_subset_rails i hi) (fun hj => R.rail_subset_rails j hj)))
  obtain ⟨C, _, hCj, _, w, hw, rfl⟩ := hxP
  obtain ⟨y, hy, F, hFpath, hFsec, hFoff⟩ := offRail_path_to_attachment R w.property C hw hCj
  let D := walkVertices P.walk ∪ walkVertices Q.walk
  obtain ⟨t, ht, E', hE', hD, hE'path⟩ :=
    GraphMinor.HP25.exists_first_hit D F.reverse (Or.inl hx)
  let E := E'.reverse
  have hsub {u : V} (hu : u ∈ E.support) : u ∈ F.support := by
    have hu' : u ∈ E'.support := by simpa only [E, Walk.support_reverse, List.mem_reverse] using hu
    simpa only [Walk.support_reverse, List.mem_reverse] using hE' u hu'
  have hOut {u : V} (hu : u ∈ E.support) (hut : u ≠ t) : u ∉ D := by
    apply hD u ?_ hut
    simpa only [E, Walk.support_reverse, List.mem_reverse] using hu
  have hEpath := (hE'path hFpath.reverse).reverse
  have hEsec : walkVertices E ⊆ R.vertices := fun _ hu => hFsec (hsub hu)
  have hEoff : ∀ u ∈ E.support, u ≠ y → u ∉ R.rails := fun u hu h => hFoff u (hsub hu) h
  have htOff : t ∉ R.rails := by
    apply hEoff t E.start_mem_support
    intro he
    rcases ht with hP | hQ
    · have ha : t ≠ P.start := fun h => hij (rail_unique R P.start_rail ((h.symm.trans he).symm ▸ hy))
      have hc : t ≠ P.finish := fun h => hij (rail_unique R P.finish_rail ((h.symm.trans he).symm ▸ hy))
      exact P.off_rails hP ha hc (he.symm ▸ R.rail_subset_rails j hy)
    · have ha : t ≠ Q.start := fun h => hij (rail_unique R Q.start_rail ((h.symm.trans he).symm ▸ hy))
      have hc : t ≠ Q.finish := fun h => hij (rail_unique R Q.finish_rail ((h.symm.trans he).symm ▸ hy))
      exact Q.off_rails hQ ha hc (he.symm ▸ R.rail_subset_rails j hy)
  have splice (A B : R.RailPath i i) (hA : t ∈ A.walk.support)
      (hAin : walkVertices A.walk ⊆ D) (hBin : walkVertices B.walk ⊆ D)
      (hAB : Disjoint (walkVertices A.walk) (walkVertices B.walk)) :
      ∃ T : R.RailPath i j, T.start = A.start ∧
        Disjoint (walkVertices T.walk) (walkVertices B.walk) := by
    have hta : t ≠ A.finish := fun h => htOff (h.symm ▸ R.rail_subset_rails i A.finish_rail)
    have hEA : walkVertices E ∩ walkVertices A.walk ⊆ {t} := by
      rintro u ⟨huE, huA⟩
      by_contra he
      exact hOut huE he (hAin huA)
    let T := rung_of_bypass_prefix R hij A hA hta hy E hEpath hEsec hEA hEoff
    refine ⟨T, rfl, Set.disjoint_left.mpr ?_⟩
    intro u hu huB
    change u ∈ ((A.walk.takeUntil t hA).append E).support at hu
    rcases (Walk.mem_support_append_iff _ _).mp hu with hu' | hu'
    · exact Set.disjoint_left.mp hAB (A.walk.support_takeUntil_subset_support hA hu') huB
    · by_cases hut : u = t
      · exact Set.disjoint_left.mp hAB hA (hut ▸ huB)
      · exact hOut hu' hut (hBin huB)
  rcases ht with htP | htQ
  · let P' := reverseRailPath R P
    have he : walkVertices P'.walk = walkVertices P.walk := by
      ext v
      change v ∈ P.walk.reverse.support ↔ v ∈ P.walk.support
      simp only [Walk.support_reverse, List.mem_reverse]
    have htP' : t ∈ walkVertices P'.walk := he.symm ▸ (show t ∈ walkVertices P.walk from htP)
    obtain ⟨T, hT, hd⟩ := splice P' Q htP'
      (he.symm ▸ (show walkVertices P.walk ⊆ D from subset_union_left))
      subset_union_right (he.symm ▸ hdis)
    change T.start = P.finish at hT
    exact tripod_or_twist_of_mixed_cross R hij hn stable Q T (hT.symm ▸ hbc) (hT.symm ▸ hcd)
      hQpanel hd.symm
  · obtain ⟨T, hT, hd⟩ := splice Q P htQ subset_union_right subset_union_left hdis.symm
    exact tripod_or_twist_of_mixed_cross R hij hn stable P T (hT.symm ▸ hab) (hT.symm ▸ hbc)
      hPpanel hd.symm

private theorem railPanel_comm (R : SectionRailBoundary G k) (i j : Fin k) :
    railPanel R i j = railPanel R j i := by
  ext v
  have swap (a b : Fin k) : v ∈ railPanel R a b → v ∈ railPanel R b a := by
    rintro (h | ⟨C, ha, hb, hother, w, hw, rfl⟩)
    · exact Or.inl h.symm
    · exact Or.inr ⟨C, hb, ha, fun t ht => (hother t ht).symm, w, hw, rfl⟩
  exact ⟨swap i j, swap j i⟩

/-- A panel cross yields a twist or a tripod based on one of its two rails. -/
theorem tripod_or_twist_of_panel_cross (R : SectionRailBoundary G k) {i j : Fin k}
    (hij : i ≠ j) {next : Fin k → Fin k → Prop} (hn : next i j)
    (stable : R.inducedLinkage.StableBridges)
    (hcross : (railPanelSociety R hij).HasCross) :
    R.HasTwist next ∨
      (∃ L : PanelLeg R j, Nonempty (PanelTripod R i L)) ∨
      ∃ L : PanelLeg R i, Nonempty (PanelTripod R j L) := by
  let S := railPanelSociety R hij
  obtain ⟨a, b, c, d, p, q, hab, hbc, hcd, hp, hq, hdis, hP, hQ⟩ := hcross
  let m := (R.walk i).support.length
  have inLeft (x : Fin (railPanelBoundary R i j).length) (hx : x.val < m) :
      (S.boundary x).val ∈ R.rail i := by
    change ((R.walk i).support ++ (R.walk j).support.reverse)[x.val] ∈ (R.walk i).support
    rw [List.getElem_append_left hx]
    exact List.getElem_mem hx
  have inRight (x : Fin (railPanelBoundary R i j).length) (hx : m ≤ x.val) :
      (S.boundary x).val ∈ R.rail j := by
    change ((R.walk i).support ++ (R.walk j).support.reverse)[x.val] ∈ (R.walk j).support
    rw [List.getElem_append_right hx, ← List.mem_reverse]
    exact List.getElem_mem _
  have hneP : S.boundary a ≠ S.boundary c := fun h => (hab.trans hbc).ne (S.boundary.injective h)
  have hneQ : S.boundary b ≠ S.boundary d := fun h => (hbc.trans hcd).ne (S.boundary.injective h)
  let f := (SimpleGraph.Embedding.induce (G := G) (railPanel R i j)).toHom
  have hMap {u v : railPanel R i j} (w : (G.induce (railPanel R i j)).Walk u v) :
      walkVertices (w.map f) ⊆ railPanel R i j := by
    intro x hx
    change x ∈ (w.map f).support at hx
    rw [Walk.support_map] at hx
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hx
    exact z.property
  have hdMap : Disjoint (walkVertices (p.map f)) (walkVertices (q.map f)) := by
    apply Set.disjoint_left.mpr
    intro x hx hx'
    change x ∈ (p.map f).support at hx
    change x ∈ (q.map f).support at hx'
    rw [Walk.support_map] at hx hx'
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hx
    obtain ⟨v, hv, he⟩ := List.mem_map.mp hx'
    exact Set.disjoint_left.mp hdis hu ((Subtype.ext he : v = u) ▸ hv)
  by_cases hc : c.val < m
  · have ha : a.val < m := (show a.val < c.val from hab.trans hbc).trans hc
    have hb : b.val < m := (show b.val < c.val from hbc).trans hc
    let P := panelLift R hij p hp hneP (inLeft a ha) (inLeft c hc) hP
    have h₁ := panel_left_before R hij hab hb
    have h₂ := panel_left_before R hij hbc hc
    by_cases hd : d.val < m
    · let Q := panelLift R hij q hq hneQ (inLeft b hb) (inLeft d hd) hQ
      exact (tripod_or_twist_of_four_on_rail R hij (Or.inl hn) stable P Q h₁ h₂
        (panel_left_before R hij hcd hd) (hMap p) (hMap q) hdMap).imp id Or.inl
    · let Q := panelLift R hij q hq hneQ (inLeft b hb) (inRight d (Nat.le_of_not_lt hd)) hQ
      exact (tripod_or_twist_of_mixed_cross R hij (Or.inl hn) stable P Q h₁ h₂
        (hMap p) hdMap).imp id Or.inl
  · by_cases hb : b.val < m
    · exact Or.inl (twist_of_panel_cross R hij hn hab hbc hcd hb (Nat.le_of_not_lt hc) p q
        hp hq hdis hP hQ)
    · have hb' : m ≤ b.val := Nat.le_of_not_lt hb
      have hc' : m ≤ c.val := hb'.trans hbc.le
      have hd' : m ≤ d.val := hc'.trans hcd.le
      let Q := reverseRailPath R (panelLift R hij q hq hneQ (inRight b hb') (inRight d hd') hQ)
      have h₁ := panel_right_before R hij hcd hc'
      have h₂ := panel_right_before R hij hbc hb'
      have hRev {u v : V} (w : G.Walk u v) : walkVertices w.reverse = walkVertices w := by
        ext z
        change z ∈ w.reverse.support ↔ z ∈ w.support
        simp only [Walk.support_reverse, List.mem_reverse]
      have hQmap : walkVertices Q.walk ⊆ railPanel R j i := by
        change walkVertices (q.map f).reverse ⊆ railPanel R j i
        rw [hRev, railPanel_comm R j i]
        exact hMap q
      by_cases ha : a.val < m
      · let P := reverseRailPath R (panelLift R hij p hp hneP (inLeft a ha) (inRight c hc') hP)
        have hdQP : Disjoint (walkVertices Q.walk) (walkVertices P.walk) := by
          change Disjoint (walkVertices (q.map f).reverse) (walkVertices (p.map f).reverse)
          simpa only [hRev] using hdMap.symm
        exact (tripod_or_twist_of_mixed_cross R hij.symm (Or.inr hn) stable Q P h₁ h₂
          hQmap hdQP).imp id Or.inr
      · have ha' : m ≤ a.val := Nat.le_of_not_lt ha
        let P := reverseRailPath R (panelLift R hij p hp hneP (inRight a ha') (inRight c hc') hP)
        have hPmap : walkVertices P.walk ⊆ railPanel R j i := by
          change walkVertices (p.map f).reverse ⊆ railPanel R j i
          rw [hRev, railPanel_comm R j i]
          exact hMap p
        have hdQP : Disjoint (walkVertices Q.walk) (walkVertices P.walk) := by
          change Disjoint (walkVertices (q.map f).reverse) (walkVertices (p.map f).reverse)
          simpa only [hRev] using hdMap.symm
        exact (tripod_or_twist_of_four_on_rail R hij.symm (Or.inr hn) stable Q P h₁ h₂
          (panel_right_before R hij hab ha') hQmap hPmap hdQP).imp id Or.inr

private theorem exists_sheltered_interval {S : ℕ → Prop} {n m : ℕ}
    (h₀ : ¬ S 0) (hn : ¬ S n) (hm : S m) (hmn : m ≤ n) :
    ∃ a c, a < m ∧ m < c ∧ c ≤ n ∧ ¬ S a ∧ ¬ S c ∧ ∀ t, a < t → t < c → S t := by
  classical
  have hLeft : ∃ d, ¬ S (m - d) := ⟨m, by simpa using h₀⟩
  have hRight : ∃ d, ¬ S (m + d) := ⟨n - m, by rwa [Nat.add_sub_of_le hmn]⟩
  let a := m - Nat.find hLeft
  let c := m + Nat.find hRight
  have ha : ¬ S a := Nat.find_spec hLeft
  have hc : ¬ S c := Nat.find_spec hRight
  have ha' : a ≤ m := Nat.sub_le _ _
  have hc' : m ≤ c := Nat.le_add_right _ _
  have hBound : c ≤ n := by
    have := Nat.find_min' hRight (show ¬ S (m + (n - m)) by rwa [Nat.add_sub_of_le hmn])
    dsimp [c]
    omega
  refine ⟨a, c, lt_of_le_of_ne ha' (fun h => ha (h.symm ▸ hm)),
    lt_of_le_of_ne hc' (fun h => hc (h ▸ hm)), hBound, ha, hc, ?_⟩
  intro t hat htc
  by_contra ht
  by_cases h : t ≤ m
  · have he := Nat.find_min' hLeft (show ¬ S (m - (m - t)) by
      rwa [Nat.sub_sub_self h])
    dsimp [a] at hat
    omega
  · have he := Nat.find_min' hRight (show ¬ S (m + (t - m)) by
      rwa [Nat.add_sub_of_le (Nat.le_of_not_ge h)])
    dsimp [c] at htc
    omega

private theorem first_escape_after_three_deletions (R : SectionRailBoundary G k)
    (hconn : R.PortalFourConnected) {X Y Z : Set V}
    (hZ : Z ⊆ R.vertices) (hcard : Z.ncard ≤ 3) (hne : (X ∩ (R.vertices \ Z)).Nonempty)
    (hdis : Disjoint X Y) (hY : R.portals \ Z ⊆ Y) :
    ∃ x ∈ X, ∃ y ∈ Y, x ≠ y ∧ ∃ p : G.Walk x y, p.IsPath ∧ walkVertices p ⊆ R.vertices \ Z ∧
      ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ X ∪ Y := by
  classical
  obtain ⟨v, hvX, hvV⟩ := hne
  let W := G.induce (R.vertices \ Z)
  let a : ↥(R.vertices \ Z) := ⟨v, hvV⟩
  let C := W.connectedComponentMk a
  obtain ⟨b, hb, hbP⟩ := hconn Z hZ hcard C
  have haC : a ∈ C.supp := (ConnectedComponent.mem_supp_iff C a).mpr rfl
  obtain ⟨w⟩ := C.reachable_of_mem_supp haC hb
  let q := w.map (SimpleGraph.Embedding.induce (R.vertices \ Z)).toHom
  have hq : walkVertices q ⊆ R.vertices \ Z := by
    intro z hz
    change z ∈ (w.map _).support at hz
    rw [Walk.support_map] at hz
    obtain ⟨u, _, rfl⟩ := List.mem_map.mp hz
    exact u.property
  obtain ⟨y, hy, p₁, hp₁, hY₁, _⟩ :=
    GraphMinor.HP25.exists_first_hit Y q (hY ⟨hbP, b.property.2⟩)
  obtain ⟨x, hx, p₂, hp₂, hX₂, _⟩ :=
    GraphMinor.HP25.exists_first_hit X p₁.reverse hvX
  let p := p₂.reverse.toPath
  have h₂ {z : V} (hz : z ∈ p.val.support) : z ∈ p₂.support := by
    have hz' := p₂.reverse.support_toPath_subset_support hz
    simpa only [Walk.support_reverse, List.mem_reverse] using hz'
  have h₁ {z : V} (hz : z ∈ p.val.support) : z ∈ p₁.support := by
    have hz' := hp₂ z (h₂ hz)
    simpa only [Walk.support_reverse, List.mem_reverse] using hz'
  refine ⟨x, hx, y, hy, fun h => Set.disjoint_left.mp hdis hx (h.symm ▸ hy),
    p, p.property, fun _ hz => hq (hp₁ _ (h₁ hz)), ?_⟩
  intro z hz hzx hzy hzXY
  exact hzXY.elim (hX₂ z (h₂ hz) hzx) (hY₁ z (h₁ hz) hzy)

/-- The vertices in the tripod up to the start of its leg. -/
def PanelTripod.body {R : SectionRailBoundary G k} {i j : Fin k} {L : PanelLeg R j}
    (T : PanelTripod R i L) : Set V :=
  walkVertices T.bypass ∪ walkVertices T.middle ∪ walkVertices T.connector

/-- The position lies strictly between the ends of the tripod's bypass. -/
def PanelTripod.shelters {R : SectionRailBoundary G k} {i j : Fin k} {L : PanelLeg R j}
    (T : PanelTripod R i L) (n : ℕ) : Prop :=
  railPosition R i T.a < n ∧ n < railPosition R i T.c

def shelteredAt (R : SectionRailBoundary G k) (i : Fin k) {j : Fin k}
    (L : PanelLeg R j) (n : ℕ) : Prop :=
  ∃ T : PanelTripod R i L, T.shelters n

/-- A nonempty consecutive run of sheltered vertices with unsheltered ends. -/
structure PanelShelteredInterval (R : SectionRailBoundary G k) (i : Fin k) {j : Fin k}
    (L : PanelLeg R j) where
  first : ℕ
  last : ℕ
  seed : ℕ
  first_lt_seed : first < seed
  seed_lt_last : seed < last
  last_le_length : last ≤ (R.walk i).length
  first_unsheltered : ¬ shelteredAt R i L first
  last_unsheltered : ¬ shelteredAt R i L last
  interior_sheltered : ∀ n, first < n → n < last → shelteredAt R i L n

theorem panelShelteredInterval_exists {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) : Nonempty (PanelShelteredInterval R i L) := by
  have hm : shelteredAt R i L (railPosition R i T.b) := ⟨T,
    (before_iff_railPosition R T.a_rail T.b_rail).mp T.ab,
    (before_iff_railPosition R T.b_rail T.c_rail).mp T.bc⟩
  obtain ⟨a, c, ha, hc, hn, h₁, h₂, h₃⟩ :=
    exists_sheltered_interval
      (show ¬ shelteredAt R i L 0 from fun ⟨_, h, _⟩ => Nat.not_lt_zero _ h)
      (show ¬ shelteredAt R i L (R.walk i).length from fun ⟨T', _, h⟩ =>
        (Nat.not_lt_of_ge (getVert_railPosition R T'.c_rail).1) h)
      hm (getVert_railPosition R T.b_rail).1
  exact ⟨⟨a, c, railPosition R i T.b, ha, hc, hn, h₁, h₂, h₃⟩⟩

def PanelShelteredInterval.interior {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (B : PanelShelteredInterval R i L) : Set V :=
  {v | v ∈ R.rail i ∧ B.first < railPosition R i v ∧ railPosition R i v < B.last}

def PanelShelteredInterval.closedInterval {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (B : PanelShelteredInterval R i L) : Set V :=
  {v | v ∈ R.rail i ∧ B.first ≤ railPosition R i v ∧ railPosition R i v ≤ B.last}

def PanelShelteredInterval.tripods {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (B : PanelShelteredInterval R i L) : Set V :=
  ⋃ (T : PanelTripod R i L) (_ : ∃ v ∈ B.interior, T.shelters (railPosition R i v)), T.body

def PanelShelteredInterval.deleted {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (B : PanelShelteredInterval R i L) : Set V :=
  {(R.walk i).getVert B.first, (R.walk i).getVert B.last, L.start}

def PanelShelteredInterval.source {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (B : PanelShelteredInterval R i L) : Set V :=
  (B.interior ∪ B.tripods) \ (walkVertices L.walk ∪ B.deleted)

def PanelShelteredInterval.target {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (B : PanelShelteredInterval R i L) : Set V :=
  (R.rails \ B.closedInterval) ∪ (walkVertices L.walk \ {L.start})

private theorem PanelShelteredInterval.tripod_contacts {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L)
    (T : PanelTripod R i L) {v : V} (hv : v ∈ B.interior) (hT : T.shelters (railPosition R i v)) :
    T.a ∈ B.closedInterval ∧ T.b ∈ B.closedInterval ∧ T.c ∈ B.closedInterval := by
  have hab := (before_iff_railPosition R T.a_rail T.b_rail).mp T.ab
  have hbc := (before_iff_railPosition R T.b_rail T.c_rail).mp T.bc
  have ha : B.first ≤ railPosition R i T.a := by
    by_contra! h
    exact B.first_unsheltered ⟨T, h, hv.2.1.trans hT.2⟩
  have hc : railPosition R i T.c ≤ B.last := by
    by_contra! h
    exact B.last_unsheltered ⟨T, hT.1.trans hv.2.2, h⟩
  exact ⟨⟨T.a_rail, ha, (hab.trans hbc).le.trans hc⟩,
    ⟨T.b_rail, ha.trans hab.le, hbc.le.trans hc⟩,
    ⟨T.c_rail, ha.trans (hab.trans hbc).le, hc⟩⟩

private theorem PanelShelteredInterval.source_rail {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L)
    {v : V} (hv : v ∈ B.source) (hvR : v ∈ R.rails) : v ∈ B.interior := by
  rcases hv.1 with h | h
  · exact h
  obtain ⟨T, hT⟩ := mem_iUnion.mp h
  obtain ⟨⟨u, hu, hTu⟩, hvT⟩ := mem_iUnion.mp hT
  obtain ⟨ha, hb, hc⟩ := B.tripod_contacts T hu hTu
  have hvc : v ∈ B.closedInterval := by
    rcases T.off_rails ⟨hvT, hvR⟩ with (rfl | rfl | rfl | rfl)
    · exact ha
    · exact hb
    · exact hc
    · exact (hv.2 (Or.inl L.walk.start_mem_support)).elim
  refine ⟨hvc.1, lt_of_le_of_ne hvc.2.1 ?_, lt_of_le_of_ne hvc.2.2 ?_⟩
  · intro h
    have he : v = (R.walk i).getVert B.first := by rw [h, (getVert_railPosition R hvc.1).2]
    exact hv.2 (Or.inr (Or.inl he))
  · intro h
    have he : v = (R.walk i).getVert B.last := by rw [← h, (getVert_railPosition R hvc.1).2]
    exact hv.2 (Or.inr (Or.inr (Or.inl he)))

private theorem PanelShelteredInterval.source_disjoint_target {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L) :
    Disjoint B.source B.target := by
  apply Set.disjoint_left.mpr
  intro v hv htarget
  rcases htarget with ⟨hrail, houtside⟩ | ⟨hL, _⟩
  · have hI := B.source_rail hv hrail
    exact houtside ⟨hI.1, hI.2.1.le, hI.2.2.le⟩
  · exact hv.2 (Or.inl hL)

private theorem PanelShelteredInterval.escape {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L)
    (hij : i ≠ j) (hconn : R.PortalFourConnected) :
    ∃ x ∈ B.source, ∃ y ∈ B.target, x ≠ y ∧ ∃ p : G.Walk x y, p.IsPath ∧
      walkVertices p ⊆ R.vertices \ B.deleted ∧
      ∀ z ∈ p.support, z ≠ x → z ≠ y → z ∉ B.source ∪ B.target := by
  have hfirst := B.first_lt_seed.le.trans (B.seed_lt_last.le.trans B.last_le_length)
  have hseed := B.seed_lt_last.le.trans B.last_le_length
  have hZ : B.deleted ⊆ R.vertices := by
    rintro _ (rfl | rfl | rfl)
    · exact R.within i ((R.walk i).getVert_mem_support _)
    · exact R.within i ((R.walk i).getVert_mem_support _)
    · exact L.in_section L.walk.start_mem_support
  have hcard : B.deleted.ncard ≤ 3 := by
    unfold PanelShelteredInterval.deleted
    have h₁ := Set.ncard_insert_le ((R.walk i).getVert B.first)
      ({(R.walk i).getVert B.last, L.start} : Set V)
    have h₂ := Set.ncard_insert_le ((R.walk i).getVert B.last) ({L.start} : Set V)
    rw [Set.ncard_singleton] at h₂
    omega
  have hne : (B.source ∩ (R.vertices \ B.deleted)).Nonempty := by
    let x := (R.walk i).getVert B.seed
    have hx : x ∈ R.rail i := (R.walk i).getVert_mem_support _
    have hpos : railPosition R i x = B.seed := railPosition_getVert R i hseed
    have hxI : x ∈ B.interior := ⟨hx, hpos.symm ▸ B.first_lt_seed, hpos.symm ▸ B.seed_lt_last⟩
    have hL : x ∉ walkVertices L.walk := by
      intro h
      have he : x ≠ L.finish := fun he => hij (rail_unique R hx (he.symm ▸ L.finish_rail))
      exact L.off_rails x h he (R.rail_subset_rails i hx)
    have hD : x ∉ B.deleted := by
      rintro (he | he | he)
      · have h := congrArg (railPosition R i) he
        rw [hpos, railPosition_getVert R i hfirst] at h
        exact B.first_lt_seed.ne h.symm
      · have h := congrArg (railPosition R i) he
        rw [hpos, railPosition_getVert R i B.last_le_length] at h
        exact B.seed_lt_last.ne h
      · exact hL (he.symm ▸ L.walk.start_mem_support)
    exact ⟨x, ⟨Or.inl hxI, fun h => h.elim hL hD⟩, R.within i hx, hD⟩
  have hTarget : R.portals \ B.deleted ⊆ B.target := by
    rintro v ⟨hportal, hdelete⟩
    refine Or.inl ⟨R.portals_subset_rails hportal, ?_⟩
    intro hclosed
    rcases hportal with hleft | hright
    · have he := R.rail_leftPortal hclosed.1 hleft
      have hz : railPosition R i v = 0 := by
        rw [he]
        simpa only [Walk.getVert_zero] using railPosition_getVert R i (n := 0) (Nat.zero_le _)
      have h := hclosed.2.1
      have hf : B.first = 0 := by omega
      exact hdelete (Or.inl (by simpa only [hf, Walk.getVert_zero] using he))
    · have he := R.rail_rightPortal hclosed.1 hright
      have hz : railPosition R i v = (R.walk i).length := by
        rw [he]
        simpa only [Walk.getVert_length] using railPosition_getVert R i (le_refl (R.walk i).length)
      have h := hclosed.2.2
      have hf : B.last = (R.walk i).length := by have := B.last_le_length; omega
      exact hdelete (Or.inr (Or.inl (by simpa only [hf, Walk.getVert_length] using he)))
  exact first_escape_after_three_deletions R hconn hZ hcard hne B.source_disjoint_target hTarget

private theorem PanelShelteredInterval.clean_escape {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L) (hij : i ≠ j)
    {x y : V} (hx : x ∈ B.source) (hy : y ∈ B.target) (E : G.Walk x y)
    (hE : walkVertices E ⊆ R.vertices \ B.deleted)
    (hEavoid : ∀ z ∈ E.support, z ≠ x → z ≠ y → z ∉ B.source ∪ B.target) :
    ∃ T : PanelTripod R i L,
      (T.a ∈ B.closedInterval ∧ T.b ∈ B.closedInterval ∧ T.c ∈ B.closedInterval) ∧
      ((x ∈ B.interior ∧ T.shelters (railPosition R i x)) ∨ (x ∉ R.rails ∧ x ∈ T.body)) ∧
      walkVertices E ∩ T.body ⊆ {x} ∧
      walkVertices E ∩ walkVertices L.walk ⊆ {y} ∧ walkVertices E ∩ R.rails ⊆ {x, y} := by
  classical
  have hTi : ∃ (T : PanelTripod R i L) (u : V), u ∈ B.interior ∧ T.shelters (railPosition R i u) ∧
      ((x ∈ B.interior ∧ T.shelters (railPosition R i x)) ∨ (x ∉ R.rails ∧ x ∈ T.body)) := by
    by_cases hxR : x ∈ R.rails
    · have hxI := B.source_rail hx hxR
      obtain ⟨T, hT⟩ := B.interior_sheltered _ hxI.2.1 hxI.2.2
      exact ⟨T, x, hxI, hT, Or.inl ⟨hxI, hT⟩⟩
    · have ht := hx.1.resolve_left (fun h => hxR (R.rail_subset_rails i h.1))
      obtain ⟨T, hT'⟩ := mem_iUnion.mp ht
      obtain ⟨⟨u, hu, hTu⟩, hTx⟩ := mem_iUnion.mp hT'
      exact ⟨T, u, hu, hTu, Or.inr ⟨hxR, hTx⟩⟩
  obtain ⟨T, u, hu, hT, hxT⟩ := hTi
  have hContact := B.tripod_contacts T hu hT
  have hBody {z : V} (hz : z ∈ T.body) (hzD : z ∉ B.deleted) : z ∈ B.source := by
    have hzT : z ∈ B.tripods := mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨⟨u, hu, hT⟩, hz⟩⟩
    refine ⟨Or.inr hzT, ?_⟩
    rintro (hzL | hzD')
    · have he : z = L.start := T.meets_leg ⟨hz, hzL⟩
      exact hzD (Or.inr (Or.inr he))
    · exact hzD hzD'
  have hLeg {z : V} (hz : z ∈ walkVertices L.walk) (hzD : z ∉ B.deleted) : z ∈ B.target :=
    Or.inr ⟨hz, fun he => hzD (Or.inr (Or.inr he))⟩
  have hRail {z : V} (hz : z ∈ R.rails) (hzD : z ∉ B.deleted) : z ∈ B.source ∪ B.target := by
    by_cases hc : z ∈ B.closedInterval
    · left
      have hI : z ∈ B.interior := by
        refine ⟨hc.1, lt_of_le_of_ne hc.2.1 ?_, lt_of_le_of_ne hc.2.2 ?_⟩
        · intro h
          have he : z = (R.walk i).getVert B.first := by rw [h, (getVert_railPosition R hc.1).2]
          exact hzD (Or.inl he)
        · intro h
          have he : z = (R.walk i).getVert B.last := by rw [← h, (getVert_railPosition R hc.1).2]
          exact hzD (Or.inr (Or.inl he))
      refine ⟨Or.inl hI, ?_⟩
      rintro (hzL | hzD')
      · have hne : z ≠ L.finish := fun he => hij (rail_unique R hc.1 (he.symm ▸ L.finish_rail))
        exact L.off_rails z hzL hne hz
      · exact hzD hzD'
    · exact Or.inr (Or.inl ⟨hz, hc⟩)
  refine ⟨T, hContact, hxT, ?_, ?_, ?_⟩
  · rintro z ⟨hzE, hzT⟩
    by_contra hzx
    have hzX := hBody hzT (hE hzE).2
    have hzy : z ≠ y := fun e => Set.disjoint_left.mp B.source_disjoint_target hzX (e.symm ▸ hy)
    exact hEavoid z hzE hzx hzy (Or.inl hzX)
  · rintro z ⟨hzE, hzL⟩
    by_contra hzy
    have hzx : z ≠ x := fun h => hx.2 (Or.inl (h ▸ hzL))
    exact hEavoid z hzE hzx hzy (Or.inr (hLeg hzL (hE hzE).2))
  · rintro z ⟨hzE, hzR⟩
    by_contra h
    exact hEavoid z hzE (fun e => h (Or.inl e)) (fun e => h (Or.inr e))
      (hRail hzR (hE hzE).2)

private noncomputable def PanelLeg.suffix {R : SectionRailBoundary G k} {j : Fin k}
    (L : PanelLeg R j) {y : V} (hy : y ∈ L.walk.support) : PanelLeg R j := by
  classical
  exact {
    start := y
    finish := L.finish
    walk := L.walk.dropUntil y hy
    path := L.path.dropUntil hy
    finish_rail := L.finish_rail
    in_section := fun _ h => L.in_section (L.walk.support_dropUntil_subset_support hy h)
    off_rails := fun z hz h => L.off_rails z (L.walk.support_dropUntil_subset_support hy hz) h }

private theorem PanelLeg.suffix_shorter {R : SectionRailBoundary G k} {j : Fin k}
    (L : PanelLeg R j) {y : V} (hy : y ∈ L.walk.support) (hys : y ≠ L.start) :
    (L.suffix hy).walk.length < L.walk.length := by
  classical
  change (L.walk.dropUntil y hy).length < L.walk.length
  have hpos : 0 < (L.walk.takeUntil y hy).length :=
    Walk.not_nil_iff_lt_length.mp (fun h => hys h.eq.symm)
  have he := congrArg Walk.length (Walk.take_spec L.walk hy)
  rw [Walk.length_append] at he
  omega

private theorem PanelTripod.bypass_avoids_leg {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) :
    Disjoint (walkVertices T.bypass) (walkVertices L.walk) := by
  apply Set.disjoint_left.mpr
  intro z hz hL
  have hs : z = L.start := T.meets_leg ⟨Or.inl (Or.inl hz), hL⟩
  exact Set.disjoint_left.mp T.bypass_disjoint_middle hz (hs.symm ▸ T.middle.end_mem_support)

private def PanelTripod.railBypass {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) : R.RailPath i i where
  start := T.a
  finish := T.c
  walk := T.bypass
  path := T.bypass_path
  nontrivial := by
    have hab := (before_iff_railPosition R T.a_rail T.b_rail).mp T.ab
    have hbc := (before_iff_railPosition R T.b_rail T.c_rail).mp T.bc
    exact fun h => (hab.trans hbc).ne (congrArg (railPosition R i) h)
  start_rail := T.a_rail
  finish_rail := T.c_rail
  in_section := fun _ h => T.in_section (Or.inl (Or.inl h))
  off_rails := by
    intro z hz ha hc hR
    rcases T.off_rails ⟨Or.inl (Or.inl hz), hR⟩ with (h | h | h | h)
    · exact ha h
    · exact Set.disjoint_left.mp T.bypass_disjoint_middle hz (h.symm ▸ T.middle.start_mem_support)
    · exact hc h
    · exact Set.disjoint_left.mp T.bypass_disjoint_middle hz (h.symm ▸ T.middle.end_mem_support)

private def PanelTripod.rung {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) (hij : i ≠ j) : R.RailPath i j where
  start := T.b
  finish := L.finish
  walk := T.middle.append L.walk
  path := GraphMinor.HP25.isPath_append_of T.middle_path L.path
    (fun _ h hs => T.meets_leg ⟨Or.inl (Or.inr h), hs⟩)
  nontrivial := fun h => hij (rail_unique R T.b_rail (h.symm ▸ L.finish_rail))
  start_rail := T.b_rail
  finish_rail := L.finish_rail
  in_section := by
    intro z hz
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · exact T.in_section (Or.inl (Or.inr h))
    · exact L.in_section h
  off_rails := by
    intro z hz hb hd hzR
    rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
    · rcases T.off_rails ⟨Or.inl (Or.inr h), hzR⟩ with (ha | hb' | hc | hs)
      · exact Set.disjoint_left.mp T.bypass_disjoint_middle (ha.symm ▸ T.bypass.start_mem_support) h
      · exact hb hb'
      · exact Set.disjoint_left.mp T.bypass_disjoint_middle (hc.symm ▸ T.bypass.end_mem_support) h
      · exact L.off_rails z (hs.symm ▸ L.walk.start_mem_support) hd hzR
    · exact L.off_rails z h hd hzR

private theorem PanelTripod.railBypass_disjoint_rung {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) (hij : i ≠ j) :
    Disjoint (walkVertices T.railBypass.walk) (walkVertices (T.rung hij).walk) := by
  apply Set.disjoint_left.mpr
  intro z hz h
  rcases (Walk.mem_support_append_iff _ _).mp h with hm | hL
  · exact Set.disjoint_left.mp T.bypass_disjoint_middle hz hm
  · exact Set.disjoint_left.mp T.bypass_avoids_leg hz hL

private theorem PanelTripod.spurOffRail {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) :
    ∀ z ∈ (T.connector.append L.walk).support, z ≠ L.finish → z ∉ R.rails := by
  intro z hz hzd hzR
  rcases (Walk.mem_support_append_iff _ _).mp hz with h | h
  · rcases T.off_rails ⟨Or.inr h, hzR⟩ with (ha | hb | hc | hs)
    · have ht : z = T.joint := T.connector_meets_bypass ⟨h, ha.symm ▸ T.bypass.start_mem_support⟩
      exact T.joint_ne_a (ht.symm.trans ha)
    · have ht : z = L.start := T.connector_meets_middle ⟨h, hb.symm ▸ T.middle.start_mem_support⟩
      exact L.off_rails z (ht.symm ▸ L.walk.start_mem_support) hzd hzR
    · have ht : z = T.joint := T.connector_meets_bypass ⟨h, hc.symm ▸ T.bypass.end_mem_support⟩
      exact T.joint_ne_c (ht.symm.trans hc)
    · exact L.off_rails z (hs.symm ▸ L.walk.start_mem_support) hzd hzR
  · exact L.off_rails z h hzd hzR

private theorem reverse_prefix_eq_suffix {u v x : V} (p : G.Walk u v) (hp : p.IsPath)
    (hx : x ∈ p.support) :
    letI := Classical.decEq V
    p.reverse.takeUntil x (by simpa only [Walk.support_reverse, List.mem_reverse] using hx) =
      (p.dropUntil x hx).reverse := by
  classical
  let A := (p.takeUntil x hx).reverse
  let B := (p.dropUntil x hx).reverse
  have he : p.reverse = B.append A := by
    have h := congrArg Walk.reverse (p.take_spec hx)
    simpa only [Walk.reverse_append] using h.symm
  have append_eq {W : G.Walk v u} (hw : W = B.append A) (hwx : x ∈ W.support) :
      W.takeUntil x hwx = B.takeUntil x B.end_mem_support := by
    subst W
    exact Walk.takeUntil_append_of_mem_left B A B.end_mem_support
  rw [append_eq he]
  apply Walk.ext_support
  have hb : B.IsPath := (hp.dropUntil hx).reverse
  have hl := (hb.getVert_eq_end_iff (B.length_takeUntil_le_length B.end_mem_support)).mp
    (B.getVert_length_takeUntil B.end_mem_support)
  exact (B.support_takeUntil_prefix_support B.end_mem_support).eq_of_length (by
    simp only [Walk.length_support, hl])

private theorem PanelTripod.body_component_attachments {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) (hij : i ≠ j)
    {x : V} (hxT : x ∈ T.body) (hx : x ∈ R.vertices \ R.rails)
    (C : (G.induce (R.vertices \ R.rails)).ConnectedComponent)
    (hxC : (⟨x, hx⟩ : ↥(R.vertices \ R.rails)) ∈ C.supp) :
    R.OffRailAttaches C i ∧ R.OffRailAttaches C j := by
  classical
  let P := T.railBypass
  let P' := reverseRailPath R P
  let D := T.connector.append L.walk
  have hD := GraphMinor.HP25.isPath_append_of T.connector_path L.path
    (fun _ hc hL => T.meets_leg ⟨Or.inr hc, hL⟩)
  have hDsec : walkVertices D ⊆ R.vertices := by
    intro z hz
    rcases (Walk.mem_support_append_iff T.connector L.walk).mp hz with h | h
    · exact T.in_section (Or.inr h)
    · exact L.in_section h
  have hDP : walkVertices D ∩ walkVertices P.walk ⊆ {T.joint} := by
    rintro z ⟨hzD, hzP⟩
    rcases (Walk.mem_support_append_iff T.connector L.walk).mp hzD with h | h
    · exact T.connector_meets_bypass ⟨h, hzP⟩
    · exact (Set.disjoint_left.mp T.bypass_avoids_leg hzP h).elim
  have hRev (z : V) : z ∈ P'.walk.support ↔ z ∈ P.walk.support := by
    change z ∈ P.walk.reverse.support ↔ z ∈ P.walk.support
    simp only [Walk.support_reverse, List.mem_reverse]
  let U := rung_of_bypass_prefix R hij P T.joint_mem T.joint_ne_c L.finish_rail D hD hDsec hDP T.spurOffRail
  have ht : T.joint ∈ P'.walk.support := (hRev _).mpr T.joint_mem
  let U' := rung_of_bypass_prefix R hij P' ht T.joint_ne_a L.finish_rail D hD hDsec
    (fun z hz => hDP ⟨hz.1, (hRev z).mp hz.2⟩) T.spurOffRail
  rcases hxT with (hxP | hxM) | hxC'
  · change x ∈ T.bypass.support at hxP
    have hsplit := Walk.take_spec T.bypass T.joint_mem
    rw [← hsplit, Walk.mem_support_append_iff] at hxP
    rcases hxP with h | h
    · exact railPath_component_attachments R U ((Walk.mem_support_append_iff _ _).mpr (Or.inl h)) hx C hxC
    · have h' : x ∈ (P'.walk.takeUntil T.joint ht).support := by
        change x ∈ (T.bypass.reverse.takeUntil T.joint ht).support
        rw [reverse_prefix_eq_suffix T.bypass T.bypass_path T.joint_mem, Walk.support_reverse,
          List.mem_reverse]
        exact h
      exact railPath_component_attachments R U' ((Walk.mem_support_append_iff _ _).mpr (Or.inl h')) hx C hxC
  · exact railPath_component_attachments R (T.rung hij)
      ((Walk.mem_support_append_iff _ _).mpr (Or.inl hxM)) hx C hxC
  · have h : x ∈ D.support := (Walk.mem_support_append_iff _ _).mpr (Or.inl hxC')
    exact railPath_component_attachments R U ((Walk.mem_support_append_iff _ _).mpr (Or.inr h)) hx C hxC

theorem PanelTripod.offrail_exit_on_pair {R : SectionRailBoundary G k}
    {i j l : Fin k} {L : PanelLeg R j} (T : PanelTripod R i L) (hij : i ≠ j)
    (hOnly : ∀ C : (G.induce (R.vertices \ R.rails)).ConnectedComponent,
      R.OffRailAttaches C i → R.OffRailAttaches C j →
      ∀ a, R.OffRailAttaches C a → a = i ∨ a = j)
    {x y : V} (hxT : x ∈ T.body) (hxR : x ∉ R.rails) (hy : y ∈ R.rail l)
    (E : G.Walk x y) (hEsec : walkVertices E ⊆ R.vertices)
    (hER : walkVertices E ∩ R.rails ⊆ {x,y}) : l = i ∨ l = j := by
  have hx : x ∈ R.vertices \ R.rails := ⟨hEsec E.start_mem_support, hxR⟩
  let v : ↥(R.vertices \ R.rails) := ⟨x, hx⟩
  let C := (G.induce (R.vertices \ R.rails)).connectedComponentMk v
  have hv : v ∈ C.supp := (ConnectedComponent.mem_supp_iff C v).mpr rfl
  obtain ⟨hi, hj⟩ := T.body_component_attachments hij hxT hx C hv
  apply hOnly C hi hj l
  refine offRailAttaches_of_walk R C E hx hv hy hEsec ?_
  intro z hz hzy hzR
  exact hxR (((hER ⟨hz, hzR⟩).resolve_right hzy) ▸ hzR)

private theorem PanelTripod.graft_along_middle {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) {x y : V}
    (hx : x ∈ R.rail i) (hxT : T.shelters (railPosition R i x)) (hy : y ∈ L.walk.support)
    (E : G.Walk x y) (hE : E.IsPath) (hEsec : walkVertices E ⊆ R.vertices)
    (hEP : Disjoint (walkVertices T.bypass) (walkVertices E))
    (hEC : walkVertices E ∩ walkVertices T.connector ⊆ {y})
    (hEL : walkVertices E ∩ walkVertices L.walk ⊆ {y})
    (hER : walkVertices E ∩ R.rails ⊆ {x,y}) :
    Nonempty (PanelTripod R i (L.suffix hy)) := by
  classical
  let U := L.walk.takeUntil y hy
  let M := L.walk.dropUntil y hy
  have hU : walkVertices U ⊆ walkVertices L.walk := L.walk.support_takeUntil_subset_support hy
  have hM : walkVertices M ⊆ walkVertices L.walk := L.walk.support_dropUntil_subset_support hy
  have hUM {z : V} (hu : z ∈ U.support) (hm : z ∈ M.support) : z = y :=
    GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil L.path hy hu hm
  have hsM : L.start ∉ M.support ∨ L.start = y := by
    by_cases h : L.start ∈ M.support
    · exact Or.inr (hUM U.start_mem_support h)
    · exact Or.inl h
  let C := T.connector.append U
  have hCpart {z : V} (h : z ∈ C.support) : z ∈ T.connector.support ∨ z ∈ U.support :=
    (Walk.mem_support_append_iff _ _).mp h
  have hab := (before_iff_railPosition R T.a_rail hx).mpr hxT.1
  have hbc := (before_iff_railPosition R hx T.c_rail).mpr hxT.2
  refine ⟨{
    a := T.a
    b := x
    c := T.c
    joint := T.joint
    bypass := T.bypass
    middle := E
    connector := C
    a_rail := T.a_rail
    b_rail := hx
    c_rail := T.c_rail
    ab := hab
    bc := hbc
    joint_mem := T.joint_mem
    joint_ne_a := T.joint_ne_a
    joint_ne_c := T.joint_ne_c
    bypass_path := T.bypass_path
    middle_path := hE
    connector_path := GraphMinor.HP25.isPath_append_of T.connector_path
      (L.path.takeUntil hy) (fun z hz hU' => T.meets_leg ⟨Or.inr hz, hU hU'⟩)
    bypass_disjoint_middle := hEP
    connector_meets_bypass := ?_
    connector_meets_middle := ?_
    meets_leg := ?_
    in_section := ?_
    off_rails := ?_ }⟩
  · rintro z ⟨hzC, hzP⟩
    rcases hCpart hzC with h | h
    · exact T.connector_meets_bypass ⟨h, hzP⟩
    · exact (Set.disjoint_left.mp T.bypass_avoids_leg hzP (hU h)).elim
  · rintro z ⟨hzC, hzE⟩
    rcases hCpart hzC with h | h
    · exact hEC ⟨hzE, h⟩
    · exact hEL ⟨hzE, hU h⟩
  · rintro z ⟨(hzP | hzE) | hzC, hzM⟩
    · exact (Set.disjoint_left.mp T.bypass_avoids_leg hzP (hM hzM)).elim
    · exact hEL ⟨hzE, hM hzM⟩
    · rcases hCpart hzC with h | h
      · have hs : z = L.start := T.meets_leg ⟨Or.inr h, hM hzM⟩
        exact hs.trans (hsM.resolve_left (fun hn => hn (hs ▸ hzM)))
      · exact hUM h hzM
  · rintro z ((hzP | hzE) | hzC)
    · exact T.in_section (Or.inl (Or.inl hzP))
    · exact hEsec hzE
    · exact (hCpart hzC).elim (fun h => T.in_section (Or.inr h)) (fun h => L.in_section (hU h))
  · have hLegRail {z : V} (hz : z ∈ U.support) (hzR : z ∈ R.rails) : z = y := by
      have hf : z = L.finish := by
        by_contra hn
        exact L.off_rails z (hU hz) hn hzR
      exact hUM hz (hf.symm ▸ M.end_mem_support)
    have hStartRail (h : L.start ∈ R.rails) : L.start = y := hLegRail U.start_mem_support h
    rintro z ⟨(hzP | hzE) | hzC, hzR⟩
    · rcases T.off_rails ⟨Or.inl (Or.inl hzP), hzR⟩ with (h | h | h | h)
      · exact Or.inl h
      · exact (Set.disjoint_left.mp T.bypass_disjoint_middle hzP (h.symm ▸ T.middle.start_mem_support)).elim
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (h.trans (hStartRail (h ▸ hzR)))))
    · rcases hER ⟨hzE, hzR⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · rcases hCpart hzC with h | h
      · rcases T.off_rails ⟨Or.inr h, hzR⟩ with (ha | hb | hc | hs)
        · have ht : z = T.joint := T.connector_meets_bypass ⟨h, ha.symm ▸ T.bypass.start_mem_support⟩
          exact (T.joint_ne_a (ht.symm.trans ha)).elim
        · have ht : z = L.start := T.connector_meets_middle ⟨h, hb.symm ▸ T.middle.start_mem_support⟩
          exact Or.inr (Or.inr (Or.inr (ht.trans (hStartRail (ht ▸ hzR)))))
        · have ht : z = T.joint := T.connector_meets_bypass ⟨h, hc.symm ▸ T.bypass.end_mem_support⟩
          exact (T.joint_ne_c (ht.symm.trans hc)).elim
        · exact Or.inr (Or.inr (Or.inr (hs.trans (hStartRail (hs ▸ hzR)))))
      · exact Or.inr (Or.inr (Or.inr (hLegRail h hzR)))

private theorem PanelTripod.sheltered_contact {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) (hij : i ≠ j) {x : V}
    (hx : x ∈ R.rail i) (hxT : T.shelters (railPosition R i x)) :
    (x ∈ T.body → x = T.b) ∧ x ∉ T.bypass.support ∧ x ∉ T.connector.support := by
  have hxL : x ∉ L.walk.support := by
    intro h
    have hne : x ≠ L.finish := fun he => hij (rail_unique R hx (he.symm ▸ L.finish_rail))
    exact L.off_rails x h hne (R.rail_subset_rails i hx)
  have hxOnly (h : x ∈ T.body) : x = T.b := by
    rcases T.off_rails ⟨h, R.rail_subset_rails i hx⟩ with h | h | h | h
    · exact (hxT.1.ne (congrArg (railPosition R i) h).symm).elim
    · exact h
    · exact (hxT.2.ne (congrArg (railPosition R i) h)).elim
    · exact (hxL (h.symm ▸ L.walk.start_mem_support)).elim
  have hxP : x ∉ T.bypass.support := fun h =>
    Set.disjoint_left.mp T.bypass_disjoint_middle h
      ((hxOnly (Or.inl (Or.inl h))).symm ▸ T.middle.start_mem_support)
  have hxC : x ∉ T.connector.support := by
    intro h
    have he := hxOnly (Or.inr h)
    have hm : x ∈ T.middle.support := he.symm ▸ T.middle.start_mem_support
    have hs : x = L.start := T.connector_meets_middle ⟨h, hm⟩
    exact hxL (hs.symm ▸ L.walk.start_mem_support)
  exact ⟨hxOnly, hxP, hxC⟩

private theorem PanelTripod.graft_at_sheltered_vertex {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) (hij : i ≠ j) {x y : V}
    (hx : x ∈ R.rail i) (hxT : T.shelters (railPosition R i x)) (hy : y ∈ L.walk.support)
    (E : G.Walk x y) (hE : E.IsPath) (hEsec : walkVertices E ⊆ R.vertices)
    (hEB : walkVertices E ∩ T.body ⊆ {x})
    (hEL : walkVertices E ∩ walkVertices L.walk ⊆ {y})
    (hER : walkVertices E ∩ R.rails ⊆ {x,y}) :
    Nonempty (PanelTripod R i (L.suffix hy)) := by
  obtain ⟨_, hxP, hxC⟩ := T.sheltered_contact hij hx hxT
  refine T.graft_along_middle hx hxT hy E hE hEsec (Set.disjoint_left.mpr ?_) ?_ hEL hER
  · intro z hzP hzE
    have he : z = x := hEB ⟨hzE, Or.inl (Or.inl hzP)⟩
    exact hxP (he ▸ hzP)
  · rintro z ⟨hzE, hzC⟩
    have he : z = x := hEB ⟨hzE, Or.inr hzC⟩
    exact (hxC (he ▸ hzC)).elim

private theorem PanelTripod.redirect_middle {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) {x y : V}
    (hx : x ∈ T.middle.support) (hxR : x ∉ R.rails) (hxs : x ≠ L.start)
    (E : G.Walk x y) (hE : E.IsPath)
    (hEsec : walkVertices E ⊆ R.vertices) (hEB : walkVertices E ∩ T.body ⊆ {x})
    (hEL : walkVertices E ∩ walkVertices L.walk ⊆ {y})
    (hER : walkVertices E ∩ R.rails ⊆ {x,y}) :
    ∃ M : G.Walk T.b y, M.IsPath ∧ walkVertices M ⊆ R.vertices ∧
      Disjoint (walkVertices T.bypass) (walkVertices M) ∧
      Disjoint (walkVertices T.connector) (walkVertices M) ∧
      walkVertices M ∩ walkVertices L.walk ⊆ {y} ∧ walkVertices M ∩ R.rails ⊆ {T.b, y} := by
  classical
  let P := T.middle.takeUntil x hx
  have hP : walkVertices P ⊆ walkVertices T.middle := T.middle.support_takeUntil_subset_support hx
  have hsP : L.start ∉ P.support := fun h =>
    hxs (GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil T.middle_path hx h
      (T.middle.dropUntil x hx).end_mem_support).symm
  let M := P.append E
  have hParts {z : V} (h : z ∈ M.support) : z ∈ P.support ∨ z ∈ E.support :=
    (Walk.mem_support_append_iff _ _).mp h
  have hM := GraphMinor.HP25.isPath_append_of (T.middle_path.takeUntil hx) hE
    (fun _ hp he => hEB ⟨he, Or.inl (Or.inr (hP hp))⟩)
  refine ⟨M, hM, ?_, Set.disjoint_left.mpr ?_, Set.disjoint_left.mpr ?_, ?_, ?_⟩
  · intro z hz
    exact (hParts hz).elim (fun h => T.in_section (Or.inl (Or.inr (hP h)))) (fun h => hEsec h)
  · intro z hzP hzM
    rcases hParts hzM with h | h
    · exact Set.disjoint_left.mp T.bypass_disjoint_middle hzP (hP h)
    · have he : z = x := hEB ⟨h, Or.inl (Or.inl hzP)⟩
      exact Set.disjoint_left.mp T.bypass_disjoint_middle hzP (he.symm ▸ hx)
  · intro z hzC hzM
    rcases hParts hzM with h | h
    · have he : z = L.start := T.connector_meets_middle ⟨hzC, hP h⟩
      exact hsP (he ▸ h)
    · have he : z = x := hEB ⟨h, Or.inr hzC⟩
      have hs : z = L.start := T.connector_meets_middle ⟨hzC, he.symm ▸ hx⟩
      exact hxs (he.symm.trans hs)
  · rintro z ⟨hzM, hzL⟩
    rcases hParts hzM with h | h
    · have he : z = L.start := T.meets_leg ⟨Or.inl (Or.inr (hP h)), hzL⟩
      exact (hsP (he ▸ h)).elim
    · exact hEL ⟨h, hzL⟩
  · rintro z ⟨hzM, hzR⟩
    rcases hParts hzM with h | h
    · rcases T.off_rails ⟨Or.inl (Or.inr (hP h)), hzR⟩ with (he | he | he | he)
      · exact (Set.disjoint_left.mp T.bypass_disjoint_middle
          (he.symm ▸ T.bypass.start_mem_support) (hP h)).elim
      · exact Or.inl he
      · exact (Set.disjoint_left.mp T.bypass_disjoint_middle
          (he.symm ▸ T.bypass.end_mem_support) (hP h)).elim
      · exact (hsP (he ▸ h)).elim
    · exact Or.inr ((hER ⟨h, hzR⟩).resolve_left (fun he => hxR (he ▸ hzR)))

private theorem PanelTripod.graft_at_middle_vertex {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) {x y : V}
    (hx : x ∈ T.middle.support) (hxR : x ∉ R.rails) (hxs : x ≠ L.start)
    (hy : y ∈ L.walk.support) (E : G.Walk x y) (hE : E.IsPath)
    (hEsec : walkVertices E ⊆ R.vertices) (hEB : walkVertices E ∩ T.body ⊆ {x})
    (hEL : walkVertices E ∩ walkVertices L.walk ⊆ {y})
    (hER : walkVertices E ∩ R.rails ⊆ {x,y}) :
    Nonempty (PanelTripod R i (L.suffix hy)) := by
  obtain ⟨M, hM, hMsec, hMP, hMC, hML, hMR⟩ := T.redirect_middle hx hxR hxs E hE hEsec hEB hEL hER
  have hB : T.shelters (railPosition R i T.b) :=
    ⟨(before_iff_railPosition R T.a_rail T.b_rail).mp T.ab,
      (before_iff_railPosition R T.b_rail T.c_rail).mp T.bc⟩
  exact T.graft_along_middle T.b_rail hB hy M hM hMsec hMP
    (fun _ h => (Set.disjoint_left.mp hMC h.2 h.1).elim) hML hMR

private theorem PanelTripod.graft_along_connector {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) {x y : V} (hy : y ∈ L.walk.support)
    (hx : x ∈ T.bypass.support) (hxa : x ≠ T.a) (hxc : x ≠ T.c)
    (E : G.Walk x y) (hE : E.IsPath) (hEsec : walkVertices E ⊆ R.vertices)
    (hEP : walkVertices E ∩ walkVertices T.bypass ⊆ {x})
    (hEM : walkVertices E ∩ walkVertices T.middle ⊆ {y})
    (hEL : walkVertices E ∩ walkVertices L.walk ⊆ {y})
    (hER : walkVertices E ∩ R.rails ⊆ {y}) :
    Nonempty (PanelTripod R i (L.suffix hy)) := by
  classical
  let U := L.walk.takeUntil y hy
  let L' := L.suffix hy
  let M := T.middle.append U
  have hU : walkVertices U ⊆ walkVertices L.walk := L.walk.support_takeUntil_subset_support hy
  have hL' : walkVertices L'.walk ⊆ walkVertices L.walk := L.walk.support_dropUntil_subset_support hy
  have hParts {z : V} (h : z ∈ M.support) : z ∈ T.middle.support ∨ z ∈ U.support :=
    (Walk.mem_support_append_iff _ _).mp h
  have hUM {z : V} (hu : z ∈ U.support) (hm : z ∈ L'.walk.support) : z = y :=
    GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil L.path hy hu hm
  have hLegRail {z : V} (hz : z ∈ U.support) (hzR : z ∈ R.rails) : z = y := by
    have hf : z = L.finish := by
      by_contra hn
      exact L.off_rails z (hU hz) hn hzR
    exact hUM hz (hf.symm ▸ L'.walk.end_mem_support)
  refine ⟨{
    a := T.a
    b := T.b
    c := T.c
    joint := x
    bypass := T.bypass
    middle := M
    connector := E
    a_rail := T.a_rail
    b_rail := T.b_rail
    c_rail := T.c_rail
    ab := T.ab
    bc := T.bc
    joint_mem := hx
    joint_ne_a := hxa
    joint_ne_c := hxc
    bypass_path := T.bypass_path
    middle_path := GraphMinor.HP25.isPath_append_of T.middle_path
      (L.path.takeUntil hy) (fun z hz hU' => T.meets_leg ⟨Or.inl (Or.inr hz), hU hU'⟩)
    connector_path := hE
    bypass_disjoint_middle := Set.disjoint_left.mpr ?_
    connector_meets_bypass := hEP
    connector_meets_middle := ?_
    meets_leg := ?_
    in_section := ?_
    off_rails := ?_ }⟩
  · intro z hzP hzM
    rcases hParts hzM with h | h
    · exact Set.disjoint_left.mp T.bypass_disjoint_middle hzP h
    · exact Set.disjoint_left.mp T.bypass_avoids_leg hzP (hU h)
  · rintro z ⟨hzE, hzM⟩
    rcases hParts hzM with h | h
    · exact hEM ⟨hzE, h⟩
    · exact hEL ⟨hzE, hU h⟩
  · rintro z ⟨(hzP | hzM) | hzE, hzL⟩
    · exact (Set.disjoint_left.mp T.bypass_avoids_leg hzP (hL' hzL)).elim
    · rcases hParts hzM with h | h
      · have he : z = L.start := T.meets_leg ⟨Or.inl (Or.inr h), hL' hzL⟩
        exact hUM (he.symm ▸ U.start_mem_support) hzL
      · exact hUM h hzL
    · exact hEL ⟨hzE, hL' hzL⟩
  · rintro z ((hzP | hzM) | hzE)
    · exact T.in_section (Or.inl (Or.inl hzP))
    · exact (hParts hzM).elim (fun h => T.in_section (Or.inl (Or.inr h))) (fun h => L.in_section (hU h))
    · exact hEsec hzE
  · rintro z ⟨(hzP | hzM) | hzE, hzR⟩
    · rcases T.off_rails ⟨Or.inl (Or.inl hzP), hzR⟩ with (h | h | h | h)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr (hLegRail (h.symm ▸ U.start_mem_support) hzR)))
    · rcases hParts hzM with h | h
      · rcases T.off_rails ⟨Or.inl (Or.inr h), hzR⟩ with (h' | h' | h' | h')
        · exact Or.inl h'
        · exact Or.inr (Or.inl h')
        · exact Or.inr (Or.inr (Or.inl h'))
        · exact Or.inr (Or.inr (Or.inr (hLegRail (h'.symm ▸ U.start_mem_support) hzR)))
      · exact Or.inr (Or.inr (Or.inr (hLegRail h hzR)))
    · exact Or.inr (Or.inr (Or.inr (hER ⟨hzE, hzR⟩)))

private theorem PanelTripod.graft_at_offrail_vertex {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} (T : PanelTripod R i L) {x y : V}
    (hx : x ∈ T.body) (hxR : x ∉ R.rails) (hxs : x ≠ L.start)
    (hy : y ∈ L.walk.support) (E : G.Walk x y) (hE : E.IsPath)
    (hEsec : walkVertices E ⊆ R.vertices) (hEB : walkVertices E ∩ T.body ⊆ {x})
    (hEL : walkVertices E ∩ walkVertices L.walk ⊆ {y})
    (hER : walkVertices E ∩ R.rails ⊆ {x,y}) :
    Nonempty (PanelTripod R i (L.suffix hy)) := by
  classical
  have hER' : walkVertices E ∩ R.rails ⊆ {y} :=
    fun _ hz => (hER hz).resolve_left (fun h => hxR (h ▸ hz.2))
  rcases hx with (hxP | hxM) | hxC
  · have hxa : x ≠ T.a := fun h => hxR (h.symm ▸ R.rail_subset_rails i T.a_rail)
    have hxc : x ≠ T.c := fun h => hxR (h.symm ▸ R.rail_subset_rails i T.c_rail)
    refine T.graft_along_connector hy hxP hxa hxc E hE hEsec (fun _ hz => hEB ⟨hz.1, Or.inl (Or.inl hz.2)⟩)
      ?_ hEL hER'
    rintro z ⟨hzE, hzM⟩
    have he : z = x := hEB ⟨hzE, Or.inl (Or.inr hzM)⟩
    exact (Set.disjoint_left.mp T.bypass_disjoint_middle hxP (he ▸ hzM)).elim
  · exact T.graft_at_middle_vertex hxM hxR hxs hy E hE hEsec hEB hEL hER
  · let P := T.connector.takeUntil x hxC
    have hP : walkVertices P ⊆ walkVertices T.connector := T.connector.support_takeUntil_subset_support hxC
    have hsP : L.start ∉ P.support := fun h =>
      hxs (GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil T.connector_path hxC h
        (T.connector.dropUntil x hxC).end_mem_support).symm
    let C := P.append E
    have hParts {z : V} (h : z ∈ C.support) : z ∈ P.support ∨ z ∈ E.support :=
      (Walk.mem_support_append_iff _ _).mp h
    have hC := GraphMinor.HP25.isPath_append_of (T.connector_path.takeUntil hxC) hE
      (fun _ hp he => hEB ⟨he, Or.inr (hP hp)⟩)
    refine T.graft_along_connector hy T.joint_mem T.joint_ne_a T.joint_ne_c C hC ?_ ?_ ?_ ?_ ?_
    · intro z hz
      exact (hParts hz).elim (fun h => T.in_section (Or.inr (hP h))) (fun h => hEsec h)
    · rintro z ⟨hzC, hzP⟩
      rcases hParts hzC with h | h
      · exact T.connector_meets_bypass ⟨hP h, hzP⟩
      · have he : z = x := hEB ⟨h, Or.inl (Or.inl hzP)⟩
        exact T.connector_meets_bypass ⟨he.symm ▸ hxC, hzP⟩
    · rintro z ⟨hzC, hzM⟩
      rcases hParts hzC with h | h
      · have he : z = L.start := T.connector_meets_middle ⟨hP h, hzM⟩
        exact (hsP (he ▸ h)).elim
      · have he : z = x := hEB ⟨h, Or.inl (Or.inr hzM)⟩
        have hs : z = L.start := T.connector_meets_middle ⟨he.symm ▸ hxC, hzM⟩
        exact (hxs (he.symm.trans hs)).elim
    · rintro z ⟨hzC, hzL⟩
      rcases hParts hzC with h | h
      · have he : z = L.start := T.meets_leg ⟨Or.inr (hP h), hzL⟩
        exact (hsP (he ▸ h)).elim
      · exact hEL ⟨h, hzL⟩
    · rintro z ⟨hzC, hzR⟩
      rcases hParts hzC with h | h
      · rcases T.off_rails ⟨Or.inr (hP h), hzR⟩ with (ha | hb | hc | hs)
        · have he : z = T.joint :=
            T.connector_meets_bypass ⟨hP h, ha.symm ▸ T.bypass.start_mem_support⟩
          exact (T.joint_ne_a (he.symm.trans ha)).elim
        · have he : z = L.start :=
            T.connector_meets_middle ⟨hP h, hb.symm ▸ T.middle.start_mem_support⟩
          exact (hsP (he ▸ h)).elim
        · have he : z = T.joint :=
            T.connector_meets_bypass ⟨hP h, hc.symm ▸ T.bypass.end_mem_support⟩
          exact (T.joint_ne_c (he.symm.trans hc)).elim
        · exact (hsP (hs ▸ h)).elim
      · exact hER' ⟨h, hzR⟩

theorem shortest_tripod_leg {R : SectionRailBoundary G k} {i j : Fin k}
    (hex : ∃ L : PanelLeg R j, Nonempty (PanelTripod R i L)) :
    ∃ L : PanelLeg R j, Nonempty (PanelTripod R i L) ∧
      ∀ L' : PanelLeg R j, Nonempty (PanelTripod R i L') → L.walk.length ≤ L'.walk.length := by
  classical
  have hLen : ∃ n, ∃ L : PanelLeg R j, L.walk.length = n ∧ Nonempty (PanelTripod R i L) := by
    obtain ⟨L, hT⟩ := hex
    exact ⟨_, L, rfl, hT⟩
  obtain ⟨L, hn, hT⟩ := Nat.find_spec hLen
  refine ⟨L, hT, fun L' hT' => ?_⟩
  exact hn.symm ▸ Nat.find_min' hLen ⟨L', rfl, hT'⟩

/-- After deleting the ends of a sheltered interval and the start of a
shortest leg, a surviving path leaves the interval or its tripods. Its
endpoint lies on a rail outside the interval. -/
theorem PanelShelteredInterval.shortest_leg_escape {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L)
    (hij : i ≠ j) (hconn : R.PortalFourConnected)
    (hmin : ∀ L' : PanelLeg R j, Nonempty (PanelTripod R i L') → L.walk.length ≤ L'.walk.length) :
    ∃ x ∈ B.source, ∃ y ∈ B.target, x ≠ y ∧ ∃ E : G.Walk x y, E.IsPath ∧
      walkVertices E ⊆ R.vertices \ B.deleted ∧ y ∈ R.rails \ B.closedInterval ∧
      y ∉ walkVertices L.walk ∧
      ∃ T : PanelTripod R i L,
        (T.a ∈ B.closedInterval ∧ T.b ∈ B.closedInterval ∧ T.c ∈ B.closedInterval) ∧
        ((x ∈ B.interior ∧ T.shelters (railPosition R i x)) ∨ (x ∉ R.rails ∧ x ∈ T.body)) ∧
        walkVertices E ∩ T.body ⊆ {x} ∧
        walkVertices E ∩ walkVertices L.walk ⊆ {y} ∧ walkVertices E ∩ R.rails ⊆ {x, y} := by
  obtain ⟨x, hx, y, hy, hxy, E, hE, hEsec, hAvoid⟩ := B.escape hij hconn
  obtain ⟨T, hContacts, hXT, hEB, hEL, hER⟩ := B.clean_escape hij hx hy E hEsec hAvoid
  have hyL : y ∉ walkVertices L.walk := by
    intro hy'
    have hyS : y ≠ L.start := fun he => (hEsec E.end_mem_support).2 (Or.inr (Or.inr he))
    have hxS : x ≠ L.start := fun he => (hEsec E.start_mem_support).2 (Or.inr (Or.inr he))
    have hT' : Nonempty (PanelTripod R i (L.suffix hy')) := by
      rcases hXT with ⟨hxI, hxT⟩ | ⟨hxR, hxT⟩
      · exact T.graft_at_sheltered_vertex hij hxI.1 hxT hy' E hE
          (hEsec.trans sdiff_subset) hEB hEL hER
      · exact T.graft_at_offrail_vertex hxT hxR hxS hy' E hE (hEsec.trans sdiff_subset) hEB hEL hER
    exact (Nat.not_lt_of_ge (hmin _ hT')) (L.suffix_shorter hy' hyS)
  exact ⟨x, hx, y, hy, hxy, E, hE, hEsec, hy.resolve_right (fun h => hyL h.1), hyL,
    T, hContacts, hXT, hEB, hEL, hER⟩

theorem PanelTripod.obstruction_of_sheltered_exit {R : SectionRailBoundary G k}
    {i j l : Fin k} {L : PanelLeg R j} (T : PanelTripod R i L) (hij : i ≠ j) (hil : i ≠ l)
    {next : Fin k → Fin k → Prop} (hn : next i j ∨ next j i)
    (hThrough : j ≠ l → (next i l ∨ next l i) →
      (next j i ∧ next i l) ∨ (next l i ∧ next i j))
    {x y : V} (hx : x ∈ R.rail i) (hshelter : T.shelters (railPosition R i x))
    (hy : y ∈ R.rail l) (hyL : y ∉ walkVertices L.walk)
    (E : G.Walk x y) (hE : E.IsPath) (hEsec : walkVertices E ⊆ R.vertices)
    (hEB : walkVertices E ∩ T.body ⊆ {x})
    (hEL : walkVertices E ∩ walkVertices L.walk ⊆ {y})
    (hER : walkVertices E ∩ R.rails ⊆ {x,y}) :
    R.HasTwist next ∨ R.HasJump next ∨ R.HasTunnel next := by
  let P := T.railBypass
  let Q : R.RailPath i l := {
    start := x
    finish := y
    walk := E
    path := hE
    nontrivial := fun he => hil (rail_unique R hx (he.symm ▸ hy))
    start_rail := hx
    finish_rail := hy
    in_section := hEsec
    off_rails := fun _ h ha hb hR => (hER ⟨h, hR⟩).elim ha hb }
  have hab : R.Before i P.start Q.start := (before_iff_railPosition R T.a_rail hx).mpr hshelter.1
  have hbc : R.Before i Q.start P.finish := (before_iff_railPosition R hx T.c_rail).mpr hshelter.2
  obtain ⟨hOnly, hxP, hxC⟩ := T.sheltered_contact hij hx hshelter
  have hPQ : Disjoint (walkVertices P.walk) (walkVertices Q.walk) := by
    apply Set.disjoint_left.mpr
    intro z hp hq
    have he : z = x := hEB ⟨hq, Or.inl (Or.inl hp)⟩
    exact hxP (he ▸ hp)
  have hLQ : Disjoint (walkVertices L.walk) (walkVertices Q.walk) := by
    apply Set.disjoint_left.mpr
    intro z hzL hzQ
    have he : z = y := hEL ⟨hzQ, hzL⟩
    exact hyL (he ▸ hzL)
  by_cases hjl : j = l
  · subst l
    let D := T.connector.append L.walk
    have hD := GraphMinor.HP25.isPath_append_of T.connector_path L.path
      (fun _ hc hL => T.meets_leg ⟨Or.inr hc, hL⟩)
    have hDsec : walkVertices D ⊆ R.vertices := by
      intro z hz
      rcases (Walk.mem_support_append_iff T.connector L.walk).mp hz with h | h
      · exact T.in_section (Or.inr h)
      · exact L.in_section h
    have hDP : walkVertices D ∩ walkVertices P.walk ⊆ {T.joint} := by
      rintro z ⟨hzD, hzP⟩
      rcases (Walk.mem_support_append_iff T.connector L.walk).mp hzD with h | h
      · exact T.connector_meets_bypass ⟨h, hzP⟩
      · exact (Set.disjoint_left.mp T.bypass_avoids_leg hzP h).elim
    have hdQ : Disjoint (walkVertices D) (walkVertices Q.walk) := by
      apply Set.disjoint_left.mpr
      intro z hzD hzQ
      rcases (Walk.mem_support_append_iff T.connector L.walk).mp hzD with h | h
      · have e : z = x := hEB ⟨hzQ, Or.inr h⟩
        exact hxC (e ▸ h)
      · exact Set.disjoint_left.mp hLQ h hzQ
    have hne : L.finish ≠ Q.finish := by
      change L.finish ≠ y
      intro e
      exact hyL (e ▸ (show L.finish ∈ walkVertices L.walk from L.walk.end_mem_support))
    exact Or.inl (twist_of_bypass_spur R hij hn P Q hab hbc hPQ
      T.joint_mem T.joint_ne_a T.joint_ne_c L.finish_rail hne D hD hDsec hDP hdQ T.spurOffRail)
  · by_cases hn' : next i l ∨ next l i
    · let U := T.rung hij
      have hUV {z : V} (hu : z ∈ walkVertices U.walk) (hq : z ∈ walkVertices Q.walk) :
          z = U.start ∧ z = Q.start := by
        rcases (Walk.mem_support_append_iff T.middle L.walk).mp hu with h | h
        · have he : z = x := hEB ⟨hq, Or.inl (Or.inr h)⟩
          exact ⟨he.trans (hOnly (Or.inl (Or.inr (he ▸ h)))), he⟩
        · exact (Set.disjoint_left.mp hLQ h hq).elim
      right
      right
      rcases hThrough hjl hn' with ⟨hj, hl⟩ | ⟨hl, hj⟩
      · exact ⟨j, i, l, hj, hl, P, U, Q, T.ab, T.bc, hab, hbc,
          T.railBypass_disjoint_rung hij, hPQ, by
            intro _ hu hq
            exact hUV hu hq⟩
      · exact ⟨l, i, j, hl, hj, P, Q, U, hab, hbc, T.ab, T.bc,
          hPQ, T.railBypass_disjoint_rung hij, by
            intro _ hq hu
            exact (hUV hu hq).symm⟩
    · exact Or.inr (Or.inl ⟨i, l, hil, fun h => hn' (Or.inl h), fun h => hn' (Or.inr h), ⟨Q⟩⟩)

/-- An escape from an off-rail tripod vertex to the opposite rail,
away from the leg, produces a twist. -/
theorem PanelTripod.twist_of_offrail_exit {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} {next : Fin k → Fin k → Prop}
    (T : PanelTripod R i L) (hij : i ≠ j) (hn : next i j ∨ next j i)
    {x y : V} (hx : x ∉ R.rails) (hxT : x ∈ T.body) (hy : y ∈ R.rail j)
    (hyL : y ∉ walkVertices L.walk) (E : G.Walk x y) (hE : E.IsPath)
    (hEsec : walkVertices E ⊆ R.vertices)
    (hEB : walkVertices E ∩ T.body ⊆ {x})
    (hEL : walkVertices E ∩ walkVertices L.walk ⊆ {y})
    (hER : walkVertices E ∩ R.rails ⊆ {x, y}) : R.HasTwist next := by
  classical
  let P := T.railBypass
  let Q := T.rung hij
  have hsepL : Disjoint (walkVertices E) (walkVertices L.walk) := by
    apply Set.disjoint_left.mpr
    intro z hz hL
    exact hyL (hEL ⟨hz, hL⟩ ▸ hL)
  have hxL : x ≠ L.start := fun he =>
    Set.disjoint_left.mp hsepL E.start_mem_support (he.symm ▸ L.walk.start_mem_support)
  have hyD : y ≠ L.finish := fun he => hyL (he.symm ▸ L.walk.end_mem_support)
  have hEoff (z : V) (hz : z ∈ E.support) (hzy : z ≠ y) : z ∉ R.rails := by
    intro hR
    exact (hER ⟨hz, hR⟩).elim (fun h => hx (h ▸ hR)) hzy
  rcases hxT with (hxP | hxM) | hxC
  · refine twist_of_bypass_spur R hij hn P Q T.ab T.bc (T.railBypass_disjoint_rung hij)
      hxP (fun h => hx (h.symm ▸ R.rail_subset_rails i T.a_rail))
      (fun h => hx (h.symm ▸ R.rail_subset_rails i T.c_rail)) hy hyD E hE hEsec
      (fun _ h => hEB ⟨h.1, Or.inl (Or.inl h.2)⟩) ?_ hEoff
    apply Set.disjoint_left.mpr
    intro z hz hQ
    rcases (Walk.mem_support_append_iff T.middle L.walk).mp hQ with hm | hL
    · have h := hEB ⟨hz, Or.inl (Or.inr hm)⟩
      exact Set.disjoint_left.mp T.bypass_disjoint_middle hxP (h ▸ hm)
    · exact Set.disjoint_left.mp hsepL hz hL
  · let A := T.middle.takeUntil x hxM
    have hA : walkVertices A ⊆ walkVertices T.middle := T.middle.support_takeUntil_subset_support hxM
    have hAs : L.start ∉ A.support := fun h =>
      hxL (GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil T.middle_path hxM h
        (T.middle.dropUntil x hxM).end_mem_support).symm
    let B := T.connector.append L.walk
    have hB := GraphMinor.HP25.isPath_append_of T.connector_path L.path
      (fun _ hc hL => T.meets_leg ⟨Or.inr hc, hL⟩)
    have hBs : walkVertices B ⊆ R.vertices := by
      intro z hz
      exact ((Walk.mem_support_append_iff T.connector L.walk).mp hz).elim
        (fun h => T.in_section (Or.inr h)) (fun h => L.in_section h)
    have hBP : walkVertices B ∩ walkVertices P.walk ⊆ {T.joint} := by
      rintro z ⟨hz, hp⟩
      rcases (Walk.mem_support_append_iff T.connector L.walk).mp hz with hc | hl
      · exact T.connector_meets_bypass ⟨hc, hp⟩
      · exact (Set.disjoint_left.mp T.bypass_avoids_leg hp hl).elim
    let Q' : R.RailPath i j := {
      start := T.b
      finish := y
      walk := A.append E
      path := GraphMinor.HP25.isPath_append_of (T.middle_path.takeUntil hxM) hE
        (fun _ h₁ h₂ => hEB ⟨h₂, Or.inl (Or.inr (hA h₁))⟩)
      nontrivial := fun he => hij (rail_unique R T.b_rail (he.symm ▸ hy))
      start_rail := T.b_rail
      finish_rail := hy
      in_section := fun _ h =>
        ((Walk.mem_support_append_iff A E).mp h).elim
          (fun h => T.in_section (Or.inl (Or.inr (hA h)))) (fun h => hEsec h)
      off_rails := by
        intro z hz hb hy' hR
        rcases (Walk.mem_support_append_iff A E).mp hz with ha | he
        · rcases T.off_rails ⟨Or.inl (Or.inr (hA ha)), hR⟩ with h | h | h | h
          · exact Set.disjoint_left.mp T.bypass_disjoint_middle (h.symm ▸ T.bypass.start_mem_support) (hA ha)
          · exact hb h
          · exact Set.disjoint_left.mp T.bypass_disjoint_middle (h.symm ▸ T.bypass.end_mem_support) (hA ha)
          · exact hAs (h ▸ ha)
        · exact hEoff z he hy' hR }
    refine twist_of_bypass_spur R hij hn P Q' T.ab T.bc (Set.disjoint_left.mpr ?_)
      T.joint_mem T.joint_ne_a T.joint_ne_c L.finish_rail hyD.symm B hB hBs hBP
      (Set.disjoint_left.mpr ?_) T.spurOffRail
    · intro z hp hq
      rcases (Walk.mem_support_append_iff A E).mp hq with h | h
      · exact Set.disjoint_left.mp T.bypass_disjoint_middle hp (hA h)
      · have he := hEB ⟨h, Or.inl (Or.inl hp)⟩
        exact Set.disjoint_left.mp T.bypass_disjoint_middle (he ▸ hp) hxM
    · intro z hz hq
      rcases (Walk.mem_support_append_iff T.connector L.walk).mp hz with hc | hl <;>
        rcases (Walk.mem_support_append_iff A E).mp hq with ha | he
      · exact hAs (T.connector_meets_middle ⟨hc, hA ha⟩ ▸ ha)
      · have h := hEB ⟨he, Or.inr hc⟩
        exact hxL (T.connector_meets_middle ⟨h ▸ hc, hxM⟩)
      · exact hAs (T.meets_leg ⟨Or.inl (Or.inr (hA ha)), hl⟩ ▸ ha)
      · exact Set.disjoint_left.mp hsepL he hl
  · let A := T.connector.takeUntil x hxC
    have hA : walkVertices A ⊆ walkVertices T.connector := T.connector.support_takeUntil_subset_support hxC
    have hAs : L.start ∉ A.support := fun h =>
      hxL (GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil T.connector_path hxC h
        (T.connector.dropUntil x hxC).end_mem_support).symm
    let D := A.append E
    have hD := GraphMinor.HP25.isPath_append_of (T.connector_path.takeUntil hxC) hE
      (fun _ h₁ h₂ => hEB ⟨h₂, Or.inr (hA h₁)⟩)
    refine twist_of_bypass_spur R hij hn P Q T.ab T.bc (T.railBypass_disjoint_rung hij)
      T.joint_mem T.joint_ne_a T.joint_ne_c hy hyD D hD ?_ ?_ (Set.disjoint_left.mpr ?_) ?_
    · intro z hz
      exact ((Walk.mem_support_append_iff A E).mp hz).elim
        (fun h => T.in_section (Or.inr (hA h))) (fun h => hEsec h)
    · rintro z ⟨hz, hp⟩
      rcases (Walk.mem_support_append_iff A E).mp hz with h | h
      · exact T.connector_meets_bypass ⟨hA h, hp⟩
      · have he := hEB ⟨h, Or.inl (Or.inl hp)⟩
        exact he.trans (T.connector_meets_bypass ⟨hxC, he ▸ hp⟩)
    · intro z hz hq
      rcases (Walk.mem_support_append_iff A E).mp hz with ha | he <;>
        rcases (Walk.mem_support_append_iff T.middle L.walk).mp hq with hm | hl
      · exact hAs (T.connector_meets_middle ⟨hA ha, hm⟩ ▸ ha)
      · exact hAs (T.meets_leg ⟨Or.inr (hA ha), hl⟩ ▸ ha)
      · have h := hEB ⟨he, Or.inl (Or.inr hm)⟩
        exact hxL (T.connector_meets_middle ⟨hxC, h ▸ hm⟩)
      · exact Set.disjoint_left.mp hsepL he hl
    · intro z hz hy' hR
      rcases (Walk.mem_support_append_iff A E).mp hz with ha | he
      · have hzd : z ≠ L.finish := fun h => hAs (T.meets_leg
          ⟨Or.inr (hA ha), h.symm ▸ L.walk.end_mem_support⟩ ▸ ha)
        exact T.spurOffRail z ((Walk.mem_support_append_iff _ _).mpr (Or.inl (hA ha))) hzd hR
      · exact hEoff z he hy' hR

private theorem sheltered_of_oriented_tripod {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} {a b c t : V} {n : ℕ}
    (P : G.Walk a c) (M : G.Walk b L.start) (C : G.Walk t L.start)
    (ha : a ∈ R.rail i) (hb : b ∈ R.rail i) (hc : c ∈ R.rail i)
    (horder :
      (railPosition R i a < railPosition R i b ∧ railPosition R i b < railPosition R i c ∧
        railPosition R i a < n ∧ n < railPosition R i c) ∨
      (railPosition R i c < railPosition R i b ∧ railPosition R i b < railPosition R i a ∧
        railPosition R i c < n ∧ n < railPosition R i a))
    (ht : t ∈ P.support) (hta : t ≠ a) (htc : t ≠ c)
    (hP : P.IsPath) (hM : M.IsPath) (hC : C.IsPath)
    (hPM : Disjoint (walkVertices P) (walkVertices M))
    (hCP : walkVertices C ∩ walkVertices P ⊆ {t})
    (hCM : walkVertices C ∩ walkVertices M ⊆ {L.start})
    (hL : (walkVertices P ∪ walkVertices M ∪ walkVertices C) ∩ walkVertices L.walk ⊆ {L.start})
    (hsec : walkVertices P ∪ walkVertices M ∪ walkVertices C ⊆ R.vertices)
    (hrail : (walkVertices P ∪ walkVertices M ∪ walkVertices C) ∩ R.rails ⊆ {a,b,c,L.start}) :
    shelteredAt R i L n := by
  rcases horder with ⟨hab, hbc, han, hnc⟩ | ⟨hcb, hba, hcn, hna⟩
  · exact ⟨⟨a, b, c, t, P, M, C, ha, hb, hc,
      (before_iff_railPosition R ha hb).mpr hab, (before_iff_railPosition R hb hc).mpr hbc,
      ht, hta, htc, hP, hM, hC, hPM, hCP, hCM, hL, hsec, hrail⟩, han, hnc⟩
  · have hrev : walkVertices P.reverse = walkVertices P := by
      ext z
      change z ∈ P.reverse.support ↔ z ∈ P.support
      simp only [Walk.support_reverse, List.mem_reverse]
    refine ⟨⟨c, b, a, t, P.reverse, M, C, hc, hb, ha,
      (before_iff_railPosition R hc hb).mpr hcb, (before_iff_railPosition R hb ha).mpr hba,
      by simpa only [Walk.support_reverse, List.mem_reverse] using ht,
      htc, hta, hP.reverse, hM, hC, ?_, ?_, hCM, ?_, ?_, ?_⟩, hcn, hna⟩
    · rwa [hrev]
    · rwa [hrev]
    · rwa [hrev]
    · rwa [hrev]
    · rw [hrev]
      intro z hz
      rcases hrail hz with (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
      · exact Or.inr (Or.inr (Or.inr h))

private theorem sheltered_of_stem_graft {R : SectionRailBoundary G k} {i j : Fin k}
    {L : PanelLeg R j} {a b x y : V} {n : ℕ}
    (A : G.Walk a L.start) (M : G.Walk b L.start) (E : G.Walk x y)
    (ha : a ∈ R.rail i) (hb : b ∈ R.rail i) (hy : y ∈ R.rail i)
    (horder :
      (railPosition R i a < railPosition R i b ∧ railPosition R i b < railPosition R i y ∧
        railPosition R i a < n ∧ n < railPosition R i y) ∨
      (railPosition R i y < railPosition R i b ∧ railPosition R i b < railPosition R i a ∧
        railPosition R i y < n ∧ n < railPosition R i a))
    (hA : A.IsPath) (hM : M.IsPath) (hE : E.IsPath)
    (hx : x ∈ A.support) (hxR : x ∉ R.rails)
    (hAM : walkVertices A ∩ walkVertices M ⊆ {L.start})
    (hAL : walkVertices A ∩ walkVertices L.walk ⊆ {L.start})
    (hML : walkVertices M ∩ walkVertices L.walk ⊆ {L.start})
    (hAR : walkVertices A ∩ R.rails ⊆ {a, L.start})
    (hMR : walkVertices M ∩ R.rails ⊆ {b, L.start})
    (hEA : walkVertices E ∩ walkVertices A ⊆ {x})
    (hEM : Disjoint (walkVertices E) (walkVertices M))
    (hEL : Disjoint (walkVertices E) (walkVertices L.walk))
    (hER : walkVertices E ∩ R.rails ⊆ {x,y})
    (hAsec : walkVertices A ⊆ R.vertices) (hMsec : walkVertices M ⊆ R.vertices)
    (hEsec : walkVertices E ⊆ R.vertices) : shelteredAt R i L n := by
  classical
  have hxa : x ≠ a := fun h => hxR (h.symm ▸ R.rail_subset_rails i ha)
  have hxy : x ≠ y := fun h => hxR (h.symm ▸ R.rail_subset_rails i hy)
  have hxs : x ≠ L.start := fun h => Set.disjoint_left.mp hEL E.start_mem_support
    (h.symm ▸ L.walk.start_mem_support)
  let A₁ := A.takeUntil x hx
  let A₂ := A.dropUntil x hx
  let P := A₁.append E
  have h₁ : walkVertices A₁ ⊆ walkVertices A := A.support_takeUntil_subset_support hx
  have h₂ : walkVertices A₂ ⊆ walkVertices A := A.support_dropUntil_subset_support hx
  have hsplit {z : V} (hz₁ : z ∈ A₁.support) (hz₂ : z ∈ A₂.support) : z = x :=
    GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil hA hx hz₁ hz₂
  have hs₁ : L.start ∉ A₁.support := fun h => hxs (hsplit h A₂.end_mem_support).symm
  have ha₂ : a ∉ A₂.support := fun h => hxa (hsplit A₁.start_mem_support h).symm
  have hparts {z : V} (hz : z ∈ P.support) : z ∈ A₁.support ∨ z ∈ E.support :=
    (Walk.mem_support_append_iff _ _).mp hz
  have hxP : x ∈ P.support := (Walk.mem_support_append_iff _ _).mpr (Or.inr E.start_mem_support)
  refine sheltered_of_oriented_tripod P M A₂ ha hb hy horder hxP hxa hxy
    (GraphMinor.HP25.isPath_append_of (hA.takeUntil hx) hE
      (fun _ h₃ h₄ => hEA ⟨h₄, h₁ h₃⟩)) hM (hA.dropUntil hx)
    (Set.disjoint_left.mpr ?_) ?_ (fun _ hz => hAM ⟨h₂ hz.1, hz.2⟩) ?_ ?_ ?_
  · intro z hzP hzM
    rcases hparts hzP with h | h
    · exact hs₁ (hAM ⟨h₁ h, hzM⟩ ▸ h)
    · exact Set.disjoint_left.mp hEM h hzM
  · rintro z ⟨hz₂, hzP⟩
    exact (hparts hzP).elim (fun h => hsplit h hz₂) (fun h => hEA ⟨h, h₂ hz₂⟩)
  · rintro z ⟨(hzP | hzM) | hz₂, hzL⟩
    · exact (hparts hzP).elim (fun h => hAL ⟨h₁ h, hzL⟩)
        (fun h => (Set.disjoint_left.mp hEL h hzL).elim)
    · exact hML ⟨hzM, hzL⟩
    · exact hAL ⟨h₂ hz₂, hzL⟩
  · rintro z ((hzP | hzM) | hz₂)
    · exact (hparts hzP).elim (fun h => hAsec (h₁ h)) (fun h => hEsec h)
    · exact hMsec hzM
    · exact hAsec (h₂ hz₂)
  · rintro z ⟨(hzP | hzM) | hz₂, hzR⟩
    · rcases hparts hzP with h | h
      · rcases hAR ⟨h₁ h, hzR⟩ with h' | h'
        · exact Or.inl h'
        · exact Or.inr (Or.inr (Or.inr h'))
      · exact Or.inr (Or.inr (Or.inl ((hER ⟨h, hzR⟩).resolve_left (fun e => hxR (e ▸ hzR)))))
    · rcases hMR ⟨hzM, hzR⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr ((hAR ⟨h₂ hz₂, hzR⟩).resolve_left (fun e => ha₂ (e ▸ hz₂)))))

private theorem PanelTripod.shelters_after_offrail_graft {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (T : PanelTripod R i L) (P : R.RailPath i i)
    (hP : walkVertices P.walk = walkVertices T.bypass)
    (hja : T.joint ≠ P.start) (hjc : T.joint ≠ P.finish)
    {x y : V} {n : ℕ} (hx : x ∈ T.body) (hxR : x ∉ R.rails) (hy : y ∈ R.rail i)
    (horder :
      (railPosition R i P.start < railPosition R i T.b ∧
        railPosition R i T.b < railPosition R i P.finish ∧
        railPosition R i P.finish ≤ n ∧ n < railPosition R i y) ∨
      (railPosition R i y < n ∧ n ≤ railPosition R i P.finish ∧
        railPosition R i P.finish < railPosition R i T.b ∧
        railPosition R i T.b < railPosition R i P.start))
    (E : G.Walk x y) (hE : E.IsPath) (hEsec : walkVertices E ⊆ R.vertices)
    (hEB : walkVertices E ∩ T.body ⊆ {x})
    (hEL : Disjoint (walkVertices E) (walkVertices L.walk))
    (hER : walkVertices E ∩ R.rails ⊆ {x,y}) : shelteredAt R i L n := by
  classical
  have hxs : x ≠ L.start := fun e => Set.disjoint_left.mp hEL E.start_mem_support
    (e.symm ▸ L.walk.start_mem_support)
  have ht : T.joint ∈ P.walk.support := by
    change T.joint ∈ walkVertices P.walk
    rw [hP]
    exact T.joint_mem
  let A := P.walk.takeUntil T.joint ht
  let B := P.walk.dropUntil T.joint ht
  have hA : walkVertices A ⊆ walkVertices P.walk := P.walk.support_takeUntil_subset_support ht
  have hB : walkVertices B ⊆ walkVertices P.walk := P.walk.support_dropUntil_subset_support ht
  have hsplit {z : V} (ha : z ∈ A.support) (hb : z ∈ B.support) : z = T.joint :=
    GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil P.path ht ha hb
  have hAend : P.finish ∉ A.support := fun h => hjc (hsplit h B.end_mem_support).symm
  have hBstart : P.start ∉ B.support := fun h => hja (hsplit A.start_mem_support h).symm
  have hCR {z : V} (hz : z ∈ T.connector.support) (hR : z ∈ R.rails) : z = L.start := by
    by_contra hs
    have hd : z ≠ L.finish := fun e =>
      hs (T.meets_leg ⟨Or.inr hz, e.symm ▸ L.walk.end_mem_support⟩)
    exact T.spurOffRail z ((Walk.mem_support_append_iff _ _).mpr (Or.inl hz)) hd hR
  have hMR : walkVertices T.middle ∩ R.rails ⊆ {T.b,L.start} := by
    rintro z ⟨hz, hr⟩
    rcases T.off_rails ⟨Or.inl (Or.inr hz), hr⟩ with (ha | hb | hc | hs)
    · exact (Set.disjoint_left.mp T.bypass_disjoint_middle (ha.symm ▸ T.bypass.start_mem_support) hz).elim
    · exact Or.inl hb
    · exact (Set.disjoint_left.mp T.bypass_disjoint_middle (hc.symm ▸ T.bypass.end_mem_support) hz).elim
    · exact Or.inr hs
  have stem {d : V} (H : G.Walk d T.joint) (hH : H.IsPath)
      (hHP : walkVertices H ⊆ walkVertices P.walk) (hHR : walkVertices H ∩ R.rails ⊆ {d}) :
      let D := H.append T.connector
      D.IsPath ∧ walkVertices D ⊆ T.body ∧ walkVertices D ∩ R.rails ⊆ {d,L.start} ∧
        walkVertices D ∩ walkVertices T.middle ⊆ {L.start} := by
    intro D
    refine ⟨GraphMinor.HP25.isPath_append_of hH T.connector_path
      (fun _ hz hz' => T.connector_meets_bypass ⟨hz', hP ▸ hHP hz⟩), ?_, ?_, ?_⟩
    · intro z hz
      exact ((Walk.mem_support_append_iff H T.connector).mp hz).elim
        (fun h => Or.inl (Or.inl (hP ▸ hHP h))) Or.inr
    · rintro z ⟨hz, hr⟩
      exact ((Walk.mem_support_append_iff H T.connector).mp hz).elim
        (fun h => Or.inl (hHR ⟨h, hr⟩)) (fun h => Or.inr (hCR h hr))
    · rintro z ⟨hz, hm⟩
      exact ((Walk.mem_support_append_iff H T.connector).mp hz).elim
        (fun h => (Set.disjoint_left.mp T.bypass_disjoint_middle (hP ▸ hHP h) hm).elim)
        (fun h => T.connector_meets_middle ⟨h, hm⟩)
  have hAR : walkVertices A ∩ R.rails ⊆ {P.start} := by
    rintro z ⟨hz, hr⟩
    by_contra he
    exact P.off_rails (hA hz) he (fun e => hAend (e ▸ hz)) hr
  have hBRsub : walkVertices B.reverse ⊆ walkVertices P.walk := by
    intro z hz
    change z ∈ B.reverse.support at hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    exact hB hz
  have hBR : walkVertices B.reverse ∩ R.rails ⊆ {P.finish} := by
    rintro z ⟨hz, hr⟩
    change z ∈ B.reverse.support at hz
    rw [Walk.support_reverse, List.mem_reverse] at hz
    by_contra he
    exact P.off_rails (hB hz) (fun e => hBstart (e ▸ hz)) he hr
  let D := A.append T.connector
  let F := B.reverse.append T.connector
  obtain ⟨hD, hDB, hDR, hDM⟩ := stem A (P.path.takeUntil ht) hA hAR
  obtain ⟨hF, hFB, hFR, hFM⟩ := stem B.reverse (P.path.dropUntil ht).reverse hBRsub hBR
  have hMsec : walkVertices T.middle ⊆ R.vertices := fun _ h => T.in_section (Or.inl (Or.inr h))
  have hML : walkVertices T.middle ∩ walkVertices L.walk ⊆ {L.start} :=
    fun _ h => T.meets_leg ⟨Or.inl (Or.inr h.1), h.2⟩
  have hOrderA :
      (railPosition R i P.start < railPosition R i T.b ∧ railPosition R i T.b < railPosition R i y ∧
        railPosition R i P.start < n ∧ n < railPosition R i y) ∨
      (railPosition R i y < railPosition R i T.b ∧ railPosition R i T.b < railPosition R i P.start ∧
        railPosition R i y < n ∧ n < railPosition R i P.start) := by
    rcases horder with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
    · exact Or.inl ⟨h₁, by omega, by omega, h₄⟩
    · exact Or.inr ⟨by omega, h₄, h₁, by omega⟩
  by_cases hxD : x ∈ D.support
  · refine sheltered_of_stem_graft D T.middle E P.start_rail T.b_rail hy hOrderA hD T.middle_path hE hxD
      hxR hDM (fun _ h => T.meets_leg ⟨hDB h.1, h.2⟩) hML hDR hMR
      (fun _ h => hEB ⟨h.1, hDB h.2⟩) (Set.disjoint_left.mpr ?_) hEL hER
      (hDB.trans T.in_section) hMsec hEsec
    intro z hz hm
    have he : z = x := hEB ⟨hz, Or.inl (Or.inr hm)⟩
    exact hxs (hDM ⟨hxD, he ▸ hm⟩)
  by_cases hxM : x ∈ T.middle.support
  · have hOrderM :
        (railPosition R i T.b < railPosition R i P.finish ∧ railPosition R i P.finish < railPosition R i y ∧
          railPosition R i T.b < n ∧ n < railPosition R i y) ∨
        (railPosition R i y < railPosition R i P.finish ∧ railPosition R i P.finish < railPosition R i T.b ∧
          railPosition R i y < n ∧ n < railPosition R i T.b) := by
      rcases horder with ⟨h₁,h₂,h₃,h₄⟩ | ⟨h₁,h₂,h₃,h₄⟩
      · exact Or.inl ⟨h₂, by omega, by omega, h₄⟩
      · exact Or.inr ⟨by omega, h₃, h₁, by omega⟩
    refine sheltered_of_stem_graft T.middle F E T.b_rail P.finish_rail hy hOrderM T.middle_path hF hE hxM
      hxR (fun _ h => hFM ⟨h.2,h.1⟩) hML (fun _ h => T.meets_leg ⟨hFB h.1, h.2⟩) hMR hFR
      (fun _ h => hEB ⟨h.1, Or.inl (Or.inr h.2)⟩) (Set.disjoint_left.mpr ?_) hEL hER
      hMsec (hFB.trans T.in_section) hEsec
    intro z hz hf
    have he : z = x := hEB ⟨hz, hFB hf⟩
    exact hxs (hFM ⟨he ▸ hf, hxM⟩)
  have hxP : x ∈ P.walk.support := by
    change x ∈ walkVertices P.walk
    rw [hP]
    rcases hx with (h | h) | h
    · exact h
    · exact (hxM h).elim
    · exact (hxD ((Walk.mem_support_append_iff A T.connector).mpr (Or.inr h))).elim
  have hxA : x ∉ A.support := fun h => hxD ((Walk.mem_support_append_iff A T.connector).mpr (Or.inl h))
  let U := P.walk.takeUntil x hxP
  let W := U.append E
  have hU : walkVertices U ⊆ walkVertices P.walk := P.walk.support_takeUntil_subset_support hxP
  have hJ : T.joint ∈ U.support := by
    by_contra hj
    have hlen : U.length < A.length := by
      by_contra! hn
      apply hj
      have h := U.getVert_mem_support A.length
      rw [P.walk.getVert_takeUntil hxP hn, P.walk.getVert_length_takeUntil ht] at h
      exact h
    apply hxA
    have h := A.getVert_mem_support U.length
    rw [P.walk.getVert_takeUntil ht hlen.le, P.walk.getVert_length_takeUntil hxP] at h
    exact h
  have hUc : P.finish ∉ U.support := fun h => hxR
    ((GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil P.path hxP h
      (P.walk.dropUntil x hxP).end_mem_support) ▸ R.rail_subset_rails i P.finish_rail)
  have hxc : x ∉ T.connector.support := fun h => hxD
    ((Walk.mem_support_append_iff A T.connector).mpr (Or.inr h))
  have hWB {z : V} (hz : z ∈ W.support) : z ∈ U.support ∨ z ∈ E.support :=
    (Walk.mem_support_append_iff _ _).mp hz
  have hjy : T.joint ≠ y := fun e => hxA (hEB ⟨e.symm ▸ E.end_mem_support, Or.inl (Or.inl T.joint_mem)⟩ ▸ A.end_mem_support)
  refine sheltered_of_oriented_tripod W T.middle T.connector P.start_rail T.b_rail hy hOrderA
    ((Walk.mem_support_append_iff _ _).mpr (Or.inl hJ)) hja hjy
    (GraphMinor.HP25.isPath_append_of (P.path.takeUntil hxP) hE
      (fun _ hu he => hEB ⟨he, Or.inl (Or.inl (hP ▸ hU hu))⟩))
    T.middle_path T.connector_path (Set.disjoint_left.mpr ?_) ?_ T.connector_meets_middle ?_ ?_ ?_
  · intro z hz hm
    rcases hWB hz with h | h
    · exact Set.disjoint_left.mp T.bypass_disjoint_middle (hP ▸ hU h) hm
    · exact hxM (hEB ⟨h, Or.inl (Or.inr hm)⟩ ▸ hm)
  · rintro z ⟨hc, hz⟩
    rcases hWB hz with h | h
    · exact T.connector_meets_bypass ⟨hc, hP ▸ hU h⟩
    · exact (hxc (hEB ⟨h, Or.inr hc⟩ ▸ hc)).elim
  · rintro z ⟨(hz | hm) | hc, hl⟩
    · exact (hWB hz).elim
        (fun h => (Set.disjoint_left.mp T.bypass_avoids_leg (hP ▸ hU h) hl).elim)
        (fun h => (Set.disjoint_left.mp hEL h hl).elim)
    · exact hML ⟨hm, hl⟩
    · exact T.meets_leg ⟨Or.inr hc, hl⟩
  · rintro z ((hz | hm) | hc)
    · exact (hWB hz).elim (fun h => P.in_section (hU h)) (fun h => hEsec h)
    · exact hMsec hm
    · exact T.in_section (Or.inr hc)
  · rintro z ⟨(hz | hm) | hc, hr⟩
    · rcases hWB hz with h | h
      · left
        by_contra he
        exact P.off_rails (hU h) he (fun e => hUc (e ▸ h)) hr
      · exact Or.inr (Or.inr (Or.inl ((hER ⟨h, hr⟩).resolve_left (fun e => hxR (e ▸ hr)))))
    · rcases hMR ⟨hm, hr⟩ with h | h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inr (Or.inr (Or.inr (hCR hc hr)))

/-- An off-rail vertex of a tripod cannot escape past an end of its
sheltered interval on the same rail. The escape extends the shelter
past that end while preserving the leg. -/
theorem PanelTripod.same_rail_offrail_escape {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (T : PanelTripod R i L) (B : PanelShelteredInterval R i L)
    (hContacts : T.a ∈ B.closedInterval ∧ T.b ∈ B.closedInterval ∧ T.c ∈ B.closedInterval)
    {x y : V} (hx : x ∈ T.body) (hxR : x ∉ R.rails) (hy : y ∈ R.rail i) (hyB : y ∉ B.closedInterval)
    (E : G.Walk x y) (hE : E.IsPath) (hEsec : walkVertices E ⊆ R.vertices)
    (hEB : walkVertices E ∩ T.body ⊆ {x})
    (hEL : Disjoint (walkVertices E) (walkVertices L.walk))
    (hER : walkVertices E ∩ R.rails ⊆ {x,y}) : False := by
  have hab := (before_iff_railPosition R T.a_rail T.b_rail).mp T.ab
  have hbc := (before_iff_railPosition R T.b_rail T.c_rail).mp T.bc
  by_cases hbefore : railPosition R i y < B.first
  · let P := reverseRailPath R T.railBypass
    have hRev : walkVertices P.walk = walkVertices T.bypass := by
      ext z
      change z ∈ T.bypass.reverse.support ↔ z ∈ T.bypass.support
      simp only [Walk.support_reverse, List.mem_reverse]
    exact B.first_unsheltered (T.shelters_after_offrail_graft P hRev T.joint_ne_c T.joint_ne_a
      hx hxR hy (Or.inr ⟨hbefore, hContacts.1.2.1, hab, hbc⟩) E hE hEsec hEB hEL hER)
  · have hafter : B.last < railPosition R i y := by
      by_contra! h
      exact hyB ⟨hy, Nat.le_of_not_gt hbefore, h⟩
    exact B.last_unsheltered (T.shelters_after_offrail_graft T.railBypass rfl T.joint_ne_a T.joint_ne_c
      hx hxR hy (Or.inl ⟨hab, hbc, hContacts.2.2.2.2, hafter⟩) E hE hEsec hEB hEL hER)

private theorem PanelShelteredInterval.escape_finish_on_rail {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L) (hij : i ≠ j)
    {next : Fin k → Fin k → Prop} (hn : next i j ∨ next j i)
    (hThrough : ∀ l, j ≠ l → (next i l ∨ next l i) →
      (next j i ∧ next i l) ∨ (next l i ∧ next i j))
    (hOnly : ∀ C : (G.induce (R.vertices \ R.rails)).ConnectedComponent,
      R.OffRailAttaches C i → R.OffRailAttaches C j →
      ∀ a, R.OffRailAttaches C a → a = i ∨ a = j)
    (hmin : ∀ L' : PanelLeg R j, Nonempty (PanelTripod R i L') → L.walk.length ≤ L'.walk.length)
    (noTwist : ¬ R.HasTwist next) (noJump : ¬ R.HasJump next) (noTunnel : ¬ R.HasTunnel next)
    {x y : V} (hx : x ∈ B.source) (hy : y ∈ B.target) (E : G.Walk x y)
    (hE : E.IsPath) (hSec : walkVertices E ⊆ R.vertices \ B.deleted)
    (hAvoid : ∀ z ∈ E.support, z ≠ x → z ≠ y → z ∉ B.source ∪ B.target) :
    y ∈ R.rail i ∧ y ∉ walkVertices L.walk := by
  obtain ⟨T, _, hXT, hEB, hEL, hER⟩ := B.clean_escape hij hx hy E hSec hAvoid
  have hSec' := hSec.trans sdiff_subset
  have hyL : y ∉ walkVertices L.walk := by
    intro h
    have hyS : y ≠ L.start := fun he => (hSec E.end_mem_support).2 (Or.inr (Or.inr he))
    have hxS : x ≠ L.start := fun he => (hSec E.start_mem_support).2 (Or.inr (Or.inr he))
    have he : Nonempty (PanelTripod R i (L.suffix h)) := by
      rcases hXT with ⟨hxI, hs⟩ | ⟨hxR, hxT⟩
      · exact T.graft_at_sheltered_vertex hij hxI.1 hs h E hE hSec' hEB hEL hER
      · exact T.graft_at_offrail_vertex hxT hxR hxS h E hE hSec' hEB hEL hER
    exact (not_lt_of_ge (hmin _ he)) (L.suffix_shorter h hyS)
  have hyr := (hy.resolve_right (fun h => hyL h.1)).1
  obtain ⟨l, hl⟩ := mem_iUnion.mp hyr
  refine ⟨?_, hyL⟩
  by_cases hil : i = l
  · exact hil.symm ▸ hl
  rcases hXT with ⟨hxI, hs⟩ | ⟨hxR, hxT⟩
  · have h := T.obstruction_of_sheltered_exit hij hil hn (hThrough l) hxI.1 hs hl hyL E hE hSec'
      hEB hEL hER
    exact h.elim (fun h => (noTwist h).elim) (fun h => h.elim
      (fun h => (noJump h).elim) (fun h => (noTunnel h).elim))
  · rcases T.offrail_exit_on_pair hij hOnly hxT hxR hl E hSec' hER with h | rfl
    · exact (hil h.symm).elim
    · exact (noTwist (T.twist_of_offrail_exit hij hn hxR hxT hl hyL E hE hSec' hEB hEL hER)).elim

private theorem PanelShelteredInterval.attachment_after_escape {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    {x y : V} (hx : x ∈ B.interior) (hy : y ∈ R.rail i) (hyB : y ∉ B.closedInterval)
    (E : G.Walk x y) (hSec : walkVertices E ⊆ R.vertices \ B.deleted)
    (hER : walkVertices E ∩ R.rails ⊆ {x,y})
    (hAvoid : ∀ z ∈ E.support, z ≠ x → z ≠ y → z ∉ B.source ∪ B.target) :
    ∃ u ∈ E.support, ∃ v ∈ B.source ∪ B.target ∪ {L.start}, ∃ A : G.Walk u v,
      u ≠ x ∧ u ≠ y ∧ v ∉ E.support ∧ A.IsPath ∧ walkVertices A ⊆ R.vertices ∧
      (∀ z ∈ A.support, z ≠ v → z ∉ B.source ∪ B.target ∪ {L.start}) ∧
      (∀ z ∈ A.support, z ≠ u → z ∉ E.support) ∧
      (∀ z ∈ A.support, z ≠ v → z ∉ R.rails) ∧ v ∉ R.rail i := by
  classical
  have hne : x ≠ y := fun h => hyB (h ▸ ⟨hx.1, hx.2.1.le, hx.2.2.le⟩)
  have ha : ¬ G.Adj x y := by
    have hfirst : B.first ≤ (R.walk i).length := by
      exact B.first_lt_seed.le.trans (B.seed_lt_last.le.trans B.last_le_length)
    have hlo : ((R.walk i).getVert B.first) ∈ R.rail i := (R.walk i).getVert_mem_support _
    have hhi : ((R.walk i).getVert B.last) ∈ R.rail i := (R.walk i).getVert_mem_support _
    rcases (show railPosition R i y < B.first ∨ B.last < railPosition R i y by
      by_contra! h
      exact hyB ⟨hy, h.1, h.2⟩) with h | h
    · intro e
      exact no_rail_edge_across R stable hy hlo hx.1
        ((before_iff_railPosition R hy hlo).mpr (by rwa [railPosition_getVert R i hfirst]))
        ((before_iff_railPosition R hlo hx.1).mpr (by rw [railPosition_getVert R i hfirst]; exact hx.2.1))
        e.symm
    · exact no_rail_edge_across R stable hx.1 hhi hy
        ((before_iff_railPosition R hx.1 hhi).mpr (by rw [railPosition_getVert R i B.last_le_length]; exact hx.2.2))
        ((before_iff_railPosition R hhi hy).mpr (by rwa [railPosition_getVert R i B.last_le_length]))
  have hex : ∃ z ∈ E.support, z ≠ x ∧ z ≠ y := by
    by_contra! h
    exact ha (adj_of_support_pair E hne (fun z hz => or_iff_not_imp_left.mpr (h z hz)))
  obtain ⟨z, hz, hzx, hzy⟩ := hex
  have hzr : z ∈ R.vertices \ R.rails :=
    ⟨(hSec hz).1, fun h => (hER ⟨hz,h⟩).elim hzx hzy⟩
  let w : ↥(R.vertices \ R.rails) := ⟨z,hzr⟩
  let C := (G.induce (R.vertices \ R.rails)).connectedComponentMk w
  have hw : w ∈ C.supp := (ConnectedComponent.mem_supp_iff C w).mpr rfl
  obtain ⟨l, hli, hatt⟩ : ∃ l, l ≠ i ∧ R.OffRailAttaches C l := by
    obtain ⟨a, b, h, ha, hb⟩ := offRail_has_two_attachments R hconn stable C
    by_cases e : a = i
    · exact ⟨b, fun b => h (e.trans b.symm), hb⟩
    · exact ⟨a, e, ha⟩
  obtain ⟨w', hw', P, hP, hPsec, hPoff⟩ := offRail_path_to_attachment R hzr C hw hatt
  have hwR : w' ∈ R.rails := R.rail_subset_rails l hw'
  have hPi : ∀ u ∈ P.support, u ∉ R.rail i := by
    intro u hu hui
    by_cases e : u = w'
    · exact hli (rail_unique R hw' (e ▸ hui))
    · exact hPoff u hu e (R.rail_subset_rails i hui)
  let S := B.source ∪ B.target ∪ {L.start}
  have hwS : w' ∈ S :=
    Or.inl (Or.inr (Or.inl ⟨hwR, fun h => hPi w' P.end_mem_support h.1⟩))
  obtain ⟨v, hv, Q, hQP, hQS, hpQ⟩ := GraphMinor.HP25.exists_first_hit S P hwS
  have hvE : v ∉ E.support := by
    intro h
    have hvx : v ≠ x := fun e => hPi v (hQP _ Q.end_mem_support) (e.symm ▸ hx.1)
    have hvy : v ≠ y := fun e => hPi v (hQP _ Q.end_mem_support) (e.symm ▸ hy)
    exact hv.elim (hAvoid v h hvx hvy)
      (fun hs => (hSec h).2 (Or.inr (Or.inr hs)))
  have hzQ : z ∈ Q.reverse.support := by rw [Walk.support_reverse, List.mem_reverse]; exact Q.start_mem_support
  obtain ⟨u, hu, W, hW, hWE, hWPath⟩ :=
    GraphMinor.HP25.exists_first_hit (walkVertices E) Q.reverse hz
  let A := W.reverse
  have hAQ {a : V} (h : a ∈ A.support) : a ∈ Q.support := by
    change a ∈ W.reverse.support at h
    rw [Walk.support_reverse, List.mem_reverse] at h
    have he := hW a h
    rwa [Walk.support_reverse, List.mem_reverse] at he
  have huP : u ∈ P.support := hQP _ (hAQ A.start_mem_support)
  have hAoff (a : V) (ha : a ∈ A.support) (hav : a ≠ v) : a ∉ R.rails := by
    apply hPoff a (hQP _ (hAQ ha))
    intro e
    exact hav (by
      have hwp : w' ∈ Q.support := e ▸ hAQ ha
      exact e.trans (by_contra fun h => hQS w' hwp h hwS))
  refine ⟨u, hu, v, hv, A, fun e => hPi _ huP (e.symm ▸ hx.1),
    fun e => hPi _ huP (e.symm ▸ hy), hvE, (hWPath (hpQ hP).reverse).reverse,
    fun _ h => hPsec (hQP _ (hAQ h)), fun _ h hne => hQS _ (hAQ h) hne, ?_,
    hAoff, hPi _ (hQP _ Q.end_mem_support)⟩
  intro a ha hau
  change a ∈ W.reverse.support at ha
  rw [Walk.support_reverse, List.mem_reverse] at ha
  exact hWE a ha hau

private theorem PanelTripod.outer_contact_walk {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (T : PanelTripod R i L) {b : V}
    (hb : b = T.a ∨ b = T.c) :
    ∃ M : G.Walk b L.start, M.IsPath ∧
      walkVertices M ⊆ walkVertices T.bypass ∪ walkVertices T.connector ∧
      walkVertices M ∩ R.rails ⊆ {b, L.start} := by
  classical
  have build (P : R.RailPath i i)
      (hP : walkVertices P.walk = walkVertices T.bypass)
      (ht : T.joint ∈ P.walk.support) (htc : T.joint ≠ P.finish) :
      ∃ M : G.Walk P.start L.start, M.IsPath ∧
        walkVertices M ⊆ walkVertices T.bypass ∪ walkVertices T.connector ∧
        walkVertices M ∩ R.rails ⊆ {P.start, L.start} := by
    let A := P.walk.takeUntil T.joint ht
    have hA : walkVertices A ⊆ walkVertices T.bypass :=
      hP ▸ P.walk.support_takeUntil_subset_support ht
    have hAc : P.finish ∉ A.support := fun h => htc
      (GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil P.path ht h
        (P.walk.dropUntil T.joint ht).end_mem_support).symm
    let M := A.append T.connector
    refine ⟨M, GraphMinor.HP25.isPath_append_of (P.path.takeUntil ht) T.connector_path
      (fun _ hu hv => T.connector_meets_bypass ⟨hv, hA hu⟩), ?_, ?_⟩
    · intro z hz
      exact ((Walk.mem_support_append_iff A T.connector).mp hz).imp (fun h => hA h) id
    · rintro z ⟨hz,hR⟩
      rcases (Walk.mem_support_append_iff A T.connector).mp hz with ha | hc
      · exact Or.inl (by
          by_contra he
          exact P.off_rails (P.walk.support_takeUntil_subset_support ht ha) he
            (fun he' => hAc (he' ▸ ha)) hR)
      · rcases T.off_rails ⟨Or.inr hc, hR⟩ with h | h | h | h
        · have he := T.connector_meets_bypass ⟨hc, h.symm ▸ T.bypass.start_mem_support⟩
          exact (T.joint_ne_a (he.symm.trans h)).elim
        · exact Or.inr (T.connector_meets_middle ⟨hc, h.symm ▸ T.middle.start_mem_support⟩)
        · have he := T.connector_meets_bypass ⟨hc, h.symm ▸ T.bypass.end_mem_support⟩
          exact (T.joint_ne_c (he.symm.trans h)).elim
        · exact Or.inr h
  rcases hb with rfl | rfl
  · exact build T.railBypass rfl T.joint_mem T.joint_ne_c
  · let P := reverseRailPath R T.railBypass
    have hp : walkVertices P.walk = walkVertices T.bypass := by
      ext a
      change a ∈ T.bypass.reverse.support ↔ a ∈ T.bypass.support
      simp only [Walk.support_reverse, List.mem_reverse]
    have ht : T.joint ∈ walkVertices T.bypass := T.joint_mem
    rw [← hp] at ht
    exact build P hp ht T.joint_ne_a

private theorem PanelTripod.same_rail_escape_hits_leg_start {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L)
    (T : PanelTripod R i L) (hij : i ≠ j)
    {x y u : V} (hx : x ∈ B.interior) (hxT : T.shelters (railPosition R i x))
    (hy : y ∈ R.rail i) (hyB : y ∉ B.closedInterval)
    (E : G.Walk x y) (hE : E.IsPath) (hSec : walkVertices E ⊆ R.vertices)
    (hEB : walkVertices E ∩ T.body ⊆ {x})
    (hEL : Disjoint (walkVertices E) (walkVertices L.walk))
    (hER : walkVertices E ∩ R.rails ⊆ {x,y})
    (hu : u ∈ E.support) (hux : u ≠ x) (huy : u ≠ y)
    (A : G.Walk u L.start) (hA : A.IsPath) (hAS : walkVertices A ⊆ R.vertices)
    (hAvoid : ∀ z ∈ A.support, z ≠ L.start → z ∉ B.source ∪ B.target ∪ {L.start})
    (hAE : ∀ z ∈ A.support, z ≠ u → z ∉ E.support)
    (hAoff : ∀ z ∈ A.support, z ≠ L.start → z ∉ R.rails) : False := by
  have hContacts := B.tripod_contacts T hx hxT
  obtain ⟨_, hxP, hxC⟩ := T.sheltered_contact hij hx.1 hxT
  have hAL : walkVertices A ∩ walkVertices L.walk ⊆ {L.start} := by
    rintro z ⟨hz,hL⟩
    by_contra h
    exact hAvoid z hz h (Or.inl (Or.inr (Or.inr ⟨hL,h⟩)))
  have hAT : walkVertices A ∩ T.body ⊆ {L.start} := by
    rintro z ⟨hz,hT⟩
    by_contra h
    apply hAvoid z hz h
    have hh : z ∈ B.tripods := mem_iUnion.mpr ⟨T, mem_iUnion.mpr ⟨⟨x,hx,hxT⟩,hT⟩⟩
    refine Or.inl (Or.inl ⟨Or.inr hh, ?_⟩)
    rintro (hL | (he | he | he))
    · exact h (hAL ⟨hz,hL⟩)
    · exact hAoff z hz h (he.symm ▸ R.rail_subset_rails i ((R.walk i).getVert_mem_support _))
    · exact hAoff z hz h (he.symm ▸ R.rail_subset_rails i ((R.walk i).getVert_mem_support _))
    · exact h he
  have make {b : V} {n : ℕ} (hb : b ∈ R.rail i)
      (horder :
        (railPosition R i x < railPosition R i b ∧ railPosition R i b < railPosition R i y ∧
          railPosition R i x < n ∧ n < railPosition R i y) ∨
        (railPosition R i y < railPosition R i b ∧ railPosition R i b < railPosition R i x ∧
          railPosition R i y < n ∧ n < railPosition R i x))
      (hOld : b = T.a ∨ b = T.c) : shelteredAt R i L n := by
    obtain ⟨M, hM, hMsec, hMoff⟩ := T.outer_contact_walk hOld
    have hMb : walkVertices M ⊆ T.body := fun _ h =>
      (hMsec h).elim (fun h => Or.inl (Or.inl h)) Or.inr
    refine sheltered_of_oriented_tripod E M A hx.1 hb hy horder hu hux huy hE hM hA
      (Set.disjoint_left.mpr ?_) ?_ (fun _ h => hAT ⟨h.1,hMb h.2⟩) ?_ ?_ ?_
    · intro z hz hm
      have he := hEB ⟨hz, hMb hm⟩
      exact (hMsec hm).elim (fun hs => hxP (he ▸ hs)) (fun hs => hxC (he ▸ hs))
    · rintro z ⟨hz,hp⟩
      by_contra h
      exact hAE z hz h hp
    · rintro z ⟨(hp | hm) | ha, hl⟩
      · exact (Set.disjoint_left.mp hEL hp hl).elim
      · exact T.meets_leg ⟨hMb hm,hl⟩
      · exact hAL ⟨ha,hl⟩
    · rintro z ((hp | hm) | ha)
      · exact hSec hp
      · exact T.in_section (hMb hm)
      · exact hAS ha
    · rintro z ⟨(hp | hm) | ha, hr⟩
      · exact (hER ⟨hp,hr⟩).elim Or.inl (fun h => Or.inr (Or.inr (Or.inl h)))
      · exact (hMoff ⟨hm,hr⟩).elim (fun h => Or.inr (Or.inl h)) (fun h => Or.inr (Or.inr (Or.inr h)))
      · exact Or.inr (Or.inr (Or.inr (by by_contra h; exact hAoff z ha h hr)))
  rcases (show railPosition R i y < B.first ∨ B.last < railPosition R i y by
    by_contra! h
    exact hyB ⟨hy,h.1,h.2⟩) with h | h
  · exact B.first_unsheltered (make T.a_rail
      (Or.inr ⟨h.trans_le hContacts.1.2.1, hxT.1, h, hx.2.1⟩) (Or.inl rfl))
  · exact B.last_unsheltered (make T.c_rail
      (Or.inl ⟨hxT.2, hContacts.2.2.2.2.trans_lt h, hx.2.2, h⟩) (Or.inr rfl))

private theorem PanelShelteredInterval.no_same_rail_escape_from_rail {R : SectionRailBoundary G k}
    {i j : Fin k} {L : PanelLeg R j} (B : PanelShelteredInterval R i L) (hij : i ≠ j)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (hEnd : ∀ {x y : V}, x ∈ B.source → y ∈ B.target → ∀ E : G.Walk x y, E.IsPath →
      walkVertices E ⊆ R.vertices \ B.deleted →
      (∀ z ∈ E.support, z ≠ x → z ≠ y → z ∉ B.source ∪ B.target) →
      y ∈ R.rail i ∧ y ∉ walkVertices L.walk)
    {x y : V} (hx : x ∈ B.source) (hy : y ∈ B.target) (hxR : x ∈ R.rails)
    (E : G.Walk x y) (hE : E.IsPath) (hSec : walkVertices E ⊆ R.vertices \ B.deleted)
    (hAvoid : ∀ z ∈ E.support, z ≠ x → z ≠ y → z ∉ B.source ∪ B.target) : False := by
  classical
  obtain ⟨hyR, hyL⟩ := hEnd hx hy E hE hSec hAvoid
  have hyB : y ∉ B.closedInterval := (hy.resolve_right (fun h => hyL h.1)).2
  obtain ⟨T, _, hXT, hEB, hEL, hER⟩ := B.clean_escape hij hx hy E hSec hAvoid
  obtain ⟨hxI, hxT⟩ := hXT.resolve_right (fun h => h.1 hxR)
  have hEdL : Disjoint (walkVertices E) (walkVertices L.walk) := by
    apply Set.disjoint_left.mpr
    intro z he hl
    exact hyL (hEL ⟨he,hl⟩ ▸ hl)
  obtain ⟨u, hu, v, hv, A, hux, huy, hvE, hA, hAS, hAA, hAE, hAoff, hvR⟩ :=
    B.attachment_after_escape stable hconn hxI hyR hyB E hSec hER hAvoid
  by_cases hs : v = L.start
  · subst v
    exact T.same_rail_escape_hits_leg_start B hij hxI hxT hyR hyB E hE
      (hSec.trans sdiff_subset) hEB hEdL hER hu hux huy A hA hAS hAA hAE hAoff
  have hAS' : walkVertices A ⊆ R.vertices \ B.deleted := by
    intro z hz
    have hzR : z ∉ R.rail i := by
      by_cases h : z = v
      · exact h.symm ▸ hvR
      · exact fun hi => hAoff z hz h (R.rail_subset_rails i hi)
    refine ⟨hAS hz, ?_⟩
    rintro (h | h | h)
    · exact hzR (h.symm ▸ (R.walk i).getVert_mem_support _)
    · exact hzR (h.symm ▸ (R.walk i).getVert_mem_support _)
    · have hzv : z ≠ v := fun he => hs (he.symm.trans h)
      exact hAA z hz hzv (Or.inr h)
  have huE {z : V} (h : z ∈ A.support) (h' : z ∈ E.support) : z = u := by
    by_contra hn
    exact hAE z h hn h'
  rcases hv.resolve_right (fun h => hs h) with hvX | hvY
  · let D := E.dropUntil u hu
    have hD : walkVertices D ⊆ walkVertices E := E.support_dropUntil_subset_support hu
    have hDx : x ∉ D.support := fun h => hux
      (GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil hE hu (E.takeUntil u hu).start_mem_support h).symm
    let P := A.reverse.append D
    have hP := GraphMinor.HP25.isPath_append_of hA.reverse (hE.dropUntil hu)
      (fun z h₁ h₂ => huE (by simpa only [Walk.support_reverse, List.mem_reverse] using h₁) (hD h₂))
    have hPsec : walkVertices P ⊆ R.vertices \ B.deleted := by
      intro z hz
      rcases (Walk.mem_support_append_iff A.reverse D).mp hz with h | h
      · apply hAS'
        change z ∈ A.support
        simpa only [Walk.support_reverse, List.mem_reverse] using h
      · exact hSec (hD h)
    have hPavoid : ∀ z ∈ P.support, z ≠ v → z ≠ y → z ∉ B.source ∪ B.target := by
      intro z hz hzv hzy hs
      rcases (Walk.mem_support_append_iff A.reverse D).mp hz with h | h
      · exact hAA z (by simpa only [Walk.support_reverse, List.mem_reverse] using h) hzv (Or.inl hs)
      · exact hAvoid z (hD h) (fun he => hDx (he ▸ h)) hzy hs
    have hvOff : v ∉ R.rails := fun he => hvR (B.source_rail hvX he).1
    obtain ⟨T', hContacts, hvT, hPB, hPL, hPR⟩ := B.clean_escape hij hvX hy P hPsec hPavoid
    have hBody := (hvT.resolve_left (fun h => hvOff (R.rail_subset_rails i h.1.1))).2
    have hPL' : Disjoint (walkVertices P) (walkVertices L.walk) := by
      apply Set.disjoint_left.mpr
      intro z hz hl
      exact hyL (hPL ⟨hz,hl⟩ ▸ hl)
    exact T'.same_rail_offrail_escape B hContacts hBody hvOff hyR hyB P hP
      (hPsec.trans sdiff_subset) hPB hPL' hPR
  · let D := E.takeUntil u hu
    have hD : walkVertices D ⊆ walkVertices E := E.support_takeUntil_subset_support hu
    have hDy : y ∉ D.support := fun h => huy
      (GraphMinor.HP25.eq_of_mem_takeUntil_dropUntil hE hu h (E.dropUntil u hu).end_mem_support).symm
    let P := D.append A
    have hP := GraphMinor.HP25.isPath_append_of (hE.takeUntil hu) hA
      (fun _ h₁ h₂ => huE h₂ (hD h₁))
    have hPsec : walkVertices P ⊆ R.vertices \ B.deleted := by
      intro z hz
      exact ((Walk.mem_support_append_iff D A).mp hz).elim (fun h => hSec (hD h)) (fun h => hAS' h)
    have hPavoid : ∀ z ∈ P.support, z ≠ x → z ≠ v → z ∉ B.source ∪ B.target := by
      intro z hz hzx hzv hs
      rcases (Walk.mem_support_append_iff D A).mp hz with h | h
      · exact hAvoid z (hD h) hzx (fun he => hDy (he ▸ h)) hs
      · exact hAA z h hzv (Or.inl hs)
    exact hvR (hEnd hx hvY P hP hPsec hPavoid).1

private theorem no_panelTripod_of_no_obstructions {R : SectionRailBoundary G k} {i j : Fin k}
    {next : Fin k → Fin k → Prop}
    (hij : i ≠ j) (hn : next i j ∨ next j i)
    (hThrough : ∀ l, j ≠ l → (next i l ∨ next l i) →
      (next j i ∧ next i l) ∨ (next l i ∧ next i j))
    (hOnly : ∀ C : (G.induce (R.vertices \ R.rails)).ConnectedComponent,
      R.OffRailAttaches C i → R.OffRailAttaches C j →
      ∀ a, R.OffRailAttaches C a → a = i ∨ a = j)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (noTwist : ¬ R.HasTwist next) (noJump : ¬ R.HasJump next) (noTunnel : ¬ R.HasTunnel next) :
    ¬ ∃ L : PanelLeg R j, Nonempty (PanelTripod R i L) := by
  intro h
  obtain ⟨L, ⟨T⟩, hmin⟩ := shortest_tripod_leg h
  obtain ⟨B⟩ := panelShelteredInterval_exists T
  obtain ⟨x, hx, y, hy, _, E, hE, hSec, hAvoid⟩ := B.escape hij hconn
  have hEnd {u v : V} (hu : u ∈ B.source) (hv : v ∈ B.target) (P : G.Walk u v)
      (hP : P.IsPath) (hPS : walkVertices P ⊆ R.vertices \ B.deleted)
      (hA : ∀ z ∈ P.support, z ≠ u → z ≠ v → z ∉ B.source ∪ B.target) :=
    B.escape_finish_on_rail hij hn hThrough hOnly hmin noTwist noJump noTunnel hu hv P hP hPS hA
  obtain ⟨hyR, hyL⟩ := hEnd hx hy E hE hSec hAvoid
  have hyB := (hy.resolve_right (fun h => hyL h.1)).2
  obtain ⟨T', hContacts, hXT, hEB, hEL, hER⟩ := B.clean_escape hij hx hy E hSec hAvoid
  rcases hXT with ⟨hxI, _⟩ | ⟨hxR, hxT⟩
  · exact B.no_same_rail_escape_from_rail hij stable hconn (fun {_ _} => hEnd)
      hx hy (R.rail_subset_rails i hxI.1) E hE hSec hAvoid
  · have hEL' : Disjoint (walkVertices E) (walkVertices L.walk) := by
      apply Set.disjoint_left.mpr
      intro z he hl
      exact hyL (hEL ⟨he,hl⟩ ▸ hl)
    exact T'.same_rail_offrail_escape B hContacts hxT hxR hyR hyB E hE
      (hSec.trans sdiff_subset) hEB hEL' hER

/-- Excluding the jump, twist and tunnel alternatives eliminates every
cross in a panel. The adjacent-pair relation is a path or cycle. -/
theorem railPanel_no_cross_of_no_obstructions (R : SectionRailBoundary G k)
    {next : Fin k → Fin k → Prop} {i j : Fin k} (hij : i ≠ j) (hn : next i j)
    (hThrough : ∀ a b l, a ≠ b → b ≠ l → (next a b ∨ next b a) →
      (next a l ∨ next l a) → (next b a ∧ next a l) ∨ (next l a ∧ next a b))
    (hOnly : ∀ C : (G.induce (R.vertices \ R.rails)).ConnectedComponent,
      ∀ a b, a ≠ b → R.OffRailAttaches C a → R.OffRailAttaches C b →
      ∀ l, R.OffRailAttaches C l → l = a ∨ l = b)
    (stable : R.inducedLinkage.StableBridges) (hconn : R.PortalFourConnected)
    (noTwist : ¬ R.HasTwist next) (noJump : ¬ R.HasJump next) (noTunnel : ¬ R.HasTunnel next) :
    ¬ (railPanelSociety R hij).HasCross := by
  intro h
  rcases tripod_or_twist_of_panel_cross R hij hn stable h with h | h | h
  · exact noTwist h
  · exact no_panelTripod_of_no_obstructions hij (Or.inl hn) (fun l hl => hThrough i j l hij hl (Or.inl hn))
      (fun C => hOnly C i j hij) stable hconn noTwist noJump noTunnel h
  · exact no_panelTripod_of_no_obstructions hij.symm (Or.inr hn)
      (fun l hl => hThrough j i l hij.symm hl (Or.inr hn))
      (fun C => hOnly C j i hij.symm) stable hconn noTwist noJump noTunnel h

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
