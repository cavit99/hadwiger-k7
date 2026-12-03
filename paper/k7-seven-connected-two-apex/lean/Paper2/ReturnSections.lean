module

public import Paper2.ReturnGlobal
public import Paper2.RailStationary

/-! The sections and recurrent bridge graph used by the Return Lemma. -/

@[expose] public section

namespace Paper2

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- Two distinct bags containing the same vertex overlap at an intervening
portal. -/
theorem LinearDecomp.overlap_portal {m : ℕ} (D : LinearDecomp G m)
    {i j : Fin (m + 1)} {x : V} (hij : i ≠ j) (hi : x ∈ D.bag i) (hj : x ∈ D.bag j) :
    x ∈ ⋃ k, D.portal k := by
  have forward {i j : Fin (m + 1)} (hij : i < j) (hi : x ∈ D.bag i) (hj : x ∈ D.bag j) :
      x ∈ ⋃ k, D.portal k := by
    let k : Fin m := ⟨i.val, by have := j.isLt; change i.val < j.val at hij; omega⟩
    have hk : k.castSucc = i := rfl
    have hj' : k.succ ≤ j := hij
    exact Set.mem_iUnion.mpr ⟨k, hk ▸ hi, D.interval (by change i.val ≤ i.val + 1; omega) hj' ⟨hi, hj⟩⟩
  rcases lt_or_gt_of_ne hij with h | h
  · exact forward h hi hj
  · exact forward h hj hi

/-- Cutting at all visited coarse portals places each elementary piece
in an end graph or one of the two original collar shores. -/
theorem ReturnSplit.Interval.in_linear_bag {m : ℕ} (D : LinearDecomp G m)
    {u v : V} {p : G.Walk u v} {S : Set V} (I : ReturnSplit.Interval p S)
    (hp : p.IsPath) (hMark : (⋃ k, D.portal k) ⊆ S) :
    ∃ i, walkVertices I.walk ⊆ D.bag i := by
  apply I.in_region hp D.bag (fun {_ _ _} h hi hj => hMark (D.overlap_portal h hi hj))
  exact fun {_ _} _ _ h => D.edge_bag h

namespace RailDecomp

variable {q n : ℕ} (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a < b)

/-- The bridge-adjacency graph of a slab. The vertices are all rails,
including the stationary ones. -/
def bridgeGraph : SimpleGraph (Fin q) where
  Adj := D.BridgeAdjacent hab.le
  symm := ⟨fun r s ⟨hne, x, y, p, hp, hx, hy, he, hf⟩ => by
    refine ⟨hne.symm, y, x, p.reverse, hp.reverse, hy, hx, ?_, ?_⟩
    · intro z hz
      exact he z (by simpa [Walk.support_reverse] using hz)
    · intro z hz hzy hzx
      exact hf z (by simpa [Walk.support_reverse] using hz) hzx hzy⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The labels of the rail vertices traversed by a path give a walk in the
bridge-adjacency graph. Each consecutive distinct pair of labels is
witnessed by its actual complementary-bridge path. -/
theorem bridgeGraph_reachable_of_walk {u v : V} {r s : Fin q} {P : Set (Fin q)}
    {p : G.Walk u v} (hp : p.IsPath)
    (hU : walkVertices p ⊆ D.cuts.slab a b)
    (hu : u ∈ (D.route hab.le r).support) (hv : v ∈ (D.route hab.le s).support)
    (hP : ∀ ⦃x t⦄, x ∈ p.support → x ∈ (D.route hab.le t).support → t ∈ P) :
    (returnGraph (D.bridgeGraph hab) P).Reachable r s := by
  classical
  let railSet := ⋃ t, walkVertices (D.route hab.le t)
  have hall : ∀ x ∈ railSet, ∃ t, x ∈ (D.route hab.le t).support :=
    fun _ hx => Set.mem_iUnion.mp hx
  let label (x : V) : Fin q := if hx : x ∈ railSet then (hall x hx).choose else r
  have label_agree {x : V} {t : Fin q} (h : x ∈ (D.route hab.le t).support) :
      label x = t := by
    have hx : x ∈ railSet := Set.mem_iUnion.mpr ⟨t, h⟩
    dsimp [label]
    rw [dite_eq_left hx]
    by_contra hne
    exact Set.disjoint_left.mp (D.route_disjoint hab.le hab.le hne) (hall x hx).choose_spec h
  let H := returnGraph (D.bridgeGraph hab) P
  have hr : H.Reachable (label u) (label v) := by
    apply ReturnSplit.connect_of_intervals (G := G) (p := p) railSet (R := fun x y =>
      H.Reachable (label x) (label y)) Reachable.rfl (fun {_ _ _} => Reachable.trans)
    intro I
    let x := p.getVert I.first
    let y := p.getVert I.last
    have marked_mem {k : ℕ} (hk : ReturnSplit.Marked p railSet k) : p.getVert k ∈ railSet := by
      rcases hk.2 with h | h | h
      · exact h.symm ▸ (p.getVert_zero.symm ▸ Set.mem_iUnion.mpr ⟨r, hu⟩)
      · exact h.symm ▸ (p.getVert_length.symm ▸ Set.mem_iUnion.mpr ⟨s, hv⟩)
      · exact h
    obtain ⟨i, hi⟩ := hall x (marked_mem I.marked_first)
    obtain ⟨j, hj⟩ := hall y (marked_mem I.marked_last)
    change H.Reachable (label x) (label y)
    rw [label_agree hi, label_agree hj]
    by_cases h : i = j
    · exact h ▸ Reachable.rfl
    have he : (D.bridgeGraph hab).Adj i j := by
      refine ⟨h, x, y, I.walk, I.walk_isPath hp, hi, hj, ?_, ?_⟩
      · intro z hz
        obtain ⟨k, rfl, _, _⟩ := I.vertex_position hz
        exact hU (p.getVert_mem_support k)
      · intro z hz hzx hzy k hzk
        exact I.interior_unmarked hz hzx hzy (Set.mem_iUnion.mpr ⟨k, hzk⟩)
    exact (show H.Adj i j from ⟨he,
      hP (p.getVert_mem_support _) hi, hP (p.getVert_mem_support _) hj⟩).reachable
  simpa only [label_agree hu, label_agree hv] using hr

end RailDecomp


variable {ι : Type}

/-- A moving rail belongs to one moving component. A stationary rail can
attach to several, via recurrent bridges. -/
def RailAttached (J : SimpleGraph ι) (moving : Set ι) (r : ι)
    (c : (J.induce moving).ConnectedComponent) : Prop :=
  (∃ hr : r ∈ moving, (J.induce moving).connectedComponentMk ⟨r, hr⟩ = c) ∨
    (r ∉ moving ∧ ∃ t : moving, (J.induce moving).connectedComponentMk t = c ∧ J.Adj r t.val)

private theorem railAttached_of_adj {J : SimpleGraph ι} {moving : Set ι} {r : ι}
    {t : moving} (h : J.Adj r t.val) :
    RailAttached J moving r ((J.induce moving).connectedComponentMk t) := by
  by_cases hr : r ∈ moving
  · exact Or.inl ⟨hr, ConnectedComponent.sound
      (show (J.induce moving).Adj ⟨r, hr⟩ t from h).reachable⟩
  · exact Or.inr ⟨hr, t, rfl, h⟩

/-- If the interior rail labels are all moving, the endpoint labels
belong or attach to one moving component, or both are stationary with
a recurrent bridge directly between them. -/
theorem railAttached_or_stationary_bridge {J : SimpleGraph ι} {moving : Set ι} {r s : ι}
    (hne : r ≠ s ∨ r ∈ moving)
    (h : (returnGraph J (moving ∪ {r, s})).Reachable r s) :
    (∃ c, RailAttached J moving r c ∧ RailAttached J moving s c) ∨
      (r ∉ moving ∧ s ∉ moving ∧ J.Adj r s) := by
  classical
  by_cases e : r = s
  · subst s
    have hr := hne.resolve_left (fun h => h rfl)
    exact Or.inl ⟨_, Or.inl ⟨hr, rfl⟩, Or.inl ⟨hr, rfl⟩⟩
  obtain ⟨p⟩ := h
  let w := p.toPath.val
  have hw := p.toPath.property
  have hpos : 0 < w.length := by
    by_contra! hn
    exact e (Walk.eq_of_length_eq_zero (Nat.le_zero.mp hn))
  let H := returnGraph J (moving ∪ {r, s})
  by_cases hl : 1 < w.length
  · have moving_interior (k : ℕ) (hk₀ : 0 < k) (hk₁ : k < w.length) :
        w.getVert k ∈ moving := by
      have hm := (w.adj_getVert_succ hk₁).2.1
      rcases hm with hm | hm
      · exact hm
      obtain he | he := (Set.mem_insert_iff.mp hm).imp_right Set.mem_singleton_iff.mp
      · exact (hk₀.ne' ((hw.getVert_eq_start_iff hk₁.le).mp he)).elim
      · exact (hk₁.ne ((hw.getVert_eq_end_iff hk₁.le).mp he)).elim
    let x : moving := ⟨w.getVert 1, moving_interior 1 (by omega) hl⟩
    let y : moving := ⟨w.getVert (w.length - 1), moving_interior (w.length - 1) (by omega) (by omega)⟩
    let mid : H.Walk x.val y.val :=
      ((w.drop 1).take (w.length - 2)).copy rfl (by
        change (w.drop 1).getVert (w.length - 2) = w.getVert (w.length - 1)
        rw [Walk.drop_getVert]
        congr 1
        omega)
    have mid_moving : walkVertices mid ⊆ moving := by
      intro z hz
      change z ∈ (((w.drop 1).take (w.length - 2)).copy _ _).support at hz
      rw [Walk.support_copy] at hz
      obtain ⟨i, hi, _⟩ := Walk.mem_support_iff_exists_getVert.mp hz
      rw [Walk.take_getVert, Walk.drop_getVert] at hi
      rw [← hi]
      have hle := Nat.min_le_left (w.length - 2) i
      exact moving_interior _ (by omega) (by omega)
    let midJ := mid.mapLe (returnGraph_le J _)
    have midJ_moving : ∀ z ∈ midJ.support, z ∈ moving := by
      intro z hz
      rw [Walk.support_mapLe_eq_support] at hz
      exact mid_moving hz
    have hxy : (J.induce moving).Reachable x y :=
      (midJ.induce moving midJ_moving).reachable
    have hrx : J.Adj r x.val := by
      have h := (w.adj_getVert_succ (i := 0) hpos).1
      simpa only [Walk.getVert_zero] using h
    have hys : J.Adj y.val s := by
      have h := (w.adj_getVert_succ (i := w.length - 1) (by omega)).1
      rw [Nat.sub_add_cancel (by omega), Walk.getVert_length] at h
      exact h
    have hc := ConnectedComponent.sound hxy
    exact Or.inl ⟨_, railAttached_of_adj hrx, hc.symm ▸ railAttached_of_adj hys.symm⟩
  · have hlen : w.length = 1 := by omega
    have hrs : J.Adj r s := by
      have h := (w.adj_getVert_succ (i := 0) hpos).1
      rwa [Walk.getVert_zero, Nat.zero_add, ← hlen, Walk.getVert_length] at h
    by_cases hr : r ∈ moving
    · exact Or.inl ⟨_, Or.inl ⟨hr, rfl⟩, railAttached_of_adj hrs.symm⟩
    by_cases hs : s ∈ moving
    · exact Or.inl ⟨_, railAttached_of_adj hrs, Or.inl ⟨hs, rfl⟩⟩
    exact Or.inr ⟨hr, hs, hrs⟩


namespace RailDecomp

variable {q n : ℕ} (D : RailDecomp G q (n + 1)) {a b : Fin (n + 1)} (hab : a < b)

/-- On a homogeneous decomposition, the graph of bridge adjacencies
is independent of which nonempty consecutive slab is used. -/
theorem Homogeneous.bridgeAdjacent_slab {D : RailDecomp G q (n + 1)} (h : D.Homogeneous)
    {a b c d : Fin (n + 1)} (hab : a < b) (hcd : c < d) (r s : Fin q) :
    D.BridgeAdjacent hab.le r s ↔ D.BridgeAdjacent hcd.le r s := by
  rw [D.bridgeAdjacent_iff_exists_fine hab, D.bridgeAdjacent_iff_exists_fine hcd]
  have forward {a b : Fin (n + 1)} (hab : a < b) {j : Fin n}
      (hj : D.BridgeAdjacent (show j.castSucc ≤ j.succ from Nat.le_succ _) r s) :
      ∃ i : Fin n, a ≤ i.castSucc ∧ i.succ ≤ b ∧
        D.BridgeAdjacent (show i.castSucc ≤ i.succ from Nat.le_succ _) r s := by
    let i : Fin n := ⟨a.val, Nat.lt_of_lt_of_le hab (Nat.le_of_lt_succ b.isLt)⟩
    exact ⟨i, le_rfl, hab, (h.bridgeAdjacent j i r s).mp hj⟩
  exact ⟨fun ⟨_, _, _, hj⟩ => forward hcd hj, fun ⟨_, _, _, hj⟩ => forward hab hj⟩

/-- Rail labels that advance throughout the homogeneous decomposition. -/
def movingRails : Set (Fin q) := {r | ¬ D.Stationary r}

private theorem stationary_mem_route {c d : Fin (n + 1)} (hcd : c ≤ d)
    {r : Fin q} (hr : D.Stationary r) :
    D.contact 0 r ∈ walkVertices (D.route hcd r) := by
  rw [← hr c]
  exact (D.route hcd r).start_mem_support

/-- Classification of an elementary piece from its actual bridge
walk in the half-slab. A purely stationary piece witnesses a direct
stationary-pair record, even when it traverses a nontrivial bridge. -/
theorem classify_return_piece (h : D.Homogeneous) {c d : Fin (n + 1)} (hcd : c < d)
    {u v : V} {p : G.Walk u v} {S : Set V} (I : ReturnSplit.Interval p S)
    (hp : p.IsPath) (hStat : D.stationaryVertices ⊆ S)
    (hU : walkVertices I.walk ⊆ D.cuts.slab c d) {r s : Fin q}
    (hr : p.getVert I.first ∈ (D.route hcd.le r).support)
    (hs : p.getVert I.last ∈ (D.route hcd.le s).support) :
    let J := D.bridgeGraph hab
    let Moving := D.movingRails
    (∃ K, RailAttached J Moving r K ∧ RailAttached J Moving s K) ∨
      (r ∉ Moving ∧ s ∉ Moving ∧ J.Adj r s) := by
  have hStationary (t : Fin q) (ht : t ∉ D.movingRails) :
      walkVertices (D.route hcd.le t) = {D.contact 0 t} :=
    D.stationary_route_support hcd.le (by simpa [movingRails] using ht)
  have hEnds : p.getVert I.first ≠ p.getVert I.last :=
    fun he => I.nonempty.ne (hp.getVert_injOn I.marked_first.1 I.marked_last.1 he)
  have hne : r ≠ s ∨ r ∈ D.movingRails := by
    by_cases e : r = s
    · subst s
      right
      by_contra hn
      have hu : p.getVert I.first ∈ walkVertices (D.route hcd.le r) := hr
      have hv : p.getVert I.last ∈ walkVertices (D.route hcd.le r) := hs
      rw [hStationary r hn] at hu hv
      exact hEnds ((Set.mem_singleton_iff.mp hu).trans (Set.mem_singleton_iff.mp hv).symm)
    · exact Or.inl e
  have hJ : D.bridgeGraph hcd = D.bridgeGraph hab := by
    ext r s
    exact h.bridgeAdjacent_slab hcd hab r s
  apply railAttached_or_stationary_bridge hne
  rw [← hJ]
  apply D.bridgeGraph_reachable_of_walk hcd (I.walk_isPath hp) hU hr hs
  intro x t hx hxt
  by_cases ht : t ∈ D.movingRails
  · exact Or.inl ht
  have hxs : x ∈ walkVertices (D.route hcd.le t) := hxt
  rw [hStationary t ht] at hxs
  have he : x = D.contact 0 t := Set.mem_singleton_iff.mp hxs
  have hxS : x ∈ S := hStat ⟨t, by simpa [movingRails] using ht, he.symm⟩
  by_cases hxl : x = p.getVert I.first
  · exact Or.inr (Or.inl (by
      by_contra hne
      exact Set.disjoint_left.mp (D.route_disjoint hcd.le hcd.le hne) hxt (hxl.symm ▸ hr)))
  by_cases hxr : x = p.getVert I.last
  · exact Or.inr (Or.inr (by
      by_contra hne
      exact Set.disjoint_left.mp (D.route_disjoint hcd.le hcd.le hne) hxt (hxr.symm ▸ hs)))
  exact (I.interior_unmarked hx hxl hxr hxS).elim

/-- A witness for bridge adjacency stays off the stationary vertices
except at its own two attachment vertices. -/
theorem bridge_walk_avoids_stationary
    {c d : Fin (n + 1)} (hcd : c < d) {r s : Fin q}
    (hAdj : D.BridgeAdjacent hcd.le r s) :
    ∃ (x y : V) (p : G.Walk x y), x ∈ (D.route hcd.le r).support ∧
      y ∈ (D.route hcd.le s).support ∧
      walkVertices p ⊆ D.cuts.slab c d ∧
      walkVertices p ⊆ (D.cuts.slab c d \ D.stationaryVertices) ∪ {x, y} := by
  obtain ⟨_, x, y, p, _, hx, hy, hSlab, hOff⟩ := hAdj
  refine ⟨x, y, p, hx, hy, fun z hz => hSlab z hz, ?_⟩
  intro z hz
  by_cases hzx : z = x
  · exact Or.inr (Or.inl hzx)
  by_cases hzy : z = y
  · exact Or.inr (Or.inr hzy)
  refine Or.inl ⟨hSlab z hz, ?_⟩
  rintro ⟨t, ht, rfl⟩
  exact hOff _ hz hzx hzy t (D.stationary_mem_route hcd.le ht)

/-- The recurrent bridges give a section core for a whole moving
component. Paths witnessing adjacency are chosen inside the actual
section, with support disjoint from the stationary vertices. -/
theorem exists_return_core (h : D.Homogeneous) {c d : Fin (n + 1)} (hcd : c < d)
    (K : ((D.bridgeGraph hab).induce (D.movingRails)).ConnectedComponent) :
    ∃ core : Set V, (G.induce core).Connected ∧
      core ⊆ D.cuts.slab c d \ D.stationaryVertices ∧
      ∀ r : K, walkVertices (D.route hcd.le r.val.val) ⊆ core := by
  have bridges (e : K.toSimpleGraph.Dart) :
      ∃ (x y : V) (p : G.Walk x y), p.IsPath ∧
        x ∈ (D.route hcd.le e.fst.val.val).support ∧ y ∈ (D.route hcd.le e.snd.val.val).support ∧
        (∀ z ∈ p.support, z ∈ D.cuts.slab c d) ∧
        ∀ z ∈ p.support, z ≠ x → z ≠ y → ∀ t, z ∉ (D.route hcd.le t).support :=
    ((h.bridgeAdjacent_slab hab hcd _ _).mp e.adj).2
  choose x y p hp using bridges
  let L : SectionRailLinks G K.toSimpleGraph :=
    ⟨fun r => walkVertices (D.route hcd.le r.val.val),
      fun r => (D.route hcd.le r.val.val).connected_induce_support,
      x, y, fun e => (hp e).2.1, fun e => (hp e).2.2.1, p⟩
  refine ⟨L.core, L.connected_core K.connected_toSimpleGraph, ?_, ?_⟩
  · rintro z (hz | hz)
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hz
      exact ⟨D.route_in_slab hcd.le r.val.val hr,
        Set.disjoint_left.mp (D.route_avoids_stationary hcd.le r.val.property) hr⟩
    · obtain ⟨e, he⟩ := Set.mem_iUnion.mp hz
      refine ⟨(hp e).2.2.2.1 z he, ?_⟩
      by_cases hx : z = x e
      · exact Set.disjoint_left.mp (D.route_avoids_stationary hcd.le e.fst.val.property)
          (hx.symm ▸ (hp e).2.1)
      by_cases hy : z = y e
      · exact Set.disjoint_left.mp (D.route_avoids_stationary hcd.le e.snd.val.property)
          (hy.symm ▸ (hp e).2.2.1)
      rintro ⟨t, ht, rfl⟩
      exact (hp e).2.2.2.2 _ he hx hy t (D.stationary_mem_route hcd.le ht)
  · exact fun r z hz => Or.inl (Set.mem_iUnion.mpr ⟨r, hz⟩)

theorem _root_.Paper2.WalkIn.map_to_retained {H : SimpleGraph V} {U W : Set V} {x y : V}
    (hw : WalkIn G W x y) (hWU : W ⊆ U) (hH : returnGraph G U ≤ H) :
    WalkIn H W x y := by
  obtain ⟨p, hp⟩ := hw.reachable_returnGraph hWU
  refine ⟨p.mapLe hH, fun v hv => ?_⟩
  exact hp (by simpa only [walkVertices, Walk.support_mapLe_eq_support] using hv)

/-- The routing certificate for a collar assembled from genuine
homogeneous sections. The only geometric data about the arms are their
walks, their rail labels and their tips in each even section. -/
noncomputable def returnCollar (h : D.Homogeneous) {H : SimpleGraph V} {T deleted : Set V}
    (hDeleted : deleted ⊆ D.stationaryVertices)
    (lo hi : Fin q → Fin (n + 1)) (inside : ∀ i, lo i < hi i)
    (gap : ∀ ⦃i j⦄, i < j → hi i < lo j)
    (keep : ∀ i, returnGraph G (D.cuts.slab (lo i) (hi i) \ deleted) ≤ H)
    (label : T → Fin q) (tip : Fin q → T → V) (arm : ∀ i t, H.Walk t.val (tip i t))
    (tip_on_rail : ∀ i t, tip i t ∈ (D.route (inside i).le (label t)).support)
    (stationary_tip : ∀ i t, label t ∉ D.movingRails → tip i t = t.val)
    (tip_survives : ∀ i t, tip i t ∉ deleted) :
    ReturnCollar H T q ((D.bridgeGraph hab).induce (D.movingRails)).ConnectedComponent := by
  classical
  let Moving := D.movingRails
  let J := D.bridgeGraph hab
  let Even (i : Fin q) := D.cuts.slab (lo i) (hi i) \ D.stationaryVertices
  choose core hcore using fun i c => D.exists_return_core hab h (inside i) c
  have stationary_endpoint (i : Fin q) (t : T) {x : V}
      (hx : x ∈ (D.route (inside i).le (label t)).support) (ht : label t ∉ Moving) :
      x = tip i t := by
    have he : walkVertices (D.route (inside i).le (label t)) = {D.contact 0 (label t)} :=
      D.stationary_route_support (inside i).le (by simpa [Moving, movingRails] using ht)
    have hxt : x ∈ walkVertices (D.route (inside i).le (label t)) := hx
    have htip : tip i t ∈ walkVertices (D.route (inside i).le (label t)) := tip_on_rail i t
    rw [he] at hxt htip
    exact (Set.mem_singleton_iff.mp hxt).trans (Set.mem_singleton_iff.mp htip).symm
  refine ⟨Even, ?_, core, fun i c => (hcore i c).2.1, ?_, tip, arm,
    fun t => RailAttached J Moving (label t), ?_,
    fun s t => label s ∉ Moving ∧ label t ∉ Moving ∧ J.Adj (label s) (label t), ?_⟩
  · intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact slabs_inter_disjoint_off_stationary h (gap hij)
    · exact (slabs_inter_disjoint_off_stationary h (gap hji)).symm
  · intro i c
    apply (hcore i c).1.mono
    intro u v huv
    have hsub : core i c ⊆ D.cuts.slab (lo i) (hi i) \ deleted :=
      fun _ hz => ⟨((hcore i c).2.1 hz).1, fun hd => ((hcore i c).2.1 hz).2 (hDeleted hd)⟩
    exact keep i ⟨huv, hsub u.property, hsub v.property⟩
  · intro i t c ht
    rcases ht with ⟨hr, hc⟩ | ⟨hn, s, hc, hs⟩
    · let r : c := ⟨⟨label t, hr⟩, (c.mem_supp_iff _).mpr hc⟩
      exact ⟨_, (hcore i c).2.2 r (tip_on_rail i t), WalkIn.refl (Or.inr rfl)⟩
    · let r : c := ⟨s, (c.mem_supp_iff _).mpr hc⟩
      have hAdj := (h.bridgeAdjacent_slab hab (inside i) _ _).mp hs
      obtain ⟨x, y, p, hx, hy, hp, hpD⟩ := D.bridge_walk_avoids_stationary (inside i) hAdj
      obtain rfl := stationary_endpoint i t hx hn
      have hyS := Set.disjoint_left.mp
        (D.route_avoids_stationary (inside i).le s.property) hy
      have hyE : y ∈ Even i := ⟨hp p.end_mem_support, hyS⟩
      have hw : WalkIn G (Even i ∪ {tip i t}) (tip i t) y := by
        refine ⟨p, fun z hz => ?_⟩
        rcases hpD hz with he | he
        · exact Or.inl he
        obtain hzx | hzy := (Set.mem_insert_iff.mp he).imp_right Set.mem_singleton_iff.mp
        · exact Or.inr hzx
        · exact Or.inl (hzy.symm ▸ hyE)
      have hKeep : Even i ∪ {tip i t} ⊆ D.cuts.slab (lo i) (hi i) \ deleted := by
        rintro z (hz | hz)
        · exact ⟨hz.1, fun hd => hz.2 (hDeleted hd)⟩
        obtain rfl := Set.mem_singleton_iff.mp hz
        exact ⟨hp p.start_mem_support, tip_survives i t⟩
      exact ⟨y, (hcore i c).2.2 r hy, hw.map_to_retained hKeep (keep i)⟩
  · intro s t hPair i
    have hAdj := (h.bridgeAdjacent_slab hab (inside i) _ _).mp hPair.2.2
    obtain ⟨x, y, p, hx, hy, hp, hpD⟩ := D.bridge_walk_avoids_stationary (inside i) hAdj
    obtain rfl := stationary_endpoint i s hx hPair.1
    obtain rfl := stationary_endpoint i t hy hPair.2.1
    have hs := stationary_tip i s hPair.1
    have ht := stationary_tip i t hPair.2.1
    have hKeep : Even i ∪ {tip i s, tip i t} ⊆ D.cuts.slab (lo i) (hi i) \ deleted := by
      rintro z (hz | hz)
      · exact ⟨hz.1, fun hd => hz.2 (hDeleted hd)⟩
      obtain rfl | rfl := (Set.mem_insert_iff.mp hz).imp_right Set.mem_singleton_iff.mp
      · exact ⟨hp p.start_mem_support, tip_survives i s⟩
      · exact ⟨hp p.end_mem_support, tip_survives i t⟩
    simpa only [hs, ht] using (show WalkIn G _ _ _ from ⟨p, hpD⟩).map_to_retained hKeep (keep i)

end RailDecomp
end Paper2
