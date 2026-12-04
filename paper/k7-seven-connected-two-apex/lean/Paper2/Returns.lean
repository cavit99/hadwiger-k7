module

public import Paper2.Basic
public import GraphMinor.Menger.SimpleGraph
import Paper2.Join

/-! Routing and reassembly for the collars in Lemma 5.5. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- The vertex set traversed by a walk, including both ends. -/
def walkVertices {u v : V} (p : G.Walk u v) : Set V :=
  {x | x ∈ p.support}

private theorem append_avoids {u v w : V} {Z : Set V}
    {p : G.Walk u v} {r : G.Walk v w}
    (hp : Disjoint (walkVertices p) Z) (hr : Disjoint (walkVertices r) Z) :
    Disjoint (walkVertices (p.append r)) Z := by
  apply Set.disjoint_left.mpr
  intro x hx hxZ
  rcases (Walk.mem_support_append_iff p r).mp hx with hx | hx
  · exact Set.disjoint_left.mp hp hx hxZ
  · exact Set.disjoint_left.mp hr hx hxZ

private theorem reverse_avoids {u v : V} {Z : Set V}
    {p : G.Walk u v} (hp : Disjoint (walkVertices p) Z) :
    Disjoint (walkVertices p.reverse) Z := by
  simpa [walkVertices, Walk.support_reverse] using hp

private theorem edge_avoids {u v : V} (h : G.Adj u v) {Z : Set V}
    (hu : u ∉ Z) (hv : v ∉ Z) : Disjoint (walkVertices h.toWalk) Z := by
  rw [Set.disjoint_left]
  intro x hx hxZ
  change x ∈ [u, v] at hx
  simp at hx
  rcases hx with rfl | rfl
  · exact hu hxZ
  · exact hv hxZ

private theorem many_disjoint_some_avoids [Finite V] {ι : Type} {S : ι → Set V}
    (hS : Pairwise fun i j => Disjoint (S i) (S j))
    (Z : Set V) (hZ : Z.ncard < Nat.card ι) : ∃ i, Disjoint (S i) Z := by
  classical
  by_contra! h
  have pick (i : ι) : ∃ v, v ∈ S i ∧ v ∈ Z := by
    simpa [Set.disjoint_left] using h i
  choose f hf using pick
  let fZ : ι → Z := fun i => ⟨f i, (hf i).2⟩
  have inj : Function.Injective fZ := by
    intro i j hij
    by_contra hne
    have h : f i = f j := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hS hne) (hf i).1
      (h.symm ▸ (hf j).1)
  exact (not_lt_of_ge (Nat.card_le_card_of_injective fZ inj)) hZ

private theorem walk_of_induced_reachable {S : Set V} {u v : V} {hu : u ∈ S} {hv : v ∈ S}
    (h : (G.induce S).Reachable ⟨u, hu⟩ ⟨v, hv⟩) :
    ∃ p : G.Walk u v, walkVertices p ⊆ S := by
  obtain ⟨p⟩ := h
  let incl : G.induce S →g G := ⟨Subtype.val, @fun _ _ h => h⟩
  refine ⟨p.map incl, ?_⟩
  intro x hx
  change x ∈ (p.map incl).support at hx
  rw [Walk.support_map] at hx
  obtain ⟨y, _, rfl⟩ := List.mem_map.mp hx
  exact y.property

/-- An advancing segment between positions `i` and `j` leaves the
two opposing collar arms vertex-disjoint even if they use the same rail. -/
theorem opposite_rail_arms_disjoint {u v : V} {p : G.Walk u v} (hp : p.IsPath)
    {i j : ℕ} (hij : i < j) (hj : j ≤ p.length) :
    Disjoint (walkVertices (p.take i)) (walkVertices (p.drop j).reverse) := by
  rw [Set.disjoint_left]
  intro x hx hy
  change x ∈ (p.take i).support at hx
  change x ∈ (p.drop j).reverse.support at hy
  rw [Walk.support_reverse, List.mem_reverse] at hy
  obtain ⟨a, ha, haLe⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  obtain ⟨b, hb, hbLe⟩ := Walk.mem_support_iff_exists_getVert.mp hy
  rw [Walk.take_getVert] at ha
  rw [Walk.drop_getVert] at hb
  rw [Walk.take_length, Nat.min_def] at haLe
  rw [Walk.drop_length] at hbLe
  have hm : min i a ≤ p.length := by omega
  have hn : j + b ≤ p.length := by omega
  have he := hp.getVert_injOn hm hn (ha.trans hb.symm)
  omega

/-- The rail segments of an advancing component and one selected bridge
walk for each oriented recurrent adjacency in a section. -/
structure SectionRailLinks (G : SimpleGraph V) {ι : Type} (J : SimpleGraph ι) where
  rail : ι → Set V
  rail_connected : ∀ r, (G.induce (rail r)).Connected
  entry : J.Dart → V
  exit : J.Dart → V
  entry_mem : ∀ d, entry d ∈ rail d.fst
  exit_mem : ∀ d, exit d ∈ rail d.snd
  bridge : ∀ d, G.Walk (entry d) (exit d)

def SectionRailLinks.core {ι : Type} {J : SimpleGraph ι} (L : SectionRailLinks G J) : Set V :=
  (⋃ r, L.rail r) ∪ ⋃ d : J.Dart, walkVertices (L.bridge d)

/-- A connected recurrent-rail component gives a connected section core.
Every vertex of a selected bridge can reach that bridge's attachment
on its first rail. -/
theorem SectionRailLinks.connected_core {ι : Type} {J : SimpleGraph ι}
    (L : SectionRailLinks G J) (hJ : J.Connected) : (G.induce L.core).Connected := by
  classical
  have railIn (r : ι) : L.rail r ⊆ L.core := fun _ hx => Or.inl (Set.mem_iUnion.mpr ⟨r, hx⟩)
  have bridgeIn (d : J.Dart) : walkVertices (L.bridge d) ⊆ L.core :=
    fun _ hx => Or.inr (Set.mem_iUnion.mpr ⟨d, hx⟩)
  have railNonempty (r : ι) : ∃ x, x ∈ L.rail r := by
    obtain ⟨x⟩ := (L.rail_connected r).nonempty
    exact ⟨x.val, x.property⟩
  choose pick hPick using railNonempty
  let root (r : ι) : ↥L.core := ⟨pick r, railIn r (hPick r)⟩
  have along (r : ι) {x : V} (hx : x ∈ L.rail r) :
      (G.induce L.core).Reachable ⟨x, railIn r hx⟩ (root r) :=
    ((L.rail_connected r).preconnected ⟨x, hx⟩ ⟨pick r, hPick r⟩).map
      (G.induceHomOfLE (railIn r)).toHom
  have across (d : J.Dart) : (G.induce L.core).Reachable (root d.fst) (root d.snd) :=
    (along d.fst (L.entry_mem d)).symm.trans
      (((L.bridge d).induce L.core (fun _ hx => bridgeIn d hx)).reachable.trans
        (along d.snd (L.exit_mem d)))
  have between (r s : ι) : (G.induce L.core).Reachable (root r) (root s) := by
    have hr := (J.reachable_iff_reflTransGen r s).mp (hJ.preconnected r s)
    induction hr with
    | refl => exact Reachable.rfl
    | @tail a b _ hab hroot =>
        exact hroot.trans (across ⟨(a, b), hab⟩)
  have reachesRail (x : ↥L.core) : ∃ r, (G.induce L.core).Reachable x (root r) := by
    rcases x.property with hx | hx
    · obtain ⟨r, hr⟩ := Set.mem_iUnion.mp hx
      exact ⟨r, along r hr⟩
    · obtain ⟨d, hd⟩ := Set.mem_iUnion.mp hx
      let firstPart := (L.bridge d).takeUntil x.val hd
      have hp : walkVertices firstPart ⊆ L.core :=
        fun _ h => bridgeIn d ((L.bridge d).support_takeUntil_subset_support hd h)
      exact ⟨d.fst, ((firstPart.induce L.core (fun _ h => hp h)).reachable).symm.trans
        (along d.fst (L.entry_mem d))⟩
  rw [connected_iff]
  refine ⟨fun x y => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := reachesRail x
    obtain ⟨s, hs⟩ := reachesRail y
    exact hr.trans ((between r s).trans hs.symm)
  · obtain ⟨r⟩ := hJ.nonempty
    exact ⟨root r⟩

/-- Data supplied by the even sections of one collar. Each terminal has an
arm to a core vertex or its neighbour in the given section. In the manuscript,
advancing terminals use their own rails, and stationary terminals use singleton
arms with an edge to the core obtained from their incident bridges. The graph
may already omit unused vertices of the bounding portals. -/
structure CollarRouting (G : SimpleGraph V) (A B : Set V) (q : ℕ) where
  core : Fin q → Set V
  disjoint_core : Pairwise fun i j => Disjoint (core i) (core j)
  connected_core : ∀ i, (G.induce (core i)).Connected
  tip : Fin q → ↥(A ∪ B) → V
  arm : ∀ i t, G.Walk t.val (tip i t)
  disjoint_arm : ∀ i, Pairwise fun a b => Disjoint (walkVertices (arm i a)) (walkVertices (arm i b))
  tip_access : ∀ i t, tip i t ∈ core i ∨ ∃ x ∈ core i, G.Adj (tip i t) x

private theorem CollarRouting.keep_arm {A B : Set V} {q : ℕ}
    (C : CollarRouting G A B q) {Z : Set V} {i : Fin q}
    (hcore : Disjoint (C.core i) Z) {t : ↥(A ∪ B)}
    (ht : Disjoint (walkVertices (C.arm i t)) Z) :
    ∃ x ∈ C.core i, ∃ p : G.Walk t.val x, Disjoint (walkVertices p) Z := by
  rcases C.tip_access i t with hx | ⟨x, hx, hadj⟩
  · exact ⟨_, hx, _, ht⟩
  · have hw := Set.disjoint_left.mp ht (C.arm i t).end_mem_support
    have hxZ := Set.disjoint_left.mp hcore hx
    exact ⟨x, hx, _, append_avoids ht (edge_avoids hadj hw hxZ)⟩

/-- A separator with fewer than `s` vertices misses an even section and
one arm from each side. Counting whole arm supports permits endpoint deletions. -/
theorem CollarRouting.linkage [Finite V] {A B : Set V} {q s : ℕ}
    (C : CollarRouting G A B q) (ha : s ≤ A.ncard) (hb : s ≤ B.ncard)
    (hq : s ≤ q) : HasDisjointPaths G A B s := by
  classical
  apply GraphMinor.Menger.exists_disjointPaths G A B inferInstance s
  intro Z hZ
  by_contra! hz
  obtain ⟨i, hi⟩ := many_disjoint_some_avoids C.disjoint_core Z (by simpa using lt_of_lt_of_le hz hq)
  let aterm : A → ↥(A ∪ B) := fun a => ⟨a.val, Or.inl a.property⟩
  let bterm : B → ↥(A ∪ B) := fun b => ⟨b.val, Or.inr b.property⟩
  have ainj : Function.Injective aterm := fun _ _ h =>
    Subtype.ext (congrArg (fun t : ↥(A ∪ B) => t.val) h)
  have binj : Function.Injective bterm := fun _ _ h =>
    Subtype.ext (congrArg (fun t : ↥(A ∪ B) => t.val) h)
  obtain ⟨a, hpa⟩ := many_disjoint_some_avoids
    (fun a b hab => C.disjoint_arm i (fun h => hab (ainj h))) Z
    (lt_of_lt_of_le hz ha)
  obtain ⟨b, hpb⟩ := many_disjoint_some_avoids
    (fun a b hab => C.disjoint_arm i (fun h => hab (binj h))) Z
    (lt_of_lt_of_le hz hb)
  obtain ⟨u, hu, pu, hpu⟩ := C.keep_arm hi (t := aterm a) hpa
  obtain ⟨v, hv, pv, hpv⟩ := C.keep_arm hi (t := bterm b) hpb
  obtain ⟨p, hp⟩ := walk_of_induced_reachable ((C.connected_core i).preconnected ⟨u, hu⟩ ⟨v, hv⟩)
  let walk := pu.append (p.append pv.reverse)
  have avoid : Disjoint (walkVertices walk) Z :=
    append_avoids hpu (append_avoids (Set.disjoint_of_subset_left hp hi) (reverse_avoids hpv))
  obtain ⟨x, hx, hxZ⟩ :=
    hZ ⟨a.val, b.val, walk.toPath.val, walk.toPath.property, a.property, b.property⟩
  exact Set.disjoint_left.mp avoid (walk.support_toPath_subset_support hx) hxZ

/-- Both endpoint sets are exhausted when their cardinalities equal the
number of pairwise vertex-disjoint paths. -/
theorem linkage_saturates [Finite V] {A B : Set V} {s : ℕ}
    {P : Fin s → PathFromTo G A B}
    (hP : Pairwise fun i j => Disjoint (walkVertices (P i).walk) (walkVertices (P j).walk))
    (hA : A.ncard = s) (hB : B.ncard = s) :
    Function.Bijective (fun i => (⟨(P i).first, (P i).first_mem⟩ : A)) ∧
      Function.Bijective (fun i => (⟨(P i).last, (P i).last_mem⟩ : B)) := by
  constructor
  · apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨fun i j hij => ?_, by simp [hA]⟩
    by_contra hne
    have h : (P i).first = (P j).first := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hP hne) (P i).walk.start_mem_support
      (h.symm ▸ (P j).walk.start_mem_support)
  · apply (Nat.bijective_iff_injective_and_card _).mpr
    refine ⟨fun i j hij => ?_, by simp [hB]⟩
    by_contra hne
    have h : (P i).last = (P j).last := congrArg Subtype.val hij
    exact Set.disjoint_left.mp (hP hne) (P i).walk.end_mem_support
      (h.symm ▸ (P j).walk.end_mem_support)

/-- The only vertices used on a bounding portal with all unused vertices
omitted are the chosen endpoints of the path using it. -/
theorem linkage_portal_contacts [Finite V] {A B U : Set V} {s : ℕ}
    {P : Fin s → PathFromTo G A B}
    (hP : Pairwise fun i j => Disjoint (walkVertices (P i).walk) (walkVertices (P j).walk))
    (hA : A.ncard = s) (hB : B.ncard = s) (hU : U ⊆ A ∪ B)
    {i : Fin s} {x : V} (hx : x ∈ U) (hxP : x ∈ (P i).walk.support) :
    x = (P i).first ∨ x = (P i).last := by
  obtain ⟨ha, hb⟩ := linkage_saturates hP hA hB
  rcases hU hx with hxA | hxB
  · obtain ⟨j, hj⟩ := ha.2 ⟨x, hxA⟩
    have he : (P j).first = x := congrArg Subtype.val hj
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hP hne) hxP (he ▸ (P j).walk.start_mem_support)
    exact Or.inl (hij ▸ he.symm)
  · obtain ⟨j, hj⟩ := hb.2 ⟨x, hxB⟩
    have he : (P j).last = x := congrArg Subtype.val hj
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hP hne) hxP (he ▸ (P j).walk.end_mem_support)
    exact Or.inr (hij ▸ he.symm)

/-- A cut of smaller order than the connectivity cannot split the
remaining graph, with connectivity in the manuscript's shore formulation. -/
theorem IsKConnected.reachable_after_deletion [Finite V] {k : ℕ}
    (hG : IsKConnected k G) {Z : Set V} (hZ : Z.ncard < k)
    (u v : ↥Zᶜ) : (Paper2.delete G Z).Reachable u v := by
  classical
  by_contra h
  let A : Set V := {x | ∃ hx : x ∉ Z, (Paper2.delete G Z).Reachable u ⟨x, hx⟩}
  let B : Set V := Zᶜ \ A
  have hAs : A ⊆ Zᶜ := fun _ hx => hx.choose
  have hAu : u.val ∈ A := ⟨u.property, Reachable.rfl⟩
  have hBv : v.val ∈ B := ⟨v.property, fun ⟨_, hv⟩ => h hv⟩
  have hAB : A ∪ B = Zᶜ := Set.union_sdiff_cancel hAs
  have hcut := hG.2 A B ⟨u.val, hAu⟩ ⟨v.val, hBv⟩
    Set.disjoint_sdiff_right (by
      intro a ha b hb hab
      obtain ⟨haZ, hua⟩ := ha
      exact hb.2 ⟨hb.1, hua.trans
        (show (Paper2.delete G Z).Adj ⟨a, haZ⟩ ⟨b, hb.1⟩ from hab).reachable⟩)
  rw [hAB, compl_compl] at hcut
  exact hZ.not_ge hcut

/-- Endpoint-allowing Menger consequence of vertex connectivity. -/
theorem IsKConnected.linkage [Finite V] {k s : ℕ} {A B : Set V}
    (hG : IsKConnected k G) (hs : s ≤ k) (hA : s ≤ A.ncard) (hB : s ≤ B.ncard) :
    HasDisjointPaths G A B s := by
  classical
  apply Menger.exists_disjointPaths G A B inferInstance s
  intro Z hZ
  by_contra! hz
  obtain ⟨a, ha, haZ⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (lt_of_lt_of_le hz hA)
  obtain ⟨b, hb, hbZ⟩ := Set.exists_mem_notMem_of_ncard_lt_ncard (lt_of_lt_of_le hz hB)
  obtain ⟨w, hw⟩ := walk_of_induced_reachable
    (hG.reachable_after_deletion (lt_of_lt_of_le hz hs) ⟨a, haZ⟩ ⟨b, hbZ⟩)
  obtain ⟨x, hx, hxZ⟩ := hZ ⟨a, b, w.toPath.val, w.toPath.property, ha, hb⟩
  exact hw (w.support_toPath_subset_support hx) hxZ

/-- Cancelling equal start and end incidences preserves the balance of any
group of pieces whose two endpoint maps are injective. -/
theorem transferred_incidence_balance [Finite V] {ι : Type} {start finish : ι → V}
    (hs : Function.Injective start) (hf : Function.Injective finish) :
    (Set.range start \ Set.range finish).ncard = (Set.range finish \ Set.range start).ncard := by
  apply (Set.ncard_eq_ncard_iff_ncard_sdiff_eq_ncard_sdiff).mp
  rw [Set.ncard_range_of_injective hs, Set.ncard_range_of_injective hf]

/-- Cancelling a start and an end within one routing group preserves the
unmatched starts globally. The same statement with starts and ends exchanged
preserves the unmatched ends. Each vertex starts at most one piece over all
groups, including pieces left outside the collar. -/
theorem cancelled_incidence_sources {ι : Type} {start finish : ι → Set V}
    (hstart : Pairwise fun i j => Disjoint (start i) (start j)) :
    (⋃ i, start i \ finish i) \ (⋃ i, finish i \ start i) =
      (⋃ i, start i) \ (⋃ i, finish i) := by
  ext x
  constructor
  · rintro ⟨hs, hf⟩
    obtain ⟨i, hi, hfi⟩ := Set.mem_iUnion.mp hs
    refine ⟨Set.mem_iUnion.mpr ⟨i, hi⟩, ?_⟩
    intro h
    obtain ⟨j, hj⟩ := Set.mem_iUnion.mp h
    have hij : i ≠ j := fun e => hfi (e.symm ▸ hj)
    exact hf (Set.mem_iUnion.mpr ⟨j, hj, fun hsj => Set.disjoint_left.mp (hstart hij) hi hsj⟩)
  · rintro ⟨hs, hf⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hs
    refine ⟨Set.mem_iUnion.mpr ⟨i, hi, fun h => hf (Set.mem_iUnion.mpr ⟨i, h⟩)⟩, ?_⟩
    intro h
    obtain ⟨j, hj, _⟩ := Set.mem_iUnion.mp h
    exact hf (Set.mem_iUnion.mpr ⟨j, hj⟩)

/-- The oriented union after restoring the uncancelled pieces. A source
has no predecessor, and every reached vertex outside the sink set can
continue. The reconstruction uses only arcs in this union. -/
structure ReturnArcs (G : SimpleGraph V) (A B : Set V) where
  step : V → V → Prop
  step_adj : ∀ ⦃u v⦄, step u v → G.Adj u v
  pred_unique : ∀ ⦃u v w⦄, step u w → step v w → u = v
  no_source_pred : ∀ ⦃u v⦄, v ∈ A → ¬ step u v
  continue_of_reached : ∀ ⦃u⦄, u ∉ B → (u ∈ A ∨ ∃ v, step v u) → ∃ v, step u v

/-- The undirected graph underlying the selected directed arcs. -/
def ReturnArcs.graph {A B : Set V} (R : ReturnArcs G A B) : SimpleGraph V where
  Adj u v := R.step u v ∨ R.step v u
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun x h => G.loopless.irrefl x (h.elim (fun h => R.step_adj h) (fun h => R.step_adj h))⟩

theorem ReturnArcs.graph_le {A B : Set V} (R : ReturnArcs G A B) : R.graph ≤ G :=
  fun _ _ h => h.elim (fun h => R.step_adj h) (fun h => (R.step_adj h).symm)

private theorem walk_of_directed_reach {A B Z : Set V} (R : ReturnArcs G A B)
    {u v : V} (hu : u ∉ Z)
    (h : Relation.ReflTransGen (fun a b => R.step a b ∧ a ∉ Z ∧ b ∉ Z) u v) :
    ∃ p : R.graph.Walk u v, Disjoint (walkVertices p) Z := by
  induction h with
  | refl =>
      exact ⟨.nil, by simpa [walkVertices, Set.disjoint_left] using hu⟩
  | @tail a b _ hab ih =>
      obtain ⟨p, hp⟩ := ih
      have he : R.graph.Adj a b := Or.inl hab.1
      exact ⟨p.append he.toWalk, append_avoids hp (edge_avoids he hab.2.1 hab.2.2)⟩

/-- Reassembly of oriented pieces. If a small separator met every return
path, taking one outgoing arc at every reached vertex would inject the
reached set into a smaller set: successors lie in the reached set or the
separator, and no successor is a source. -/
theorem ReturnArcs.linkage [Finite V] {A B : Set V} (R : ReturnArcs G A B) :
    HasDisjointPaths R.graph A B A.ncard := by
  classical
  apply Menger.exists_disjointPaths R.graph A B inferInstance A.ncard
  intro Z hZ
  by_contra! hz
  let step (u v : V) := R.step u v ∧ u ∉ Z ∧ v ∉ Z
  let U : Set V := {v | v ∉ Z ∧ ∃ a ∈ A, a ∉ Z ∧ Relation.ReflTransGen step a v}
  have hUZ : Disjoint U Z := Set.disjoint_left.mpr (fun _ hu hzv => hu.1 hzv)
  have hAU : A ⊆ U ∪ Z := by
    intro a ha
    by_cases haZ : a ∈ Z
    · exact Or.inr haZ
    · exact Or.inl ⟨haZ, a, ha, haZ, .refl⟩
  have hUB : ∀ ⦃u⦄, u ∈ U → u ∉ B := by
    intro v hv hvB
    obtain ⟨_, a, ha, haZ, h⟩ := hv
    obtain ⟨w, hw⟩ := walk_of_directed_reach R haZ h
    obtain ⟨x, hx, hxZ⟩ := hZ ⟨a, v, w.toPath.val, w.toPath.property, ha, hvB⟩
    exact Set.disjoint_left.mp hw (w.support_toPath_subset_support hx) hxZ
  have next (u : U) : ∃ v, R.step u.val v := by
    obtain ⟨_, a, ha, _, h⟩ := u.property
    apply R.continue_of_reached (hUB u.property)
    rcases h.cases_tail with e | ⟨p, _, hp⟩
    · exact Or.inl (e.symm ▸ ha)
    · exact Or.inr ⟨p, hp.1⟩
  choose f hf using next
  have hfU (u : U) : f u ∈ U ∪ Z := by
    by_cases hfZ : f u ∈ Z
    · exact Or.inr hfZ
    · obtain ⟨huZ, a, ha, haZ, h⟩ := u.property
      exact Or.inl ⟨hfZ, a, ha, haZ, h.tail ⟨hf u, huZ, hfZ⟩⟩
  let f' : U → ↥((U ∪ Z) \ A) :=
    fun u => ⟨f u, hfU u, fun ha => R.no_source_pred ha (hf u)⟩
  have hinj : Function.Injective f' := by
    intro u v hu
    have h : f u = f v := congrArg Subtype.val hu
    exact Subtype.ext (R.pred_unique (hf u) (h.symm ▸ hf v))
  have hcount : U.ncard ≤ ((U ∪ Z) \ A).ncard := Nat.card_le_card_of_injective f' hinj
  have h₁ := Set.ncard_sdiff_add_ncard_of_subset hAU
  have h₂ := Set.ncard_union_eq hUZ
  omega

/-- The path pieces after rerouting, transferring back, and discarding
cancelled incidences. Distinct pieces can meet only where one ends and the
other starts. In particular, interiors belong to just one piece. -/
structure ReturnPieces (G : SimpleGraph V) (ι : Type) where
  start : ι → V
  finish : ι → V
  walk : ∀ i, G.Walk (start i) (finish i)
  isPath : ∀ i, (walk i).IsPath
  distinct_ends : ∀ i, start i ≠ finish i
  ownership : ∀ ⦃i j x⦄, i ≠ j → x ∈ (walk i).support → x ∈ (walk j).support →
    (x = start i ∧ x = finish j) ∨ (x = finish i ∧ x = start j)

def ReturnPieces.sources {ι : Type} (P : ReturnPieces G ι) : Set V :=
  Set.range P.start \ Set.range P.finish

def ReturnPieces.sinks {ι : Type} (P : ReturnPieces G ι) : Set V :=
  Set.range P.finish \ Set.range P.start

private theorem dart_dst_ne_first {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    {dr : G.Dart} (hd : dr ∈ p.darts) : dr.snd ≠ a := by
  have hmem : dr.snd ∈ p.darts.map (fun d => d.snd) := List.mem_map.mpr ⟨dr, hd, rfl⟩
  have hn := p.cons_map_snd_darts.symm ▸ hp.support_nodup
  exact fun e => hn.notMem (e ▸ hmem)

private theorem dart_exists_of_ne_last {a b x : V} {p : G.Walk a b}
    (hx : x ∈ p.support) (h : x ≠ b) : ∃ d ∈ p.darts, d.fst = x := by
  rw [← p.map_fst_darts_append, List.mem_append] at hx
  exact List.mem_map.mp (hx.resolve_right (by simpa using h))

private theorem dart_eq_of_dst_eq {a b : V} {p : G.Walk a b} (hp : p.IsPath)
    {d e : G.Dart} (hd : d ∈ p.darts) (he : e ∈ p.darts) (h : d.snd = e.snd) : d = e := by
  have hn : (p.darts.map (fun d : G.Dart => d.snd)).Nodup := by
    rw [p.map_snd_darts]
    exact hp.support_nodup.tail
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp he
  have hij : i = j := hn.getElem_inj_iff.mp
    (show (p.darts.map (fun d : G.Dart => d.snd))[i]'(by simpa using hi) =
      (p.darts.map (fun d : G.Dart => d.snd))[j]'(by simpa using hj) from by
        simpa only [List.getElem_map] using h)
  subst j
  rfl

/-- Orient each edge along its assigned piece. The piece-ownership condition
gives uniqueness of predecessors, and each non-sink end has another piece
available to continue the route. -/
def ReturnPieces.arcs {ι : Type} (P : ReturnPieces G ι) : ReturnArcs G P.sources P.sinks where
  step u v := ∃ i, ∃ d ∈ (P.walk i).darts, d.fst = u ∧ d.snd = v
  step_adj := by
    intro u v
    rintro ⟨i, d, hd, rfl, rfl⟩
    exact d.adj
  pred_unique := by
    intro u v w
    rintro ⟨i, d, hd, rfl, rfl⟩ ⟨j, e, he, rfl, hw⟩
    by_cases hij : i = j
    · subst j
      exact congrArg (fun x : G.Dart => x.fst) (dart_eq_of_dst_eq (P.isPath i) hd he hw.symm)
    · rcases P.ownership hij
        ((P.walk i).dart_snd_mem_support_of_mem_darts hd)
        (hw ▸ (P.walk j).dart_snd_mem_support_of_mem_darts he) with hi | hj
      · exact (dart_dst_ne_first (P.isPath i) hd hi.1).elim
      · exact (dart_dst_ne_first (P.isPath j) he (hw.trans hj.2)).elim
  no_source_pred := by
    intro u v hv
    rintro ⟨i, d, hd, _, rfl⟩
    obtain ⟨j, hj⟩ := hv.1
    by_cases hij : i = j
    · subst j
      exact dart_dst_ne_first (P.isPath i) hd hj.symm
    · rcases P.ownership hij
        ((P.walk i).dart_snd_mem_support_of_mem_darts hd)
        (hj ▸ (P.walk j).start_mem_support) with hi | he
      · exact dart_dst_ne_first (P.isPath i) hd hi.1
      · exact hv.2 ⟨i, he.1.symm⟩
  continue_of_reached := by
    intro u hSink hu
    have from_start : u ∈ Set.range P.start →
        ∃ v, ∃ i, ∃ d ∈ (P.walk i).darts, d.fst = u ∧ d.snd = v := by
      rintro ⟨i, rfl⟩
      obtain ⟨d, hd, hf⟩ :=
        dart_exists_of_ne_last (P.walk i).start_mem_support (P.distinct_ends i)
      exact ⟨d.snd, i, d, hd, hf, rfl⟩
    rcases hu with hu | ⟨v, i, d, hd, _, rfl⟩
    · exact from_start hu.1
    · by_cases he : d.snd = P.finish i
      · exact from_start (by
          by_contra hn
          exact hSink ⟨⟨i, he.symm⟩, hn⟩)
      · obtain ⟨e, he', hex⟩ :=
          dart_exists_of_ne_last ((P.walk i).dart_snd_mem_support_of_mem_darts hd) he
        exact ⟨e.snd, i, e, he', hex, rfl⟩

/-- The unmatched sources and sinks of the pieces have equal cardinalities. -/
theorem ReturnPieces.endpoint_balance [Finite V] {ι : Type} (P : ReturnPieces G ι) :
    P.sources.ncard = P.sinks.ncard := by
  apply transferred_incidence_balance
  · intro i j h
    by_contra hne
    rcases P.ownership hne (P.walk i).start_mem_support
        (h.symm ▸ (P.walk j).start_mem_support) with hi | hj
    · exact P.distinct_ends j (h.symm.trans hi.2)
    · exact P.distinct_ends i hj.1
  · intro i j h
    by_contra hne
    rcases P.ownership hne (P.walk i).end_mem_support
        (h.symm ▸ (P.walk j).end_mem_support) with hi | hj
    · exact P.distinct_ends i hi.1.symm
    · exact P.distinct_ends j (hj.2.symm.trans h)

/-- Reconstruct the return linkage in the union of the pieces when the
two nominated sources are exactly the starts without a matching end. -/
theorem ReturnPieces.linkage [Finite V] {ι : Type} (P : ReturnPieces G ι)
    (hSources : P.sources.ncard = 2) :
    HasDisjointPaths P.arcs.graph P.sources P.sinks 2 :=
  hSources ▸ P.arcs.linkage

/-- Preliminary linkage in the Return Lemma. Deleting both the discarded
stationary vertices and the protected vertices at the central portal leaves
enough connectivity to link the nominated pairs. -/
theorem return_preliminary_linkage [Finite V] (hG : IsSevenConnected G)
    (D I : Set V) (hBudget : D.ncard + I.ncard + 2 ≤ 7)
    {A B : Set ↥(D ∪ I)ᶜ} (hA : 2 ≤ A.ncard) (hB : 2 ≤ B.ncard) :
    HasDisjointPaths (delete G (D ∪ I)) A B 2 := by
  have hu := Set.ncard_union_le D I
  have h₁ : (D ∪ I).ncard ≤ 7 := by omega
  have h₂ : 2 ≤ 7 - (D ∪ I).ncard := by omega
  exact (hG.delete h₁).linkage h₂ hA hB

/-- When adjacent portals only share stationary vertices, two sections
with a section between them are disjoint off the stationary vertices. -/
theorem LinearDecomp.separated_bags {m : ℕ} (D : LinearDecomp G m) (S : Set V)
    (hstationary : ∀ (i j k : Fin (m + 1)), i.val + 1 = j.val → j.val + 1 = k.val →
      D.bag i ∩ D.bag j ∩ D.bag k ⊆ S)
    {i j : Fin (m + 1)} (hgap : i.val + 2 ≤ j.val) :
    Disjoint (D.bag i \ S) (D.bag j \ S) := by
  rw [Set.disjoint_left]
  intro x hxi hxj
  let mid : Fin (m + 1) := ⟨i.val + 1, by omega⟩
  let next : Fin (m + 1) := ⟨i.val + 2, by omega⟩
  have hmid : x ∈ D.bag mid := D.interval (by change i.val ≤ i.val + 1; omega)
    (by change i.val + 1 ≤ j.val; omega) ⟨hxi.1, hxj.1⟩
  have hnext : x ∈ D.bag next := D.interval (by change i.val ≤ i.val + 2; omega)
    hgap ⟨hxi.1, hxj.1⟩
  exact hxi.2 (hstationary i mid next rfl rfl ⟨⟨hxi.1, hmid⟩, hnext⟩)

/-- The off-stationary cores of every other section form a pairwise disjoint
family. Passing to smaller cores can drop inter-component bridges and unused
vertices of the bounding portals. -/
theorem LinearDecomp.separated_section_cores {m q : ℕ} (D : LinearDecomp G m)
    (S : Set V) (hstationary : ∀ (i j k : Fin (m + 1)),
      i.val + 1 = j.val → j.val + 1 = k.val → D.bag i ∩ D.bag j ∩ D.bag k ⊆ S)
    (idx : Fin q → Fin (m + 1))
    (hgap : ∀ ⦃a b⦄, a < b → (idx a).val + 2 ≤ (idx b).val)
    {core : Fin q → Set V} (hcore : ∀ i, core i ⊆ D.bag (idx i) \ S) :
    Pairwise fun a b => Disjoint (core a) (core b) := by
  intro a b hab
  rcases lt_or_gt_of_ne hab with hab | hba
  · exact (D.separated_bags S hstationary (hgap hab)).mono (hcore a) (hcore b)
  · exact ((D.separated_bags S hstationary (hgap hba)).mono (hcore b) (hcore a)).symm

/-- The two bounding portals have at most `2*q` vertices together.
Equal numbers of disjoint starts and ends therefore fit the even-section
linkage bound. -/
theorem CollarRouting.linkage_between_portals [Finite V] {A B X Y : Set V} {q : ℕ}
    (C : CollarRouting G A B q) (hA : A.ncard = B.ncard) (hdisj : Disjoint A B)
    (hAB : A ∪ B ⊆ X ∪ Y) (hX : X.ncard ≤ q) (hY : Y.ncard ≤ q) :
    HasDisjointPaths G A B A.ncard := by
  have h₁ := Set.ncard_union_eq hdisj
  have h₂ := Set.ncard_le_ncard hAB
  have h₃ := Set.ncard_union_le X Y
  exact C.linkage le_rfl hA.le (by omega)

/-- Give each pure stationary pair a separate even section. A witnessing
bridge path has no other stationary vertices, and its interior lies in the
associated section. The resulting paths satisfy the oriented piece ownership
condition, also when a stationary end connects two consecutive pieces. -/
theorem stationary_routes [Finite V] {ι : Type} {q : ℕ} {S : Set V} {core : Fin q → Set V}
    {start finish : ι → V}
    (hS : S.ncard ≤ q) (hs : Function.Injective start) (hf : Function.Injective finish)
    (hstart : ∀ i, start i ∈ S) (hfinish : ∀ i, finish i ∈ S)
    (hne : ∀ i, start i ≠ finish i)
    (hcore : Pairwise fun a b => Disjoint (core a) (core b))
    (hstationary : ∀ j, Disjoint (core j) S)
    (hw : ∀ i j, ∃ p : G.Walk (start i) (finish i), p.IsPath ∧
      ∀ x ∈ p.support, x ≠ start i → x ≠ finish i → x ∈ core j) :
    ∃ e : ι ↪ Fin q, ∃ P : ReturnPieces G ι, P.start = start ∧ P.finish = finish ∧
      (∀ i x, x ∈ (P.walk i).support → x ≠ P.start i → x ≠ P.finish i → x ∈ core (e i)) := by
  classical
  let f : ι → S := fun i => ⟨start i, hstart i⟩
  have finj : Function.Injective f := fun _ _ h => hs (congrArg Subtype.val h)
  let : Finite ι := Finite.of_injective f finj
  let e : ι ↪ Fin q := (Finite.equivFin ι).toEmbedding.trans
    (Fin.castLEEmb ((Nat.card_le_card_of_injective f finj).trans hS))
  choose p hp using fun i => hw i (e i)
  have is_end {i j x} (hij : i ≠ j) (hxi : x ∈ (p i).support) (hxj : x ∈ (p j).support) :
      x = start i ∨ x = finish i := by
    by_contra! h
    have hc := (hp i).2 x hxi h.1 h.2
    by_cases hx : x = start j ∨ x = finish j
    · exact Set.disjoint_left.mp (hstationary (e i)) hc
        (hx.elim (fun h => h.symm ▸ hstart j) (fun h => h.symm ▸ hfinish j))
    · push Not at hx
      exact Set.disjoint_left.mp (hcore (fun h => hij (e.injective h))) hc
        ((hp j).2 x hxj hx.1 hx.2)
  refine ⟨e, ⟨start, finish, p, fun i => (hp i).1, hne, ?_⟩, rfl, rfl, fun i => (hp i).2⟩
  intro i j x hij hxi hxj
  rcases is_end hij hxi hxj with hi | hi <;> rcases is_end hij.symm hxj hxi with hj | hj
  · exact (hij (hs (hi.symm.trans hj))).elim
  · exact Or.inl ⟨hi, hj⟩
  · exact Or.inr ⟨hi, hj⟩
  · exact (hij (hf (hi.symm.trans hj))).elim

end Paper2
