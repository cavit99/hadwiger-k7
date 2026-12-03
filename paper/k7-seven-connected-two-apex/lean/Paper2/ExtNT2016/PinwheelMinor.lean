module

public import Paper2.ExtNT2016.RungBags
import GraphMinor.GM01.Basic

/-! The rooted two-hub instance of the forward implication of
Norin–Thomas (9.1), allowing a prescribed subset of the even rungs. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

abbrev PinwheelVertex (kept : Set (Fin 52)) := LadderVertex ⊕ (kept ⊕ Fin 2)

def unmarked (kept : Set (Fin 52)) (e : LadderEdge) : Prop :=
  ∀ i : kept, e ≠ markedRung i.val

def pinwheelRelation (kept : Set (Fin 52)) :
    PinwheelVertex kept → PinwheelVertex kept → Prop
  | .inl u, .inl v => ∃ e, unmarked kept e ∧ e.start = u ∧ e.finish = v
  | .inl u, .inr (.inl i) => u = (markedRung i.val).start ∨ u = (markedRung i.val).finish
  | .inr (.inl _), .inr (.inr _) => True
  | _, _ => False

def pinwheel (kept : Set (Fin 52)) : SimpleGraph (PinwheelVertex kept) :=
  SimpleGraph.fromRel (pinwheelRelation kept)

private def segmentPrefix (S : LadderSubdivision G) (e : LadderEdge) : Set V :=
  {x | x ∈ (S.path e).dropLast.support}

private theorem prefix_owner (S : LadderSubdivision G) {x : V} {e : LadderEdge}
    (hx : x ∈ segmentPrefix S e) : x = S.vertex e.start ∨ x ∈ S.interior e := by
  have h : x ∈ {y | y ∈ (S.path e).support} \ {S.vertex e.finish} :=
    prefix_support S e ▸ hx
  by_cases he : x = S.vertex e.start
  · exact Or.inl he
  · exact Or.inr ⟨h.1, he, h.2⟩

private noncomputable def railBag (S : LadderSubdivision G) (kept : Set (Fin 52))
    (v : LadderVertex) : Set V := by
  classical
  exact segmentPrefix S (.rim v.1 v.2) ∪
    if v.1 = 0 ∧ unmarked kept (.rung v.2) then segmentPrefix S (.rung v.2) else ∅

private theorem rim_unmarked (kept : Set (Fin 52)) (s : Fin 2) (j : Fin 104) :
    unmarked kept (.rim s j) := fun _ h => LadderEdge.noConfusion h

private theorem rail_root (S : LadderSubdivision G) (kept : Set (Fin 52))
    (v : LadderVertex) : S.vertex v ∈ railBag S kept v :=
  Or.inl (S.path (.rim v.1 v.2)).dropLast.start_mem_support

private theorem railBag_connected (S : LadderSubdivision G) (kept : Set (Fin 52))
    (v : LadderVertex) : (G.induce (railBag S kept v)).Connected := by
  classical
  unfold railBag
  by_cases h : v.1 = 0 ∧ unmarked kept (.rung v.2)
  · rw [ite_eq_left h]
    refine induce_union_connected (S.path (.rim v.1 v.2)).dropLast.connected_induce_support.preconnected
      (S.path (.rung v.2)).dropLast.connected_induce_support.preconnected ⟨S.vertex v, ?_, ?_⟩
    · exact (S.path (.rim v.1 v.2)).dropLast.start_mem_support
    · have e : (.rung v.2 : LadderEdge).start = v := Prod.ext h.1.symm rfl
      rw [← e]
      exact (S.path (.rung v.2)).dropLast.start_mem_support
  · rw [ite_eq_right h, union_empty]
    exact (S.path (.rim v.1 v.2)).dropLast.connected_induce_support

private theorem railBag_owner (S : LadderSubdivision G) (kept : Set (Fin 52))
    {v : LadderVertex} {x : V} (hx : x ∈ railBag S kept v) :
    x = S.vertex v ∨ ∃ e, e.start = v ∧ unmarked kept e ∧ x ∈ S.interior e := by
  classical
  change x ∈ segmentPrefix S (.rim v.1 v.2) ∨ x ∈
    (if v.1 = 0 ∧ unmarked kept (.rung v.2) then segmentPrefix S (.rung v.2) else ∅) at hx
  rcases hx with hx | hx
  · exact (prefix_owner S hx).imp_right fun h => ⟨_, rfl, rim_unmarked kept _ _, h⟩
  · split at hx
    next h =>
      have he : (.rung v.2 : LadderEdge).start = v := Prod.ext h.1.symm rfl
      rw [← he]
      exact (prefix_owner S (e := .rung v.2) hx).imp_right fun hI => ⟨_, rfl, h.2, hI⟩
    next => exact (notMem_empty x hx).elim

private theorem railBag_subset (S : LadderSubdivision G) (kept : Set (Fin 52)) (v : LadderVertex) :
    railBag S kept v ⊆ S.carrier.verts := by
  intro x hx
  rcases railBag_owner S kept hx with rfl | ⟨e, _, _, h⟩
  · exact branch_mem_carrier S v
  · exact S.interior_subset e h

private theorem unmarked_prefix_subset (S : LadderSubdivision G) (kept : Set (Fin 52))
    (e : LadderEdge) (he : unmarked kept e) : segmentPrefix S e ⊆ railBag S kept e.start := by
  classical
  cases e with
  | rim s j => exact subset_union_left
  | rung j =>
    intro x hx
    unfold railBag
    refine Or.inr ?_
    change x ∈ if (0 : Fin 2) = 0 ∧ unmarked kept (.rung j) then segmentPrefix S (.rung j) else ∅
    rwa [ite_eq_left (show (0 : Fin 2) = 0 ∧ unmarked kept (.rung j) from ⟨rfl, he⟩)]

private theorem railBags_disjoint (S : LadderSubdivision G) (kept : Set (Fin 52)) :
    Pairwise (fun v w => Disjoint (railBag S kept v) (railBag S kept w)) := by
  intro v w hvw
  apply Set.disjoint_left.2
  intro x hx hy
  rcases railBag_owner S kept hx with rfl | ⟨e, hE, _, hI⟩
  · rcases railBag_owner S kept hy with he | ⟨f, _, _, hJ⟩
    · exact hvw (S.vertex.injective he)
    · exact S.avoidsBranches f _ hJ.1 hJ.2.1 hJ.2.2 ⟨v, rfl⟩
  · rcases railBag_owner S kept hy with rfl | ⟨f, hF, _, hJ⟩
    · exact S.avoidsBranches e _ hI.1 hI.2.1 hI.2.2 ⟨w, rfl⟩
    · have hef : e ≠ f := by
        rintro rfl
        exact hvw (hE.symm.trans hF)
      exact S.privateInteriors hef _ hI.1 hI.2.1 hI.2.2 hJ.1 hJ.2.1 hJ.2.2

variable {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

private theorem rail_vane_disjoint (M : FeasibleMould S hubs) (kept : Set (Fin 52))
    (v : LadderVertex) (i : kept) : Disjoint (railBag S kept v) (vaneRegion M i.val) := by
  apply Set.disjoint_left.2
  intro x hx hy
  rcases hy with hy | hy
  · rcases railBag_owner S kept hx with rfl | ⟨e, _, he, hi⟩
    · exact S.avoidsBranches _ _ hy.1 hy.2.1 hy.2.2 ⟨v, rfl⟩
    · exact S.privateInteriors (he i) _ hi.1 hi.2.1 hi.2.2 hy.1 hy.2.1 hy.2.2
  · exact hy.1 (Or.inl (railBag_subset S kept v hx))

theorem vaneRegion_disjoint_hubs (M : FeasibleMould S hubs) (i : Fin 52) :
    Disjoint (vaneRegion M i) (range hubs) := by
  apply Set.disjoint_left.2
  intro x hx hh
  rcases hx with hx | hx
  · exact Set.disjoint_left.1 M.outside hh (S.interior_subset _ hx)
  · exact hx.1 (Or.inr hh)

private theorem singleton_connected (x : V) : (G.induce ({x} : Set V)).Connected := by
  let : Nonempty ↥({x} : Set V) := ⟨⟨x, rfl⟩⟩
  refine ⟨fun a b => ?_⟩
  have h : a = b := Subtype.ext (a.property.trans b.property.symm)
  exact h ▸ Reachable.rfl

variable (M : FeasibleMould S hubs) (kept : Set (Fin 52))

private noncomputable def bag (B : ∀ i : kept, VaneBag M i.val) : PinwheelVertex kept → Set V
  | .inl v => railBag S kept v
  | .inr (.inl i) => (B i).verts
  | .inr (.inr a) => {hubs a}

private theorem bag_disjoint (B : ∀ i : kept, VaneBag M i.val) :
    Pairwise (fun u v => Disjoint (bag M kept B u) (bag M kept B v)) := by
  have sh (a : Fin 2) : ({hubs a} : Set V) ⊆ range hubs := singleton_subset_iff.mpr (mem_range_self _)
  rintro (u | (u | u)) (v | (v | v)) h
  · exact railBags_disjoint S kept (fun h' => h (congrArg Sum.inl h'))
  · exact (rail_vane_disjoint M kept u v).mono_right (B v).located
  · exact M.outside.symm.mono (railBag_subset S kept u) (sh v)
  · exact ((rail_vane_disjoint M kept v u).mono_right (B u).located).symm
  · exact (vaneRegions_disjoint M (fun h' => h (congrArg (fun i => Sum.inr (Sum.inl i))
      (Subtype.ext h')))).mono (B u).located (B v).located
  · exact (vaneRegion_disjoint_hubs M u.val).mono (B u).located (sh v)
  · exact M.outside.mono (sh u) (railBag_subset S kept v)
  · exact (vaneRegion_disjoint_hubs M v.val).symm.mono (sh u) (B v).located
  · exact Set.disjoint_singleton.2 (hubs.injective.ne (fun h' => h (congrArg (fun a => Sum.inr
      (Sum.inr a)) h')))

private theorem bag_contact (B : ∀ i : kept, VaneBag M i.val) {u v : PinwheelVertex kept}
    (h : pinwheelRelation kept u v) :
    ∃ x ∈ bag M kept B u, ∃ y ∈ bag M kept B v, G.Adj x y := by
  rcases u with u | (i | a) <;> rcases v with v | (j | b) <;> try exact False.elim h
  · obtain ⟨e, he, rfl, rfl⟩ := h
    let p := S.path e
    exact ⟨p.penultimate, unmarked_prefix_subset S kept e he p.dropLast.end_mem_support,
      S.vertex e.finish, rail_root S kept e.finish, p.adj_penultimate (segment_not_nil S e)⟩
  · rcases h with rfl | rfl
    · exact ⟨_, rail_root S kept _, (B j).start⟩
    · exact ⟨_, rail_root S kept _, (B j).finish⟩
  · obtain ⟨x, hx, he⟩ := (B i).hub b
    exact ⟨x, hx, hubs b, rfl, he.symm⟩

/-- The hub branch sets are the original singletons. Dropping a vane
puts its rung back into the ladder without subdivision. -/
@[no_expose] noncomputable def modelOfVaneBags (B : ∀ i : kept, VaneBag M i.val) :
    MinorModel (pinwheel kept) G where
  bag := bag M kept B
  connected := by
    rintro (v | (i | a))
    · exact railBag_connected S kept v
    · exact (B i).connected
    · exact singleton_connected (hubs a)
  disjoint := bag_disjoint M kept B
  contact := by
    intro u v huv
    rcases huv.2 with h | h
    · exact bag_contact M kept B h
    · obtain ⟨y, hy, x, hx, hxy⟩ := bag_contact M kept B h
      exact ⟨x, hx, y, hy, hxy.symm⟩

theorem modelOfVaneBags_rail_root (B : ∀ i : kept, VaneBag M i.val) (v : LadderVertex) :
    S.vertex v ∈ (modelOfVaneBags M kept B).bag (.inl v) :=
  rail_root S kept v

theorem modelOfVaneBags_disjoint_exterior (B : ∀ i : kept, VaneBag M i.val)
    {D : Set V} (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (havoid : ∀ i : kept, Disjoint D (vaneRegion M i.val)) (u : PinwheelVertex kept) :
    Disjoint D ((modelOfVaneBags M kept B).bag u) := by
  rcases u with v | (i | a)
  · exact Set.disjoint_left.2 (fun _ hx hy => hD hx (Or.inl (railBag_subset S kept v hy)))
  · exact (havoid i).mono_right (B i).located
  · exact Set.disjoint_left.2 (fun _ hx hy => hD hx (Or.inr ⟨a, hy.symm⟩))

include M in
theorem exists_rooted_pinwheel_minor :
    ∃ N : MinorModel (pinwheel kept) G, ∀ a, N.bag (.inr (.inr a)) = {hubs a} := by
  classical
  exact ⟨modelOfVaneBags M kept (fun i => Classical.choice (exists_vaneBag M i.val)), fun _ => rfl⟩

include M in
/-- Express the minor in GraphMinor's multigraph API as well. -/
theorem pinwheel_isIsoMinor [Finite V] :
    GraphMinor.IsIsoMinor (Graph.ofSimpleGraph (pinwheel kept)) (Graph.ofSimpleGraph G) := by
  obtain ⟨N, _⟩ := exists_rooted_pinwheel_minor M kept
  let H : (⊤ : SimpleGraph V).Subgraph := SimpleGraph.toSubgraph G le_top
  let K (i : PinwheelVertex kept) := H.induce (N.bag i)
  rw [GraphMinor.GM01.ofSimpleGraph_eq_toGraph G]
  apply GraphMinor.GM01.isIsoMinor_ofSimpleGraph_of_connected_subgraphs (pinwheel kept)
    (Set.toFinite H.verts) K
  · exact fun i => ⟨fun _ _ => trivial, fun _ _ h => h.2.2⟩
  · intro i
    have heq : (K i).coe = G.induce (N.bag i) := by
      ext x y
      exact ⟨fun h => h.2.2, fun h => ⟨x.property, y.property, h⟩⟩
    exact Subgraph.connected_iff'.2 (heq ▸ N.connected i)
  · exact N.disjoint
  · exact N.contact

/-- An additional edge between the subdividing vertices of two rungs. -/
def pinwheelWithVaneChord (kept : Set (Fin 52)) (i j : kept) :
    SimpleGraph (PinwheelVertex kept) :=
  pinwheel kept ⊔ fromEdgeSet {s(Sum.inr (Sum.inl i), Sum.inr (Sum.inl j))}

/-- Absorb a connected connector prefix into a specified bag and use its
last edge as a new contact. All other branch sets are preserved. -/
theorem exists_minorModel_with_edge {W : Type} {H : SimpleGraph W}
    (N : MinorModel H G) (left right : W) {D : Set V}
    (hc : (G.induce D).Connected) (hmeet : (N.bag left ∩ D).Nonempty)
    (hdisj : ∀ ⦃v⦄, v ≠ left → Disjoint D (N.bag v))
    (htouch : ∃ x ∈ D, ∃ y ∈ N.bag right, G.Adj x y) :
    ∃ N' : MinorModel (H ⊔ fromEdgeSet {s(left, right)}) G,
      N'.bag left = N.bag left ∪ D ∧ ∀ v ≠ left, N'.bag v = N.bag v := by
  classical
  let A := Function.update N.bag left (N.bag left ∪ D)
  have hl : A left = N.bag left ∪ D := Function.update_self ..
  have hr {v : W} (hv : v ≠ left) : A v = N.bag v := Function.update_of_ne hv ..
  have hsub (v : W) : N.bag v ⊆ A v := by
    by_cases hv : v = left
    · subst v
      rw [hl]
      exact subset_union_left
    · rw [hr hv]
  have hpair : ∀ ⦃u v⦄, u ≠ v → Disjoint (A u) (A v) := by
    intro u v huv
    by_cases hu : u = left
    · subst u
      rw [hl, hr huv.symm, disjoint_union_left]
      exact ⟨N.disjoint huv, hdisj huv.symm⟩
    · by_cases hv : v = left
      · subst v
        rw [hr hu, hl, disjoint_union_right]
        exact ⟨N.disjoint huv, (hdisj hu).symm⟩
      · rw [hr hu, hr hv]
        exact N.disjoint huv
  refine ⟨⟨A, ?_, hpair, ?_⟩, hl, fun _ hv => hr hv⟩
  · intro v
    by_cases hv : v = left
    · subst v
      rw [hl]
      exact induce_union_connected (N.connected left).preconnected hc.preconnected hmeet
    · rw [hr hv]
      exact N.connected v
  · intro u v huv
    rcases huv with huv | huv
    · obtain ⟨x, hx, y, hy, hxy⟩ := N.contact huv
      exact ⟨x, hsub u hx, y, hsub v hy, hxy⟩
    · have he : s(u, v) = s(left, right) := huv.1
      obtain ⟨x, hx, y, hy, hxy⟩ := htouch
      have hx' : x ∈ A left := hl ▸ Or.inr hx
      have hy' : y ∈ A right := hsub right hy
      rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨x, hx', y, hy', hxy⟩
      · exact ⟨y, hy', x, hx', hxy.symm⟩

/-- The prefix of a connector is absorbed into its first vane branch
set. Its last edge supplies the extra contact to the second vane. -/
theorem chord_minor_of_connector (B : ∀ i : kept, VaneBag M i.val) (i j : kept)
    {D : Set V} (hc : (G.induce D).Connected) (hD : D ⊆ (S.carrier.verts ∪ range hubs)ᶜ)
    (hmeet : ((B i).verts ∩ D).Nonempty)
    (havoid : ∀ k : kept, k ≠ i → Disjoint D (B k).verts)
    (htouch : ∃ x ∈ D, ∃ y ∈ (B j).verts, G.Adj x y) :
    IsMinor (pinwheelWithVaneChord kept i j) G := by
  let N := modelOfVaneBags M kept B
  let left : PinwheelVertex kept := .inr (.inl i)
  let right : PinwheelVertex kept := .inr (.inl j)
  have hdisj {v : PinwheelVertex kept} (hv : v ≠ left) : Disjoint D (N.bag v) := by
    rcases v with v | (k | a)
    · exact Set.disjoint_left.2 (fun _ hx hy => hD hx (Or.inl (railBag_subset S kept v hy)))
    · exact havoid k (fun e => hv (congrArg (fun k => Sum.inr (Sum.inl k)) e))
    · exact Set.disjoint_left.2 (fun _ hx hy => hD hx (Or.inr ⟨a, hy.symm⟩))
  obtain ⟨N', _, _⟩ := exists_minorModel_with_edge N left right hc hmeet (fun _ hv => hdisj hv) htouch
  exact ⟨N'⟩

end Paper2.ExtNT2016
