import BipartiteContractibility.Defs
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finite.Prod
import Mathlib.Data.Finite.Sum
import Mathlib.Tactic.FinCases

namespace BipartiteContractibility

open SimpleGraph

universe u v
variable {T : Type u} {V : Type v}

/-- Four distinct endpoints of two demand edges. -/
def IndependentEnds (i j k l : T) : Prop :=
  i ≠ k ∧ i ≠ l ∧ j ≠ k ∧ j ≠ l

/-- The intended independent-disjointness hypothesis for an integral unit flow. -/
structure IndependentFlow (H : SimpleGraph T) (G : SimpleGraph V) (r : T ↪ V) where
  path : ∀ ⦃i j⦄, H.Adj i j → G.Walk (r i) (r j)
  isPath : ∀ ⦃i j⦄ (h : H.Adj i j), (path h).IsPath
  disjoint : ∀ ⦃i j k l⦄ (e : H.Adj i j) (f : H.Adj k l),
    IndependentEnds i j k l →
      Disjoint {x | x ∈ (path e).support} {x | x ∈ (path f).support}

/-- Minimum degree at least two, expressed by two distinct neighbours at every vertex. -/
def TwoNeighbours (H : SimpleGraph T) : Prop :=
  ∀ v, ∃ a b, a ≠ b ∧ H.Adj v a ∧ H.Adj v b

theorem twoNeighbours_iff_degree_ge_two (H : SimpleGraph T)
    [∀ v, Fintype (H.neighborSet v)] : TwoNeighbours H ↔ ∀ v, 2 ≤ H.degree v := by
  classical
  unfold TwoNeighbours
  refine forall_congr' (fun v => ?_)
  change (∃ a b, a ≠ b ∧ H.Adj v a ∧ H.Adj v b) ↔ 1 < (H.neighborFinset v).card
  simp only [Finset.one_lt_card_iff, SimpleGraph.mem_neighborFinset]
  exact exists_congr (fun _ => exists_congr (fun _ => by tauto))

def Scheme.toIndependentFlow {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (s : Scheme H G r) : IndependentFlow H G r where
  path := s.path
  isPath := s.isPath
  disjoint := by
    intro i j k l e f he
    refine Set.disjoint_left.mpr ?_
    intro x hxe hxf
    obtain ⟨a, ha⟩ := s.common_end x ⟨i, j, e, hxe⟩
    rcases ha i j e hxe with rfl | rfl <;> rcases ha k l f hxf with h | h
    · exact he.1 h
    · exact he.2.1 h
    · exact he.2.2.1 h
    · exact he.2.2.2 h

private theorem Bipartition.no_triangle {H : SimpleGraph T} {side : T → Bool}
    (hside : Bipartition H side) {i j k : T} (e : H.Adj i j) (f : H.Adj i k) (g : H.Adj j k) :
    False := by
  have hij := hside e
  have hik := hside f
  have hjk := hside g
  cases hi : side i <;> cases hj : side j <;> cases hk : side k <;> simp_all

private theorem IndependentFlow.incident_of_intersection {H : SimpleGraph T} {G : SimpleGraph V}
    {r : T ↪ V} (F : IndependentFlow H G r) {i j k l : T} (e : H.Adj i j) (f : H.Adj k l)
    {x : V} (hxe : x ∈ (F.path e).support) (hxf : x ∈ (F.path f).support) :
    i = k ∨ i = l ∨ j = k ∨ j = l := by
  by_contra! h
  exact Set.disjoint_left.mp (F.disjoint e f h) hxe hxf

private theorem other_end_of_incident {H : SimpleGraph T} {a b i j : T} (e : H.Adj i j)
    (hb : b ≠ i ∧ b ≠ j) (h : a = i ∨ a = j ∨ b = i ∨ b = j) :
    ∃ c, H.Adj a c ∧ c ≠ b ∧ ((a = i ∧ c = j) ∨ (a = j ∧ c = i)) := by
  rcases h with rfl | rfl | h | h
  · exact ⟨j, e, Ne.symm hb.2, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨i, H.symm e, Ne.symm hb.1, Or.inr ⟨rfl, rfl⟩⟩
  · exact (hb.1 h).elim
  · exact (hb.2 h).elim

private theorem IndependentFlow.common_end_of_bipartition {H : SimpleGraph T} {G : SimpleGraph V}
    {r : T ↪ V} (F : IndependentFlow H G r) {side : T → Bool} (hs : Bipartition H side)
    (x : V) (hx : ∃ (i j : T) (h : H.Adj i j), x ∈ (F.path h).support) :
    ∃ a, ∀ (i j : T) (h : H.Adj i j), x ∈ (F.path h).support → a = i ∨ a = j := by
  classical
  obtain ⟨a, b, hab, hxab⟩ := hx
  by_cases ha : ∀ (i j : T) (h : H.Adj i j), x ∈ (F.path h).support → a = i ∨ a = j
  · exact ⟨a, ha⟩
  push_neg at ha
  obtain ⟨k, l, hkl, hxkl, hav⟩ := ha
  refine ⟨b, ?_⟩
  intro i j hij hxij
  by_contra! hbv
  obtain ⟨c, hac, hcb, hc⟩ := other_end_of_incident hij hbv
    (F.incident_of_intersection hab hij hxab hxij)
  have hs' : b = k ∨ b = l ∨ a = k ∨ a = l := by
    rcases F.incident_of_intersection hab hkl hxab hxkl with h | h | h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  obtain ⟨d, hbd, hda, hd⟩ := other_end_of_incident hkl hav hs'
  have hcd : c ≠ d := fun h => hs.no_triangle hab hac (h ▸ hbd)
  have hab' := H.ne_of_adj hab
  have had := hda.symm
  have he : IndependentEnds i j k l := by
    rcases hc with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hd with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      exact ⟨by assumption, by assumption, by assumption, by assumption⟩
  exact Set.disjoint_left.mp (F.disjoint hij hkl he) hxij hxkl

private theorem IndependentFlow.root_ends_of_twoNeighbours {H : SimpleGraph T}
    {G : SimpleGraph V} {r : T ↪ V} (F : IndependentFlow H G r) {side : T → Bool}
    (hs : Bipartition H side) (hd : TwoNeighbours H) {i j v : T} (h : H.Adj i j)
    (hx : r v ∈ (F.path h).support) : v = i ∨ v = j := by
  by_contra! hv
  have hout : ∃ w, H.Adj v w ∧ w ≠ i ∧ w ≠ j := by
    obtain ⟨a, b, hab, hva, hvb⟩ := hd v
    by_cases ha : a ≠ i ∧ a ≠ j
    · exact ⟨a, hva, ha⟩
    by_cases hb : b ≠ i ∧ b ≠ j
    · exact ⟨b, hvb, hb⟩
    have ha' : a = i ∨ a = j := (em (a = i)).imp_right (fun h => not_not.mp (fun h' => ha ⟨h, h'⟩))
    have hb' : b = i ∨ b = j := (em (b = i)).imp_right (fun h => not_not.mp (fun h' => hb ⟨h, h'⟩))
    exfalso
    rcases ha' with rfl | rfl <;> rcases hb' with rfl | rfl
    · exact hab rfl
    · exact hs.no_triangle h (H.symm hva) (H.symm hvb)
    · exact hs.no_triangle h (H.symm hvb) (H.symm hva)
    · exact hab rfl
  obtain ⟨w, hvw, hwi, hwj⟩ := hout
  exact Set.disjoint_left.mp (F.disjoint hvw h ⟨hv.1, hv.2, hwi, hwj⟩)
    (F.path hvw).start_mem_support hx

/-- Pairwise disjointness of paths for independent demands gives a scheme under
    the two-neighbour hypothesis. -/
def IndependentFlow.toScheme {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (F : IndependentFlow H G r) {side : T → Bool} (hs : Bipartition H side)
    (hd : TwoNeighbours H) : Scheme H G r where
  path := F.path
  isPath := F.isPath
  root_ends := fun {_ _ _} h hx => F.root_ends_of_twoNeighbours hs hd h hx
  common_end := F.common_end_of_bipartition hs

theorem bipartite_flow_of_contractible {H : SimpleGraph T} {G : SimpleGraph V} [Finite V]
    {r : T ↪ V} (hH : Contractible.{u,v} H) {side : T → Bool} (hs : Bipartition H side)
    (hd : TwoNeighbours H) (F : IndependentFlow H G r) :
    Nonempty (RootedModel H G r) :=
  hH (F.toScheme hs hd)

/-- Attach a four-cycle at each prescribed root, with three private new vertices. -/
def addPrivateCycles (G : SimpleGraph V) (r : T ↪ V) : SimpleGraph (V ⊕ T × Fin 3) where
  Adj
    | .inl x, .inl y => G.Adj x y
    | .inl x, .inr (i, k) => x = r i ∧ k ≠ 1
    | .inr (i, k), .inl x => x = r i ∧ k ≠ 1
    | .inr (i, k), .inr (j, l) => i = j ∧ (k.val + 1 = l.val ∨ l.val + 1 = k.val)
  symm := by
    intro x y h
    cases x <;> cases y
    · exact G.symm h
    · exact h
    · exact h
    · exact ⟨h.1.symm, h.2.symm⟩
  loopless := by
    intro x h
    cases x with
    | inl x => exact G.loopless x h
    | inr x =>
      have hx := h.2
      omega

abbrev addDemandCycles (H : SimpleGraph T) : SimpleGraph (T ⊕ T × Fin 3) :=
  addPrivateCycles H (Function.Embedding.refl T)

def cycleRoots (r : T ↪ V) : (T ⊕ T × Fin 3) ↪ (V ⊕ T × Fin 3) :=
  r.sumMap (Function.Embedding.refl _)

@[simp] theorem cycleRoots_inl (r : T ↪ V) (i : T) :
    cycleRoots r (.inl i) = .inl (r i) := rfl

@[simp] theorem cycleRoots_inr (r : T ↪ V) (i : T × Fin 3) :
    cycleRoots r (.inr i) = .inr i := rfl

def cycleSide (side : T → Bool) : (T ⊕ T × Fin 3) → Bool
  | .inl i => side i
  | .inr (i, k) => if k = 1 then side i else !side i

theorem addDemandCycles_bipartition {H : SimpleGraph T} {side : T → Bool}
    (hs : Bipartition H side) : Bipartition (addDemandCycles H) (cycleSide side) := by
  intro i j h
  rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
  · exact hs h
  · change i = j ∧ l ≠ 1 at h
    obtain ⟨rfl, hl⟩ := h
    simp [cycleSide, hl]
  · change j = i ∧ k ≠ 1 at h
    obtain ⟨rfl, hk⟩ := h
    simp [cycleSide, hk]
  · change i = j ∧ (k.val + 1 = l.val ∨ l.val + 1 = k.val) at h
    obtain ⟨rfl, hkl⟩ := h
    fin_cases k <;> fin_cases l <;> simp [cycleSide] at hkl ⊢

theorem addDemandCycles_twoNeighbours (H : SimpleGraph T) : TwoNeighbours (addDemandCycles H) := by
  rintro (i | ⟨i, k⟩)
  · exact ⟨.inr (i, 0), .inr (i, 2), by simp,
      ⟨rfl, by decide⟩, ⟨rfl, by decide⟩⟩
  by_cases hk : k = 1
  · subst k
    exact ⟨.inr (i, 0), .inr (i, 2), by simp,
      ⟨rfl, Or.inr rfl⟩, ⟨rfl, Or.inl rfl⟩⟩
  · refine ⟨.inl i, .inr (i, 1), by simp, ⟨rfl, hk⟩, ⟨rfl, ?_⟩⟩
    have hne : k.val ≠ 1 := fun h => hk (Fin.ext h)
    omega

private def inlHom (G : SimpleGraph V) (r : T ↪ V) : G →g addPrivateCycles G r where
  toFun := Sum.inl
  map_rel' := fun h => h

private def cycleWalk {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (s : Scheme H G r) (i j : T ⊕ T × Fin 3) (h : (addDemandCycles H).Adj i j) :
    (addPrivateCycles G r).Walk (cycleRoots r i) (cycleRoots r j) :=
  match i, j with
  | .inl _, .inl _ => (s.path h).map (inlHom G r)
  | .inl i, .inr (j, k) =>
    (show (addPrivateCycles G r).Adj (.inl (r i)) (.inr (j, k)) from
      ⟨congrArg r h.1, h.2⟩).toWalk
  | .inr (i, k), .inl j =>
    (show (addPrivateCycles G r).Adj (.inr (i, k)) (.inl (r j)) from
      ⟨congrArg r h.1, h.2⟩).toWalk
  | .inr (i, k), .inr (j, l) =>
    (show (addPrivateCycles G r).Adj (.inr (i, k)) (.inr (j, l)) from h).toWalk

private theorem cycleWalk_isPath {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (s : Scheme H G r) (i j : T ⊕ T × Fin 3) (h : (addDemandCycles H).Adj i j) :
    (cycleWalk s i j h).IsPath := by
  rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
  · exact Walk.map_isPath_of_injective Sum.inl_injective (s.isPath h)
  · simp [cycleWalk, Adj.toWalk]
  · simp [cycleWalk, Adj.toWalk]
  · have hij := (addDemandCycles H).ne_of_adj h
    simp [cycleWalk, Adj.toWalk, Walk.isPath_def] at *
    exact hij

private theorem mem_cycleWalk {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (s : Scheme H G r) {i j : T ⊕ T × Fin 3} (h : (addDemandCycles H).Adj i j)
    {x : V ⊕ T × Fin 3} (hx : x ∈ (cycleWalk s i j h).support) :
    (∃ (i' j' : T) (h' : H.Adj i' j') (y : V), i = Sum.inl i' ∧ j = Sum.inl j' ∧ x = Sum.inl y ∧
      y ∈ (s.path h').support) ∨ x = cycleRoots r i ∨ x = cycleRoots r j := by
  rcases i with i | ⟨i, k⟩ <;> rcases j with j | ⟨j, l⟩
  · simp only [cycleWalk, Walk.support_map, List.mem_map] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    exact Or.inl ⟨i, j, h, y, rfl, rfl, hxy.symm, hy⟩
  · exact Or.inr (by simpa [cycleWalk, Adj.toWalk] using hx)
  · exact Or.inr (by simpa [cycleWalk, Adj.toWalk] using hx)
  · exact Or.inr (by simpa [cycleWalk, Adj.toWalk] using hx)

private theorem cycleWalk_root_ends {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (s : Scheme H G r) {i j k : T ⊕ T × Fin 3} (h : (addDemandCycles H).Adj i j)
    (hx : cycleRoots r k ∈ (cycleWalk s i j h).support) : k = i ∨ k = j := by
  rcases mem_cycleWalk s h hx with ⟨i', j', h', y, rfl, rfl, hky, hy⟩ | hki | hkj
  · cases k with
    | inl k =>
      have hk : r k = y := Sum.inl.inj hky
      rcases s.root_ends (k := k) h' (hk.symm ▸ hy) with hk' | hk'
      · exact Or.inl (congrArg Sum.inl hk')
      · exact Or.inr (congrArg Sum.inl hk')
    | inr k => cases hky
  · exact Or.inl ((cycleRoots r).injective hki)
  · exact Or.inr ((cycleRoots r).injective hkj)

/-- The old walks stay in the original graph; every private-cycle walk is a single edge. -/
def Scheme.addPrivateCycles {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (s : Scheme H G r) : Scheme (addDemandCycles H) (addPrivateCycles G r) (cycleRoots r) where
  path := fun {i j} h => cycleWalk s i j h
  isPath := fun {i j} h => cycleWalk_isPath s i j h
  root_ends := fun {_ _ _} h hx => cycleWalk_root_ends s h hx
  common_end := by
    intro x hx
    by_cases hroot : x ∈ Set.range (cycleRoots r)
    · obtain ⟨k, rfl⟩ := hroot
      exact ⟨k, fun i j h hx => cycleWalk_root_ends (i := i) (j := j) s h hx⟩
    have originalVisit : ∀ {i j} (h : (addDemandCycles H).Adj i j),
        x ∈ (cycleWalk s i j h).support →
        ∃ (i' j' : T) (h' : H.Adj i' j') (y : V), i = Sum.inl i' ∧ j = Sum.inl j' ∧ x = Sum.inl y ∧
          y ∈ (s.path h').support := by
      intro i j h hx
      rcases mem_cycleWalk s h hx with hold | hi | hj
      · exact hold
      · exact (hroot ⟨i, hi.symm⟩).elim
      · exact (hroot ⟨j, hj.symm⟩).elim
    obtain ⟨i, j, h, hv⟩ := hx
    obtain ⟨i', j', h', y, _, _, rfl, hy⟩ := originalVisit h hv
    obtain ⟨k, hk⟩ := s.common_end y ⟨i', j', h', hy⟩
    refine ⟨Sum.inl k, fun i j h hx => ?_⟩
    obtain ⟨i', j', h', z, rfl, rfl, hz, hzs⟩ := originalVisit h hx
    cases Sum.inl.inj hz
    rcases hk i' j' h' hzs with hk' | hk'
    · exact Or.inl (congrArg Sum.inl hk')
    · exact Or.inr (congrArg Sum.inl hk')

private theorem original_of_mem_old_bag {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (M : RootedModel (addDemandCycles H) (addPrivateCycles G r) (cycleRoots r))
    {i : T} {x : V ⊕ T × Fin 3} (hx : x ∈ M.bag (.inl i)) : ∃ y, x = Sum.inl y := by
  cases x with
  | inl x => exact ⟨x, rfl⟩
  | inr x =>
    exact (Set.disjoint_left.mp (M.disjoint (show Sum.inl i ≠ Sum.inr x by simp)) hx
      (M.root_mem (.inr x))).elim

private theorem restrictCycleWalk {G : SimpleGraph V} {r : T ↪ V}
    {x y : V ⊕ T × Fin 3} (p : (addPrivateCycles G r).Walk x y)
    (h : ∀ z ∈ p.support, ∃ w, z = Sum.inl w) :
    ∃ (a b : V) (q : G.Walk a b), x = Sum.inl a ∧ y = Sum.inl b ∧
      ∀ z ∈ q.support, Sum.inl z ∈ p.support := by
  induction p with
  | @nil x =>
    obtain ⟨a, rfl⟩ := h x (by simp)
    exact ⟨a, a, .nil, rfl, rfl, fun z hz => by simpa using hz⟩
  | @cons x y z e p ih =>
    obtain ⟨a, rfl⟩ := h x (Walk.cons e p).start_mem_support
    obtain ⟨b, c, q, rfl, rfl, hq⟩ := ih (fun w hw => h w (List.mem_cons_of_mem _ hw))
    refine ⟨a, c, .cons e q, rfl, rfl, fun w hw => ?_⟩
    simp only [Walk.support_cons, List.mem_cons] at hw ⊢
    exact hw.imp (congrArg Sum.inl) (hq w)

/-- All added host vertices are prescribed roots, so the old branch sets stay in the
    original graph. -/
def RootedModel.restrictPrivateCycles {H : SimpleGraph T} {G : SimpleGraph V} {r : T ↪ V}
    (M : RootedModel (addDemandCycles H) (addPrivateCycles G r) (cycleRoots r)) :
    RootedModel H G r where
  bag i := Sum.inl ⁻¹' M.bag (.inl i)
  root_mem i := M.root_mem (.inl i)
  nonempty i := ⟨r i, M.root_mem (.inl i)⟩
  connected i := by
    intro u v hu hv
    obtain ⟨p, hp⟩ := M.connected (.inl i) hu hv
    obtain ⟨a, b, q, ha, hb, hq⟩ :=
      restrictCycleWalk p (fun z hz => original_of_mem_old_bag M (hp z hz))
    cases Sum.inl.inj ha
    cases Sum.inl.inj hb
    exact ⟨q, fun z hz => hp _ (hq z hz)⟩
  disjoint := by
    intro i j hij
    exact Set.disjoint_left.mpr (fun _ hx hy =>
      Set.disjoint_left.mp (M.disjoint (fun h => hij (Sum.inl.inj h))) hx hy)
  adjacent := by
    intro i j h
    obtain ⟨x, hx, y, hy, hxy⟩ := M.adjacent (i := .inl i) (j := .inl j) h
    obtain ⟨a, rfl⟩ := original_of_mem_old_bag M hx
    obtain ⟨b, rfl⟩ := original_of_mem_old_bag M hy
    exact ⟨a, hx, b, hy, hxy⟩

/-- The rooted bipartite-flow assertion for all finite demands and hosts at the given
    universe levels. -/
def BipartiteFlowProperty : Prop :=
  ∀ {T : Type u} [Finite T] {H : SimpleGraph T} {side : T → Bool},
    Bipartition H side → TwoNeighbours H →
    ∀ {V : Type v} [Finite V] {G : SimpleGraph V} {r : T ↪ V},
      IndependentFlow H G r → Nonempty (RootedModel H G r)

/-- Corollary 4.1 implies contractibility for all finite bipartite demands via
    private four-cycle augmentation. -/
theorem private_four_cycle_reduction {H : SimpleGraph T} [Finite T] {side : T → Bool}
    (hflow : BipartiteFlowProperty.{u, max u v}) (hs : Bipartition H side) :
    Contractible.{u,v} H := by
  intro V instV G r s
  obtain ⟨M⟩ := hflow (addDemandCycles_bipartition hs) (addDemandCycles_twoNeighbours H)
    s.addPrivateCycles.toIndependentFlow
  exact ⟨M.restrictPrivateCycles⟩

theorem bipartite_flow_iff_bipartite_contractibility :
    BipartiteFlowProperty.{u,u} ↔
      ∀ {T : Type u} [Finite T] {H : SimpleGraph T} {side : T → Bool},
        Bipartition H side → Contractible.{u,u} H := by
  constructor
  · intro h T _ H side hs
    exact private_four_cycle_reduction h hs
  · intro h T _ H side hs hd V _ G r F
    exact bipartite_flow_of_contractible (h hs) hs hd F

end BipartiteContractibility
