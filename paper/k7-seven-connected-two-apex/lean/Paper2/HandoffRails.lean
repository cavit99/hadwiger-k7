module

public import Paper2.Handoff

@[expose] public section

namespace Paper2.Handoff

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- The intervals occupied by the sixteen ports on the two protected
rails. They are listed in rail order, with the first rail first at each
of the eight positions. -/
structure RailPorts (G : SimpleGraph V) where
  first : Fin 2 → V
  last : Fin 2 → V
  rail : ∀ r, G.Walk (first r) (last r)
  isPath : ∀ r, (rail r).IsPath
  disjoint : Pairwise fun r s => Disjoint {x | x ∈ (rail r).support} {x | x ∈ (rail s).support}
  lo : Fin 8 → Fin 2 → ℕ
  hi : Fin 8 → Fin 2 → ℕ
  orders : ∀ k r, lo k r ≤ hi k r
  within : ∀ k r, hi k r ≤ (rail r).length
  gaps : ∀ ⦃j k⦄, j < k → ∀ r, hi j r < lo k r

namespace RailPorts

variable (P : RailPorts G)

def support (k : Fin 8) (r : Fin 2) : Set V :=
  {x | x ∈ (((P.rail r).drop (P.lo k r)).take (P.hi k r - P.lo k r)).support}

theorem support_connected (k : Fin 8) (r : Fin 2) :
    (G.induce (P.support k r)).Connected :=
  (((P.rail r).drop _).take _).connected_induce_support

theorem lo_mem (k : Fin 8) (r : Fin 2) : (P.rail r).getVert (P.lo k r) ∈ P.support k r :=
  (((P.rail r).drop _).take _).start_mem_support

theorem hi_mem (k : Fin 8) (r : Fin 2) : (P.rail r).getVert (P.hi k r) ∈ P.support k r := by
  have h := (((P.rail r).drop (P.lo k r)).take (P.hi k r - P.lo k r)).end_mem_support
  have he : ((P.rail r).drop (P.lo k r)).getVert (P.hi k r - P.lo k r) =
      (P.rail r).getVert (P.hi k r) := by
    rw [Walk.drop_getVert, Nat.add_sub_of_le (P.orders k r)]
  exact he ▸ (show _ ∈ P.support k r from h)

theorem support_position (k : Fin 8) (r : Fin 2) {x : V} (hx : x ∈ P.support k r) :
    ∃ i, (P.rail r).getVert i = x ∧ P.lo k r ≤ i ∧ i ≤ P.hi k r := by
  obtain ⟨j, hj, _⟩ := Walk.mem_support_iff_exists_getVert.1 hx
  rw [Walk.take_getVert, Walk.drop_getVert] at hj
  have hbound := Nat.min_le_left (P.hi k r - P.lo k r) j
  have horder := P.orders k r
  exact ⟨_, hj, by omega, by omega⟩

theorem support_subset_rail (k : Fin 8) (r : Fin 2) :
    P.support k r ⊆ {x | x ∈ (P.rail r).support} := by
  intro x hx
  obtain ⟨i, hi, _, _⟩ := P.support_position k r hx
  rw [← hi]
  exact (P.rail r).getVert_mem_support i

theorem support_disjoint {j k : Fin 8} {r s : Fin 2}
    (hne : j ≠ k ∨ r ≠ s) : Disjoint (P.support j r) (P.support k s) := by
  by_cases hrs : r = s
  · subst s
    apply Set.disjoint_left.2
    intro x hx hy
    obtain ⟨a, ha, hja, haj⟩ := P.support_position j r hx
    obtain ⟨b, hb, hkb, hbk⟩ := P.support_position k r hy
    have eq := (P.isPath r).getVert_injOn (haj.trans (P.within j r))
      (hbk.trans (P.within k r)) (ha.trans hb.symm)
    rcases lt_or_gt_of_ne (hne.resolve_right (fun h => h rfl)) with h | h
    · have g := P.gaps h r
      omega
    · have g := P.gaps h r
      omega
  · exact (P.disjoint hrs).mono (P.support_subset_rail j r) (P.support_subset_rail k s)

/-- The slot and rail of a non-hub vertex of the handoff mould. -/
def slot (i : Fin 17) (hi : i.val < 16) : Fin 8 :=
  ⟨i.val / 2, by omega⟩

def side (i : Fin 17) : Fin 2 :=
  ⟨i.val % 2, by omega⟩

noncomputable def region (hub : Set V) (i : Fin 17) : Set V :=
  if hi : i.val < 16 then P.support (slot i hi) (side i) else hub

theorem region_connected {hub : Set V} (hconn : (G.induce hub).Connected) (i : Fin 17) :
    (G.induce (P.region hub i)).Connected := by
  classical
  by_cases hi : i.val < 16
  · rw [region, dite_eq_left hi]
    exact P.support_connected (slot i hi) (side i)
  · rw [region, dite_eq_right hi]
    exact hconn

theorem region_disjoint {hub : Set V}
    (havoid : ∀ r, Disjoint {x | x ∈ (P.rail r).support} hub) :
    Pairwise fun i j => Disjoint (P.region hub i) (P.region hub j) := by
  classical
  intro i j hne
  by_cases hi : i.val < 16 <;> by_cases hj : j.val < 16
  · rw [region, region, dite_eq_left hi, dite_eq_left hj]
    apply P.support_disjoint
    by_contra! h
    have h₁ := congrArg Fin.val h.1
    have h₂ := congrArg Fin.val h.2
    change i.val / 2 = j.val / 2 at h₁
    change i.val % 2 = j.val % 2 at h₂
    exact hne (Fin.ext (by omega))
  · rw [region, region, dite_eq_left hi, dite_eq_right hj]
    exact (havoid _).mono_left (P.support_subset_rail _ _)
  · rw [region, region, dite_eq_right hi, dite_eq_left hj]
    exact ((havoid _).mono_left (P.support_subset_rail _ _)).symm
  · exact (hne (Fin.ext (by have := i.isLt; have := j.isLt; omega))).elim

end RailPorts

/-- Edges that go straight along one rail at a handoff or at the final
unswapped pair of ports. -/
def straightEdges (crossed : Bool) : List (Fin 17 × Fin 17) :=
  [(2, 4), (3, 5), (6, 8), (7, 9), (10, 12), (11, 13)] ++
    if crossed then [] else [(12, 14), (13, 15)]

private theorem straight_vertices (crossed : Bool) (i j : Fin 17)
    (h : (i, j) ∈ straightEdges crossed) :
    i.val < 16 ∧ j.val < 16 ∧ RailPorts.side i = RailPorts.side j := by
  revert crossed i j
  decide

/-- A straight arm of a handoff is a literal rail edge. This uses the
chosen port endpoint and the next port start, so it consumes no interior
vertices of any routed cross, rung, contact, or return. -/
theorem RailPorts.straight_path (P : RailPorts G) {hub : Set V} {crossed : Bool}
    {i j : Fin 17} (hst : (i, j) ∈ straightEdges crossed)
    (hgap : ∀ (hi : i.val < 16) (hj : j.val < 16),
      P.hi (slot i hi) (side i) + 1 = P.lo (slot j hj) (side j)) :
    ∃ p : ConnectingPath G (P.region hub i) (P.region hub j), p.interior = ∅ := by
  obtain ⟨hi, hj, hside⟩ := straight_vertices crossed i j hst
  have hlen := (P.orders (slot j hj) (side j)).trans (P.within (slot j hj) (side j))
  rw [← hgap hi hj, ← hside] at hlen
  have adj := (P.rail (side i)).adj_getVert_succ (Nat.lt_of_succ_le hlen)
  let u := (P.rail (side i)).getVert (P.hi (slot i hi) (side i))
  let v := (P.rail (side j)).getVert (P.lo (slot j hj) (side j))
  have edge : G.Adj u v := by
    dsimp [u, v]
    rw [← hgap hi hj, ← hside]
    exact adj
  have hu : u ∈ P.region hub i := by rw [region, dite_eq_left hi]; exact P.hi_mem _ _
  have hv : v ∈ P.region hub j := by rw [region, dite_eq_left hj]; exact P.lo_mem _ _
  refine ⟨⟨u, v, hu, hv, edge.toWalk, edge.isPath_toWalk⟩, ?_⟩
  apply Set.eq_empty_of_forall_notMem
  rintro z ⟨hz, hzu, hzv⟩
  change z ∈ [u, v] at hz
  exact (List.mem_cons.1 hz).elim hzu (fun h => hzv (List.mem_singleton.1 h))

/-- Assemble the three handoffs on two actual rail paths. The straight
handoff edges are generated from rail order. The remaining edges come
from the crossing, rung, seventh-bag and return paths. -/
theorem RailPorts.hasK7Minor (P : RailPorts G) {hub : Set V} {crossed : Bool}
    (hHub : (G.induce hub).Connected)
    (hAvoid : ∀ r, Disjoint {x | x ∈ (P.rail r).support} hub)
    (hgap : ∀ i j, (i, j) ∈ straightEdges crossed →
      ∀ (hi : i.val < 16) (hj : j.val < 16),
        P.hi (slot i hi) (side i) + 1 = P.lo (slot j hj) (side j))
    (path : ∀ ⦃i j⦄, i < j → (graph crossed).Adj i j → (i, j) ∉ straightEdges crossed →
      ConnectingPath G (P.region hub i) (P.region hub j))
    (clean : ∀ ⦃i j⦄ (hij : i < j) (h : (graph crossed).Adj i j) (hs : (i, j) ∉ straightEdges crossed)
      (k : Fin 17), Disjoint (path hij h hs).interior (P.region hub k))
    (independent : ∀ ⦃i j k l⦄ (hij : i < j) (hkl : k < l)
      (h : (graph crossed).Adj i j) (h' : (graph crossed).Adj k l)
      (hs : (i, j) ∉ straightEdges crossed) (hs' : (k, l) ∉ straightEdges crossed), i ≠ k →
        Disjoint (path hij h hs).interior (path hkl h' hs').interior) :
    HasK7Minor G := by
  classical
  have straight {i j : Fin 17} (hs : (i, j) ∈ straightEdges crossed) :=
    P.straight_path (hub := hub) hs (hgap i j hs)
  let routes ⦃i j : Fin 17⦄ (hij : i < j) (h : (graph crossed).Adj i j) :=
    if hs : (i, j) ∈ straightEdges crossed then (straight hs).choose else path hij h hs
  have route_straight {i j : Fin 17} (hij : i < j) (h : (graph crossed).Adj i j)
      (hs : (i, j) ∈ straightEdges crossed) : (routes hij h).interior = ∅ := by
    change (if ht : (i, j) ∈ straightEdges crossed then (straight ht).choose
      else path hij h ht).interior = ∅
    rw [dite_eq_left hs]
    exact (straight hs).choose_spec
  have route_other {i j : Fin 17} (hij : i < j) (h : (graph crossed).Adj i j)
      (hs : (i, j) ∉ straightEdges crossed) : routes hij h = path hij h hs := by
    change (if ht : (i, j) ∈ straightEdges crossed then (straight ht).choose else path hij h ht) = _
    exact dite_eq_right hs
  refine hasK7Minor_of_routes (c := crossed) {
    region := P.region hub
    connected := P.region_connected hHub
    disjoint := P.region_disjoint hAvoid
    path := routes
    clean := ?_
    independent := ?_ }
  · intro i j hij h k
    by_cases hs : (i, j) ∈ straightEdges crossed
    · rw [route_straight hij h hs]
      simp
    · rw [route_other hij h hs]
      exact clean hij h hs k
  · intro i j k l hij hkl h h' hn
    by_cases hs : (i, j) ∈ straightEdges crossed
    · rw [route_straight hij h hs]
      simp
    · rw [route_other hij h hs]
      by_cases ht : (k, l) ∈ straightEdges crossed
      · rw [route_straight hkl h' ht]
        simp
      · rw [route_other hkl h' ht]
        exact independent hij hkl h h' hs ht hn

end Paper2.Handoff
