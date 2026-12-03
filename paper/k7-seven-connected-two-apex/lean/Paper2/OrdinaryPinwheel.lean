module

public import Paper2.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

/-! The ordinary two-pinwheel case of Theorem 5.7. The literature statement
is Norin–Thomas (10.2) at two hubs. The construction below uses the
interior-attachment alternative in the definition of feasibility before
(9.1), including links with a common off-ladder part on the same rung.
-/

@[expose] public section

namespace Paper2.OrdinaryPinwheel

open SimpleGraph Set

abbrev LadderVertex := Fin 2 × Fin 104

/-- Each rim edge has its cyclic orientation. Rungs run from rim zero to rim one. -/
inductive LadderEdge where
  | rim (side : Fin 2) (i : Fin 104)
  | rung (i : Fin 104)
  deriving DecidableEq

def LadderEdge.start : LadderEdge → LadderVertex
  | .rim s i => (s, i)
  | .rung i => (0, i)

def LadderEdge.finish : LadderEdge → LadderVertex
  | .rim s i => (s, i + 1)
  | .rung i => (1, i)

/-- Rungs numbered 2, 4, …, 104 when starting the count at one. -/
def markedRung (i : Fin 52) : LadderEdge := .rung ⟨2 * i.val + 1, by omega⟩

variable {V : Type} {G : SimpleGraph V}

/-- A homeomorphic embedding of the 104-rung circular ladder, given by its
branch vertices and the simple replacement path of each specified edge. -/
structure LadderSubdivision (G : SimpleGraph V) where
  vertex : LadderVertex ↪ V
  path : ∀ e : LadderEdge, G.Walk (vertex e.start) (vertex e.finish)
  isPath : ∀ e, (path e).IsPath
  avoidsBranches : ∀ e x, x ∈ (path e).support →
    x ≠ vertex e.start → x ≠ vertex e.finish → x ∉ range vertex
  privateInteriors : ∀ ⦃e f⦄, e ≠ f → ∀ x,
    x ∈ (path e).support → x ≠ vertex e.start → x ≠ vertex e.finish →
    x ∈ (path f).support → x ≠ vertex f.start → x ≠ vertex f.finish → False

def LadderSubdivision.interior (S : LadderSubdivision G) (e : LadderEdge) : Set V :=
  {x | x ∈ (S.path e).support ∧ x ≠ S.vertex e.start ∧ x ≠ S.vertex e.finish}

def LadderSubdivision.carrier (S : LadderSubdivision G) : G.Subgraph :=
  ⨆ e, (S.path e).toSubgraph

theorem LadderSubdivision.interior_subset (S : LadderSubdivision G) (e : LadderEdge) :
    S.interior e ⊆ S.carrier.verts := by
  intro x hx
  rw [LadderSubdivision.carrier, Subgraph.verts_iSup]
  exact Set.mem_iUnion.2 ⟨e, (S.path e).mem_verts_toSubgraph.2 hx.1⟩

/-- An `S ∪ Z`-link as defined before Norin–Thomas (9.1). The second clause
allows an arbitrary connected core outside `S ∪ Z` with selected attachment
edges to `S ∪ Z`. -/
def IsMouldLink (S : G.Subgraph) (Z : Set V) (B : G.Subgraph) : Prop :=
  (∃ (u v : V) (h : G.Adj u v), u ∈ S.verts ∪ Z ∧ v ∈ S.verts ∪ Z ∧
    ¬ S.Adj u v ∧ B = G.subgraphOfAdj h) ∨
  ∃ K : G.Subgraph, K.Connected ∧ Disjoint K.verts (S.verts ∪ Z) ∧ K ≤ B ∧
    (∀ u v, B.Adj u v → K.Adj u v ∨
      (u ∈ K.verts ∧ v ∈ S.verts ∪ Z) ∨ (v ∈ K.verts ∧ u ∈ S.verts ∪ Z)) ∧
    (∀ u ∈ B.verts, u ∈ K.verts ∨ ∃ v ∈ K.verts, B.Adj u v)

/-- The four feasibility conditions specialised to a fixed two-hub mould
on the even rungs, with both alternatives of condition (iv). -/
structure FeasibleMould (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) where
  outside : Disjoint (range hubs) S.carrier.verts
  link : Fin 52 → Fin 2 → G.Subgraph
  isLink : ∀ i a, IsMouldLink S.carrier (range hubs) (link i a)
  hub_mem : ∀ i a, hubs a ∈ (link i a).verts
  separated : ∀ ⦃i j⦄, i ≠ j → ∀ a b,
    (link i a).verts ∩ (link j b).verts ⊆ S.carrier.verts ∪ range hubs
  attachment : ∀ i a,
    (∃ x ∈ S.interior (markedRung i), x ∈ (link i a).verts) ∨
      (S.vertex (markedRung i).start ∈ (link i a).verts ∧
       S.vertex (markedRung i).finish ∈ (link i a).verts ∧
       ∀ b, link i a = link i b)

/-- The exact two-hub instance of Norin–Thomas (10.2), with
`8 * (6 * 2 + 1) = 104` rungs and a six-connected host. -/
def NT2016_10_2 : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V) (S : LadderSubdivision G) (hubs : Fin 2 ↪ V),
    IsKConnected 6 G → Nonempty (FeasibleMould S hubs) →
      IsPlanar (delete G (range hubs)) ∨ HasK7Minor G

/-- The contacts used in the manuscript: either both hubs see an internal
rung vertex directly, or a common external connected part sees both hubs
and an internal rung vertex. -/
inductive RungContact (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) (i : Fin 52) where
  | direct (mark : V) (onRung : mark ∈ S.interior (markedRung i))
      (hubEdge : ∀ a, G.Adj (hubs a) mark)
  | shared (mark : V) (onRung : mark ∈ S.interior (markedRung i))
      (K : G.Subgraph) (connected : K.Connected)
      (external : Disjoint K.verts (S.carrier.verts ∪ range hubs))
      (hubEnd : Fin 2 → V) (hubEnd_mem : ∀ a, hubEnd a ∈ K.verts)
      (hubEdge : ∀ a, G.Adj (hubs a) (hubEnd a))
      (rungEnd : V) (rungEnd_mem : rungEnd ∈ K.verts) (rungEdge : G.Adj mark rungEnd)

namespace RungContact

variable {S : LadderSubdivision G} {hubs : Fin 2 ↪ V} {i : Fin 52}

def core : RungContact S hubs i → Set V
  | .direct _ _ _ => ∅
  | .shared _ _ K _ _ _ _ _ _ _ _ => K.verts

def link (C : RungContact S hubs i) (a : Fin 2) : G.Subgraph :=
  match C with
  | .direct _ _ h => G.subgraphOfAdj (h a)
  | .shared _ _ K _ _ _ _ ha _ _ he => K ⊔ G.subgraphOfAdj (ha a) ⊔ G.subgraphOfAdj he

private theorem direct_or_core (C : RungContact S hubs i) (a : Fin 2)
    {x : V} (hx : x ∈ (C.link a).verts) : x ∈ S.carrier.verts ∪ range hubs ∪ C.core := by
  cases C with
  | direct mark hm h =>
    simp only [link, subgraphOfAdj_verts, mem_insert_iff, mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · exact Or.inl (Or.inr ⟨a, rfl⟩)
    · exact Or.inl (Or.inl (S.interior_subset _ hm))
  | shared mark hm K hc hd ends hs ha t ht he =>
    simp only [link, Subgraph.verts_sup, subgraphOfAdj_verts, mem_union, mem_insert_iff,
      mem_singleton_iff] at hx
    rcases hx with ((hk | (rfl | rfl)) | (rfl | rfl))
    · exact Or.inr hk
    · exact Or.inl (Or.inr ⟨a, rfl⟩)
    · exact Or.inr (hs a)
    · exact Or.inl (Or.inl (S.interior_subset _ hm))
    · exact Or.inr ht

private theorem hub_mem (C : RungContact S hubs i) (a : Fin 2) :
    hubs a ∈ (C.link a).verts := by
  cases C <;> simp [link, Subgraph.verts_sup, subgraphOfAdj_verts]

private theorem interior_mem (C : RungContact S hubs i) (a : Fin 2) :
    ∃ x ∈ S.interior (markedRung i), x ∈ (C.link a).verts := by
  cases C with
  | direct mark hm h =>
    exact ⟨mark, hm, by simp [link, subgraphOfAdj_verts]⟩
  | shared mark hm K hc hd ends hs ha t ht he =>
    exact ⟨mark, hm, by simp [link, Subgraph.verts_sup, subgraphOfAdj_verts]⟩

private theorem isMouldLink (C : RungContact S hubs i) (a : Fin 2)
    (outside : Disjoint (range hubs) S.carrier.verts) :
    IsMouldLink S.carrier (range hubs) (C.link a) := by
  cases C with
  | direct mark hm h =>
    exact Or.inl ⟨hubs a, mark, h a, Or.inr ⟨a, rfl⟩, Or.inl (S.interior_subset _ hm),
      fun he => Set.disjoint_left.1 outside ⟨a, rfl⟩ (S.carrier.edge_vert he), rfl⟩
  | shared mark hm K hc hd ends hs ha t ht he =>
    let L := K ⊔ G.subgraphOfAdj (ha a) ⊔ G.subgraphOfAdj he
    have hw : hubs a ∈ S.carrier.verts ∪ range hubs := Or.inr ⟨a, rfl⟩
    have hv : mark ∈ S.carrier.verts ∪ range hubs := Or.inl (S.interior_subset _ hm)
    refine Or.inr ⟨K, hc, hd, (le_sup_left (b := G.subgraphOfAdj (ha a))).trans le_sup_left,
      ?_, ?_⟩
    · intro x y hxy
      change L.Adj x y at hxy
      simp only [L, Subgraph.sup_adj, subgraphOfAdj_adj, Sym2.eq_iff] at hxy
      rcases hxy with ((hk | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)) | (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩))
      · exact Or.inl hk
      · exact Or.inr (Or.inr ⟨hs a, hw⟩)
      · exact Or.inr (Or.inl ⟨hs a, hw⟩)
      · exact Or.inr (Or.inr ⟨ht, hv⟩)
      · exact Or.inr (Or.inl ⟨ht, hv⟩)
    · intro x hx
      change x ∈ L.verts at hx
      simp only [L, Subgraph.verts_sup, subgraphOfAdj_verts, mem_union, mem_insert_iff,
        mem_singleton_iff] at hx
      rcases hx with ((hk | (rfl | rfl)) | (rfl | rfl))
      · exact Or.inl hk
      · exact Or.inr ⟨ends a, hs a, by
          change L.Adj (hubs a) (ends a)
          exact Subgraph.sup_adj.mpr (Or.inl (Subgraph.sup_adj.mpr
            (Or.inr (G.subgraphOfAdj_adj_self (ha a)))))⟩
      · exact Or.inl (hs a)
      · exact Or.inr ⟨t, ht, by
          exact Subgraph.sup_adj.mpr (Or.inr (G.subgraphOfAdj_adj_self he))⟩
      · exact Or.inl ht

end RungContact

/-- Links belonging to the same rung can share their entire exterior core.
Disjointness of the exterior cores for distinct rungs supplies feasibility
condition (iii). -/
def feasible_of_contacts (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (outside : Disjoint (range hubs) S.carrier.verts) (C : ∀ i, RungContact S hubs i)
    (disjoint : Pairwise fun i j => Disjoint (C i).core (C j).core) :
    FeasibleMould S hubs where
  outside := outside
  link i a := (C i).link a
  isLink i a := by exact (C i).isMouldLink a outside
  hub_mem i a := by exact (C i).hub_mem a
  separated := by
    intro i j hij a b x hx
    rcases (C i).direct_or_core a hx.1 with h | hi
    · exact h
    rcases (C j).direct_or_core b hx.2 with h | hj
    · exact h
    exact (Set.disjoint_left.1 (disjoint hij) hi hj).elim
  attachment i a := by exact Or.inl ((C i).interior_mem a)

theorem planar_delete_of_feasible [Finite V] (nt : NT2016_10_2)
    (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (S : LadderSubdivision G) (hubs : Fin 2 ↪ V) (mould : FeasibleMould S hubs) :
    IsPlanar (delete G (range hubs)) := by
  have h6 : IsKConnected 6 G := ⟨by have := hc.1; omega,
    fun A B hA hB hd h => Nat.le_trans (by decide) (hc.2 A B hA hB hd h)⟩
  exact (nt G S hubs h6 ⟨mould⟩).resolve_right hfree

theorem planar_delete_of_contacts [Finite V] (nt : NT2016_10_2)
    (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (outside : Disjoint (range hubs) S.carrier.verts) (C : ∀ i, RungContact S hubs i)
    (disjoint : Pairwise fun i j => Disjoint (C i).core (C j).core) :
    IsPlanar (delete G (range hubs)) :=
  planar_delete_of_feasible nt hc hfree S hubs (feasible_of_contacts S hubs outside C disjoint)

theorem twoApex_of_contacts [Finite V] (nt : NT2016_10_2)
    (hc : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (S : LadderSubdivision G) (hubs : Fin 2 ↪ V)
    (outside : Disjoint (range hubs) S.carrier.verts) (C : ∀ i, RungContact S hubs i)
    (disjoint : Pairwise fun i j => Disjoint (C i).core (C j).core) : IsTwoApex G := by
  refine ⟨range hubs, ?_, planar_delete_of_contacts nt hc hfree S hubs outside C disjoint⟩
  rw [Set.ncard_range_of_injective hubs.injective, Nat.card_fin]

end Paper2.OrdinaryPinwheel
