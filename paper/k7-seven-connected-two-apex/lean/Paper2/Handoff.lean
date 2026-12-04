module

public import Paper2.HandoffLifting
public import Paper2.HandoffRouting

@[expose] public section

namespace Paper2.Handoff

open SimpleGraph Set

/-- Ports 0–3, 4–7 and 8–11 are the entries and exits of the first three
portions. Ports 12–15 belong to the last portion. In each portion the
ports are ordered as the two rail entries, then the two rail exits.
Vertex 16 represents the connected seventh bag. -/
def fixedEdges : List (Fin 17 × Fin 17) :=
  [-- Swaps between the two rails.
    (0, 3), (1, 2), (4, 7), (5, 6), (8, 11), (9, 10),
    -- The three handoffs.
    (2, 4), (2, 5), (3, 4), (3, 5),
    (6, 8), (6, 9), (7, 8), (7, 9),
    (10, 12), (10, 13), (11, 12), (11, 13),
    -- Rungs within the first three portions.
    (0, 1), (4, 5), (8, 9),
    -- Contacts to the first rail before and after each swap.
    (0, 16), (2, 16), (4, 16), (6, 16), (8, 16), (10, 16)]

def edges (crossed : Bool) : List (Fin 17 × Fin 17) :=
  fixedEdges ++
    if crossed then [(12, 15), (13, 14), (14, 1), (15, 0)]
    else [(12, 14), (13, 15), (14, 0), (15, 1)]

/-- The graph obtained by contracting the rail intervals and connecting paths
of the three-handoff construction. The two return pairings use opposite
choices for the final swap. -/
def graph (crossed : Bool) : SimpleGraph (Fin 17) where
  Adj u v := u ≠ v ∧ ((u, v) ∈ edges crossed ∨ (v, u) ∈ edges crossed)
  symm := ⟨fun _ _ ⟨hne, h⟩ => ⟨hne.symm, h.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

instance (crossed : Bool) : DecidableRel (graph crossed).Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ ((u, v) ∈ edges crossed ∨ (v, u) ∈ edges crossed)))

/-- The first two owners occur at both ends of the chain. The middle
owners each occur in a single portion and the last owner is the seventh bag. -/
def owner (crossed : Bool) (v : Fin 17) : Fin 7 :=
  match v.val with
  | 0 | 3 | 12 => 0
  | 1 | 2 | 13 => 1
  | 4 | 7 => 2
  | 5 | 6 => 3
  | 8 | 11 => 4
  | 9 | 10 => 5
  | 14 => if crossed then 1 else 0
  | 15 => if crossed then 0 else 1
  | _ => 6

def root (i : Fin 7) : Fin 17 :=
  match i.val with
  | 0 => 0
  | 1 => 1
  | 2 => 4
  | 3 => 5
  | 4 => 8
  | 5 => 9
  | _ => 16

private theorem root_owned (c : Bool) (i : Fin 7) : owner c (root i) = i := by
  revert c i
  decide

private theorem reaches_root (c : Bool) (i : Fin 7) (v : Fin 17) (h : owner c v = i) :
    v = root i ∨ (graph c).Adj (root i) v ∨
      ∃ w : Fin 17, owner c w = i ∧ (graph c).Adj (root i) w ∧ (graph c).Adj w v := by
  revert c i v
  decide

private theorem owner_contact (c : Bool) (i j : Fin 7) (hne : i ≠ j) :
    ∃ u v : Fin 17, owner c u = i ∧ owner c v = j ∧ (graph c).Adj u v := by
  revert c i j
  decide

/-- Three handoffs yield the (K_7) model for either return pairing. -/
def model (c : Bool) : MinorModel (clique 7) (graph c) where
  bag i := {v | owner c v = i}
  connected i := by
    apply (connected_iff_exists_forall_reachable (G := (graph c).induce _)).mpr
    refine ⟨⟨root i, root_owned c i⟩, ?_⟩
    intro v
    obtain h | h | ⟨w, hw, hu, hv⟩ := reaches_root c i v.1 v.2
    · have heq : v = ⟨root i, root_owned c i⟩ := Subtype.ext h
      exact heq ▸ Reachable.rfl
    · exact ⟨.cons h .nil⟩
    · let middle : ↥{z | owner c z = i} := ⟨w, hw⟩
      have leftEdge : ((graph c).induce {z | owner c z = i}).Adj
          ⟨root i, root_owned c i⟩ middle := hu
      have rightEdge : ((graph c).induce {z | owner c z = i}).Adj middle v := hv
      exact ⟨leftEdge.toWalk.append rightEdge.toWalk⟩
  disjoint i j hij :=
    Set.disjoint_left.2 (fun _ hi hj => hij (hi.symm.trans hj))
  contact := by
    intro i j hij
    obtain ⟨u, v, hu, hv, h⟩ := owner_contact c i j hij
    exact ⟨u, hu, v, hv, h⟩

/-- Lift the three-handoff model through the contracted rail and bridge
pieces. Every output bag is the union of the pieces with its designated
owner. -/
theorem hasK7Minor_of_model {V : Type} {G : SimpleGraph V} {c : Bool}
    (M : MinorModel (graph c) G) : HasK7Minor G :=
  ⟨(model c).comp M⟩

/-- The three-handoff construction from disjoint connected rail intervals,
the seventh region, and the swap, handoff, rung and return paths. -/
theorem hasK7Minor_of_routes {V : Type} {G : SimpleGraph V} {c : Bool}
    (R : RoutedModel (graph c) G) : HasK7Minor G :=
  hasK7Minor_of_model R.toMinorModel


end Paper2.Handoff
