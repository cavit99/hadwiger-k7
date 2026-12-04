module

public import Paper2.HandoffLifting
import Mathlib.Data.Fin.VecNotation

/-! The three cap crosses in Figure 4 of `bounded_tw.tex`.

A cell represents a connected piece of the strip. The reserve contributes
two distinct common neighbours, each adjacent to all three stationary
vertices. No edge between the two reserve vertices is required.
-/

@[expose] public section

namespace Paper2.CapModels

open SimpleGraph

abbrev Cell (r : ℕ) := Fin r × Fin 6

/-- The right summand consists of three stationary vertices followed by the
second vertex of the reserve cell. -/
abbrev Vertex (r : ℕ) := Cell r ⊕ Fin 4

structure Template (r : ℕ) where
  bottom : Fin r
  reserveColumn : Fin 6
  cross : List (Cell r × Cell r)
  stripBags : Fin 4 → List (Cell r)

def Template.reserve {r : ℕ} (T : Template r) : Cell r := (T.bottom, T.reserveColumn)

def Template.relation {r : ℕ} (T : Template r) : Vertex r → Vertex r → Prop
  | .inl u, .inl v =>
      (u ≠ T.reserve ∧ v ≠ T.reserve ∧
        ((u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
          (u.2 = v.2 ∧ u.1.val + 1 = v.1.val))) ∨ (u, v) ∈ T.cross
  | .inl u, .inr a => u.1 = T.bottom ∧ a.val < 3
  | .inr u, .inr a => u = 3 ∧ a.val < 3
  | .inr _, .inl _ => False

instance {r : ℕ} (T : Template r) : DecidableRel T.relation := fun u v =>
  match u, v with
  | .inl u, .inl v => inferInstanceAs (Decidable
      ((u ≠ T.reserve ∧ v ≠ T.reserve ∧
        ((u.1 = v.1 ∧ u.2.val + 1 = v.2.val) ∨
          (u.2 = v.2 ∧ u.1.val + 1 = v.1.val))) ∨ (u, v) ∈ T.cross))
  | .inl u, .inr a => inferInstanceAs (Decidable (u.1 = T.bottom ∧ a.val < 3))
  | .inr u, .inr a => inferInstanceAs (Decidable (u = 3 ∧ a.val < 3))
  | .inr _, .inl _ => inferInstanceAs (Decidable False)

def Template.graph {r : ℕ} (T : Template r) : SimpleGraph (Vertex r) :=
  .fromRel T.relation

instance {r : ℕ} (T : Template r) : DecidableRel T.graph.Adj :=
  inferInstanceAs (DecidableRel (fromRel T.relation).Adj)

/-- Ordered branch sets, with a new vertex attached to a vertex later in
the list. Labels `0, …, 3` are the four strip bags. -/
def Template.bag {r : ℕ} (T : Template r) (i : Fin 7) : List (Vertex r) :=
  if h : i.val < 4 then (T.stripBags ⟨i.val, h⟩).map Sum.inl
  else if i = 4 then [.inl T.reserve, .inr 0]
  else if i = 5 then [.inr 3, .inr 1]
  else [.inr 2]

private def treeOrder {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Bool
  | [] => true
  | v :: vs => treeOrder G vs && (vs.isEmpty || vs.any (fun w => decide (G.Adj v w)))

private theorem connected_of_treeOrder {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    {s : List V} (hs : s ≠ []) (h : treeOrder G s = true) :
    (G.induce {v | v ∈ s}).Connected := by
  induction s with
  | nil => contradiction
  | cons v vs ih =>
    cases vs with
    | nil =>
      apply (connected_iff_exists_forall_reachable _).mpr
      refine ⟨⟨v, by simp⟩, ?_⟩
      intro w
      have hw : w.val = v := by simpa using w.property
      have : (⟨v, by simp⟩ : {u // u ∈ [v]}) = w := Subtype.ext hw.symm
      rw [this]
    | cons w ws =>
      have hgood : treeOrder G (w :: ws) = true ∧ ∃ t ∈ w :: ws, G.Adj v t := by
        simpa only [treeOrder, Bool.and_eq_true, List.isEmpty_cons, Bool.false_or,
          List.any_eq_true, decide_eq_true_eq] using h
      obtain ⟨t, ht, hvt⟩ := hgood.2
      have hconn := ih (by simp) hgood.1
      let f : G.induce {u | u ∈ w :: ws} →g G.induce {u | u ∈ v :: w :: ws} :=
        ⟨fun u => ⟨u.val, List.mem_cons_of_mem v u.property⟩, fun a => a⟩
      apply (connected_iff_exists_forall_reachable _).mpr
      refine ⟨f ⟨t, ht⟩, ?_⟩
      intro ⟨u, hu⟩
      rcases List.mem_cons.mp hu with rfl | hu'
      · exact Adj.reachable (show ((G.induce {x | x ∈ u :: w :: ws}).Adj
            (f ⟨t, ht⟩) ⟨u, hu⟩) from hvt.symm)
      · exact (hconn.preconnected ⟨t, ht⟩ ⟨u, hu'⟩).map f

private def goodTree {r : ℕ} (T : Template r) (i : Fin 7) : Prop :=
  T.bag i ≠ [] ∧ treeOrder T.graph (T.bag i) = true

private instance {r : ℕ} (T : Template r) (i : Fin 7) : Decidable (goodTree T i) :=
  inferInstanceAs (Decidable (T.bag i ≠ [] ∧ treeOrder T.graph (T.bag i) = true))

private def disjointLists {r : ℕ} (T : Template r) (i j : Fin 7) : Prop :=
  ∀ u ∈ T.bag i, u ∉ T.bag j

private instance {r : ℕ} (T : Template r) (i j : Fin 7) : Decidable (disjointLists T i j) :=
  List.decidableBAll _ _

private def contactLists {r : ℕ} (T : Template r) (i j : Fin 7) : Prop :=
  ∃ u ∈ T.bag i, ∃ v ∈ T.bag j, T.graph.Adj u v

private instance {r : ℕ} (T : Template r) (i j : Fin 7) : Decidable (contactLists T i j) :=
  let : DecidablePred (fun u => ∃ v ∈ T.bag j, T.graph.Adj u v) :=
    fun _ => List.decidableBEx _ _
  List.decidableBEx _ _

private def checkedModel {r : ℕ} (T : Template r)
    (ht : ∀ i, goodTree T i)
    (hd : ∀ i j, i ≠ j → disjointLists T i j)
    (hc : ∀ i j, i ≠ j → contactLists T i j) :
    MinorModel (clique 7) T.graph where
  bag i := {v | v ∈ T.bag i}
  connected i := connected_of_treeOrder T.graph (ht i).1 (ht i).2
  disjoint := fun i j hij => Set.disjoint_left.mpr (fun _ hu hv => hd i j hij _ hu hv)
  contact := fun {i j} hij => hc i j hij

/-- The four-right-end panel. Rows are numbered from the top. -/
def fourRight : Template 4 where
  bottom := 3
  reserveColumn := 0
  cross := [((0, 5), (2, 5)), ((1, 5), (3, 5))]
  stripBags := ![[(3, 2)], [(3, 3)],
    [(3, 4), (2, 4), (2, 5), (0, 5), (3, 1), (0, 4), (2, 1), (0, 3), (1, 1), (0, 2), (0, 1)],
    [(3, 5), (2, 2), (1, 5), (2, 3), (1, 4), (1, 3)]]

/-- The three-right-end panel. -/
def threeRight : Template 3 where
  bottom := 2
  reserveColumn := 1
  cross := [((1, 0), (1, 5)), ((0, 5), (2, 5))]
  stripBags := ![[(0, 5), (2, 2), (0, 4), (1, 2), (0, 3), (0, 2)],
    [(2, 3), (1, 4), (1, 3)], [(2, 5), (2, 4)], [(2, 0), (1, 5), (1, 0)]]

/-- The two-right-end panel. -/
def twoRight : Template 2 where
  bottom := 1
  reserveColumn := 2
  cross := [((0, 0), (1, 5)), ((1, 0), (0, 5))]
  stripBags := ![[(1, 3), (0, 3), (0, 2), (0, 1)], [(1, 4), (0, 5), (0, 4)],
    [(1, 1), (1, 0)], [(1, 5), (0, 0)]]

@[no_expose] def fourRightModel : MinorModel (clique 7) fourRight.graph :=
  checkedModel fourRight (by decide) (by decide) (by decide)

@[no_expose] def threeRightModel : MinorModel (clique 7) threeRight.graph :=
  checkedModel threeRight (by decide) (by decide) (by decide)

@[no_expose] def twoRightModel : MinorModel (clique 7) twoRight.graph :=
  checkedModel twoRight (by decide) (by decide) (by decide)

theorem fourRightModel_bag (i : Fin 7) : fourRightModel.bag i = {v | v ∈ fourRight.bag i} := by unfold fourRightModel; rfl

theorem threeRightModel_bag (i : Fin 7) : threeRightModel.bag i = {v | v ∈ threeRight.bag i} := by unfold threeRightModel; rfl

theorem twoRightModel_bag (i : Fin 7) : twoRightModel.bag i = {v | v ∈ twoRight.bag i} := by unfold twoRightModel; rfl

theorem fourRight_hasK7Minor : HasK7Minor fourRight.graph := ⟨fourRightModel⟩

theorem threeRight_hasK7Minor : HasK7Minor threeRight.graph := ⟨threeRightModel⟩

theorem twoRight_hasK7Minor : HasK7Minor twoRight.graph := ⟨twoRightModel⟩

/-- Each labelled cap bag lifts to the union of the host bags of its cells
and reserve or stationary vertices. -/
theorem hasK7Minor_of_capCross {V : Type} {G : SimpleGraph V}
    (cap : IsMinor fourRight.graph G ∨ IsMinor threeRight.graph G ∨ IsMinor twoRight.graph G) :
    HasK7Minor G := by
  rcases cap with h | h | h
  · exact fourRight_hasK7Minor.trans h
  · exact threeRight_hasK7Minor.trans h
  · exact twoRight_hasK7Minor.trans h

end Paper2.CapModels
