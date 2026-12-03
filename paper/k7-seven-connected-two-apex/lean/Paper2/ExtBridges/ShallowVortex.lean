module

public import Paper2.Basic

public section

namespace Paper2.ExtBridges

open SimpleGraph Set

/-- The shallow vortex grid of Thilikos–Wiederrecht, Definition 1. The coordinates and
adjacency agree with the surface branch's shallow vortex grid. -/
@[expose] def shallowVortexGrid (r : ℕ) : SimpleGraph (Fin r × Fin (4 * r)) :=
  fromRel fun u v =>
    (u.2 = v.2 ∧ u.1.val + 1 = v.1.val) ∨
    (u.1 = v.1 ∧ (u.2.val + 1) % (4 * r) = v.2.val) ∨
    (u.1.val = 0 ∧ v.1.val = 0 ∧ u.2.val % 4 < 2 ∧ u.2.val + 2 = v.2.val)

private instance (r : ℕ) : DecidableRel (shallowVortexGrid r).Adj := fun _u _v =>
  inferInstanceAs (Decidable (_ ∧ (_ ∨ _)))

private abbrev Vertex := Fin 18 × Fin 72

/-! Three translates give the three pairs of adjacent bags from the ring blowup
of a plane `K₄` in Thilikos–Wiederrecht §3.4. Each pair uses six of the
boundary's four-column blocks. The contacts to the next pair run along
nested intervals in rows 2–5. The seventh bag occupies row 6. -/

private def evenBag : List Vertex :=
  [(0, 0), (1, 0), (0, 2), (1, 2), (1, 3), (1, 4), (1, 5), (0, 5), (0, 7),
   (0, 8), (0, 10), (1, 10), (2, 10), (1, 11), (3, 10), (1, 12), (4, 10), (1, 13),
   (5, 10), (0, 13), (0, 15), (0, 16), (0, 18), (1, 18), (2, 18), (1, 19), (3, 18),
   (2, 19), (1, 20), (3, 19), (2, 20), (1, 21), (3, 20), (2, 21), (0, 21), (3, 21),
   (2, 22), (0, 23), (3, 22), (2, 23), (1, 23), (3, 23), (2, 24), (3, 24), (2, 25),
   (3, 25)]

private def oddBag : List Vertex :=
  [(0, 1), (1, 1), (0, 3), (0, 4), (0, 6), (1, 6), (1, 7), (1, 8), (1, 9),
   (2, 9), (0, 9), (3, 9), (0, 11), (4, 9), (0, 12), (5, 9), (0, 14), (1, 14),
   (1, 15), (1, 16), (2, 16), (1, 17), (3, 16), (2, 17), (0, 17), (4, 16), (3, 17),
   (0, 19), (5, 16), (4, 17), (0, 20), (5, 17), (4, 18), (0, 22), (5, 18), (4, 19),
   (1, 22), (5, 19), (4, 20), (5, 20), (4, 21), (5, 21), (4, 22), (5, 22), (4, 23),
   (5, 23), (4, 24), (5, 24), (4, 25), (5, 25), (4, 26), (5, 26), (3, 26), (5, 27),
   (2, 26), (5, 28), (5, 29), (5, 30), (4, 30), (3, 30), (2, 30)]

private def vertices (i : Fin 7) : List Vertex :=
  if i.val = 6 then List.ofFn (fun j : Fin 72 => (6, j))
  else (if i.val % 2 = 0 then evenBag else oddBag).map
    (fun v => (v.1, ⟨(v.2.val + 24 * (i.val / 2)) % 72, Nat.mod_lt _ (by decide)⟩))

/-- A nonempty list in which every vertex except the last has a later neighbour. -/
@[expose] def linkedOrder {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] : List V → Bool
  | [] => false
  | [_] => true
  | v :: w :: t => (w :: t).any (fun u => decide (G.Adj v u)) && linkedOrder G (w :: t)

theorem connected_of_linkedOrder {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj]
    {L : List V} (h : linkedOrder G L = true) :
    (G.induce {v | v ∈ L}).Connected := by
  induction L with
  | nil => contradiction
  | cons v tail ih =>
    cases tail with
    | nil =>
      simpa using (Walk.nil : G.Walk v v).connected_induce_support
    | cons w t =>
      obtain ⟨hnear, htail⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨u, hu, hAdj⟩ := List.any_eq_true.mp hnear
      have hv : v ∈ ({v} : Set V) := rfl
      have h := connected_induce_union
        (G := G) (s := {v}) (t := {x | x ∈ w :: t})
        Preconnected.of_subsingleton (ih htail).preconnected hv hu (of_decide_eq_true hAdj)
      have he : ({v} : Set V) ∪ {x | x ∈ w :: t} = {x | x ∈ v :: w :: t} := by
        ext x
        simp
      exact he ▸ h

private theorem connected_check : ∀ i,
    linkedOrder (shallowVortexGrid 18) (vertices i).reverse = true := by
  decide

private theorem disjoint_check :
    ∀ i j : Fin 7, i ≠ j → (vertices i).all (fun v => !(vertices j).contains v) = true := by
  decide

private def column (n : ℕ) : Fin 72 := ⟨n % 72, Nat.mod_lt _ (by decide)⟩

private def rimContact (i j : Fin 7) : Vertex × Vertex :=
  let offset := if i.val % 2 = 0 then (if j.val % 2 = 0 then 24 else 25)
    else (if j.val % 2 = 0 then 26 else 30)
  let c := column (24 * (i.val / 2) + offset)
  ((2, c), (1, c))

private def apexContact (i : Fin 7) : Vertex × Vertex :=
  let c := column (24 * (i.val / 2) + if i.val % 2 = 0 then 10 else 9)
  ((5, c), (6, c))

private def witness (i j : Fin 7) : Vertex × Vertex :=
  if j.val = 6 then apexContact i
  else if i.val = 6 then (apexContact j).swap
  else if i.val / 2 = j.val / 2 then
    ((0, column (24 * (i.val / 2) + i.val % 2)), (0, column (24 * (j.val / 2) + j.val % 2)))
  else if (i.val / 2 + 1) % 3 = j.val / 2 then rimContact i j
  else (rimContact j i).swap

private theorem contact_check : ∀ i j : Fin 7, i ≠ j →
    (witness i j).1 ∈ vertices i ∧ (witness i j).2 ∈ vertices j ∧
      (shallowVortexGrid 18).Adj (witness i j).1 (witness i j).2 := by
  decide

/-- Seven connected, disjoint bags in the order-18 shallow vortex grid. -/
def shallowVortexK7Model : MinorModel (clique 7) (shallowVortexGrid 18) where
  bag i := {v | v ∈ vertices i}
  connected i := by
    have h := connected_of_linkedOrder _ (connected_check i)
    have he : ({v | v ∈ (vertices i).reverse} : Set Vertex) = {v | v ∈ vertices i} :=
      Set.ext fun _ => List.mem_reverse
    exact he ▸ h
  disjoint := by
    intro i j hij
    refine Set.disjoint_left.mpr fun v hi hj => ?_
    have hn := List.all_eq_true.mp (disjoint_check i j hij) v hi
    have hnot : v ∉ vertices j := by simpa using hn
    exact hnot hj
  contact := by
    intro i j hij
    obtain ⟨hv, hw, hAdj⟩ := contact_check i j hij.ne
    exact ⟨_, hv, _, hw, hAdj⟩

theorem tw2022_k7 : HasK7Minor (shallowVortexGrid 18) := ⟨shallowVortexK7Model⟩

end Paper2.ExtBridges
