module

public import Paper2.CylinderGrids

/-! Six-ring certificates for Kawarabayashi–Norine–Thomas–Wollan's
Lemmas 4.1 and 8.1 (arXiv:1203.2171v2, Figures 1 and 5). -/

@[expose] public section

namespace Paper2.ExtLinkages

open SimpleGraph SectionRailBoundary

private instance (r t : ℕ) : DecidableRel (ringGrid r t).Adj := by
  intro u v
  unfold ringGrid railCycle railCyclicNext railLinearNext
  dsimp
  infer_instance

private instance (r : ℕ) {t : ℕ} (left right : Fin 2 ↪ Fin t) :
    DecidableRel (linkedRingGrid r left right).Adj := by
  intro u v
  change Decidable ((ringGrid (r + 1) t).Adj u v ∨ u ≠ v ∧ ∃ k : Fin 2,
    (u = toLex (0, left k) ∧ v = toLex (Fin.last r, right k)) ∨
    (v = toLex (0, left k) ∧ u = toLex (Fin.last r, right k)))
  infer_instance

private instance (r : ℕ) {t : ℕ} (ends : Fin 2 → Fin 4 → Fin t) :
    DecidableRel (doubleCrossedRingGrid r ends).Adj := by
  intro u v
  change Decidable ((ringGrid (r + 1) t).Adj u v ∨ u ≠ v ∧ ∃ (s p : Fin 2),
    (u = toLex (capRing r s, ends s (firstCrossEnd p)) ∧
      v = toLex (capRing r s, ends s (secondCrossEnd p))) ∨
    (v = toLex (capRing r s, ends s (firstCrossEnd p)) ∧
      u = toLex (capRing r s, ends s (secondCrossEnd p))))
  infer_instance

private def hasTreeOrder {V : Type} (G : SimpleGraph V) : List V → Prop
  | [] => False
  | [_] => True
  | u :: v :: vs => hasTreeOrder G (v :: vs) ∧ ∃ w ∈ v :: vs, G.Adj u w

private instance treeOrderDecidable {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] :
    (s : List V) → Decidable (hasTreeOrder G s)
  | [] => isFalse id
  | [_] => isTrue trivial
  | u :: v :: vs =>
    @instDecidableAnd _ _ (treeOrderDecidable G (v :: vs))
      (List.decidableBEx (fun w => G.Adj u w) (v :: vs))

private theorem treeOrder_connected {V : Type} (G : SimpleGraph V)
    {s : List V} (hs : hasTreeOrder G s) : (G.induce {v | v ∈ s}).Connected := by
  induction s with
  | nil => exact hs.elim
  | cons v vs ih =>
    have hv : (G.induce ({v} : Set V)).Connected := by
      refine (connected_iff_exists_forall_reachable _).mpr ⟨⟨v, rfl⟩, ?_⟩
      rintro ⟨w, rfl⟩
      exact Reachable.rfl
    cases vs with
    | nil =>
      rw [show {w | w ∈ [v]} = ({v} : Set V) from Set.ext fun _ => List.mem_singleton]
      exact hv
    | cons w ws =>
      obtain ⟨ht, z, hz, hvz⟩ := hs
      have eq : {u | u ∈ v :: w :: ws} = ({v} : Set V) ∪ {u | u ∈ w :: ws} := by
        ext u
        exact List.mem_cons
      rw [eq]
      exact G.connected_induce_union hv.preconnected (ih ht).preconnected rfl hz hvz

private def betweenLists {V : Type} (G : SimpleGraph V) (A B : List V) :=
  ∃ a ∈ A, ∃ b ∈ B, G.Adj a b

private instance {V : Type} (G : SimpleGraph V) [DecidableRel G.Adj] (A B : List V) :
    Decidable (betweenLists G A B) :=
  letI _inner (a : V) := List.decidableBEx (fun b => G.Adj a b) B
  List.decidableBEx (fun a => ∃ b ∈ B, G.Adj a b) A

private def separateLists {V : Type} (A B : List V) := ∀ a ∈ A, a ∉ B

private instance {V : Type} [DecidableEq V] (A B : List V) : Decidable (separateLists A B) :=
  List.decidableBAll (fun a => a ∉ B) A

private theorem minor_of_lists {V : Type} (G : SimpleGraph V) (bags : Fin 6 → List V)
    (ht : ∀ i, hasTreeOrder G (bags i))
    (hd : ∀ i j, i ≠ j → separateLists (bags i) (bags j))
    (hc : ∀ i j, i ≠ j → betweenLists G (bags i) (bags j)) : IsMinor (clique 6) G :=
  ⟨{ bag i := {v | v ∈ bags i}
     connected i := treeOrder_connected G (ht i)
     disjoint := fun i j h => Set.disjoint_left.mpr (fun x hx hy => hd i j h x hx hy)
     contact := fun {i j} h => hc i j h }⟩

private def lists {t : ℕ} (rows : List (List (Fin 6 × Fin t))) (i : Fin 6) :
    List (CylinderCoordinate 6 t) :=
  (rows[i.val]?.getD []).map toLex

def twoRails : Fin 2 ↪ Fin 3 :=
  ⟨Fin.castSucc, Fin.castSucc_injective _⟩

def swappedRails : Fin 2 ↪ Fin 3 :=
  (Equiv.swap (0 : Fin 2) 1).toEmbedding.trans twoRails

def fourRails (_s : Fin 2) : Fin 4 → Fin 5 := Fin.castSucc

/-- The linked three-cylinder in Figure 1. -/
theorem straight_returns_certificate : IsMinor (clique 6) (linkedRingGrid 5 twoRails twoRails) := by
  refine minor_of_lists _ (lists [
    [(4, 0), (3, 0), (2, 0)],
    [(2, 1), (1, 1)],
    [(2, 2), (1, 2)],
    [(5, 0), (1, 0), (0, 0)],
    [(5, 2), (4, 2), (3, 2), (3, 1)],
    [(4, 1), (5, 1), (0, 2), (0, 1)]]) ?_ ?_ ?_ <;> decide

/-- The six-ring model when the two returns exchange their end positions. -/
theorem swapped_returns_certificate :
    IsMinor (clique 6) (linkedRingGrid 5 twoRails swappedRails) := by
  refine minor_of_lists _ (lists [
    [(5, 1), (1, 0), (0, 0)],
    [(4, 0), (5, 0), (0, 1)],
    [(1, 1), (2, 2), (1, 2), (0, 2)],
    [(3, 0), (2, 0)],
    [(4, 1), (3, 1), (2, 1)],
    [(5, 2), (4, 2), (3, 2)]]) ?_ ?_ ?_ <;> decide

/-- The double-crossed five-cylinder in Figure 5. -/
theorem double_cross_certificate :
    IsMinor (clique 6) (doubleCrossedRingGrid 5 fourRails) := by
  refine minor_of_lists _ (lists [
    [(5, 0), (5, 2), (4, 2)],
    [(3, 2), (2, 2), (2, 1), (1, 1), (0, 1)],
    [(5, 3), (5, 1), (4, 1), (3, 1)],
    [(4, 3), (3, 3), (2, 3), (1, 3), (1, 2), (0, 2)],
    [(5, 4), (4, 4), (3, 4), (2, 4), (1, 4), (0, 4), (0, 3)],
    [(4, 0), (3, 0), (2, 0), (1, 0), (0, 0)]]) ?_ ?_ ?_ <;> decide


section ThreeRing

/-! The labelled minor models in Figures 8–11 of arXiv:1203.2192.
Each template is a three-ring cylindrical grid capped by a displayed
configuration, after suppressing the intervening degree-two vertices. -/

/-- Vertices of a three-ring cylinder and the additional vertices on its cap. -/
abbrev CappedCylinderVertex (rails junctions : ℕ) :=
  CylinderCoordinate 3 rails ⊕ Fin junctions

/-- A cap attachment is either on the innermost ring or an interior junction. -/
def capVertex {rails junctions : ℕ} (i : Fin (rails + junctions)) :
    CappedCylinderVertex rails junctions :=
  Fin.addCases (fun j => Sum.inl (toLex (0, j))) Sum.inr i

/-- The three-ring cylinder with the specified edges drawn on the cap. -/
def cappedCylinder {rails junctions : ℕ} (cap : List (Fin (rails + junctions) × Fin (rails + junctions))) :
    SimpleGraph (CappedCylinderVertex rails junctions) where
  Adj u v := u ≠ v ∧
    ((match u, v with
      | .inl a, .inl b => (ringGrid 3 rails).Adj a b
      | _, _ => False) ∨
      ∃ e ∈ cap, (u = capVertex e.1 ∧ v = capVertex e.2) ∨ (v = capVertex e.1 ∧ u = capVertex e.2))
  symm := ⟨by
    intro u v h
    refine ⟨h.1.symm, h.2.elim ?_ ?_⟩
    · intro he
      left
      cases u <;> cases v
      · exact Adj.symm (G := ringGrid 3 rails) he
      all_goals exact he
    · rintro ⟨e, he, hp⟩
      exact Or.inr ⟨e, he, hp.elim Or.inr Or.inl⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

private instance {t b : ℕ} (cap : List (Fin (t + b) × Fin (t + b))) :
    DecidableRel (cappedCylinder (rails := t) (junctions := b) cap).Adj := by
  intro u v
  letI _check : Decidable (∃ e ∈ cap,
      (u = capVertex (rails := t) (junctions := b) e.1 ∧ v = capVertex e.2) ∨
        (v = capVertex e.1 ∧ u = capVertex e.2)) :=
    List.decidableBEx _ cap
  unfold cappedCylinder
  dsimp
  cases u <;> cases v <;> infer_instance

def turtleCylinder : SimpleGraph (CappedCylinderVertex 10 2) :=
  cappedCylinder [(1, 9), (2, 4), (0, 10), (6, 10), (8, 10), (3, 11), (7, 11), (5, 11)]

def crossedPathsCylinder : SimpleGraph (CappedCylinderVertex 6 0) :=
  cappedCylinder [(0, 3), (1, 4), (2, 5)]

def gridletCylinder : SimpleGraph (CappedCylinderVertex 7 0) :=
  cappedCylinder [(0, 5), (1, 4), (2, 6), (3, 5)]

def separatedDoublecrossCylinder : SimpleGraph (CappedCylinderVertex 10 0) :=
  cappedCylinder [(0, 2), (1, 9), (3, 8), (4, 6), (5, 7)]

local notation "⟪" a "," b "⟫" => Sum.inl (toLex (a, b))

/-- Figure 8, the turtle on a three-ring cylinder. -/
theorem turtle_cylinder_certificate : IsMinor (clique 6) turtleCylinder := by
  change IsMinor (clique 6) (cappedCylinder _)
  refine minor_of_lists _ (fun i => [
    [⟪0, 3⟫, ⟪1, 3⟫, ⟪1, 2⟫, ⟪1, 1⟫, ⟪1, 0⟫, ⟪0, 0⟫],
    [⟪1, 9⟫, ⟪0, 9⟫, ⟪0, 1⟫],
    [⟪1, 4⟫, ⟪0, 4⟫, ⟪0, 2⟫],
    [⟪1, 8⟫, ⟪1, 7⟫, ⟪0, 7⟫, Sum.inr 1, ⟪0, 5⟫],
    [⟪0, 8⟫, Sum.inr 0, ⟪1, 5⟫, ⟪1, 6⟫, ⟪0, 6⟫],
    [⟪2, 9⟫, ⟪2, 8⟫, ⟪2, 7⟫, ⟪2, 6⟫, ⟪2, 5⟫, ⟪2, 4⟫, ⟪2, 3⟫,
      ⟪2, 2⟫, ⟪2, 1⟫, ⟪2, 0⟫]][i.val]?.getD []) ?_ ?_ ?_ <;> decide

/-- Figure 9, three crossed paths on a three-ring cylinder. -/
theorem crossed_paths_cylinder_certificate : IsMinor (clique 6) crossedPathsCylinder := by
  change IsMinor (clique 6) (cappedCylinder _)
  refine minor_of_lists _ (fun i => [
    [⟪1, 1⟫, ⟪0, 4⟫, ⟪0, 1⟫],
    [⟪1, 5⟫, ⟪1, 4⟫],
    [⟪1, 3⟫, ⟪0, 3⟫],
    [⟪1, 0⟫, ⟪0, 0⟫],
    [⟪1, 2⟫, ⟪0, 5⟫, ⟪0, 2⟫],
    [⟪2, 5⟫, ⟪2, 4⟫, ⟪2, 3⟫, ⟪2, 2⟫, ⟪2, 1⟫, ⟪2, 0⟫]][i.val]?.getD []) ?_ ?_ ?_ <;> decide

/-- Figure 10, the displayed gridlet on a three-ring cylinder. -/
theorem gridlet_cylinder_certificate : IsMinor (clique 6) gridletCylinder := by
  change IsMinor (clique 6) (cappedCylinder _)
  refine minor_of_lists _ (fun i => [
    [⟪1, 2⟫, ⟪0, 6⟫, ⟪0, 2⟫],
    [⟪1, 6⟫, ⟪1, 5⟫, ⟪1, 4⟫],
    [⟪1, 0⟫, ⟪0, 5⟫, ⟪0, 0⟫],
    [⟪1, 3⟫, ⟪0, 3⟫],
    [⟪1, 1⟫, ⟪0, 4⟫, ⟪0, 1⟫],
    [⟪2, 6⟫, ⟪2, 3⟫, ⟪2, 2⟫, ⟪2, 1⟫, ⟪2, 0⟫]][i.val]?.getD []) ?_ ?_ ?_ <;> decide

/-- Figure 11, the displayed separated doublecross on a three-ring cylinder. -/
theorem separated_doublecross_cylinder_certificate : IsMinor (clique 6) separatedDoublecrossCylinder := by
  change IsMinor (clique 6) (cappedCylinder _)
  refine minor_of_lists _ (fun i => [
    [⟪1, 7⟫, ⟪1, 8⟫, ⟪1, 9⟫, ⟪1, 2⟫, ⟪1, 1⟫, ⟪0, 9⟫, ⟪0, 1⟫],
    [⟪2, 4⟫, ⟪2, 5⟫, ⟪2, 6⟫, ⟪2, 7⟫, ⟪2, 8⟫, ⟪2, 9⟫, ⟪2, 0⟫,
      ⟪1, 0⟫, ⟪0, 2⟫, ⟪0, 0⟫],
    [⟪1, 6⟫, ⟪0, 6⟫, ⟪0, 4⟫],
    [⟪1, 5⟫, ⟪0, 7⟫, ⟪0, 5⟫],
    [⟪0, 8⟫, ⟪0, 3⟫],
    [⟪1, 4⟫, ⟪1, 3⟫]][i.val]?.getD []) ?_ ?_ ?_ <;> decide

end ThreeRing


/-- The two crossing pairs of a separated doublecross, with a cap edge
joining one end of the first bump to one end of the third bump. -/
def eightRailDoublecross (a b : Fin 2) : SimpleGraph (CappedCylinderVertex 8 0) :=
  cappedCylinder [(0, 2), (1, 3), (4, 6), (5, 7),
    (⟨2 * a.val, by omega⟩, ⟨4 + 2 * b.val, by omega⟩)]

private def eightRailBags (a b : Fin 2) : List (List (Fin 3 × Fin 8)) :=
  match a.val, b.val with
  | 0, 0 => [
      [(1, 2), (0, 2), (0, 0)],
      [(2, 7), (2, 0), (1, 7), (2, 1), (1, 0), (1, 1), (0, 1)],
      [(1, 3), (0, 3)],
      [(2, 5), (2, 6), (1, 6), (0, 6), (0, 4)],
      [(1, 4), (1, 5), (0, 7), (0, 5)],
      [(2, 4), (2, 3), (2, 2)]]
  | 0, 1 => [
      [(0, 2), (0, 0)],
      [(0, 4), (1, 1), (0, 3), (0, 1)],
      [(1, 4), (1, 5), (0, 7), (0, 5)],
      [(2, 3), (2, 4), (2, 5), (2, 6), (1, 6), (0, 6)],
      [(2, 7), (2, 0), (1, 7), (1, 0)],
      [(2, 1), (2, 2), (1, 3), (1, 2)]]
  | 1, 0 => [
      [(0, 6), (0, 4)],
      [(0, 0), (1, 5), (0, 7), (0, 5)],
      [(1, 0), (1, 1), (0, 3), (0, 1)],
      [(2, 7), (2, 0), (2, 1), (2, 2), (1, 2), (0, 2)],
      [(2, 3), (2, 4), (1, 3), (1, 4)],
      [(2, 5), (2, 6), (1, 7), (1, 6)]]
  | _, _ => [
      [(0, 5), (1, 0), (0, 7), (0, 0)],
      [(2, 7), (2, 2), (2, 0), (2, 1), (1, 1), (0, 1)],
      [(0, 2)],
      [(0, 4), (0, 3)],
      [(2, 4), (2, 5), (2, 6), (1, 7), (1, 6), (0, 6)],
      [(1, 5), (2, 3), (1, 4), (1, 3), (1, 2)]]

/-- Each of the four endpoint choices in the eight-rail cap has a `K₆` model. -/
theorem eight_rail_doublecross_certificate (a b : Fin 2) :
    IsMinor (clique 6) (eightRailDoublecross a b) := by
  change IsMinor (clique 6) (cappedCylinder _)
  refine minor_of_lists _
    (fun i => ((eightRailBags a b)[i.val]?.getD []).map (fun p => Sum.inl (toLex p))) ?_ ?_ ?_ <;>
    fin_cases a <;> fin_cases b <;> decide


/-- The two gridlet orders with eight distinct terminals. -/
def eightRailGridlet (secondOrder : Bool) : SimpleGraph (CappedCylinderVertex 8 0) :=
  cappedCylinder (if secondOrder then [(0, 5), (1, 4), (2, 7), (3, 6)]
    else [(0, 5), (1, 3), (2, 7), (4, 6)])

/-- Read a certificate vertex in ring order, followed by the cap junctions. -/
private def certificateVertex {rails junctions : ℕ} (i : Fin (3 * rails + junctions)) :
    CappedCylinderVertex rails junctions :=
  if h : i.val < 3 * rails then
    have ht : 0 < rails := by omega
    Sum.inl (toLex (⟨i.val / rails, (Nat.div_lt_iff_lt_mul ht).mpr h⟩,
      ⟨i.val % rails, Nat.mod_lt _ ht⟩))
  else Sum.inr ⟨i.val - 3 * rails, by omega⟩

private def numberedBags {rails junctions : ℕ}
    (L : List (List (Fin (3 * rails + junctions)))) (i : Fin 6) :
    List (CappedCylinderVertex rails junctions) :=
  (L[i.val]?.getD []).map certificateVertex

/-- Initial ends of the four bumps and the connector, with a separate
rail for each connector end. A Boolean records whether that end occurs
after the initial end of its neighbouring bump. -/
def gapDoublecrossLeft (first second : Bool) : Fin 5 → Fin 10 :=
  ![if first then 0 else 1, 2, if second then 5 else 6, 7, if first then 1 else 0]

/-- Final ends in the same ten-rail numbering. -/
def gapDoublecrossRight (second : Bool) : Fin 5 → Fin 10 :=
  ![3, 4, 8, 9, if second then 6 else 5]

/-- The connector can use either of the two slots at each gap. The bags
expand the first and fifth columns of the eight-rail certificate. -/
theorem gap_doublecross_cylinder_certificate (first second : Bool) :
    IsMinor (clique 6) (cappedCylinder (rails := 10) (junctions := 0)
      (List.ofFn fun i => (gapDoublecrossLeft first second i, gapDoublecrossRight second i))) := by
  refine minor_of_lists _ (numberedBags [
    (if first then [1, 0] else [0, 1]) ++ [3, 13],
    [2, 12, 11, 22, 10, 21, 19, 20, 29], [4, 14],
    (if second then [6, 5] else [5, 6]) ++ [8, 18, 28, 27],
    [9, 7, 17, 16, 15], [23, 24, 26, 25]]) ?_ ?_ ?_ <;>
    cases first <;> cases second <;> decide

/-- The gridlet with its shared terminal retained as a rail. -/
theorem shared_toe_gridlet_certificate :
    IsMinor (clique 6) (cappedCylinder (rails := 7) (junctions := 0)
      [(0, 4), (1, 3), (2, 6), (3, 5)]) := by
  refine minor_of_lists _ (numberedBags [
    [4, 0], [19, 20, 14, 15, 8, 1], [6, 2], [10, 3],
    [7, 13, 12, 5], [11, 18, 17, 16, 9]]) ?_ ?_ ?_ <;> decide

theorem eight_rail_gridlet_certificate (secondOrder : Bool) :
    IsMinor (clique 6) (eightRailGridlet secondOrder) := by
  cases secondOrder
  · change IsMinor (clique 6) (cappedCylinder _)
    refine minor_of_lists _ (numberedBags [
      [12, 13, 5, 0], [16, 17, 8, 9, 1], [23, 15, 7, 2], [6, 4, 3],
      [11, 10], [18, 19, 20, 21, 22, 14]]) ?_ ?_ ?_ <;> decide
  · change IsMinor (clique 6) (cappedCylinder _)
    refine minor_of_lists _ (numberedBags [
      [6, 8, 5, 0], [12, 4, 1], [14, 15, 7, 2], [11, 3],
      [22, 23, 16, 18, 17, 10, 9], [19, 20, 21, 13]]) ?_ ?_ ?_ <;> decide


/-- A turtle whose body paths share their starting vertex on one neck path. -/
def sharedBodyTurtle (a b : Fin 2) : SimpleGraph (CappedCylinderVertex 7 0) :=
  cappedCylinder [(0, 2), (1, 3), (4, 6),
    (5, ⟨2 * a.val, by omega⟩), (5, ⟨2 * b.val + 1, by omega⟩)]

/-- A turtle with disjoint body paths and one neck path. -/
def singleNeckTurtle (a b : Fin 4) : SimpleGraph (CappedCylinderVertex 8 0) :=
  cappedCylinder [(0, 2), (1, 3), (4, 7), (5, a.castLE (by decide)), (6, b.castLE (by decide))]

/-- A turtle with disjoint body paths and two neck paths meeting at rail six. -/
def splitNeckTurtle (a b : Fin 4) : SimpleGraph (CappedCylinderVertex 9 0) :=
  cappedCylinder [(0, 2), (1, 3), (4, 6), (6, 8), (5, a.castLE (by decide)), (7, b.castLE (by decide))]

private def sharedTurtleBags (a b : Fin 2) : List (List (Fin 21)) :=
  match a.val, b.val with
  | 0, 0 => [[0], [1], [17, 10, 9, 2], [6, 4, 3], [16, 15, 14, 20, 18, 19, 11, 12, 5], [13, 8, 7]]
  | 0, 1 => [[0], [10, 3, 1], [18, 17, 15, 16, 9, 2], [11, 6, 4], [14, 20, 19, 12, 5], [13, 8, 7]]
  | 1, 0 => [[16, 20, 15, 14, 7, 6, 0], [8, 1], [2], [4, 3], [5], [19, 13, 18, 12, 17, 11, 10, 9]]
  | _, _ => [[6, 0], [3, 1], [15, 16, 9, 2], [17, 18, 10, 11, 4], [5], [19, 20, 12, 14, 13, 8, 7]]

private def singleTurtleBags (a b : Fin 4) : List (List (Fin 24)) :=
  match a.val, b.val with
  | 0, 1 => [[0], [9, 6, 1], [11, 10, 2], [23, 15, 7, 4, 3], [12, 13, 5], [14, 22, 21, 20, 19, 18, 17, 16, 8]]
  | 0, 3 => [[5, 2, 0], [18, 19, 11, 3, 1], [7, 4], [14, 6], [20, 21, 22, 23, 17, 10, 16, 15, 9, 8], [13, 12]]
  | 1, 0 => [[10, 2, 0], [11, 3, 1], [20, 12, 7, 4], [13, 6, 5], [14, 15, 9, 8], [21, 19, 22, 18, 23, 17, 16]]
  | 1, 2 => [[4, 7, 0], [1], [10, 6, 2], [22, 17, 21, 18, 20, 19, 12, 11, 3], [13, 5], [23, 14, 16, 15, 9, 8]]
  | 2, 1 => [[15, 8, 7, 0], [1], [2], [11, 4, 3], [17, 16, 23, 20, 22, 21, 12, 14, 13, 6, 5], [19, 18, 10, 9]]
  | 2, 3 => [[18, 17, 23, 16, 15, 8, 1, 0], [13, 5, 2], [14, 6, 3], [12, 7, 4], [11, 10, 9], [22, 21, 20, 19]]
  | 3, 0 => [[14, 6, 2, 0], [21, 20, 22, 19, 23, 18, 16, 17, 8, 9, 1], [3], [15, 7, 4], [13, 5], [12, 11, 10]]
  | 3, 2 => [[4, 8, 7, 0], [3, 1], [14, 10, 6, 2], [21, 13, 5], [20, 22, 15, 19, 23, 18, 16, 17, 9], [12, 11]]
  | _, _ => []

private def splitTurtleBags (a b : Fin 4) : List (List (Fin 27)) :=
  match a.val, b.val with
  | 0, 1 => [[14, 9, 5, 0], [15, 16, 10, 7, 1], [18, 21, 19, 20, 11, 2], [12, 4, 3], [26, 17, 8, 6], [25, 24, 23, 22, 13]]
  | 0, 3 => [[14, 5, 2, 0], [21, 13, 12, 11, 10, 1], [16, 7, 3], [6, 4], [9, 17, 8], [20, 19, 18, 26, 22, 25, 23, 24, 15]]
  | 1, 0 => [[11, 7, 2, 0], [10, 5, 1], [24, 25, 26, 18, 19, 22, 20, 21, 12, 4, 3], [6], [9, 17, 8], [16, 23, 15, 14, 13]]
  | 1, 2 => [[6, 8, 0], [10, 5, 1], [7, 3, 2], [22, 13, 4], [12, 21, 11, 20, 19, 18, 9], [26, 25, 17, 24, 16, 23, 15, 14]]
  | 2, 1 => [[11, 18, 10, 9, 0], [16, 7, 1], [5, 2], [12, 3], [17, 8, 6, 4], [26, 19, 25, 20, 24, 21, 23, 15, 22, 14, 13]]
  | 2, 3 => [[6, 8, 0], [7, 3, 1], [5, 2], [13, 4], [21, 20, 12, 11, 10, 9], [19, 18, 26, 25, 17, 22, 24, 16, 23, 15, 14]]
  | 3, 0 => [[2, 0], [14, 5, 3, 1], [8, 13, 6, 4], [24, 15, 16, 7], [25, 20, 26, 19, 18, 17, 10, 9], [23, 22, 21, 12, 11]]
  | 3, 2 => [[10, 1, 0], [16, 7, 2], [14, 5, 3], [22, 8, 13, 6, 4], [23, 15, 21, 24, 20, 25, 19, 26, 18, 17, 9], [12, 11]]
  | _, _ => []

theorem shared_body_turtle_certificate (a b : Fin 2) :
    IsMinor (clique 6) (sharedBodyTurtle a b) := by
  change IsMinor (clique 6) (cappedCylinder _)
  refine minor_of_lists _ (numberedBags (sharedTurtleBags a b)) ?_ ?_ ?_ <;>
    fin_cases a <;> fin_cases b <;> decide

/-- The parity condition puts the two body ends on distinct legs. -/
theorem single_neck_turtle_certificate (a b : Fin 4) (h : a.val % 2 ≠ b.val % 2) :
    IsMinor (clique 6) (singleNeckTurtle a b) := by
  change IsMinor (clique 6) (cappedCylinder _)
  refine minor_of_lists _ (numberedBags (singleTurtleBags a b)) ?_ ?_ ?_ <;>
    fin_cases a <;> fin_cases b <;> first | exact (h (by decide)).elim | decide

/-- The parity condition puts the two body ends on distinct legs. -/
theorem split_neck_turtle_certificate (a b : Fin 4) (h : a.val % 2 ≠ b.val % 2) :
    IsMinor (clique 6) (splitNeckTurtle a b) := by
  change IsMinor (clique 6) (cappedCylinder _)
  refine minor_of_lists _ (numberedBags (splitTurtleBags a b)) ?_ ?_ ?_ <;>
    fin_cases a <;> fin_cases b <;> first | exact (h (by decide)).elim | decide


/-- A single-neck turtle with two separate far boundary attachments
flanking the leg ends. -/
theorem single_neck_turtle_boundary_ends_certificate :
    IsMinor (clique 6) (cappedCylinder (rails := 10) (junctions := 0)
      [(1, 3), (2, 4), (6, 9), (8, 0), (7, 5)]) := by
  refine minor_of_lists _ (numberedBags [
    [18, 8, 0, 1, 3], [27, 26, 28, 25, 24, 29, 23, 20, 21, 22, 10, 11, 12, 2],
    [4, 5], [19, 9, 6], [17, 7], [16, 15, 14, 13]]) ?_ ?_ ?_ <;> decide


/-- A noncrossed split neck with opposite body starts and a reversed
pair of far attachments, one on a leg and one on the boundary. -/
theorem split_neck_turtle_one_leg_reversed_ends_certificate :
    IsMinor (clique 6) (cappedCylinder (rails := 10) (junctions := 0)
      [(0, 8), (1, 3), (2, 5), (4, 6), (7, 9)]) := by
  refine minor_of_lists _ (numberedBags [
    [8, 3, 11, 1, 0], [12, 5, 2], [25, 24, 14, 4], [7, 6],
    [13, 26, 27, 28, 29, 23, 22, 21, 20, 10, 19, 9], [18, 17, 16, 15]]) ?_ ?_ ?_ <;> decide

/-- Three consecutive crosses cap a cylinder with twelve rails. -/
theorem three_consecutive_crosses_cylinder_certificate :
    IsMinor (clique 6) (cappedCylinder (rails := 12) (junctions := 0)
      [(0, 2), (1, 3), (4, 6), (5, 7), (8, 10), (9, 11)]) := by
  refine minor_of_lists _ (numberedBags [
    [23, 2, 9, 11, 0], [12, 10, 22, 34, 35, 24, 26, 25, 13, 1], [6, 4, 3],
    [16, 17, 8, 7, 5], [15, 14], [21, 20, 33, 32, 31, 27, 28, 29, 30, 19, 18]]) ?_ ?_ ?_ <;> decide

/-- The rim meets the first four leg toes, then the neck start, the
body start, and the neck end. The cap retains both leg attachments
and the common junction of the body paths. -/
def oppositeLegForkCap : List (Fin (7 + 3) × Fin (7 + 3)) :=
  [(0, 7), (7, 2), (1, 8), (8, 3), (4, 6), (5, 9), (9, 7), (9, 8)]

theorem opposite_leg_fork_cylinder_certificate :
    IsMinor (clique 6) (cappedCylinder (rails := 7) (junctions := 3) oppositeLegForkCap) := by
  refine minor_of_lists _ (numberedBags [
    [18, 19, 20, 6, 14, 7, 0], [8, 22, 1], [21, 2], [4, 3],
    [13, 23, 12, 5], [15, 11, 16, 17, 10, 9]]) ?_ ?_ ?_ <;> decide

/-- The free far end is before the four leg toes when `freeOnLeft` is
true. Otherwise it is between the last leg toe and the neck start. -/
def oneLegForkCap (freeOnLeft : Bool) : List (Fin (8 + 2) × Fin (8 + 2)) :=
  if freeOnLeft then [(1, 3), (2, 8), (8, 4), (5, 7), (6, 9), (9, 8), (9, 0)]
  else [(0, 8), (8, 2), (1, 3), (5, 7), (6, 9), (9, 8), (9, 4)]

theorem one_leg_fork_cylinder_certificate (freeOnLeft : Bool) :
    IsMinor (clique 6) (cappedCylinder (rails := 8) (junctions := 2) (oneLegForkCap freeOnLeft)) := by
  cases freeOnLeft
  · refine minor_of_lists _ (numberedBags [
      [18, 10, 2, 24, 0], [16, 17, 11, 4, 3, 9, 1], [12, 7, 13, 5], [14, 25, 6],
      [15, 8], [23, 22, 21, 20, 19]]) ?_ ?_ ?_ <;> decide
  · refine minor_of_lists _ (numberedBags [
      [14, 6, 25, 0], [3, 1], [24, 10, 2], [23, 15, 7, 5, 4], [9, 8],
      [16, 17, 18, 20, 22, 21, 13, 19, 12, 11]]) ?_ ?_ ?_ <;> decide

/-- The two far body ends flank the four leg toes. The three remaining
rim vertices are the neck start, the body start, and the neck end. -/
def boundaryEndsForkCap : List (Fin (9 + 1) × Fin (9 + 1)) :=
  [(1, 3), (2, 4), (6, 8), (7, 9), (9, 0), (9, 5)]

theorem boundary_ends_fork_cylinder_certificate :
    IsMinor (clique 6) (cappedCylinder (rails := 9) (junctions := 1) boundaryEndsForkCap) := by
  refine minor_of_lists _ (numberedBags [
    [22, 21, 12, 3, 1, 9, 0], [5, 4, 11, 2], [8, 6], [16, 27, 7],
    [23, 24, 17, 25, 26, 18, 20, 19, 10], [15, 14, 13]]) ?_ ?_ ?_ <;> decide

end Paper2.ExtLinkages
