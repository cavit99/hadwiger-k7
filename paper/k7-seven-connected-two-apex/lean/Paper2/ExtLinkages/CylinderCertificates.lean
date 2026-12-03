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

end Paper2.ExtLinkages
