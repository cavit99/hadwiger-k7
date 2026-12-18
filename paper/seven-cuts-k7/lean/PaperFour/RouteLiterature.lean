import PaperFour.CriticalSixRoutedTwoSetsFromLiterature

namespace PaperFour.RouteLiterature
open C21 C21.Graph Finset
open scoped Classical

abbrev K33 : SimpleGraph (Fin 6) :=
  SimpleGraph.fromRel (fun x y : Fin 6 => x.val < 3 ∧ 3 ≤ y.val)

abbrev planar (Z : Type) (J : SimpleGraph Z) : Prop :=
  ¬ C21.IsMinor (⊤ : SimpleGraph (Fin 5)) J ∧ ¬ C21.IsMinor K33 J

abbrev cone {n : Nat} (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) : SimpleGraph (Option (Fin n)) :=
  SimpleGraph.fromRel (fun x y : Option (Fin n) =>
    (∃ u v : Fin n, x = some u ∧ y = some v ∧ H.Adj u v) ∨ (x = none ∧ ∃ u ∈ S, y = some u))

/-- Exact external premises of `critical_six_routed_two_sets_from_literature`
(definitionally identical to `Section6Pilot.Route.Literature`). -/
structure Literature (G : Graph) : Prop where
  web : ∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 4 → Fin G.n), Function.Injective r
    → (∀ i : Fin 4, r i ∈ U) → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) → ¬ (∃ X Y : Finset (Fin
    G.n), X ⊆ U ∧ Y ⊆ U ∧ Disjoint X Y ∧ r 0 ∈ X ∧ r 2 ∈ X ∧ r 1 ∈ Y ∧ r 3 ∈ Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z,
    ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y)) → ∃ (V : Finset (Fin G.n)) (H K : SimpleGraph (Fin G.n)) (P
    : Finset (Fin G.n) → Finset (Fin G.n)), (univ : Finset (Fin 4)).image r ⊆ V ∧ V ⊆ U ∧ (∀ i : Fin 4,
    H.Adj (r i) (r (i + 1))) ∧ planar (Option (Fin G.n)) (cone H ((univ : Finset (Fin 4)).image r)) ∧ (∀
    x y : Fin G.n, J.Adj x y → K.Adj x y) ∧ (∀ F ∈ V.powersetCard 3, P F ⊆ U \ V) ∧ (∀ F ∈
    V.powersetCard 3, ∀ D ∈ V.powersetCard 3, F ≠ D → Disjoint (P F) (P D)) ∧ (∀ x ∈ U \ V, ∃ F ∈
    V.powersetCard 3, x ∈ P F) ∧ (∀ x y : Fin G.n, K.Adj x y → (x ∈ V ∧ y ∈ V ∧ H.Adj x y) ∨ ∃ F ∈
    V.powersetCard 3, (x ∈ P F ∧ y ∈ P F ∪ F) ∨ (y ∈ P F ∧ x ∈ P F ∪ F))
  euler : ∀ (V : Finset (Fin G.n)) (J : SimpleGraph (Option (↥V))), 3 ≤ V.card + 1 → planar (Option
    (↥V)) J → J.edgeFinset.card + 6 ≤ 3 * (V.card + 1)
  four : ∀ (V : Type) [Fintype V] (J : SimpleGraph V), planar V J → ∃ c : V → Fin 4, ∀ x y : V, J.Adj x
    y → c x ≠ c y
  rst : ∀ (U : Finset (Fin G.n)) (J : SimpleGraph (Fin G.n)) (r : Fin 3 → Fin G.n),
    Function.Injective r →
    let D := (univ : Finset (Fin 3)).image r
    D ⊆ U → (∀ x y : Fin G.n, J.Adj x y → x ∈ U ∧ y ∈ U) →
    (∀ P Q : Finset (Fin G.n), P ∪ Q = U → D ⊆ P →
      (∀ x ∈ Q \ P, ∀ y ∈ P \ Q, ¬ J.Adj x y) →
      ((Q \ P).Nonempty → 3 ≤ (P ∩ Q).card) ∧
      (4 ≤ P.card → 2 ≤ (Q \ P).card → 4 ≤ (P ∩ Q).card)) →
    let H : SimpleGraph (Fin G.n) := SimpleGraph.fromRel (fun x y : Fin G.n =>
      J.Adj x y ∨ ∃ i : Fin 3, x = r i ∧ y = r (i + 1))
    ¬ planar (Option (Fin G.n)) (cone H D) →
    ∃ X Y : Finset (Fin G.n), X ⊆ U \ D ∧ Y ⊆ U \ D ∧ X.Nonempty ∧ Y.Nonempty ∧
      Disjoint X Y ∧ (∀ Z ∈ [X,Y], ∀ x ∈ Z, ∀ y ∈ Z, Within J (fun z => z ∈ Z) x y) ∧
      (∀ d ∈ D, (∃ x ∈ X, J.Adj d x) ∧ (∃ y ∈ Y, J.Adj d y))

/-- Exact `lem:four-triples(b)` conclusion consumed by `IntersectingTransferUniqueMiss`,
`CommonLabelEliminatesTwoTripleException`, and `IntersectingMatchingShapeRealization`. -/
abbrev NoComplementSquare (G : Graph) (T : Finset (Fin G.n)) : Prop :=
  ∀ r a b d e : Fin G.n,
    [r, a, b, d, e].Nodup →
    ({r, a, b, d, e} : Finset (Fin G.n)) ⊆ T →
    (∀ x ∈ ({a, b, d, e} : Finset (Fin G.n)), ¬ G.graph.Adj r x) →
    ¬ (¬ G.graph.Adj a b ∧ ¬ G.graph.Adj b d ∧ ¬ G.graph.Adj d e ∧ ¬ G.graph.Adj e a)

/-- Exact side-indexed partition ownership predicate matching `IntersectingCommonLabelMoveEncoding`. -/
abbrev Own (G : Graph) (T A B : Finset (Fin G.n)) (i : Fin 2)
    (M : Finset (Finset (Fin G.n))) : Prop :=
  ∃ f : Fin G.n → Fin 6,
    (∀ x ∈ (if i = 0 then A else B) ∪ T, ∀ y ∈ (if i = 0 then A else B) ∪ T,
      G.graph.Adj x y → f x ≠ f y) ∧
    (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ ∃ W ∈ M, x ∈ W ∧ y ∈ W))

/-- Exact pair-transfer conclusion of `lem:transfer` (without the `h = u` clause, which T3
discharges directly via `IntersectingAdjacentMoveFromTransportedHubs`). -/
abbrev PairTransfer (G : Graph) (T A B : Finset (Fin G.n)) : Prop :=
  ∀ (i : Fin 2) (X P : Finset (Fin G.n)),
    X ⊆ T → X.card = 3 → G.graph.IsIndepSet (↑X : Set (Fin G.n)) →
    ¬ Own G T A B i {X} → P ⊆ T \ X → P.card = 2 → Own G T A B i {X, P} →
    ∃ u t z h : Fin G.n,
      u ∈ X ∧ h ∈ X ∧ t ≠ z ∧ T \ (X ∪ P) = {t, z} ∧ ¬ G.graph.Adj t z ∧
      (∀ w ∈ X, ¬ G.graph.Adj z w ↔ w = h) ∧
      let Y := insert t (X.erase u)
      G.graph.IsIndepSet (↑Y : Set (Fin G.n)) ∧ ¬ Own G T A B i {Y} ∧ ¬ Own G T A B i {Y, P}

end PaperFour.RouteLiterature
