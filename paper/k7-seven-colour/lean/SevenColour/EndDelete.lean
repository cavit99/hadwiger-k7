import SevenColour.EndAvoid
import C21.Family

/-! The deletion step for the bounds on triangles and on triples.
All induced graphs retain the original vertex type. The rooted statement
specifies the allowed support so isolated deleted names cannot be used. -/

namespace SevenColour.EndCount

open C21 C21.Graph C21.Graph.RootedSeparation Finset

/-- Five-connectivity of the induced graph on W. -/
def FiveConnectedOn (G : Graph) (W : Finset (Fin G.n)) : Prop :=
  5 < W.card ∧ ∀ A ⊆ W, ∀ B ⊆ W, A.Nonempty → B.Nonempty → G.Separated A B →
    5 ≤ (G.boundary A ∩ W).card

/-- External dense five-root theorem (Dvořák, Theorem 2), stated for
an induced subgraph with the original names. -/
def DenseFiveRoots : Prop := ∀ (G : Graph) (W : Finset (Fin G.n)),
  FiveConnectedOn G W → 4 * W.card ≤ (restrictTo G W).edges + 10 →
    ∀ r : Fin 5 ↪ Fin G.n, rootSet r ⊆ W →
      Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r (W \ rootSet r) id)

/-- The numerical inputs of Mader and Rolek–Song–Thomas used here. -/
structure InitialBounds (G : Graph) : Prop where
  extremal : G.edges + 15 ≤ 5 * G.n
  eight : ∀ x, 8 ≤ G.deg x
  high : ∃ w, ∀ x, x ≠ w → 9 ≤ G.deg x

variable {G : Graph} {E : Finset (Fin G.n)}

theorem degree_sum_lower (b : InitialBounds G) (W : Finset (Fin G.n)) :
    9 * W.card ≤ (∑ x ∈ W, G.deg x) + 1 := by
  obtain ⟨w,high⟩ := b.high
  have low (x) (_ : x ∈ W) : 9 ≤ G.deg x + (if x = w then 1 else 0) := by
    have m := b.eight x
    by_cases e : x = w
    · rw [if_pos e]; omega
    exact (high x e).trans (Nat.le_add_right _ _)
  have all := sum_le_sum low
  rw [sum_add_distrib,sum_const,smul_eq_mul, sum_boole, Nat.cast_id] at all
  have small : (W.filter (· = w)).card ≤ 1 := by
    exact card_le_one.mpr fun x hx y hy => (mem_filter.mp hx).2.trans (mem_filter.mp hy).2.symm
  omega

theorem delete_count (G : Graph) (D : Finset (Fin G.n)) :
    (∑ x ∈ Dᶜ, G.deg x) ≤ G.edges + (restrictTo G Dᶜ).edges := by
  classical
  have part := edge_partition G (disjoint_compl_right (a := D))
  have full : (restrictTo G (univ : Finset (Fin G.n))).graph = G.graph := by
    ext x y
    simp [restrictTo]
  rw [union_compl] at part
  have eq : (restrictTo G univ).edges = G.edges := by
    have count (H : Graph) : H.edges = Nat.card H.graph.edgeSet := by
      rw [Nat.card_eq_fintype_card]
      exact H.graph.edgeFinset_card
    rw [count,count]
    exact congrArg (fun H : SimpleGraph (Fin G.n) => Nat.card H.edgeSet) full
  have inc : (restrictTo G univ).incident D = G.incident D :=
    congrArg (fun H => incidentCount H D) full
  rw [eq,inc] at part
  have total : ∑ x : Fin G.n, G.deg x = 2 * G.edges := G.graph.sum_degrees_eq_twice_card_edges
  rw [← sum_add_sum_compl D] at total
  have sub : G.incident D ≤ ∑ x ∈ D, G.deg x := incident_le_degree_sum G.graph D
  omega

/-- The weak form of (3) suffices here, even dropping all internal
edges of the deleted set. -/
theorem deletion_density (b : InitialBounds G) (D : Finset (Fin G.n)) (small : D.card ≤ 3) :
    4 * Dᶜ.card ≤ (restrictTo G Dᶜ).edges + 10 := by
  have sum := degree_sum_lower b Dᶜ
  have count := delete_count G D
  have n := card_add_card_compl D
  rw [Fintype.card_fin] at n
  have bound := b.extremal
  omega

theorem order_lower (b : InitialBounds G) : 29 ≤ G.n := by
  classical
  have sum := degree_sum_lower b univ
  rw [card_univ,Fintype.card_fin] at sum
  have total : ∑ x : Fin G.n, G.deg x = 2 * G.edges := G.graph.sum_degrees_eq_twice_card_edges
  have bound := b.extremal
  omega

/-- Deleting two vertices always works. For three, it suffices that every
seven-cut misses at least one member of the deleted set. -/
theorem deletion_connected (conn : KConnected 7 G) (b : InitialBounds G)
    (D : Finset (Fin G.n)) (small : D.card ≤ 3)
    (avoid : D.card = 3 → ∀ A, SevenSide G A → ¬ D ⊆ G.boundary A) :
    FiveConnectedOn G Dᶜ := by
  constructor
  · have n := card_add_card_compl D
    rw [Fintype.card_fin] at n
    have m := order_lower b
    omega
  intro A _ B _ na nb sep
  have lo := conn.2 A B na nb sep
  have count : (G.boundary A ∩ Dᶜ).card + (G.boundary A ∩ D).card =
      (G.boundary A).card := by
    rw [← card_union_of_disjoint, ← inter_union_distrib_left, union_comm Dᶜ D, union_compl, inter_univ]
    exact disjoint_left.mpr fun _ p q => mem_compl.mp (mem_inter.mp p).2 (mem_inter.mp q).2
  have up := card_le_card (show G.boundary A ∩ D ⊆ D from inter_subset_right)
  apply Classical.byContradiction
  intro fail
  have s : SevenSide G A := ⟨na,by omega,B,nb,sep⟩
  have eq : G.boundary A ∩ D = D := eq_of_subset_of_card_le inter_subset_right (by omega)
  apply avoid (by omega) A s
  intro x hx
  exact (mem_inter.mp (show x ∈ G.boundary A ∩ D by rw [eq]; exact hx)).1

/-- Label five members of a contact set without prescribing their order. -/
theorem label_five {V : Type} (X : Finset V) (large : 5 ≤ X.card) :
    ∃ f : Fin 5 ↪ V, ∀ i, f i ∈ X := by
  classical
  let e : Fin 5 ↪ ↥X := (Fin.castLEEmb (show 5 ≤ Fintype.card ↥X by simpa using large)).trans
    (Fintype.equivFin ↥X).symm.toEmbedding
  exact ⟨e.trans (Function.Embedding.subtype (· ∈ X)),fun i => (e i).property⟩

#print axioms deletion_connected

end SevenColour.EndCount
