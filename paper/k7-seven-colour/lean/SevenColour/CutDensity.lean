import SevenColour.RootDensity

/-! Fix one omitted pair. At least one of the two closed sides gives
all ten contacts on the other five vertices. -/

namespace SevenColour.EndCount

open C21 C21.Graph C21.Graph.RootedSeparation Finset

variable {G : Graph} {A B K : Finset (Fin G.n)}

theorem cover_edges (sep : G.Separated A B) (K : Finset (Fin G.n)) :
    (restrictTo G (A ∪ B ∪ K)).edges ≤
      (restrictTo G (A ∪ K)).edges + (restrictTo G (B ∪ K)).edges := by
  classical
  rw [edges_card,edges_card,edges_card]
  apply le_trans _ (card_union_le _ _)
  apply card_le_card
  intro e
  induction e using Sym2.inductionOn with
  | _ x y =>
    rw [mem_union,SimpleGraph.mem_edgeFinset,SimpleGraph.mem_edgeFinset,
      SimpleGraph.mem_edgeFinset]
    rintro ⟨adj,m,n⟩
    simp only [mem_union] at m n
    change (G.graph.Adj x y ∧ x ∈ A ∪ K ∧ y ∈ A ∪ K) ∨
      (G.graph.Adj x y ∧ x ∈ B ∪ K ∧ y ∈ B ∪ K)
    simp only [mem_union]
    rcases m with (a | b) | k <;> rcases n with (a' | b') | k'
    · exact Or.inl ⟨adj,.inl a,.inl a'⟩
    · exact (sep.2 x a y b' adj).elim
    · exact Or.inl ⟨adj,.inl a,.inr k'⟩
    · exact (sep.2 y a' x b adj.symm).elim
    · exact Or.inr ⟨adj,.inl b,.inl b'⟩
    · exact Or.inr ⟨adj,.inl b,.inr k'⟩
    · exact Or.inl ⟨adj,.inr k,.inl a'⟩
    · exact Or.inr ⟨adj,.inr k,.inl b'⟩
    exact Or.inl ⟨adj,.inr k,.inr k'⟩

theorem disjoint_boundary {A K : Finset (Fin G.n)} (sub : K ⊆ G.boundary A) :
    Disjoint A K := disjoint_left.mpr fun _ a k => ((mem_vertexBoundary _ _ _).mp (sub k)).1 a

theorem side_density (b : InitialBounds G) (s : SevenSide G A)
    (sub : K ⊆ G.boundary A) (size : K.card = 5) :
    4 * A.card + 10 ≤ (restrictTo G (A ∪ K)).edges ∨
      4 * (opposite G A).card + 10 ≤ (restrictTo G (opposite G A ∪ K)).edges := by
  let B := opposite G A
  let D := G.boundary A \ K
  have small : D.card = 2 := by
    unfold D
    rw [card_sdiff sub,s.order,size]
  have eq : Dᶜ = A ∪ B ∪ K := by
    ext x
    simp only [D,B,opposite,closed,mem_compl,mem_sdiff,mem_union]
    by_cases a : x ∈ A
    · have out : x ∉ G.boundary A := fun h => ((mem_vertexBoundary _ _ _).mp h).1 a
      simp [a,out]
    by_cases k : x ∈ K <;> simp [a,k]
  have ab : G.Separated A B := sep_opposite G A
  have dis : Disjoint (A ∪ B) K := by
    apply disjoint_left.mpr
    intro x hx k
    rcases mem_union.mp hx with a | l
    · exact disjoint_left.mp (disjoint_boundary sub) a k
    exact mem_compl.mp l (mem_union_right _ (sub k))
  have count : Dᶜ.card = A.card + B.card + 5 := by
    rw [eq,card_union_of_disjoint dis,card_union_of_disjoint ab.1,size]
  have n := card_add_card_compl D
  rw [Fintype.card_fin] at n
  have sum := degree_sum_lower b Dᶜ
  have deleted := delete_count G D
  have upper := cover_edges ab K
  rw [← eq] at upper
  have maxEdges := b.extremal
  have both : 4 * (A.card + B.card) + 24 ≤
      (restrictTo G (A ∪ K)).edges + (restrictTo G (B ∪ K)).edges := by omega
  change _ ∨ 4 * B.card + 10 ≤ (restrictTo G (B ∪ K)).edges
  omega

theorem one_clique (targets : RootedTargets) (conn : KConnected 7 G)
    (b : InitialBounds G) (s : SevenSide G A) (r : Fin 5 ↪ Fin G.n)
    (sub : rootSet r ⊆ G.boundary A) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id) ∨
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r (opposite G A) id) := by
  obtain ⟨t,eq⟩ := opposite_side conn s
  rcases side_density b s sub (roots_card r) with a | c
  · exact Or.inl (clique_by_total targets G r A (disjoint_boundary sub)
      (five_on_side conn s sub (roots_card r)) a)
  have incl : rootSet r ⊆ G.boundary (opposite G A) := by rw [eq]; exact sub
  exact Or.inr (clique_by_total targets G r _ (disjoint_boundary incl)
    (five_on_side conn t incl (roots_card r)) c)

#print axioms one_clique

end SevenColour.EndCount
