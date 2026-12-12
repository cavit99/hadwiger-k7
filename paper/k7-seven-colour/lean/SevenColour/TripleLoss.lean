import SevenColour.TripleDensity

/-! Equation (8). The six edges placed on the four surviving neighbours
must be counted with credit for just the edges already present. -/

namespace SevenColour.Triple

open C21 C21.Graph EndCount Finset

variable {G : Graph} {A D R : Finset (Fin G.n)}

theorem clique_four_edges (size : R.card = 4)
    (all : ∀ x ∈ R, ∀ y ∈ R, x ≠ y → G.graph.Adj x y) :
    (restrictTo G R).edges = 6 := by
  classical
  let J := restrictTo G R
  have degree (u) : J.deg u = if u ∈ R then 3 else 0 := by
    rw [← card_neighbours]
    by_cases m : u ∈ R
    · have eq : J.neighbours u = R.erase u := by
        ext x
        rw [mem_neighbours,mem_erase]
        change (G.graph.Adj u x ∧ u ∈ R ∧ x ∈ R) ↔ _
        exact ⟨fun h => ⟨h.1.ne.symm,h.2.2⟩,fun h => ⟨all _ m _ h.2 h.1.symm,m,h.2⟩⟩
      rw [if_pos m,eq,card_erase_of_mem m,size]
    have eq : J.neighbours u = ∅ := by
      ext x
      simp only [mem_neighbours,not_mem_empty,iff_false]
      exact fun h => m h.2.1
    rw [if_neg m,eq,card_empty]
  have hand (L : Graph) : (∑ x : Fin L.n, L.deg x) = 2 * L.edges :=
    L.graph.sum_degrees_eq_twice_card_edges
  have count := hand J
  rw [sum_congr rfl (fun x _ => degree x),← sum_filter] at count
  have eq : univ.filter (· ∈ R) = R := by ext x; simp
  rw [eq,sum_const,smul_eq_mul,size] at count
  change J.edges = 6
  omega

theorem new_edges (G : Graph) (D A : Finset (Fin G.n))
    (size : (G.boundary A \ D).card = 4) :
    (restrictTo G (D ∪ A)ᶜ).edges + 6 ≤
      (restrictTo (completeAt G D A) (D ∪ A)ᶜ).edges +
      (restrictTo G (G.boundary A \ D)).edges := by
  classical
  let R := G.boundary A \ D
  let U := (D ∪ A)ᶜ
  let J := completeAt G D A
  have ru : R ⊆ U := by
    intro x hx
    obtain ⟨m,n⟩ := mem_sdiff.mp hx
    exact mem_compl.mpr fun t => (mem_union.mp t).elim n ((mem_vertexBoundary _ _ _).mp m).1
  have safe (x) (m : x ∈ U) : x ∉ A := fun a => mem_compl.mp m (mem_union_right _ a)
  have six : (restrictTo J R).edges = 6 := by
    apply clique_four_edges (G := J) (R := R) size
    intro x hx y hy ne
    exact ⟨safe _ (ru hx),safe _ (ru hy),Or.inr ⟨hx,hy,ne⟩⟩
  let X := (restrictTo G U).graph.edgeFinset
  let Y := (restrictTo J R).graph.edgeFinset
  have incl : X ∪ Y ⊆ (restrictTo J U).graph.edgeFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      apply SimpleGraph.mem_edgeFinset.mpr
      rcases mem_union.mp h with a | b
      · obtain ⟨adj,m,n⟩ := SimpleGraph.mem_edgeFinset.mp a
        exact ⟨⟨safe x m,safe y n,Or.inl adj⟩,m,n⟩
      obtain ⟨adj,m,n⟩ := SimpleGraph.mem_edgeFinset.mp b
      exact ⟨adj,ru m,ru n⟩
  have overlap : X ∩ Y ⊆ (restrictTo G R).graph.edgeFinset := by
    intro e
    induction e using Sym2.inductionOn with
    | _ x y =>
      intro h
      obtain ⟨a,b⟩ := mem_inter.mp h
      obtain ⟨adj,_⟩ := SimpleGraph.mem_edgeFinset.mp a
      obtain ⟨_,m,n⟩ := SimpleGraph.mem_edgeFinset.mp b
      exact SimpleGraph.mem_edgeFinset.mpr ⟨adj,m,n⟩
  have t := Nat.add_le_add (card_le_card incl) (card_le_card overlap)
  rw [card_union_add_card_inter] at t
  change (restrictTo G U).edges + 6 ≤ (restrictTo J U).edges + (restrictTo G R).edges
  rw [← six,edges_card,edges_card,edges_card,edges_card]
  exact t

theorem loss_bound (G : Graph) (D A : Finset (Fin G.n))
    (sub : A ⊆ Dᶜ) (size : (G.boundary A \ D).card = 4)
    (loss : potential (completeAt G D A).graph (D ∪ A) < potential G.graph D) :
    4 * A.card + 7 ≤ (restrictTo G Dᶜ).incident A + (restrictTo G (G.boundary A \ D)).edges := by
  have dis : Disjoint A (D ∪ A)ᶜ :=
    disjoint_left.mpr fun _ a t => mem_compl.mp t (mem_union_right _ a)
  have eq : A ∪ (D ∪ A)ᶜ = Dᶜ := by
    ext x
    simp only [mem_union,mem_compl]
    by_cases m : x ∈ A
    · simp [m,mem_compl.mp (sub m)]
    simp [m]
  have count := card_union_of_disjoint dis
  rw [eq] at count
  have part := edge_partition G dis
  rw [eq] at part
  have six := new_edges G D A size
  change ((restrictTo (completeAt G D A) (D ∪ A)ᶜ).edges : ℤ) - 4 * ((D ∪ A)ᶜ.card : ℤ)
    < ((restrictTo G Dᶜ).edges : ℤ) - 4 * (Dᶜ.card : ℤ) at loss
  omega

#print axioms loss_bound

end SevenColour.Triple
