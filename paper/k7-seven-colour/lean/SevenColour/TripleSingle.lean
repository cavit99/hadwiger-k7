import SevenColour.TripleAllocate

namespace SevenColour.Triple
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

variable {G : Graph} {x y z : Fin G.n} {W A : Finset (Fin G.n)}

/-- Every maximal first removal is terminal and supplies (8) at any
of the three deleted vertices, through the same interior. -/
theorem single (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (free : ¬ IsMinor K7 G.graph)
    (critical : CriticalAt 7 G) (h : Witness G x y z W)
    (p : MaximalPiece G {x,y,z} W A) :
    (restrictTo (completeAt G {x,y,z} A) ({x,y,z} ∪ A)ᶜ).edges + 10 <
      4 * ({x,y,z} ∪ A)ᶜ.card ∧
    ∀ b ∈ ({x,y,z} : Finset (Fin G.n)), ∃ r : Fin 5 ↪ Fin G.n,
      rootSet (G := G) r = insert b (G.boundary A \ {x,y,z}) ∧
      Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id) := by
  have facts := section_two mc me rst dv G free critical
  have steps : Completions W G.graph {x,y,z} (completeAt G {x,y,z} A).graph
      ({x,y,z} ∪ A) := .more p (.stop _ _)
  have last := terminal_deficit dv facts free h steps
    (fun _ => at_most_one mc me rst dv free critical x y z h p)
  refine ⟨last,?_⟩
  intro b bd
  have first := deletion_density facts.initial _ h.three.le
  have drop : potential (completeAt G {x,y,z} A).graph ({x,y,z} ∪ A) <
      potential G.graph {x,y,z} := by
    unfold potential
    change ((restrictTo (completeAt G {x,y,z} A) ({x,y,z} ∪ A)ᶜ).edges : ℤ) - _ <
      ((restrictTo G ({x,y,z} : Finset (Fin G.n))ᶜ).edges : ℤ) - _
    change (restrictTo (completeAt G {x,y,z} A) ({x,y,z} ∪ A)ᶜ).edges + 10 < _ at last
    omega
  have four := (p.toPiece.seven facts.conn h.three h.order h.away).2.2
  have outside : b ∉ G.boundary A \ {x,y,z} := fun m => (mem_sdiff.mp m).2 bd
  obtain ⟨r,eq⟩ := label_set G (insert b (G.boundary A \ {x,y,z}))
    (by simp [outside,four])
  exact ⟨r,eq,loss_clique dv facts h.three h.order h.away (.stop _ _) p drop b bd r eq⟩

theorem rigid {m n k l d t : ℕ}
    (light : m + 10 < 4*n) (low : 8 ≤ k+d) (high : t+d ≤ 4)
    (edges : m+5+l+15 ≤ 5*(n+2)+t)
    (degrees : 9*(n-4)+k+12 ≤ 2*m+l+1) :
    m+11 = 4*n ∧ k+d = 8 ∧ t+d = 4 ∧ m+5+l+15 = 5*(n+2)+t := by
  omega

#print axioms single
#print axioms rigid

variable {D : Finset (Fin G.n)}

theorem split_survivors (sub : D ⊆ G.boundary A) :
    (D ∪ A)ᶜ = opposite G A ∪ (G.boundary A \ D) ∧
    Disjoint (opposite G A) (G.boundary A \ D) := by
  constructor
  · ext u
    simp only [opposite,closed,mem_compl,mem_union,mem_sdiff]
    have := @sub u
    have : u ∈ G.boundary A → u ∉ A := fun m => ((mem_vertexBoundary _ _ _).mp m).1
    tauto
  exact disjoint_left.mpr fun _ m h => mem_compl.mp m (mem_union_right _ (mem_sdiff.mp h).1)

theorem degree_count (bounds : InitialBounds G) (sub : D ⊆ G.boundary A)
    (four : (G.boundary A \ D).card = 4) :
    let B := opposite G A
    let R := G.boundary A \ D
    let U := (D ∪ A)ᶜ
    9 * (U.card - 4) + (∑ u ∈ R, (G.neighbours u ∩ B).card) + 12 ≤
      2 * (restrictTo (completeAt G D A) U).edges +
      (∑ b ∈ B, (G.neighbours b ∩ D).card) + 1 := by
  classical
  let B := opposite G A
  let R := G.boundary A \ D
  let U := (D ∪ A)ᶜ
  let H := restrictTo (completeAt G D A) U
  obtain ⟨eq,dis⟩ := split_survivors sub
  change U = B ∪ R at eq
  change Disjoint B R at dis
  change R.card = 4 at four
  have safe (v) (m : v ∈ U) : v ∉ A := fun a => mem_compl.mp m (mem_union_right _ a)
  have base (b) (hb : b ∈ B) : G.deg b = H.deg b + (G.neighbours b ∩ D).card := by
    have bu : b ∈ U := eq.symm ▸ mem_union_left R hb
    have nr := disjoint_left.mp dis hb
    have s : G.neighbours b = H.neighbours b ∪ (G.neighbours b ∩ D) := by
      ext v
      rw [mem_union,mem_inter,mem_neighbours,mem_neighbours]
      constructor
      · intro e
        by_cases vd : v ∈ D
        · exact Or.inr ⟨e,vd⟩
        have va : v ∉ A := fun a => (sep_opposite G A).2 v a b hb e.symm
        exact Or.inl ⟨⟨safe _ bu,va,Or.inl e⟩,bu,mem_compl.mpr fun m =>
          (mem_union.mp m).elim vd va⟩
      rintro (⟨⟨_,_,e | m⟩,_,_⟩ | ⟨e,_⟩)
      · exact e
      · exact (nr m.1).elim
      exact e
    have sep : Disjoint (H.neighbours b) (G.neighbours b ∩ D) := by
      apply disjoint_left.mpr
      intro v a c
      exact mem_compl.mp ((mem_neighbours _ _ _).mp a).2.2 (mem_union_left _ (mem_inter.mp c).2)
    rw [← card_neighbours,← card_neighbours]
    exact (congrArg card s).trans (card_union_of_disjoint sep)
  have rim (r) (hr : r ∈ R) : (G.neighbours r ∩ B).card + 3 ≤ H.deg r := by
    have ru : r ∈ U := eq.symm ▸ mem_union_right B hr
    have s : (G.neighbours r ∩ B) ∪ R.erase r ⊆ H.neighbours r := by
      intro v m
      apply (mem_neighbours _ _ _).mpr
      rcases mem_union.mp m with a | c
      · have vu : v ∈ U := eq.symm ▸ mem_union_left R (mem_inter.mp a).2
        exact ⟨⟨safe _ ru,safe _ vu,Or.inl ((mem_neighbours _ _ _).mp (mem_inter.mp a).1)⟩,ru,vu⟩
      obtain ⟨ne,vr⟩ := mem_erase.mp c
      have vu : v ∈ U := eq.symm ▸ mem_union_right B vr
      exact ⟨⟨safe _ ru,safe _ vu,Or.inr ⟨hr,vr,ne.symm⟩⟩,ru,vu⟩
    have t := card_le_card s
    rw [card_union_of_disjoint (dis.mono inter_subset_right (erase_subset _ _)),
      card_erase_of_mem hr,four,card_neighbours] at t
    exact t
  have hand : (∑ v ∈ U, H.deg v) = 2 * H.edges := by
    have handshaking (L : Graph) : (∑ v : Fin L.n, L.deg v) = 2 * L.edges :=
      L.graph.sum_degrees_eq_twice_card_edges
    have total := handshaking H
    rw [← total]
    apply sum_subset (subset_univ _)
    intro v _ out
    rw [← card_neighbours,card_eq_zero]
    ext w
    simp only [not_mem_empty,iff_false]
    exact fun m => out ((mem_neighbours _ _ _).mp m).2.1
  have bs := degree_sum_lower bounds B
  rw [sum_congr rfl base,sum_add_distrib] at bs
  have rs := sum_le_sum rim
  rw [sum_add_distrib,sum_const,smul_eq_mul,four] at rs
  rw [eq,sum_union dis] at hand
  have size := congrArg card eq
  rw [card_union_of_disjoint dis,four] at size
  change 9 * (U.card - 4) + (∑ u ∈ R, (G.neighbours u ∩ B).card) + 12 ≤
    2 * H.edges + (∑ b ∈ B, (G.neighbours b ∩ D).card) + 1
  omega

#print axioms degree_count

end SevenColour.Triple
