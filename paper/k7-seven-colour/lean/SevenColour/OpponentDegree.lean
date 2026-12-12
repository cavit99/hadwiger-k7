import SevenColour.OpponentPiece

namespace SevenColour.Opponents
open C21 C21.Graph EndCount Triple Finset
open scoped Classical
variable {G : Graph} {e : Pair G} {T : Finset (Pair G)} {J : SimpleGraph (Fin G.n)}
  {A R : Finset (Fin G.n)}

theorem Fan.initial_total (h : Fan G e T) (three : T.card = 3) (p : Folded G T J)
    (facts : CountFacts G) :
    4 * (removed G e T)ᶜ.card ≤
      (restrictTo ⟨G.n,J⟩ (removed G e T)ᶜ).edges + 10 := by
  let H := Graph.mk G.n J
  let D := removed G e T
  let X := Ends (G := G) e
  have size : X.card = 2 := by simp [X,Ends,h.low.1.ne]
  have d : D.card = 5 := (h.labels three).1
  have same : (∑ v ∈ D, H.deg v) ≤ ∑ v ∈ X, G.deg v := by
    have sep := h.clear
    rw [tips_eq,disjoint_union_right] at sep
    rw [show D = X ∪ tails G T from rfl,sum_union sep.2]
    have zero (v) (m : v ∈ tails G T) : H.deg v = 0 := by
      rw [← card_neighbours,card_eq_zero]
      ext u
      simp only [not_mem_empty,iff_false]
      exact fun a => mem_compl.mp (p.support ((mem_neighbours _ _ _).mp a)) m
    rw [sum_eq_zero zero,add_zero]
    exact sum_le_sum fun v m => p.degree v (disjoint_left.mp h.clear m)
  have hand : (∑ v, G.deg v) = 2 * G.edges := G.graph.sum_degrees_eq_twice_card_edges
  have hand' : (∑ v, H.deg v) = 2 * H.edges := H.graph.sum_degrees_eq_twice_card_edges
  rw [← sum_add_sum_compl X] at hand
  rw [← sum_add_sum_compl D] at hand'
  have dx := card_add_card_compl X
  have dd := card_add_card_compl D
  rw [size,Fintype.card_fin] at dx
  rw [d,Fintype.card_fin] at dd
  have low := degree_sum_lower facts.initial Xᶜ
  have high := slack_eq facts.toSevenCutFacts
  have b := facts.three
  have count := delete_count H D
  change (∑ v ∈ Dᶜ, H.deg v) ≤ H.edges + (restrictTo H Dᶜ).edges at count
  have loss := p.loss
  rw [three] at loss
  change 2 * G.edges ≤ 2 * H.edges + _ + _ at loss
  change 4 * Dᶜ.card ≤ (restrictTo H Dᶜ).edges + 10
  omega

/-- Each lost duplicate at an uncontracted vertex is paid for by the
retained name of the matching edge. -/
theorem Fan.paid (h : Fan G e T) (p : Folded G T J) {v : Fin G.n}
    (out : v ∉ zone G e T) :
    G.deg v ≤ (nbr J (removed G e T)ᶜ v).card + (nbr J (heads G T) v).card + 1 +
      (if v ∈ common G e.1 e.2 then 1 else 0) := by
  let U := T.filter (fun f => J.Adj v f.1)
  have sub : U ⊆ T := filter_subset _ _
  have inside : heads G U ⊆ nbr J (heads G T) v := by
    intro w m
    obtain ⟨f,n,rfl⟩ := mem_image.mp m
    exact mem_filter.mpr ⟨mem_image_of_mem _ (sub n),(mem_filter.mp n).2⟩
  have cost := card_le_card inside
  rw [(h.sub sub).split.2.1] at cost
  let X := G.neighbours v ∩ Ends (G := G) e
  have few : X.card ≤ 1 + (if v ∈ common G e.1 e.2 then 1 else 0) := by
    have inc : X ⊆ Ends (G := G) e := inter_subset_right
    have two : (Ends (G := G) e).card = 2 := by simp [Ends,h.low.1.ne]
    by_cases n : v ∈ common G e.1 e.2
    · rw [if_pos n]
      exact (card_le_card inc).trans two.le
    rw [if_neg n]
    by_contra! many
    have eq := eq_of_subset_of_card_le inc (by omega)
    have adj (x) (mx : x ∈ Ends (G := G) e) : v ∈ G.neighbours x :=
      (mem_neighbours _ _ _).mpr ((mem_neighbours _ _ _).mp
        (mem_inter.mp (show x ∈ X from eq.symm ▸ mx)).1).symm
    exact n (mem_inter.mpr ⟨adj _ (mem_insert_self _ _),adj _ (mem_insert_of_mem (mem_singleton_self _))⟩)
  have vn : v ∉ tips G T := fun m => out (mem_union_right _ m)
  have inc : G.neighbours v ⊆ (nbr J (removed G e T)ᶜ v ∪ tails G U) ∪ X := by
    intro w m
    by_cases a : w ∈ Ends (G := G) e
    · exact mem_union_right _ (mem_inter.mpr ⟨m,a⟩)
    apply mem_union_left
    have vw := (mem_neighbours _ _ _).mp m
    by_cases b : w ∈ tips G T
    · obtain ⟨f,mf,wf⟩ := mem_biUnion.mp b
      have edge := p.send f mf v vn w wf vw
      have fu : f ∈ U := mem_filter.mpr ⟨mf,edge⟩
      rcases mem_insert.mp wf with rfl | t
      · have ht : f.1 ∈ heads G T := mem_image_of_mem _ mf
        have nt := disjoint_left.mp h.split.1 ht
        exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr fun o => (mem_union.mp o).elim a nt,edge⟩)
      exact mem_union_right _ (mem_image.mpr ⟨f,fu,(mem_singleton.mp t).symm⟩)
    have t : w ∉ removed G e T := fun m => (mem_union.mp m).elim a
      (fun z => b (by rw [tips_eq]; exact mem_union_right _ z))
    exact mem_union_left _ (mem_filter.mpr ⟨mem_compl.mpr t,(p.same vn b).mpr vw⟩)
  have top := (card_le_card inc).trans (card_union_le _ _)
  have mid := card_union_le (nbr J (removed G e T)ᶜ v) (tails G U)
  rw [card_neighbours] at top
  rw [(h.sub sub).split.2.2] at mid
  omega

#print axioms Fan.paid
#print axioms Fan.initial_total

theorem nbr_mem {V : Type} {H : SimpleGraph V} {S : Finset V} {v w : V} :
    w ∈ nbr H S v ↔ w ∈ S ∧ H.Adj v w := mem_filter

theorem Fan.dummy_density (h : Fan G e T) (p : Folded G T J)
    (facts : CountFacts G) (q : Piece ⟨G.n,J⟩ (removed G e T) (roots G e T) A)
    (eq : (Graph.mk G.n J).boundary A \ removed G e T = R)
    (inc : heads G T ⊆ R) (x : Fin G.n) (mx : x ∈ removed G e T) :
    2 * (A.card : ℤ) - 1 ≤ twiceDensity (star ⟨G.n,J⟩ x A).graph A (insert x R) := by
  let H := star ⟨G.n,J⟩ x A
  let K := insert x R
  have out : x ∉ R := by rw [← eq]; exact fun m => (mem_sdiff.mp m).2 mx
  have point (v) (m : v ∈ A) : G.deg v + 1 ≤
      (nbr H.graph A v).card + 2 * (nbr H.graph K v).card := by
    have b := h.paid p (fun t => disjoint_left.mp (outside q).1 m t)
    rw [if_neg (show v ∉ common G e.1 e.2 from disjoint_left.mp (outside q).2 m)] at b
    have vx : v ≠ x := fun e => mem_compl.mp (mem_sdiff.mp (q.allowed m)).1 (e.symm ▸ mx)
    have cover : nbr J (removed G e T)ᶜ v ⊆ nbr H.graph A v ∪ nbr J R v := by
      intro w n
      obtain ⟨a,adj⟩ := mem_filter.mp n
      by_cases wa : w ∈ A
      · exact mem_union_left _ (nbr_mem.mpr ⟨wa,Or.inl adj⟩)
      apply mem_union_right
      apply mem_filter.mpr
      rw [← eq]
      exact ⟨mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨wa,v,m,adj⟩,mem_compl.mp a⟩,adj⟩
    have le := (card_le_card cover).trans (card_union_le _ _)
    have head : nbr J (heads G T) v ⊆ nbr J R v := filter_subset_filter _ inc
    have r := card_le_card head
    have extra : insert x (nbr J R v) ⊆ nbr H.graph K v := by
      intro w n
      rcases mem_insert.mp n with rfl | n
      · exact nbr_mem.mpr ⟨mem_insert_self _ _,Or.inr ⟨vx,Or.inr ⟨rfl,m⟩⟩⟩
      obtain ⟨a,e⟩ := mem_filter.mp n
      exact nbr_mem.mpr ⟨mem_insert_of_mem a,Or.inl e⟩
    have more := card_le_card extra
    rw [card_insert_of_not_mem (show x ∉ nbr J R v from fun m => out (nbr_mem.mp m).1)] at more
    omega
  have total := sum_le_sum point
  rw [sum_add_distrib,sum_add_distrib,sum_const,smul_eq_mul,mul_one,← mul_sum,
    swap_count _ A K] at total
  have lower := degree_sum_lower facts.initial A
  change _ ≤ twiceDensity H.graph A K
  unfold twiceDensity
  have arith (n d a b : ℕ) (l : 9*n ≤ d+1) (t : d+n ≤ a+2*b) :
      2*(n : ℤ)-1 ≤ (a : ℤ)+2*b-8*n := by omega
  exact arith _ _ _ _ lower total

#print axioms Fan.dummy_density
end SevenColour.Opponents
