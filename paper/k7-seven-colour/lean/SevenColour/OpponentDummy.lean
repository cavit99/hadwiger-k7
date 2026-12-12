import SevenColour.OpponentDegree

namespace SevenColour.Opponents
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Triple Finset

structure Situation (G : Graph) (e : Pair G) (T : Finset (Pair G)) (J : SimpleGraph (Fin G.n)) : Prop where
  fan : Fan G e T
  three : T.card = 3
  fold : Folded G T J
  facts : CountFacts G
  dv : RootedTargets
  connected : ∀ A, Disjoint A (zone G e T) → A.Nonempty → G.boundary A ⊆ zone G e T →
    A = (zone G e T)ᶜ
  piece : ∀ A, Piece ⟨G.n,J⟩ (removed G e T) (roots G e T) A →
    ∃ u ∉ zone G e T, (Graph.mk G.n J).boundary A \ removed G e T = insert u (heads G T)

variable {G : Graph} {e : Pair G} {T : Finset (Pair G)} {J L : SimpleGraph (Fin G.n)}
  {A F : Finset (Fin G.n)}

theorem Situation.four (s : Situation G e T J)
    (q : Piece ⟨G.n,J⟩ (removed G e T) (roots G e T) A) :
    ((Graph.mk G.n J).boundary A \ removed G e T).card = 4 := by
  obtain ⟨u,out,eq⟩ := s.piece A q
  have n : u ∉ heads G T := fun m => out (by rw [zone_eq]; exact mem_union_right _ m)
  rw [eq,card_insert_of_not_mem n,s.fan.split.2.1,s.three]

theorem Situation.five (s : Situation G e T J)
    (q : Piece ⟨G.n,J⟩ (removed G e T) (roots G e T) A)
    (x : Fin G.n) (mx : x ∈ removed G e T) :
    FiveOutside (star ⟨G.n,J⟩ x A).graph A
      (insert x ((Graph.mk G.n J).boundary A \ removed G e T)) := by
  let H := Graph.mk G.n J
  let D := removed G e T
  let R := H.boundary A \ D
  apply expansion_of_boundary (star H x A)
  intro Z sub ne
  have size : 4 ≤ (H.boundary Z \ D).card := by
    by_contra! small
    have p : Piece H D (roots G e T) Z := ⟨ne,sub.trans q.allowed,small.le⟩
    exact (Nat.ne_of_lt small) (s.four p)
  have out : x ∉ H.boundary Z \ D := fun a => (mem_sdiff.mp a).2 mx
  have big : 5 ≤ (insert x (H.boundary Z \ D)).card := by rw [card_insert_of_not_mem out]; omega
  apply big.trans
  apply card_le_card
  intro v m
  rcases mem_insert.mp m with rfl | a
  · obtain ⟨z,hz⟩ := ne
    have vn : v ∉ Z := fun h => mem_compl.mp (mem_sdiff.mp (q.allowed (sub h))).1 mx
    exact mem_inter.mpr ⟨(mem_vertexBoundary _ _ _).mpr
      ⟨vn,z,hz,Or.inr ⟨ne_of_mem_of_not_mem hz vn,Or.inr ⟨rfl,sub hz⟩⟩⟩,
      mem_union_right _ (mem_insert_self _ _)⟩
  obtain ⟨b,n⟩ := mem_sdiff.mp a
  obtain ⟨vz,z,hz,edge⟩ := (mem_vertexBoundary _ _ _).mp b
  refine mem_inter.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨vz,z,hz,Or.inl edge⟩,?_⟩
  by_cases va : v ∈ A
  · exact mem_union_left _ va
  exact mem_union_right _ (mem_insert_of_mem (mem_sdiff.mpr
    ⟨(mem_vertexBoundary _ _ _).mpr ⟨va,z,sub hz,edge⟩,n⟩))

theorem four_six (k : Fin 5) : edgeCount (fourLabels k) ≤ 6 := by
  classical
  let H := fourLabels k
  have zero : H.degree k = 0 := by
    rw [SimpleGraph.degree_eq_zero_iff_not_mem_support]
    rintro ⟨x,h⟩
    exact h.2.1 rfl
  have few (i) (m : i ∈ (univ : Finset (Fin 5)).erase k) : H.degree i ≤ 3 := by
    have sub : H.neighborFinset i ⊆ (univ.erase k).erase i := by
      intro j n
      have e := (H.mem_neighborFinset _ _).mp n
      exact mem_erase.mpr ⟨e.ne.symm,mem_erase.mpr ⟨e.2.2,mem_univ _⟩⟩
    have le := card_le_card sub
    rw [SimpleGraph.card_neighborFinset_eq_degree,card_erase_of_mem m,
      card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at le
    exact le
  have b := sum_le_sum few
  rw [sum_const,smul_eq_mul,card_erase_of_mem (mem_univ _),card_univ,Fintype.card_fin] at b
  have count := H.sum_degrees_eq_twice_card_edges
  rw [← sum_erase_add _ _ (mem_univ k),zero] at count
  change Nat.card H.edgeSet ≤ 6
  rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card]
  omega

theorem Situation.replace (s : Situation G e T J)
    (past : Completions (roots G e T) J (removed G e T) L F)
    (q : Piece ⟨G.n,L⟩ F (roots G e T) A) (two : 2 ≤ A.card) :
    Nonempty (Replacement (completeAt ⟨G.n,L⟩ F A).graph L) := by
  obtain ⟨orig,eq,_⟩ := past.original q
  obtain ⟨u,_,bd⟩ := s.piece A orig
  have large := s.fan.piece_size s.three s.fold s.facts orig u bd two
  let D := removed G e T
  let R := (Graph.mk G.n J).boundary A \ D
  let x := e.1
  have mx : x ∈ D := mem_union_left _ (mem_insert_self _ _)
  have out : x ∉ R := fun m => (mem_sdiff.mp m).2 mx
  have five : (insert x R).card = 5 := by
    rw [card_insert_of_not_mem out]
    exact congrArg Nat.succ (s.four orig)
  let H := star ⟨G.n,J⟩ x A
  obtain ⟨r,kr⟩ := label_set H (insert x R) five
  have root : x ∈ rootSet (G := H) r := by rw [kr]; exact mem_insert_self _ _
  obtain ⟨k,hk⟩ := (mem_roots _ _).mp root
  have labels : ∀ t, t ∈ (Graph.mk G.n L).boundary A \ F ↔ ∃ i, r i = t ∧ i ≠ k := by
    intro t
    rw [eq]
    change t ∈ R ↔ _
    constructor
    · intro m
      have tr : t ∈ rootSet (G := H) r := by rw [kr]; exact mem_insert_of_mem m
      obtain ⟨i,hi⟩ := (mem_roots _ _).mp tr
      exact ⟨i,hi,fun same => out ((hi.symm.trans ((congrArg r same).trans hk)) ▸ m)⟩
    rintro ⟨i,rfl,ik⟩
    have m : r i ∈ rootSet (G := H) r := (mem_roots _ _).mpr ⟨i,rfl⟩
    rw [kr] at m
    exact (mem_insert.mp m).resolve_left fun a => ik (r.injective (a.trans hk.symm))
  have kept : ∀ a ∉ F, ∀ b ∉ F, H.graph.Adj a b → L.Adj a b := by
    rintro a ma b mb (adj | ⟨_,t | t⟩)
    · exact past.survive.2 _ ma _ mb adj
    · exact (ma (t.1.symm ▸ past.survive.1 mx)).elim
    exact (mb (t.1.symm ▸ past.survive.1 mx)).elim
  have sep : Disjoint A (rootSet (G := H) r) := by
    rw [kr]
    apply disjoint_left.mpr
    intro a m n
    rcases mem_insert.mp n with rfl | t
    · exact mem_compl.mp (mem_sdiff.mp (orig.allowed m)).1 mx
    exact ((mem_vertexBoundary _ _ _).mp (mem_sdiff.mp t).1).1 m
  have exp : FiveOutside H.graph A (rootSet (G := H) r) := by rw [kr]; exact s.five orig x mx
  have inc : heads G T ⊆ R := by unfold R D; rw [bd]; exact subset_insert _ _
  have den : 2 * (A.card : ℤ) - 1 ≤ twiceDensity H.graph A (rootSet (G := H) r) := by
    rw [kr]
    exact s.fan.dummy_density s.fold s.facts orig rfl inc x mx
  rw [density_restrict H A _ sep] at den
  obtain ⟨M⟩ := s.dv (restrictTo H (A ∪ rootSet r)) r A (restrictedSide (G := H) sep) (light_of_five H A _ exp) (fourLabels k)
    (by have := four_six k; unfold Allowed; omega)
  exact realize (G := H) L (q.allowed.trans sdiff_subset) kept r k labels (liftRestricted M)

#print axioms Situation.replace
end SevenColour.Opponents
