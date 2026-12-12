import SevenColour.EndContacts

/-! A single external labelled target theorem suffices for all the rooted
inputs so far. Count root edges and request only the missing pairs. -/

namespace SevenColour.EndCount

open C21 C21.Graph C21.Graph.RootedSeparation Finset

variable {G : Graph}

theorem edges_card (J : Graph) [Fintype J.graph.edgeSet] :
    J.edges = J.graph.edgeFinset.card := by
  have count (L : Graph) : L.edges = Nat.card L.graph.edgeSet := by
    classical
    rw [Nat.card_eq_fintype_card]
    exact L.graph.edgeFinset_card
  rw [count,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]

private theorem edge_count (H : SimpleGraph (Fin 5)) [Fintype H.edgeSet] :
    edgeCount H = H.edgeFinset.card := by
  rw [edgeCount,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]

/-- Paper 1's private root count, with no prescribed separation. -/
theorem five_pairs (H : SimpleGraph (Fin 5)) : edgeCount H + edgeCount Hᶜ = 10 := by
  classical
  have dis : Disjoint H.edgeFinset (Hᶜ).edgeFinset :=
    SimpleGraph.disjoint_edgeFinset.mpr disjoint_compl_right
  rw [edge_count H,edge_count Hᶜ,← card_union_of_disjoint dis,
    ← SimpleGraph.edgeFinset_sup, ← edge_count, sup_compl_eq_top, edge_count,
    SimpleGraph.card_edgeFinset_top_eq_card_choose_two]
  decide

theorem root_edge_budget (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) :
    (restrictTo G (rootSet r)).edges + missing (restrictTo G (A ∪ rootSet r)) r ≤ 10 := by
  classical
  let J := restrictTo G (A ∪ rootSet r)
  let H := rootGraph J r
  have incl : (restrictTo G (rootSet r)).graph.edgeFinset ⊆
      H.edgeFinset.image (Sym2.map r) := by
    intro p
    induction p using Sym2.inductionOn with
    | _ x y =>
      intro hp
      obtain ⟨adj,hx,hy⟩ := SimpleGraph.mem_edgeFinset.mp hp
      obtain ⟨i,rfl⟩ := (mem_roots r x).mp hx
      obtain ⟨j,rfl⟩ := (mem_roots r y).mp hy
      refine mem_image.mpr ⟨s(i,j),SimpleGraph.mem_edgeFinset.mpr ?_,rfl⟩
      exact ⟨adj,mem_union_right _ ((mem_roots _ _).mpr ⟨i,rfl⟩),
        mem_union_right _ ((mem_roots _ _).mpr ⟨j,rfl⟩)⟩
  have b := (card_le_card incl).trans card_image_le
  rw [← edges_card,← edge_count] at b
  change _ + edgeCount Hᶜ ≤ 10
  exact (Nat.add_le_add_right b _).trans (five_pairs H).le

theorem clique_by_total (targets : RootedTargets) (G : Graph) (r : Fin 5 ↪ Fin G.n)
    (A : Finset (Fin G.n)) (sep : Disjoint A (rootSet r))
    (exp : FiveOutside G.graph A (rootSet r))
    (total : 4 * A.card + 10 ≤ (restrictTo G (A ∪ rootSet r)).edges) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r A id) := by
  have budget := root_edge_budget G r A
  rw [edge_partition G sep] at total
  obtain ⟨M⟩ := fill_missing targets (restrictTo G (A ∪ rootSet r)) r A
    (restrictedSide sep) (light_of_five G A _ exp) (by unfold density; omega)
  exact ⟨liftRestricted M⟩

theorem expansion_of_boundary (G : Graph) (A K : Finset (Fin G.n))
    (b : ∀ X ⊆ A, X.Nonempty → 5 ≤ (G.boundary X ∩ (A ∪ K)).card) :
    FiveOutside G.graph A K := by
  classical
  have eq : (fun x y : Fin G.n => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin G.n)) := Subsingleton.elim _ _
  simp only [FiveOutside,outside,eq]
  intro X sub ne
  apply (b X sub ne).trans
  apply card_le_card
  intro x hx
  obtain ⟨bd,w⟩ := mem_inter.mp hx
  obtain ⟨out,a⟩ := (mem_vertexBoundary _ _ _).mp bd
  exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨w,out⟩,a⟩

theorem dense_of_targets (targets : RootedTargets) : DenseFiveRoots := by
  intro G W conn density r rs
  let A := W \ rootSet r
  have cover : A ∪ rootSet r = W := sdiff_union_of_subset rs
  have dis : Disjoint A (rootSet r) := sdiff_disjoint
  apply clique_by_total targets G r A dis
  · apply expansion_of_boundary
    intro X sub ne
    rw [cover]
    by_cases all : rootSet r ⊆ G.boundary X
    · exact (roots_card r).ge.trans (card_le_card (subset_inter all rs))
    obtain ⟨y,yr,ny⟩ := not_subset.mp all
    have out : y ∉ X := fun m => (mem_sdiff.mp (sub m)).2 yr
    apply conn.2 X (sub.trans sdiff_subset) {y} (singleton_subset_iff.mpr (rs yr))
      ne (singleton_nonempty _)
    refine ⟨disjoint_singleton_right.mpr out,?_⟩
    intro x hx z hz edge
    rw [mem_singleton.mp hz] at edge
    exact ny ((mem_vertexBoundary _ _ _).mpr ⟨out,x,hx,edge⟩)
  · rw [cover]
    have count := card_sdiff_add_card_eq_card rs
    rw [roots_card] at count
    unfold A
    omega

/-- An arbitrary five terminals on a seven-cut side satisfy the expansion
condition after the other two are omitted. -/
theorem five_on_side (conn : KConnected 7 G) {A K : Finset (Fin G.n)}
    (s : SevenSide G A) (sub : K ⊆ G.boundary A) (size : K.card = 5) :
    FiveOutside G.graph A K := by
  apply expansion_of_boundary
  intro X xa ne
  obtain ⟨Y,ny,sep⟩ := s.opposite
  have lo := conn.2 X Y ne ny ⟨sep.1.mono_left xa, fun x hx => sep.2 x (xa hx)⟩
  have incl : G.boundary X ⊆ (G.boundary X ∩ (A ∪ K)) ∪ (G.boundary A \ K) := by
    intro y hy
    by_cases w : y ∈ A ∪ K
    · exact mem_union_left _ (mem_inter.mpr ⟨hy,w⟩)
    obtain ⟨_,x,hx,e⟩ := (mem_vertexBoundary _ _ _).mp hy
    rw [mem_union,not_or] at w
    exact mem_union_right _ (mem_sdiff.mpr
      ⟨(mem_vertexBoundary _ _ _).mpr ⟨w.1,x,xa hx,e⟩,w.2⟩)
  have upper := (card_le_card incl).trans (card_union_le _ _)
  rw [card_sdiff sub,s.order,size] at upper
  omega

#print axioms dense_of_targets

end SevenColour.EndCount
