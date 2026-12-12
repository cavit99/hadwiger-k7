import SevenColour.OpponentFold

namespace SevenColour.Opponents
open C21 C21.Graph EndCount Triple Finset
variable {G : Graph} {e : Pair G} {T : Finset (Pair G)} {J : SimpleGraph (Fin G.n)}
  {A : Finset (Fin G.n)}

theorem outside (q : Piece ⟨G.n,J⟩ (removed G e T) (roots G e T) A) :
    Disjoint A (zone G e T) ∧ Disjoint A (common G e.1 e.2) := by
  rw [zone_eq]
  constructor
  · apply disjoint_left.mpr
    intro v m n
    obtain ⟨a,b⟩ := mem_sdiff.mp (q.allowed m)
    exact (mem_union.mp n).elim (mem_compl.mp a) (fun t => b (mem_union_left _ t))
  exact disjoint_left.mpr fun v m n => (mem_sdiff.mp (q.allowed m)).2 (mem_union_right _ n)

theorem Folded.expand (p : Folded G T J) (hc : Fan G e T) (dis : Disjoint A (zone G e T))
    (S : Finset (Fin G.n)) (bd : (Graph.mk G.n J).boundary A \ removed G e T ⊆ S) :
    G.boundary A ⊆ zone G e (T.filter fun f => f.1 ∈ S) ∪ (S \ heads G T) := by
  intro v m
  obtain ⟨out,u,um,uv⟩ := (mem_vertexBoundary _ _ _).mp m
  have un : u ∉ tips G T := fun t => disjoint_left.mp dis um (mem_union_right _ t)
  by_cases endpt : v ∈ Ends (G := G) e
  · exact mem_union_left _ (mem_union_left _ endpt)
  by_cases t : v ∈ tips G T
  · obtain ⟨f,n,vf⟩ := mem_biUnion.mp t
    have adj := p.send f n u un v vf uv
    have fm : f.1 ∈ S := by
      apply bd
      apply mem_sdiff.mpr
      have a : f.1 ∈ tips G T := tip n (mem_insert_self _ _)
      have notA : f.1 ∉ A := fun h => disjoint_left.mp dis h (mem_union_right _ a)
      refine ⟨(mem_vertexBoundary _ _ _).mpr ⟨notA,u,um,adj⟩,?_⟩
      intro h
      rcases mem_union.mp h with c | c
      · exact disjoint_left.mp hc.clear c a
      exact mem_compl.mp (p.support adj.symm) c
    exact mem_union_left _ (zone_ends (mem_filter.mpr ⟨n,fm⟩) vf)
  rw [tips_eq] at t
  have no := not_or.mp (mt mem_union.mpr t)
  apply mem_union_right
  refine mem_sdiff.mpr ⟨bd (mem_sdiff.mpr ⟨?_,?_⟩),no.1⟩
  · rw [← tips_eq] at t
    exact (mem_vertexBoundary _ _ _).mpr ⟨out,u,um,(p.same un t).mpr uv⟩
  exact fun m => (mem_union.mp m).elim endpt no.2

theorem Fan.piece (h : Fan G e T) (three : T.card = 3) (p : Folded G T J)
    (mc : MaderConnectivity) (me : MaderEdgeBound) (rst : RSTDegrees) (dv : RootedSeparation.RootedTargets)
    (free : ¬IsMinor K7 G.graph) (crit : CriticalAt 7 G) (facts : CountFacts G)
    (q : Piece ⟨G.n,J⟩ (removed G e T) (roots G e T) A) :
    ∃ u ∉ zone G e T, (Graph.mk G.n J).boundary A \ removed G e T = insert u (heads G T) := by
  let S := (Graph.mk G.n J).boundary A \ removed G e T
  let U := T.filter fun f => f.1 ∈ S
  let R := S \ heads G T
  have eq : heads G U = S ∩ heads G T := by
    ext v
    constructor
    · intro m
      obtain ⟨f,n,rfl⟩ := mem_image.mp m
      exact mem_inter.mpr ⟨(mem_filter.mp n).2,mem_image_of_mem _ (mem_filter.mp n).1⟩
    intro m
    obtain ⟨a,b⟩ := mem_inter.mp m
    obtain ⟨f,n,rfl⟩ := mem_image.mp b
    exact mem_image_of_mem _ (mem_filter.mpr ⟨n,a⟩)
  have sub : U ⊆ T := filter_subset _ _
  have small : U.card + R.card ≤ 4 := by
    have k := card_sdiff_add_card_inter S (heads G T)
    rw [← eq,(h.sub sub).split.2.1] at k
    rw [add_comm]
    exact k.trans_le q.small
  have apart : Disjoint R (zone G e T) := by
    rw [zone_eq]
    exact disjoint_left.mpr fun v m n =>
      (mem_union.mp n).elim (mem_sdiff.mp (mem_sdiff.mp m).1).2 (mem_sdiff.mp m).2
  have ar : Disjoint A R := by
    apply disjoint_left.mpr
    intro v m n
    exact ((mem_vertexBoundary _ _ _).mp (mem_sdiff.mp (mem_sdiff.mp n).1).1).1 m
  obtain ⟨same,one⟩ := h.small_boundary three mc me rst dv free crit facts sub apart small
    q.nonempty (outside q).1 ar (outside q).2 (p.expand h (outside q).1 S (Subset.refl _))
  obtain ⟨u,r⟩ := card_eq_one.mp one
  refine ⟨u,disjoint_left.mp apart (r.symm ▸ mem_singleton_self u),?_⟩
  rw [same] at eq
  change S = _
  have split : R ∪ (S ∩ heads G T) = S := sdiff_union_inter _ _
  rw [← eq,r] at split
  simpa using split.symm

#print axioms Fan.piece

theorem Fan.piece_size (h : Fan G e T) (three : T.card = 3) (p : Folded G T J)
    (facts : CountFacts G) (q : Piece ⟨G.n,J⟩ (removed G e T) (roots G e T) A)
    (u : Fin G.n) (eq : (Graph.mk G.n J).boundary A \ removed G e T = insert u (heads G T))
    (two : 2 ≤ A.card) : 4 ≤ A.card := by
  have dis := (outside q).1
  have bd : G.boundary A ⊆ insert u (zone G e T) := by
    have t := p.expand h dis _ eq.le
    intro x m
    rcases mem_union.mp (t m) with a | a
    · exact mem_insert_of_mem (zone_mono (filter_subset _ _) a)
    exact mem_insert.mpr (Or.inl ((mem_insert.mp (mem_sdiff.mp a).1).resolve_right (mem_sdiff.mp a).2))
  have inc (x) (m : x ∈ A) : G.neighbours x ⊆ A ∪ insert u (zone G e T) := by
    intro y n
    by_cases a : y ∈ A
    · exact mem_union_left _ a
    exact mem_union_right _ (bd ((mem_vertexBoundary _ _ _).mpr
      ⟨a,x,m,(mem_neighbours _ _ _).mp n⟩))
  obtain ⟨w,high⟩ := facts.initial.high
  obtain ⟨x,m,xw⟩ : ∃ x ∈ A, x ≠ w := by
    obtain ⟨x,m,y,n,xy⟩ := one_lt_card.mp two
    by_cases t : x = w
    · exact ⟨y,n,fun a => xy (t.trans a.symm)⟩
    exact ⟨x,m,t⟩
  have dx := high x xw
  have eight : (zone G e T).card = 8 := by rw [h.size,three]
  have nine := card_insert_le u (zone G e T)
  obtain ⟨y,n,xy⟩ : ∃ y ∈ A, G.graph.Adj x y := by
    by_contra none
    have sub : G.neighbours x ⊆ insert u (zone G e T) :=
      fun y a => (mem_union.mp (inc x m a)).resolve_left
        (fun b => none ⟨y,b,(mem_neighbours _ _ _).mp a⟩)
    have le := card_le_card sub
    rw [card_neighbours] at le
    have full := eq_of_subset_of_card_le sub (by rw [card_neighbours]; omega)
    have adj (v) (a : v ∈ Ends (G := G) e) : x ∈ G.neighbours v := by
      apply (mem_neighbours _ _ _).mpr
      apply SimpleGraph.Adj.symm
      apply (mem_neighbours _ _ _).mp
      rw [full]
      exact mem_insert_of_mem (mem_union_left _ a)
    exact disjoint_left.mp (outside q).2 m (mem_inter.mpr
      ⟨adj _ (mem_insert_self _ _),adj _ (mem_insert_of_mem (mem_singleton_self _))⟩)
  have count := card_union_add_card_inter (G.neighbours x) (G.neighbours y)
  rw [card_neighbours,card_neighbours] at count
  have cap := facts.localBounds.codegree x y xy
  have dy := facts.initial.eight y
  have top := (card_le_card (union_subset (inc x m) (inc y n))).trans (card_union_le _ _)
  omega

#print axioms Fan.piece_size
end SevenColour.Opponents
