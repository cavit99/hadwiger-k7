import SevenColour.Conflict
import SevenColour.Supported

namespace SevenColour.Matching
open C21 C21.Graph EndCount Finset

variable {G : Graph} {x y : Fin G.n}

abbrev without (G : Graph) (x : Fin G.n) := restrictTo G ({x} : Finset (Fin G.n))ᶜ

theorem delete_one (G : Graph) (x : Fin G.n) : G.edges = G.deg x + (without G x).edges := by
  have part := edge_partition G (disjoint_compl_right (a := {x}))
  rw [union_compl,BilightGlobal.incident_singleton_eq,← card_neighbours] at part
  have fn : (restrictTo G univ).neighbours x = G.neighbours x := by
    ext v
    rw [mem_neighbours,mem_neighbours]
    exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _,mem_univ _⟩⟩
  have full : restrictTo G univ = G := by
    have eq : (restrictTo G univ).graph = G.graph := by
      ext a b
      exact ⟨fun h => h.1,fun h => ⟨h,mem_univ _,mem_univ _⟩⟩
    exact congrArg (Graph.mk G.n) eq
  rw [fn,congrArg Graph.edges full,card_neighbours] at part
  exact part

/-- Exact loss from one contraction, keeping the absorbed name isolated. -/
theorem merge_loss (e : G.graph.Adj x y) :
    G.edges = (mergedGraph G x y).edges + 1 + (common G x y).card := by
  let J := mergedGraph G x y
  have same : without J x = without (without G x) y := by
    have eq : (without J x).graph = (without (without G x) y).graph := by
      ext a b
      simp only [without,restrictTo,J,mergedGraph,merge,mem_compl,mem_singleton]
      constructor
      · rintro ⟨⟨ay,by',_,edge | t | t⟩,ax,bx⟩
        · exact ⟨⟨edge,ax,bx⟩,ay,by'⟩
        · exact (ax t.1).elim
        exact (bx t.1).elim
      rintro ⟨⟨edge,ax,bx⟩,ay,by'⟩
      exact ⟨⟨ay,by',edge.ne,Or.inl edge⟩,ax,bx⟩
    exact congrArg (Graph.mk G.n) eq
  have n : (without G x).neighbours y = (G.neighbours y).erase x := by
    ext v
    simp only [mem_neighbours,without,restrictTo,mem_compl,mem_singleton,mem_erase]
    have := e.ne.symm
    tauto
  have m : J.neighbours x = ((G.neighbours x ∪ G.neighbours y).erase x).erase y := by
    ext v
    rw [mem_neighbours,mem_erase,mem_erase,mem_union,mem_neighbours,mem_neighbours]
    constructor
    · rintro ⟨_,vy,xv,edge | t | t⟩
      · exact ⟨vy,xv.symm,Or.inl edge⟩
      · exact ⟨vy,xv.symm,Or.inr t.2⟩
      exact (xv t.1.symm).elim
    rintro ⟨vy,vx,edge | edge⟩
    · exact ⟨e.ne,vy,vx.symm,Or.inl edge⟩
    exact ⟨e.ne,vy,vx.symm,Or.inr (Or.inl ⟨rfl,edge⟩)⟩
  have yx := (mem_neighbours _ _ _).mpr e.symm
  have xy := (mem_neighbours _ _ _).mpr e
  have a := card_erase_add_one yx
  have b := card_erase_add_one (mem_union_right (G.neighbours x) yx)
  have c := card_erase_add_one (mem_erase.mpr ⟨e.ne.symm,mem_union_left (G.neighbours y) xy⟩)
  have d := card_union_add_card_inter (G.neighbours x) (G.neighbours y)
  change G.edges = J.edges + 1 + (G.neighbours x ∩ G.neighbours y).card
  rw [delete_one G x,delete_one (without G x) y,delete_one J x,same,
    ← card_neighbours,← card_neighbours,← card_neighbours,n,m]
  omega

#print axioms merge_loss

variable {e f : Pair G}

theorem apart_symm (h : Apart (G := G) e f) : Apart (G := G) f e :=
  ⟨h.1.symm,h.2.2.1.symm,h.2.1.symm,h.2.2.2.symm⟩

theorem opposite_symm (h : Opposite G e f) : Opposite G f e := by
  refine ⟨apart_symm h.1,h.2.2.1,h.2.1,?_⟩
  rcases h.2.2.2 with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · exact Or.inl ⟨a.symm,b.symm,fun t => d t.symm,fun t => c t.symm⟩
  exact Or.inr ⟨b.symm,a.symm,fun t => c t.symm,fun t => d t.symm⟩

theorem remote {a b : Fin G.n} (ax : x ≠ a) (ay : y ≠ a) (bx : x ≠ b) (by' : y ≠ b) :
    (mergedGraph G x y).graph.Adj a b ↔ G.graph.Adj a b := by
  constructor
  · rintro ⟨_,_,_,h | t | t⟩
    · exact h
    · exact (ax t.1.symm).elim
    exact (bx t.1.symm).elim
  exact fun h => ⟨ay.symm,by'.symm,h.ne,Or.inl h⟩

theorem untouched (h : Apart (G := G) e f) :
    (mergedGraph G e.1 e.2).graph.Adj f.1 f.2 ↔ G.graph.Adj f.1 f.2 :=
  remote h.1 h.2.2.1 h.2.1 h.2.2.2

theorem same_opponents {g : Pair G} (a : Apart (G := G) e f) (b : Apart (G := G) e g) :
    Opposite (mergedGraph G e.1 e.2) f g ↔ Opposite G f g := by
  unfold Opposite Across
  rw [untouched a,untouched b,remote a.1 a.2.2.1 b.1 b.2.2.1,
    remote a.2.1 a.2.2.2 b.2.1 b.2.2.2,remote a.1 a.2.2.1 b.2.1 b.2.2.2,
    remote a.2.1 a.2.2.2 b.1 b.2.2.1]
  rfl

open scoped Classical in
theorem gained (xy : G.graph.Adj x y) {a b : Fin G.n} (ab : G.graph.Adj a b)
    (apart : Apart (G := G) (x,y) (a,b)) :
    (common (mergedGraph G x y) a b).card ≤
      (common G a b).card + (if Opposite G (x,y) (a,b) then 1 else 0) := by
  let J := mergedGraph G x y
  let C := common G a b
  let D := common J a b
  have other : D.erase x ⊆ C.erase y := by
    intro z m
    obtain ⟨zx,hz⟩ := mem_erase.mp m
    obtain ⟨az,bz⟩ := mem_inter.mp hz
    have p := (mem_neighbours J a z).mp az
    have q := (mem_neighbours J b z).mp bz
    have zy : z ≠ y := p.2.1
    exact mem_erase.mpr ⟨zy,mem_inter.mpr
      ⟨(mem_neighbours _ _ _).mpr ((remote apart.1 apart.2.2.1 zx.symm zy.symm).mp p),
       (mem_neighbours _ _ _).mpr ((remote apart.2.1 apart.2.2.2 zx.symm zy.symm).mp q)⟩⟩
  have few := card_le_card other
  have le := card_le_card (other.trans (erase_subset _ _))
  change D.card ≤ C.card + _
  by_cases new : x ∈ D
  · have add := card_erase_add_one new
    by_cases oy : y ∈ C
    · have del := card_erase_add_one oy
      omega
    by_cases ox : x ∈ C
    · have sub : D ⊆ C := by
        intro z m
        by_cases eq : z = x
        · exact eq.symm ▸ ox
        exact (mem_erase.mp (other (mem_erase.mpr ⟨eq,m⟩))).2
      exact (card_le_card sub).trans (Nat.le_add_right _ _)
    have fromMerged (v) (m : x ∈ J.neighbours v) : G.graph.Adj x v ∨ G.graph.Adj y v := by
      have h := ((mem_neighbours J _ _).mp m).symm
      rcases h.2.2.2 with k | t | t
      · exact Or.inl k
      · exact Or.inr t.2
      exact (h.ne t.1.symm).elim
    have absent (z) (n : z ∉ C) (p : G.graph.Adj z a) (q : G.graph.Adj z b) : False :=
      n (mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr p.symm,(mem_neighbours _ _ _).mpr q.symm⟩)
    have op : Opposite G (x,y) (a,b) := by
      refine ⟨apart,xy,ab,?_⟩
      rcases fromMerged a (mem_inter.mp new).1 with xa | ya <;>
        rcases fromMerged b (mem_inter.mp new).2 with xb | yb
      · exact (absent x ox xa xb).elim
      · exact Or.inl ⟨xa,yb,absent x ox xa,fun t => absent y oy t yb⟩
      · exact Or.inr ⟨xb,ya,fun t => absent x ox t xb,absent y oy ya⟩
      exact (absent y oy ya yb).elim
    rw [if_pos op]
    omega
  rw [erase_eq_of_not_mem new] at le
  omega

#print axioms gained
end SevenColour.Matching
