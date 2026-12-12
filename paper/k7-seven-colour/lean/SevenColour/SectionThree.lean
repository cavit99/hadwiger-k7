import SevenColour.TripleEdges

namespace SevenColour.Triple
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset
variable {G : Graph} {A W : Finset (Fin G.n)} {x y z : Fin G.n}

theorem rim_two (facts : SevenCutFacts G) (h : Witness G x y z W)
    (p : MaximalPiece G {x,y,z} W A)
    (eq : (∑ u ∈ G.boundary A \ {x,y,z}, (G.neighbours u ∩ opposite G A).card) +
      ((G.boundary A \ {x,y,z}) ∩ W).card = 8)
    (r) (hr : r ∈ G.boundary A \ {x,y,z}) :
    (G.neighbours r ∩ opposite G A).card ≤ 2 := by
  let R := G.boundary A \ {x,y,z}
  let B := opposite G A
  obtain ⟨side,_,four⟩ := p.toPiece.seven facts.conn h.three h.order h.away
  change R.card = 4 at four
  have lower (u) (hu : u ∈ R) :
      2 ≤ (G.neighbours u ∩ B).card + (if u ∈ W then 1 else 0) := by
    by_cases uw : u ∈ W
    · have ub : u ∈ G.boundary B := by
        unfold B; rw [(opposite_side facts.conn side).2]; exact (mem_sdiff.mp hu).1
      obtain ⟨_,a,ab,e⟩ := (mem_vertexBoundary _ _ _).mp ub
      have pos : 0 < (G.neighbours u ∩ B).card :=
        card_pos.mpr ⟨a,mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr e.symm,ab⟩⟩
      rw [if_pos uw]
      omega
    exact (p.two u hu uw).trans (Nat.le_add_right _ _)
  by_contra! high
  change 2 < (G.neighbours r ∩ B).card at high
  have lt := sum_lt_sum lower ⟨r,hr,high.trans_le (Nat.le_add_right _ _)⟩
  have inter : R.filter (· ∈ W) = R ∩ W := by ext u; simp
  rw [sum_const,smul_eq_mul,four,sum_add_distrib,sum_boole,Nat.cast_id,inter] at lt
  exact (lt_irrefl 8) (lt.trans_eq eq)

theorem three_hits
    (sub : ({x,y,z} : Finset (Fin G.n)) ⊆ G.boundary A)
    (tri : ∀ a b, (retained G A x y z).graph.Adj a b →
      4 ≤ ((retained G A x y z).neighbours a ∩ (retained G A x y z).neighbours b).card)
    (r b) (hr : r ∈ G.boundary A \ {x,y,z}) (hb : b ∈ opposite G A)
    (e : G.graph.Adj r b) (small : (G.neighbours r ∩ opposite G A).card ≤ 2) :
    3 ≤ (G.neighbours b ∩ (G.boundary A \ {x,y,z})).card := by
  let D : Finset (Fin G.n) := {x,y,z}
  let U := (D ∪ A)ᶜ
  let R := G.boundary A \ D
  let B := opposite G A
  let P := retained G A x y z
  obtain ⟨eq,dis⟩ := split_survivors sub
  change U = B ∪ R at eq
  have ru : r ∈ U := eq.symm ▸ mem_union_right B hr
  have bu : b ∈ U := eq.symm ▸ mem_union_left R hb
  have safe (v) (m : v ∈ U) : v ∉ A := fun a => mem_compl.mp m (mem_union_right _ a)
  have pe : P.graph.Adj r b := Or.inl (Or.inl ⟨⟨safe _ ru,safe _ bu,Or.inl e⟩,ru,bu⟩)
  have contacts := tri _ _ pe
  have away (v) (m : v ∈ U) : v ≠ x ∧ v ≠ z := by
    have n : v ∉ D := fun t => mem_compl.mp m (mem_union_left _ t)
    simp [D] at n
    exact ⟨n.1,n.2.2⟩
  have incl : P.neighbours r ∩ P.neighbours b ⊆
      insert x (((G.neighbours b ∩ R).erase r) ∪ ((G.neighbours r ∩ B).erase b)) := by
    intro v m
    obtain ⟨a,c⟩ := mem_inter.mp m
    have rv : P.graph.Adj r v := (mem_neighbours _ _ _).mp a
    have bv : P.graph.Adj b v := (mem_neighbours _ _ _).mp c
    have vr' := rv.ne.symm
    by_cases vx : v = x
    · exact mem_insert.mpr (Or.inl vx)
    apply mem_insert_of_mem
    rcases rv with (⟨⟨_,_,edge⟩,_,vu⟩ | ⟨_,t | t⟩) | ⟨_,t | t⟩
    · have vz := (away v vu).2
      rcases bv with (⟨⟨_,_,old⟩,_,_⟩ | ⟨_,q | q⟩) | ⟨_,q | q⟩
      · have eb := old.resolve_right (fun o => disjoint_left.mp dis hb o.1)
        rcases mem_union.mp (show v ∈ B ∪ R from eq ▸ vu) with vb | vr
        · have er := edge.resolve_right (fun o => disjoint_left.mp dis vb o.2.1)
          exact mem_union_right _ (mem_erase.mpr ⟨eb.ne.symm,mem_inter.mpr
            ⟨(mem_neighbours _ _ _).mpr er,vb⟩⟩)
        exact mem_union_left _ (mem_erase.mpr ⟨vr',mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr eb,vr⟩⟩)
      · exact ((away b bu).2 q.1).elim
      · exact (vz q.1).elim
      · exact ((away b bu).1 q.1).elim
      exact (vx q.1).elim
    · exact ((away r ru).2 t.1).elim
    · exact (disjoint_left.mp dis (mem_inter.mp t.2).2 hr).elim
    · exact ((away r ru).1 t.1).elim
    exact (vx t.1).elim
  have bound := (card_le_card incl).trans (card_insert_le _ _)
  have total := bound.trans (Nat.add_le_add_right (card_union_le _ _) 1)
  have m : b ∈ G.neighbours r ∩ B := mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr e,hb⟩
  have n : r ∈ G.neighbours b ∩ R := mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr e.symm,hr⟩
  rw [card_erase_of_mem m,card_erase_of_mem n] at total
  have result := contacts.trans total
  change (G.neighbours r ∩ B).card ≤ 2 at small
  change 3 ≤ (G.neighbours b ∩ R).card
  omega

#print axioms three_hits

theorem no_witness (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (free : ¬ IsMinor K7 G.graph)
    (critical : CriticalAt 7 G) (h : Witness G x y z W) : False := by
  classical
  have facts := section_two mc me rst dv G free critical
  obtain ⟨A,p⟩ := h.first dv facts free
  obtain ⟨side,sub,_⟩ := p.toPiece.seven facts.conn h.three h.order h.away
  obtain ⟨eq,tri⟩ := equality_case mc me rst dv free critical h p
  let D : Finset (Fin G.n) := {x,y,z}
  let R := G.boundary A \ D
  let B := opposite G A
  let T := B.filter (fun b => ∃ r ∈ R, G.graph.Adj r b)
  have low (b) (m : b ∈ T) : 3 ≤ (G.neighbours b ∩ R).card := by
    obtain ⟨hb,r,hr,e⟩ := mem_filter.mp m
    exact three_hits sub tri r b hr hb e (rim_two facts h p eq r hr)
  have cross : (∑ b ∈ B, (G.neighbours b ∩ R).card) =
      ∑ r ∈ R, (G.neighbours r ∩ B).card := by
    have m (v : Fin G.n) (S : Finset (Fin G.n)) :
        G.neighbours v ∩ S = nbr G.graph S v := by
      ext a
      rw [mem_inter,mem_neighbours,nbr,mem_filter,and_comm]
    simp_rw [m]
    exact swap_count _ _ _
  have small : T.card ≤ 2 := by
    have t := (sum_le_sum low).trans
      (sum_le_sum_of_subset (show T ⊆ B from filter_subset _ _))
    rw [sum_const,smul_eq_mul,cross] at t
    change (∑ r ∈ R, (G.neighbours r ∩ B).card) + (R ∩ W).card = 8 at eq
    omega
  obtain ⟨os,ob⟩ := opposite_side facts.conn side
  have large : 7 ≤ B.card := side_size facts.localBounds os
  have ne : (B \ T).Nonempty := by
    apply sdiff_nonempty.mpr
    intro i
    have := card_le_card i
    omega
  have sep : G.Separated (B \ T) A := by
    have s := sep_opposite G A
    exact ⟨s.1.symm.mono_left sdiff_subset,
      fun b hb a ha e => s.2 a ha b (mem_sdiff.mp hb).1 e.symm⟩
  have lo := facts.conn.2 _ _ ne side.nonempty sep
  have incl : G.boundary (B \ T) ⊆ D ∪ T := by
    intro u m
    obtain ⟨out,b,bt,e⟩ := (mem_vertexBoundary _ _ _).mp m
    by_cases ut : u ∈ T
    · exact mem_union_right _ ut
    have ub : u ∉ B := fun a => out (mem_sdiff.mpr ⟨a,ut⟩)
    have a : u ∈ G.boundary A := by
      rw [← ob]
      exact (mem_vertexBoundary _ _ _).mpr ⟨ub,b,(mem_sdiff.mp bt).1,e⟩
    apply mem_union_left
    by_contra ud
    exact (mem_sdiff.mp bt).2 (mem_filter.mpr
      ⟨(mem_sdiff.mp bt).1,u,mem_sdiff.mpr ⟨a,ud⟩,e.symm⟩)
  have n := (lo.trans (card_le_card incl)).trans (card_union_le _ _)
  have d : D.card = 3 := h.three
  omega

#print axioms no_witness

end SevenColour.Triple

namespace SevenColour
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

/-- Equation (4), without the end restriction. -/
theorem section_three (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (G : Graph) (free : ¬ IsMinor K7 G.graph)
    (critical : CriticalAt 7 G) (x y z : Fin G.n) (xy : G.graph.Adj x y)
    (xz : G.graph.Adj x z) (yz : y ≠ z) :
    ((G.neighbours y ∩ (G.neighbours x ∪ G.neighbours z)) \ {x,y,z}).card ≤ 4 := by
  by_contra! large
  obtain ⟨W,sub,size⟩ := exists_subset_card_eq (show 5 ≤ _ from large)
  refine Triple.no_witness mc me rst dv free critical (W := W) ⟨xy,xz,yz,size,?_,?_⟩
  · exact fun _ m => mem_compl.mpr (mem_sdiff.mp (sub m)).2
  intro a ha
  obtain ⟨ay,o⟩ := mem_inter.mp (mem_sdiff.mp (sub ha)).1
  exact ⟨((mem_neighbours _ _ _).mp ay).symm,(mem_union.mp o).imp
    (fun m => ((mem_neighbours _ _ _).mp m).symm) (fun m => ((mem_neighbours _ _ _).mp m).symm)⟩

/-- Equation (10) for any induced subgraph of a neighbourhood. -/
theorem link_union (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (G : Graph) (free : ¬ IsMinor K7 G.graph)
    (critical : CriticalAt 7 G) (u : Fin G.n) (L : Finset (Fin G.n)) (sub : L ⊆ G.neighbours u)
    (i j : Fin G.n) (hi : i ∈ L) (hj : j ∈ L) (e : G.graph.Adj i j) :
    (L ∩ (G.neighbours i ∪ G.neighbours j)).card ≤ 6 := by
  have b := section_three mc me rst dv G free critical i u j
    ((mem_neighbours _ _ _).mp (sub hi)).symm e ((mem_neighbours _ _ _).mp (sub hj)).ne
  let T := (G.neighbours u ∩ (G.neighbours i ∪ G.neighbours j)) \ {i,u,j}
  have incl : L ∩ (G.neighbours i ∪ G.neighbours j) ⊆ insert i (insert j T) := by
    intro v m
    obtain ⟨a,c⟩ := mem_inter.mp m
    have n := ((mem_neighbours _ _ _).mp (sub a)).ne.symm
    by_cases vi : v = i
    · exact mem_insert.mpr (Or.inl vi)
    by_cases vj : v = j
    · exact mem_insert_of_mem (mem_insert.mpr (Or.inl vj))
    exact mem_insert_of_mem (mem_insert_of_mem
      (mem_sdiff.mpr ⟨mem_inter.mpr ⟨sub a,c⟩,by simp [vi,n,vj]⟩))
  have left := (card_le_card incl).trans (card_insert_le _ _)
  have right := card_insert_le j T
  change T.card ≤ 4 at b
  omega

#check section_three
#print axioms section_three
#print axioms link_union

end SevenColour
