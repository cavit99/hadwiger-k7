import SevenColour.OpponentCut

namespace SevenColour.Opponents
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset Eight
variable {G : Graph} {A D R : Finset (Fin G.n)} {e f : Pair G} {T U : Finset (Pair G)}

theorem zone_mono (s : U ⊆ T) : zone G e U ⊆ zone G e T := by
  intro v m
  rcases mem_union.mp m with a | a
  · exact mem_union_left _ a
  obtain ⟨g,n,b⟩ := mem_biUnion.mp a
  exact mem_union_right _ (mem_biUnion.mpr ⟨g,s n,b⟩)

theorem zone_ends (m : f ∈ T) : Ends (G := G) f ⊆ zone G e T :=
  fun _ b => mem_union_right _ (mem_biUnion.mpr ⟨f,m,b⟩)

theorem Fan.away (h : Fan G e T) (s : U ⊆ T) (m : f ∈ T) (n : f ∉ U) :
    Disjoint (Ends (G := G) f) (zone G e U) := by
  apply disjoint_left.mpr
  intro v vf vu
  rcases mem_union.mp vu with a | a
  · exact disjoint_left.mp (apart_ends (h.opp f m).1) a vf
  obtain ⟨g,gu,vg⟩ := mem_biUnion.mp a
  exact disjoint_left.mp (apart_ends (h.dis f m g (s gu) (fun eq => n (eq.symm ▸ gu)))) vf vg

theorem Fan.square (h : Fan G e T) (facts : SevenCutFacts G) (side : SevenSide G A)
    (ne : T.Nonempty) (sub : zone G e T ⊆ G.boundary A) : False := by
  obtain ⟨f,m⟩ := ne
  obtain ⟨a,b,k,eq⟩ := orient (h.opp f m)
  have dis := apart_ends (h.opp f m).1
  rw [eq] at dis
  have xa : e.1 ≠ a := fun t => disjoint_left.mp dis (mem_insert_self _ _)
    (mem_insert.mpr (Or.inl t))
  have xb : e.1 ≠ b := fun t => disjoint_left.mp dis (mem_insert_self _ _)
    (mem_insert_of_mem (mem_singleton.mpr t))
  have ya : e.2 ≠ a := fun t => disjoint_left.mp dis (mem_insert_of_mem (mem_singleton_self _))
    (mem_insert.mpr (Or.inl t))
  have yb : e.2 ≠ b := fun t => disjoint_left.mp dis (mem_insert_of_mem (mem_singleton_self _))
    (mem_insert_of_mem (mem_singleton.mpr t))
  have arm := (zone_ends m).trans sub
  rw [eq] at arm
  have x := sub (mem_union_left _ (mem_insert_self e.1 {e.2}))
  have y := sub (mem_union_left _ (mem_insert_of_mem (mem_singleton_self e.2)))
  have ma := arm (mem_insert_self a {b})
  have mb := arm (mem_insert_of_mem (mem_singleton_self b))
  refine facts.noSquare A side {e.1,b} ?_ {e.2,a} ?_ (by simp [xb]) (by simp [ya])
    (by simp [disjoint_left,h.low.1.ne,xa,yb.symm,k.edge.ne.symm]) ?_
  · intro v mv
    rcases mem_insert.mp mv with rfl | t
    · exact x
    exact (mem_singleton.mp t).symm ▸ mb
  · intro v mv
    rcases mem_insert.mp mv with rfl | t
    · exact y
    exact (mem_singleton.mp t).symm ▸ ma
  intro u mu v mv
  simp only [mem_insert,mem_singleton] at mu mv
  rcases mu with rfl | rfl <;> rcases mv with rfl | rfl
  · exact h.low.1
  · exact k.across.1
  · exact k.across.2.1.symm
  exact k.edge.symm

theorem Fan.common_disjoint (h : Fan G e T) :
    Disjoint (common G e.1 e.2) (zone G e T) := by
  apply disjoint_left.mpr
  intro v m n
  obtain ⟨x,y⟩ := mem_inter.mp m
  have xv := (mem_neighbours _ _ _).mp x
  have yv := (mem_neighbours _ _ _).mp y
  rcases mem_union.mp n with a | a
  · exact (mem_insert.mp a).elim xv.ne.symm fun t => yv.ne.symm (mem_singleton.mp t)
  obtain ⟨f,mf,vf⟩ := mem_biUnion.mp a
  obtain ⟨a,b,k,eq⟩ := orient (h.opp f mf)
  rw [eq,mem_insert,mem_singleton] at vf
  rcases vf with rfl | rfl
  · exact k.across.2.2.2 yv
  exact k.across.2.2.1 xv

theorem Fan.small_boundary (h : Fan G e T) (three : T.card = 3)
    (mc : MaderConnectivity) (me : MaderEdgeBound) (rst : RSTDegrees) (dv : RootedTargets)
    (free : ¬IsMinor K7 G.graph) (crit : CriticalAt 7 G) (facts : CountFacts G)
    (s : U ⊆ T) (apart : Disjoint R (zone G e T)) (small : U.card + R.card ≤ 4)
    (ne : A.Nonempty) (outside : Disjoint A (zone G e T)) (ar : Disjoint A R)
    (roots : Disjoint A (common G e.1 e.2)) (bd : G.boundary A ⊆ zone G e U ∪ R) :
    U = T ∧ R.card = 1 := by
  by_cases all : U = T
  · subst U
    refine ⟨rfl,?_⟩
    by_contra bad
    have empty := card_eq_zero.mp (show R.card = 0 by omega)
    rw [empty,union_empty] at bd
    have eq := h.connected three mc me rst dv free crit facts outside ne bd
    obtain ⟨x,m⟩ := card_pos.mp (show 0 < (common G e.1 e.2).card by rw [h.low.2]; decide)
    exact disjoint_left.mp roots (eq.symm ▸ mem_compl.mpr (disjoint_left.mp h.common_disjoint m)) m
  obtain ⟨f,m,n⟩ := not_subset.mp (show ¬ T ⊆ U from fun le => all (Subset.antisymm s le))
  let B := Ends (G := G) f
  let S := zone G e U ∪ R
  have bn : B.Nonempty := insert_nonempty _ _
  have two : B.card = 2 := by simp [B,Ends,(h.opp f m).2.2.1.ne]
  have ab : Disjoint A B := outside.mono_right (zone_ends m)
  have bs : Disjoint B S := disjoint_union_right.mpr
    ⟨h.away s m n,apart.symm.mono_left (zone_ends m)⟩
  have sep : G.Separated A B := by
    refine ⟨ab,?_⟩
    intro x ax y by' xy
    exact disjoint_left.mp bs by' (bd ((mem_vertexBoundary _ _ _).mpr
      ⟨fun ay => disjoint_left.mp ab ay by',x,ax,xy⟩))
  have lo := facts.conn.2 A B ne bn sep
  have upper : (G.boundary A).card ≤ S.card := card_le_card bd
  have sc : S.card = 2 + 2 * U.card + R.card := by
    rw [show S = _ from rfl,card_union_of_disjoint (apart.symm.mono_left (zone_mono s)),(h.sub s).size]
  have fewer : U.card < T.card := card_lt_card ⟨s,fun le => all (Subset.antisymm s le)⟩
  have eight : S.card = 8 := by
    by_contra bad
    have seven : (G.boundary A).card = 7 := by omega
    have eq := eq_of_subset_of_card_le bd (by change S.card ≤ _; omega)
    apply (h.sub s).square facts.toSevenCutFacts ⟨ne,seven,B,bn,sep⟩ (card_pos.mp (by omega))
    rw [eq]
    exact subset_union_left
  have sh : Shore G S A := ⟨eight,disjoint_union_right.mpr
    ⟨outside.mono_right (zone_mono s),ar⟩,bd⟩
  obtain ⟨L⟩ := (h.sub s).layout (by omega) subset_union_left eight
  have big : 2 ≤ A.card := by
    by_contra! tiny
    have pos := card_pos.mpr ne
    obtain ⟨v,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
    have incl : G.neighbours v ⊆ S := by
      intro u mu
      have vu := (mem_neighbours _ _ _).mp mu
      exact bd ((mem_vertexBoundary _ _ _).mpr ⟨fun e => vu.ne (mem_singleton.mp e).symm,
        v,mem_singleton_self _,vu⟩)
    have eq := eq_of_subset_of_card_le incl (by rw [card_neighbours,eight]; exact facts.initial.eight v)
    have adj (x) (m : x ∈ Ends (G := G) e) : v ∈ G.neighbours x := by
      apply (mem_neighbours _ _ _).mpr
      apply SimpleGraph.Adj.symm
      apply (mem_neighbours _ _ _).mp
      rw [eq]
      exact mem_union_left _ (mem_union_left _ m)
    exact disjoint_left.mp roots (mem_singleton_self _) (mem_inter.mpr
      ⟨adj _ (mem_insert_self _ _),adj _ (mem_insert_of_mem (mem_singleton_self _))⟩)
  have back : B ⊆ (A ∪ S)ᶜ := by
    intro v mv
    exact mem_compl.mpr fun u => (mem_union.mp u).elim
      (disjoint_left.mp ab.symm mv) (disjoint_left.mp bs mv)
  exact (section_five mc me rst dv free crit facts L sh big (two.ge.trans (card_le_card back))).elim

#print axioms Fan.small_boundary
end SevenColour.Opponents
