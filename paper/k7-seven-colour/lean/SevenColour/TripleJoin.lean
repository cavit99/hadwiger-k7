import SevenColour.TriplePaths

/-! Four disjoint connecting sets between successive removals in §3. -/
namespace SevenColour.Triple
open C21 C21.Graph C21.Linkage EndCount Finset

variable {G : Graph} {D W A B : Finset (Fin G.n)}

noncomputable def middle (D A B : Finset (Fin G.n)) := Dᶜ \ (A ∪ B)

private theorem rim_sub (sep : G.Separated A B) :
    G.boundary A \ D ⊆ middle D A B := by
  intro x h
  obtain ⟨m,n⟩ := mem_sdiff.mp h
  obtain ⟨out,y,a,e⟩ := (mem_vertexBoundary _ _ _).mp m
  exact mem_sdiff.mpr ⟨mem_compl.mpr n,fun p =>
    (mem_union.mp p).elim out (fun b => sep.2 y a x b e)⟩

theorem join_paths (four : FourOutside G D) (sep : G.Separated A B)
    (pa : Piece G D W A)
    (sa : (G.boundary A \ D).card = 4) (sb : (G.boundary B \ D).card = 4) :
    Nonempty (Packing G.graph (middle D A B) (G.boundary A \ D) (G.boundary B \ D) 4) := by
  have ar : G.boundary A \ D ⊆ middle D A B := rim_sub sep
  have br : G.boundary B \ D ⊆ middle D A B := by
    unfold middle
    rw [union_comm]
    exact rim_sub (show G.Separated B A from
      ⟨sep.1.symm,fun x b y a e => sep.2 y a x b e.symm⟩)
  apply menger _ _ _ _ _ ar br
  intro L R cut
  have l : L ⊆ middle D A B := by rw [←cut.cover]; exact subset_union_left
  have r : R ⊆ middle D A B := by rw [←cut.cover]; exact subset_union_right
  by_cases all : G.boundary A \ D ⊆ L ∩ R
  · exact sa ▸ card_le_card all
  by_cases all' : G.boundary B \ D ⊆ L ∩ R
  · exact sb ▸ card_le_card all'
  obtain ⟨x,hx,nx⟩ := not_subset.mp all
  obtain ⟨y,hy,ny⟩ := not_subset.mp all'
  have left : (L \ R).Nonempty :=
    ⟨x,mem_sdiff.mpr ⟨cut.source hx,fun h => nx (mem_inter.mpr ⟨cut.source hx,h⟩)⟩⟩
  have right : (R \ L).Nonempty :=
    ⟨y,mem_sdiff.mpr ⟨cut.target hy,fun h => ny (mem_inter.mpr ⟨h,cut.target hy⟩)⟩⟩
  let X := A ∪ (L \ R)
  have sep' : G.Separated X (R \ L) := by
    constructor
    · apply disjoint_left.mpr
      intro i a b
      rcases mem_union.mp a with m | m
      · exact (mem_sdiff.mp (r (mem_sdiff.mp b).1)).2 (mem_union_left _ m)
      exact (mem_sdiff.mp m).2 (mem_sdiff.mp b).1
    intro i m j n e
    obtain ⟨jr,jl⟩ := mem_sdiff.mp n
    rcases mem_union.mp m with a | a
    · obtain ⟨jd,out⟩ := mem_sdiff.mp (r jr)
      exact jl (cut.source (mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr
        ⟨fun h => out (mem_union_left _ h),i,a,e⟩,mem_compl.mp jd⟩))
    exact cut.noCross i (mem_sdiff.mp a).1 (mem_sdiff.mp a).2 j jr jl e
  have sub : X ⊆ Dᶜ := union_subset (pa.allowed.trans sdiff_subset)
    (sdiff_subset.trans (l.trans sdiff_subset))
  apply (four X sub _ (sdiff_subset.trans (r.trans sdiff_subset))
    (left.mono subset_union_right) right sep').trans
  apply card_le_card
  intro v h
  obtain ⟨bd,nd⟩ := mem_sdiff.mp h
  obtain ⟨out,u,m,e⟩ := (mem_vertexBoundary _ _ _).mp bd
  have va : v ∉ A := fun a => out (mem_union_left _ a)
  have vrOf : v ∈ L → v ∈ R := fun a => Classical.byContradiction fun n =>
    out (mem_union_right _ (mem_sdiff.mpr ⟨a,n⟩))
  rcases mem_union.mp m with a | m
  · have vl := cut.source (mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨va,u,a,e⟩,nd⟩)
    exact mem_inter.mpr ⟨vl,vrOf vl⟩
  obtain ⟨ul,ur⟩ := mem_sdiff.mp m
  obtain ⟨ud,ua⟩ := mem_sdiff.mp (l ul)
  have vb : v ∉ B := fun b => ur (cut.target (mem_sdiff.mpr
    ⟨(mem_vertexBoundary _ _ _).mpr ⟨fun t => ua (mem_union_right _ t),v,b,e.symm⟩,
      mem_compl.mp ud⟩))
  have mid : v ∈ middle D A B :=
    mem_sdiff.mpr ⟨mem_compl.mpr nd,fun t => (mem_union.mp t).elim va vb⟩
  rw [←cut.cover] at mid
  have vr : v ∈ R := Classical.byContradiction fun n =>
    n (vrOf ((mem_union.mp mid).resolve_right n))
  exact mem_inter.mpr ⟨Classical.byContradiction fun n => cut.noCross u ul ur v vr n e,vr⟩

structure Joined (G : Graph) (D A B : Finset (Fin G.n))
    (C : Fin 4 → Finset (Fin G.n)) : Prop where
  inside : ∀ i, C i ⊆ middle D A B
  apart : ∀ i j x, x ∈ C i → x ∈ C j → i = j
  connected : ∀ i x, x ∈ C i → ∀ y ∈ C i, Within G.graph (· ∈ C i) x y
  left : ∀ x ∈ G.boundary A \ D, ∃ i, x ∈ C i
  right : ∀ x ∈ G.boundary B \ D, ∃ i, x ∈ C i
  starts : ∀ i, ∃ x ∈ G.boundary A \ D, x ∈ C i
  ends : ∀ i, ∃ x ∈ G.boundary B \ D, x ∈ C i

private theorem enlarge {C : Fin 4 → Finset (Fin G.n)} (j : Joined G D A B C)
    (i : Fin 4) (x y : Fin G.n) (mx : x ∈ middle D A B) (out : ∀ k, x ∉ C k)
    (m : y ∈ C i) (e : G.graph.Adj x y) :
    ∃ P, Joined G D A B P ∧ univ.biUnion C ⊂ univ.biUnion P := by
  let P (k) := if k = i then insert x (C k) else C k
  have sub (k) : C k ⊆ P k := by unfold P; split; exact subset_insert _ _; exact Subset.refl _
  have casesP (k v) (a : v ∈ P k) : v ∈ C k ∨ (v = x ∧ k = i) := by
    by_cases b : k = i
    · rw [show P k = insert x (C k) from if_pos b] at a
      exact (mem_insert.mp a).elim (fun t => Or.inr ⟨t,b⟩) Or.inl
    exact Or.inl (by simpa [P,b] using a)
  have xp : x ∈ P i := by simp [P]
  have reach (k v) (a : v ∈ P k) :
      ∃ z ∈ C k, Within G.graph (· ∈ P k) v z := by
    rcases casesP k v a with old | ⟨rfl,rfl⟩
    · exact ⟨v,old,.refl a⟩
    exact ⟨y,m,(Within.refl a).step e (sub _ m)⟩
  refine ⟨P,⟨?_,?_,?_,?_,?_,?_,?_⟩,?_,?_⟩
  · intro k v a
    exact (casesP k v a).elim (fun t => j.inside k t) (fun t => t.1.symm ▸ mx)
  · intro k l v a b
    rcases casesP k v a with h | ⟨eq,h⟩ <;> rcases casesP l v b with t | ⟨eq',t⟩
    · exact j.apart _ _ _ h t
    · exact (out k (eq' ▸ h)).elim
    · exact (out l (eq ▸ t)).elim
    exact h.trans t.symm
  · intro k u a v b
    obtain ⟨p,hp,up⟩ := reach _ _ a
    obtain ⟨q,hq,vq⟩ := reach _ _ b
    exact (up.trans ((j.connected k p hp q hq).mono fun _ h => sub k h)).trans vq.reverse
  · intro v h; obtain ⟨k,a⟩ := j.left _ h; exact ⟨k,sub k a⟩
  · intro v h; obtain ⟨k,a⟩ := j.right _ h; exact ⟨k,sub k a⟩
  · intro k; obtain ⟨v,h,a⟩ := j.starts k; exact ⟨v,h,sub k a⟩
  · intro k; obtain ⟨v,h,a⟩ := j.ends k; exact ⟨v,h,sub k a⟩
  · intro v h
    obtain ⟨k,u,a⟩ := mem_biUnion.mp h
    exact mem_biUnion.mpr ⟨k,u,sub k a⟩
  · intro back
    obtain ⟨k,_,a⟩ := mem_biUnion.mp (back (mem_biUnion.mpr ⟨i,mem_univ _,xp⟩))
    exact out k a

theorem spanning_join (four : FourOutside G D) (sep : G.Separated A B)
    (pa : Piece G D W A) (sa : (G.boundary A \ D).card = 4)
    (sb : (G.boundary B \ D).card = 4) :
    ∃ C, Joined G D A B C ∧ ∀ x ∈ middle D A B, ∃ i, x ∈ C i := by
  classical
  obtain ⟨P⟩ := join_paths four sep pa sa sb
  let Q := fun i => (P.route i).walk.support.toFinset
  have mem (i x) : x ∈ Q i ↔ (P.route i).visits x := List.mem_toFinset
  have base : Joined G D A B Q := by
    refine ⟨fun i x h => P.support i x ((mem i x).mp h),?_,?_,?_,?_,?_,?_⟩
    · exact fun i k x a b => P.exclusive i k x ((mem i x).mp a) ((mem k x).mp b)
    · intro i x a y b
      have go := walkWithin (P.route i).walk
      exact ((go x ((mem i x).mp a)).reverse.trans (go y ((mem i y).mp b))).mono
        (fun v => (mem i v).mpr)
    · intro x h
      obtain ⟨i,rfl⟩ := P.start_covers sa x h
      exact ⟨i,(mem i _).mpr (P.route i).walk.start_mem_support⟩
    · intro x h
      obtain ⟨i,rfl⟩ := P.finish_covers sb x h
      exact ⟨i,(mem i _).mpr (P.route i).walk.end_mem_support⟩
    · exact fun i => ⟨_,P.source i,(mem i _).mpr (P.route i).walk.start_mem_support⟩
    exact fun i => ⟨_,P.target i,(mem i _).mpr (P.route i).walk.end_mem_support⟩
  let candidates := univ.filter (Joined G D A B)
  obtain ⟨C,m,maximal⟩ := candidates.exists_max_image (fun c => (univ.biUnion c).card)
    ⟨Q,mem_filter.mpr ⟨mem_univ _,base⟩⟩
  have j := (mem_filter.mp m).2
  let X := middle D A B \ univ.biUnion C
  have out (x) (h : x ∈ X) (i) : x ∉ C i :=
    fun a => (mem_sdiff.mp h).2 (mem_biUnion.mpr ⟨i,mem_univ _,a⟩)
  have sub : X ⊆ Dᶜ := sdiff_subset.trans sdiff_subset
  have apart : G.Separated X A := by
    constructor
    · exact disjoint_left.mpr fun x h a =>
        (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_union_left _ a)
    intro x h y a e
    have n : x ∉ A := fun t => (mem_sdiff.mp (mem_sdiff.mp h).1).2 (mem_union_left _ t)
    obtain ⟨i,b⟩ := j.left x (mem_sdiff.mpr
      ⟨(mem_vertexBoundary _ _ _).mpr ⟨n,y,a,e.symm⟩,mem_compl.mp (sub h)⟩)
    exact out x h i b
  refine ⟨C,j,?_⟩
  intro x hx
  apply Classical.byContradiction
  intro none
  have nx : X.Nonempty := ⟨x,mem_sdiff.mpr ⟨hx,fun a => by
    obtain ⟨i,_,b⟩ := mem_biUnion.mp a
    exact none ⟨i,b⟩⟩⟩
  have lo := four X sub A (pa.allowed.trans sdiff_subset) nx pa.nonempty apart
  obtain ⟨y,hy⟩ := card_pos.mp (lt_of_lt_of_le (by decide : 0 < 4) lo)
  obtain ⟨bd,nd⟩ := mem_sdiff.mp hy
  obtain ⟨n,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp bd
  have my : y ∈ middle D A B := by
    refine mem_sdiff.mpr ⟨mem_compl.mpr nd,?_⟩
    intro t
    rcases mem_union.mp t with a | b
    · exact apart.2 u hu y a e
    have ub : u ∉ B := fun a => (mem_sdiff.mp (mem_sdiff.mp hu).1).2 (mem_union_right _ a)
    obtain ⟨i,q⟩ := j.right u (mem_sdiff.mpr
      ⟨(mem_vertexBoundary _ _ _).mpr ⟨ub,y,b,e.symm⟩,mem_compl.mp (sub hu)⟩)
    exact out u hu i q
  have used : y ∈ univ.biUnion C := Classical.byContradiction fun h => n (mem_sdiff.mpr ⟨my,h⟩)
  obtain ⟨i,_,b⟩ := mem_biUnion.mp used
  obtain ⟨L,ok,grow⟩ := enlarge j i u y (mem_sdiff.mp hu).1 (out u hu) b e
  exact (not_lt_of_ge (maximal L (mem_filter.mpr ⟨mem_univ _,ok⟩))) (card_lt_card grow)

/-- The geometric input to the two-removal contradiction, with the two
different kinds of contact guaranteed in the covering sets. -/
theorem mixed_join (maderConn : MaderConnectivity) (maderEdges : MaderEdgeBound)
    (rst : RSTDegrees) (dvorak : C21.Graph.RootedSeparation.RootedTargets)
    (free : ¬ IsMinor K7 G.graph) (critical : CriticalAt 7 G)
    (x y z : Fin G.n) (h : Witness G x y z W)
    (p : MaximalPiece G {x,y,z} W A)
    (q : Piece (completeAt G {x,y,z} A) ({x,y,z} ∪ A) W B) :
    G.Separated A B ∧ SevenSide G A ∧ SevenSide G B ∧
      ∃ C, Joined G {x,y,z} A B C ∧
        (∀ v ∈ middle {x,y,z} A B, ∃ i, v ∈ C i) ∧
        (∃ i, ∃ a ∈ C i, G.graph.Adj a x ∧ G.graph.Adj a y ∧ ¬ G.graph.Adj a z) ∧
        (∃ j, ∃ w ∈ C j, G.graph.Adj w y ∧ G.graph.Adj w z ∧ ¬ G.graph.Adj w x) := by
  have facts := section_two maderConn maderEdges rst dvorak G free critical
  have pb := (pull_piece p q).1
  have ba := (unchanged p q).1
  have ab : G.Separated A B := ⟨ba.1.symm,fun a m b n e => ba.2 b n a m e.symm⟩
  obtain ⟨sa,_,fa⟩ := p.toPiece.seven facts.conn h.three h.order h.away
  obtain ⟨sb,_,fb⟩ := pb.seven facts.conn h.three h.order h.away
  obtain ⟨C,j,cover⟩ := spanning_join (initial_four facts.conn h.three) ab p.toPiece fa fb
  have inside (v) (m : v ∈ W) : v ∈ middle {x,y,z} A B :=
    mem_sdiff.mpr ⟨h.away m,fun t => (mem_union.mp t).elim
      (fun a => (mem_sdiff.mp (p.allowed a)).2 m) (fun b => (mem_sdiff.mp (pb.allowed b)).2 m)⟩
  obtain ⟨⟨a,ma,ax,az⟩,⟨w,mw,wz,wx⟩⟩ :=
    two_contacts maderConn maderEdges rst dvorak G free critical x y z W h
  obtain ⟨i,ai⟩ := cover a (inside a ma)
  obtain ⟨k,wk⟩ := cover w (inside w mw)
  exact ⟨ab,sa,sb,C,j,cover,⟨i,a,ai,ax,(h.sees a ma).1,az⟩,
    ⟨k,w,wk,(h.sees w mw).1,wz,wx⟩⟩

#print axioms mixed_join

end SevenColour.Triple
