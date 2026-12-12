import SevenColour.TripleRoot

/-! Four paths to five contacts in a current graph. Start on the boundary
of the removed side and stop at the first contact. -/

namespace SevenColour.Triple

open C21 C21.Graph C21.Graph.RootedSeparation C21.Linkage EndCount Finset

variable {G : Graph} {F W A R : Finset (Fin G.n)}

/-- Work on the surviving vertices outside A. R can overlap W. -/
theorem four_paths (conn : FourOutside G F) (w : W.card = 5) (wf : W ⊆ Fᶜ)
    (p : Piece G F W A) (eq : G.boundary A \ F = R) (four : R.card = 4) :
    ∃ P : Packing G.graph (F ∪ A)ᶜ R W 4, ∀ i, Trimmed (P.route i) R W := by
  have rs : R ⊆ (F ∪ A)ᶜ := by
    intro x m
    rw [← eq] at m
    obtain ⟨a,n⟩ := mem_sdiff.mp m
    exact mem_compl.mpr fun u => (mem_union.mp u).elim n ((mem_vertexBoundary _ _ _).mp a).1
  have ws : W ⊆ (F ∪ A)ᶜ := by
    intro x m
    exact mem_compl.mpr fun u => (mem_union.mp u).elim (mem_compl.mp (wf m))
      (fun h => (mem_sdiff.mp (p.allowed h)).2 m)
  apply menger_paths _ _ _ _ _ rs ws
  intro L U cut
  have left : L ⊆ (F ∪ A)ᶜ := by rw [← cut.cover]; exact subset_union_left
  have right : U ⊆ (F ∪ A)ᶜ := by rw [← cut.cover]; exact subset_union_right
  by_cases all : R ⊆ L ∩ U
  · exact four ▸ card_le_card all
  by_cases allW : W ⊆ L ∩ U
  · have b := card_le_card allW
    omega
  obtain ⟨x,hx,n⟩ := not_subset.mp all
  obtain ⟨y,hy,m⟩ := not_subset.mp allW
  have X : (L \ U).Nonempty :=
    ⟨x,mem_sdiff.mpr ⟨cut.source hx,fun a => n (mem_inter.mpr ⟨cut.source hx,a⟩)⟩⟩
  have Y : (U \ L).Nonempty :=
    ⟨y,mem_sdiff.mpr ⟨cut.target hy,fun a => m (mem_inter.mpr ⟨a,cut.target hy⟩)⟩⟩
  have sub : (F ∪ A)ᶜ ⊆ Fᶜ :=
    fun _ a => mem_compl.mpr fun f => mem_compl.mp a (mem_union_left _ f)
  have sep : G.Separated (U \ L) (L \ U) := by
    refine ⟨disjoint_left.mpr fun _ a b => (mem_sdiff.mp a).2 (mem_sdiff.mp b).1,?_⟩
    intro a ma b mb adj
    exact cut.noCross _ (mem_sdiff.mp mb).1 (mem_sdiff.mp mb).2 _
      (mem_sdiff.mp ma).1 (mem_sdiff.mp ma).2 adj.symm
  apply (conn _ (sdiff_subset.trans (right.trans sub)) _
    (sdiff_subset.trans (left.trans sub)) Y X sep).trans
  apply card_le_card
  intro t ht
  obtain ⟨a,tf⟩ := mem_sdiff.mp ht
  obtain ⟨out,v,b,e⟩ := (mem_vertexBoundary _ _ _).mp a
  obtain ⟨vu,vl⟩ := mem_sdiff.mp b
  have ta : t ∉ A := by
    intro h
    have na : v ∉ A := fun d => mem_compl.mp (right vu) (mem_union_right _ d)
    have vr : v ∈ G.boundary A \ F := mem_sdiff.mpr
      ⟨(mem_vertexBoundary _ _ _).mpr ⟨na,t,h,e.symm⟩,mem_compl.mp (sub (right vu))⟩
    rw [eq] at vr
    exact vl (cut.source vr)
  have allowed : t ∈ (F ∪ A)ᶜ := mem_compl.mpr fun h => (mem_union.mp h).elim tf ta
  rw [← cut.cover] at allowed
  have tl : t ∈ L := by
    apply Classical.byContradiction
    intro n
    exact out (mem_sdiff.mpr ⟨(mem_union.mp allowed).resolve_left n,n⟩)
  have tu : t ∈ U := by
    apply Classical.byContradiction
    intro n
    exact cut.noCross t tl n v vu vl e.symm
  exact mem_inter.mpr ⟨tl,tu⟩

theorem spare_root (P : Packing G.graph (F ∪ A)ᶜ R W 4)
    (tr : ∀ i, Trimmed (P.route i) R W) (w : W.card = 5) :
    ∃ u ∈ W, ∀ i, ¬ (P.route i).visits u := by
  let used := univ.image fun i => (P.route i).finish
  have small : used.card ≤ 4 := by
    apply card_image_le.trans
    rw [card_univ,Fintype.card_fin]
  have miss : ¬ W ⊆ used := fun m => by have := card_le_card m; omega
  obtain ⟨u,uw,out⟩ := not_subset.mp miss
  exact ⟨u,uw,fun i hit => out (mem_image.mpr ⟨i,mem_univ _,((tr i).last u hit uw).symm⟩)⟩

variable {x y z u : Fin G.n}

private def backward (p : Route G.graph) : Route G.graph :=
  ⟨p.finish,p.start,p.walk.reverse⟩

private theorem visits_backward (p : Route G.graph) (v : Fin G.n) :
    (backward (G := G) p).visits v ↔ p.visits v := by
  simp [backward,Route.visits,SimpleGraph.Walk.support_reverse]

/-- One terminal stays at x. The four others travel to their distinct
first contacts in W, leaving u untouched. -/
theorem extend_four (P : Packing G.graph (F ∪ A)ᶜ R W 4)
    (four : R.card = 4) (unused : ∀ i, ¬ (P.route i).visits u)
    (xa : x ∉ A) (xf : x ∈ F) (yf : y ∈ F) (zf : z ∈ F) (xy : x ≠ y) (xz : x ≠ z) (xu : x ≠ u)
    (avoid : A ⊆ ({u,y,z} : Finset (Fin G.n))ᶜ)
    (s : Fin 5 ↪ Fin G.n) (labels : rootSet s = insert x R)
    (M : RootedModel (⊤ : SimpleGraph (Fin 5)) G s A id) :
    ∃ r : Fin 5 ↪ Fin G.n, rootSet r ⊆ insert x W ∧
      rootSet r ⊆ ({u,y,z} : Finset (Fin G.n))ᶜ ∧
      Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r
        (({u,y,z} : Finset (Fin G.n))ᶜ \ rootSet r) id) := by
  have noX (i) : ¬ (P.route i).visits x := fun h =>
    mem_compl.mp (P.support i _ h) (mem_union_left _ xf)
  let single : Route G.graph := ⟨x,x,.nil⟩
  have make (i : Fin 5) : ∃ p : Route G.graph,
      p.finish = s i ∧ (p = single ∨ ∃ j, p = backward (G := G) (P.route j)) := by
    have si : s i ∈ rootSet s := (mem_roots _ _).mpr ⟨i,rfl⟩
    rw [labels] at si
    rcases mem_insert.mp si with e | e
    · exact ⟨single,e.symm,Or.inl rfl⟩
    obtain ⟨j,m⟩ := P.start_covers four _ e
    exact ⟨_,m,Or.inr ⟨j,rfl⟩⟩
  choose p ends kind using make
  have singleton_hit (v) (h : single.visits v) : v = x :=
    SimpleGraph.Walk.mem_support_nil_iff.mp h
  have apart (i j v) (a : (p i).visits v) (b : (p j).visits v) : i = j := by
    apply s.injective
    rw [← ends i,← ends j]
    have eq : p i = p j := by
      rcases kind i with l | ⟨k,l⟩ <;> rcases kind j with m | ⟨t,m⟩
      · exact l.trans m.symm
      · rw [l] at a
        rw [m,visits_backward,singleton_hit _ a] at b
        exact (noX t b).elim
      · rw [m] at b
        rw [l,visits_backward,singleton_hit _ b] at a
        exact (noX k a).elim
      · rw [l,visits_backward] at a
        rw [m,visits_backward] at b
        have kt := P.exclusive k t v a b
        rw [l,m,kt]
    rw [eq]
  let r : Fin 5 ↪ Fin G.n := ⟨fun i => (p i).start,by
    intro i j eq
    change (p i).start = (p j).start at eq
    exact apart i j _ (p i).walk.start_mem_support (eq.symm ▸ (p j).walk.start_mem_support)⟩
  let Z : Finset (Fin G.n) := {u,y,z}
  have mem (i) : (p i).visits (r i) := (p i).walk.start_mem_support
  have ok (i v) (m : (p i).visits v) : v ∈ Zᶜ ∧ v ∉ A := by
    rcases kind i with l | ⟨k,l⟩
    · rw [l] at m
      rw [singleton_hit _ m]
      exact ⟨by simp [Z,xy,xz,xu],xa⟩
    rw [l,visits_backward] at m
    have n := mem_compl.mp (P.support k v m)
    have vf : v ∉ F := fun q => n (mem_union_left _ q)
    have vu : v ≠ u := fun e => unused k (e ▸ m)
    exact ⟨by simp [Z,vu,ne_of_mem_of_not_mem yf vf |>.symm,ne_of_mem_of_not_mem zf vf |>.symm],
      fun q => n (mem_union_right _ q)⟩
  have outer : rootSet r ⊆ insert x W := by
    intro v hv
    obtain ⟨i,rfl⟩ := (mem_roots _ _).mp hv
    change (p i).start ∈ insert x W
    rcases kind i with m | ⟨k,m⟩
    · rw [m]; exact mem_insert_self _ _
    rw [m]
    exact mem_insert_of_mem (P.target k)
  have alive : rootSet r ⊆ Zᶜ := by
    intro v hv
    obtain ⟨i,rfl⟩ := (mem_roots _ _).mp hv
    exact (ok i _ (mem i)).1
  have sub : A ⊆ Zᶜ \ rootSet r := by
    intro v va
    refine mem_sdiff.mpr ⟨avoid va,?_⟩
    intro m
    obtain ⟨i,rfl⟩ := (mem_roots _ _).mp m
    exact (ok i _ (mem i)).2 va
  refine ⟨r,outer,alive,⟨extendAlong M sub p (fun _ => rfl) ends ?_
    (fun i v a => (ok i v a).2) apart⟩⟩
  intro i v m
  by_cases k : v ∈ rootSet r
  · obtain ⟨j,rfl⟩ := (mem_roots _ _).mp k
    exact Or.inr (congrArg r (apart _ _ _ m (mem j)).symm)
  exact Or.inl (mem_sdiff.mpr ⟨(ok i v m).1,k⟩)

/-- In the all-z case, any clique on R plus x already finishes.
The unused root and z are adjacent. Use them as the two helpers, placing
y with the unused root. -/
theorem close_uniform (h : Witness G x y z W) (all : ∀ a ∈ W, G.graph.Adj a z)
    (four : FourOutside G F) (wf : W ⊆ Fᶜ) (inc : {x,y,z} ⊆ F)
    (p : Piece G F W A) (eq : G.boundary A \ F = R) (size : R.card = 4)
    (s : Fin 5 ↪ Fin G.n) (labels : rootSet s = insert x R)
    (M : RootedModel (⊤ : SimpleGraph (Fin 5)) G s A id) :
    IsMinor K7 G.graph := by
  obtain ⟨P,tr⟩ := four_paths four h.order wf p eq size
  obtain ⟨v,vw,unused⟩ := spare_root P tr h.order
  have xf : x ∈ F := inc (by simp)
  have yf : y ∈ F := inc (by simp)
  have zf : z ∈ F := inc (by simp)
  have xv : x ≠ v := ne_of_mem_of_not_mem xf (mem_compl.mp (wf vw))
  have xa : x ∉ A := fun m => mem_compl.mp (mem_sdiff.mp (p.allowed m)).1 xf
  have safe : A ⊆ ({v,y,z} : Finset (Fin G.n))ᶜ := by
    intro a ha
    obtain ⟨m,n⟩ := mem_sdiff.mp (p.allowed ha)
    have av := ne_of_mem_of_not_mem vw n
    have ay := ne_of_mem_of_not_mem yf (mem_compl.mp m)
    have az := ne_of_mem_of_not_mem zf (mem_compl.mp m)
    simp [av.symm,ay.symm,az.symm]
  obtain ⟨r,support,away,⟨N⟩⟩ := extend_four P size unused xa xf yf zf
    h.xy.ne h.xz.ne xv safe s labels M
  have next : Witness G v y z (rootSet r) := by
    refine ⟨(h.sees _ vw).1,all _ vw,h.yz,roots_card r,away,?_⟩
    intro a ha
    rcases mem_insert.mp (support ha) with ax | aw
    · rw [ax]; exact ⟨h.xy,Or.inr h.xz⟩
    exact ⟨(h.sees _ aw).1,Or.inr (all _ aw)⟩
  exact next.close (Subset.refl _) away r rfl N

theorem not_uniform (maderConn : MaderConnectivity) (maderEdges : MaderEdgeBound)
    (rst : RSTDegrees) (dvorak : RootedTargets) (G : Graph)
    (free : ¬ IsMinor K7 G.graph) (critical : CriticalAt 7 G)
    (x y z : Fin G.n) (W : Finset (Fin G.n)) (h : Witness G x y z W) :
    ¬ ∀ a ∈ W, G.graph.Adj a z := by
  intro all
  have facts := section_two maderConn maderEdges rst dvorak G free critical
  obtain ⟨J,D,B,past,p,four,noMinor,_,_,size,eq,_,drop⟩ :=
    forced_drop maderConn maderEdges rst dvorak G free critical x y z W h
  let R := G.boundary B \ {x,y,z}
  have xr : x ∉ R := fun m => (mem_sdiff.mp m).2 (by simp)
  have five : (insert x R).card = 5 := by
    rw [card_insert_of_not_mem xr]
    exact congrArg Nat.succ size
  obtain ⟨s,labels⟩ := label_set G _ five
  obtain ⟨M⟩ := loss_clique dvorak facts h.three h.order h.away past p drop x (by simp) s labels
  have wf := past.roots h.away
  apply noMinor
  apply close_uniform (G := ⟨G.n,J⟩) (h.persists (J := J) past) _ four wf past.survive.1 p.toPiece eq size s labels M
  intro a aw
  exact past.reserve _ (mem_union_right _ (wf aw)) _ (mem_union_left _ (by simp)) (all a aw)

/-- Both kinds of contact needed for the next step really occur. -/
theorem two_contacts (maderConn : MaderConnectivity) (maderEdges : MaderEdgeBound)
    (rst : RSTDegrees) (dvorak : RootedTargets) (G : Graph)
    (free : ¬ IsMinor K7 G.graph) (critical : CriticalAt 7 G)
    (x y z : Fin G.n) (W : Finset (Fin G.n)) (h : Witness G x y z W) :
    (∃ a ∈ W, G.graph.Adj a x ∧ ¬ G.graph.Adj a z) ∧
    (∃ w ∈ W, G.graph.Adj w z ∧ ¬ G.graph.Adj w x) := by
  have facts := section_two maderConn maderEdges rst dvorak G free critical
  constructor
  · have some := not_uniform maderConn maderEdges rst dvorak G free critical x y z W h
    obtain ⟨a,n⟩ := not_forall.mp some
    obtain ⟨aw,nz⟩ := _root_.not_imp.mp n
    exact ⟨a,aw,(h.sees a aw).2.resolve_right nz,nz⟩
  have cap := facts.localBounds.codegree _ _ h.xy
  have miss : ¬ W ⊆ G.neighbours x ∩ G.neighbours y :=
    fun sub => by have := card_le_card sub; have := h.order; omega
  obtain ⟨w,ww,out⟩ := not_subset.mp miss
  obtain ⟨wy,choice⟩ := h.sees w ww
  have wx : ¬ G.graph.Adj w x := fun e => out (mem_inter.mpr
    ⟨(mem_neighbours _ _ _).mpr e.symm,(mem_neighbours _ _ _).mpr wy.symm⟩)
  exact ⟨w,ww,choice.resolve_left wx,wx⟩

#check two_contacts
#print axioms two_contacts

end SevenColour.Triple
