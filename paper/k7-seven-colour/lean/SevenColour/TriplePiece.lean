import SevenColour.SectionTwo

/-! The first removal in §3. Boundaries always refer to the original
graph. Removing D from the boundary gives the separator in G minus D. -/

namespace SevenColour.Triple

open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

variable {G : Graph} {D W A : Finset (Fin G.n)}

/-- A nonempty root-free interior with at most four remaining neighbours. -/
structure Piece (G : Graph) (D W A : Finset (Fin G.n)) : Prop where
  nonempty : A.Nonempty
  allowed : A ⊆ Dᶜ \ W
  small : (G.boundary A \ D).card ≤ 4

structure MaximalPiece (G : Graph) (D W A : Finset (Fin G.n)) : Prop extends Piece G D W A where
  maximal : ∀ U, Piece G D W U → A ⊆ U → U = A

theorem choose_maximal (a : Piece G D W A) :
    ∃ U, MaximalPiece G D W U := by
  classical
  let F := (univ : Finset (Finset (Fin G.n))).filter (Piece G D W)
  have m (U) : U ∈ F ↔ Piece G D W U := by simp [F]
  obtain ⟨U,hu,maxCard⟩ := F.exists_max_image card ⟨A,(m A).mpr a⟩
  refine ⟨U,(m U).mp hu,?_⟩
  intro V hv sub
  exact (eq_of_subset_of_card_le sub (maxCard V ((m V).mpr hv))).symm

/-- Equality of the original separator with D plus the four neighbours. -/
theorem Piece.seven (p : Piece G D W A) (conn : KConnected 7 G)
    (d : D.card = 3) (w : W.card = 5) (wd : W ⊆ Dᶜ) :
    SevenSide G A ∧ D ⊆ G.boundary A ∧ (G.boundary A \ D).card = 4 := by
  have upper := p.small
  have absent : ¬ W ⊆ G.boundary A \ D := fun s => by have := card_le_card s; omega
  obtain ⟨x,hx,n⟩ := not_subset.mp absent
  have out : x ∉ G.boundary A := fun b => n (mem_sdiff.mpr ⟨b,mem_compl.mp (wd hx)⟩)
  have xa : x ∉ A := fun m => (mem_sdiff.mp (p.allowed m)).2 hx
  have sep : G.Separated A {x} := by
    refine ⟨disjoint_singleton_right.mpr xa,?_⟩
    intro y hy z hz e
    rw [mem_singleton.mp hz] at e
    exact out ((mem_vertexBoundary _ _ _).mpr ⟨xa,y,hy,e⟩)
  have lo := conn.2 A _ p.nonempty (singleton_nonempty _) sep
  have sum := card_sdiff_add_card_inter (G.boundary A) D
  have sub : G.boundary A ∩ D ⊆ D := inter_subset_right
  have t := card_le_card sub
  have eq := eq_of_subset_of_card_le sub (by omega)
  refine ⟨⟨p.nonempty,by omega,_,singleton_nonempty _,sep⟩,?_,by omega⟩
  intro y hy
  exact (mem_inter.mp (show y ∈ G.boundary A ∩ D by rw [eq]; exact hy)).1

/-- If no interior can be removed, the ordinary rooted input finishes. -/
theorem clique_or_piece_total (targets : RootedTargets)
    (total : 4 * Dᶜ.card ≤ (restrictTo G Dᶜ).edges + 10)
    (w : W.card = 5) (wd : W ⊆ Dᶜ) (r : Fin 5 ↪ Fin G.n) (labels : rootSet r = W) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r (Dᶜ \ rootSet r) id) ∨
      ∃ U, MaximalPiece G D W U := by
  by_cases ex : ∃ A, Piece G D W A
  · obtain ⟨U,p⟩ := ex
    exact Or.inr (choose_maximal p)
  left
  have rw' : rootSet r ⊆ Dᶜ := by rw [labels]; exact wd
  have eq : (Dᶜ \ rootSet r) ∪ rootSet r = Dᶜ := sdiff_union_of_subset rw'
  apply clique_by_total targets G r _ sdiff_disjoint
  · apply expansion_of_boundary
    intro X sub ne
    rw [eq]
    rw [labels] at sub
    apply Classical.byContradiction
    intro low
    apply ex
    refine ⟨X,ne,sub,?_⟩
    have h : G.boundary X \ D = G.boundary X ∩ Dᶜ := by ext x; simp
    rw [h]
    omega
  rw [eq,card_sdiff rw',roots_card]
  have five := card_le_card wd
  omega

theorem clique_or_piece (targets : RootedTargets) (b : InitialBounds G)
    (d : D.card = 3) (w : W.card = 5) (wd : W ⊆ Dᶜ) (r : Fin 5 ↪ Fin G.n)
    (labels : rootSet r = W) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r (Dᶜ \ rootSet r) id) ∨
      ∃ U, MaximalPiece G D W U := by
  exact clique_or_piece_total targets (deletion_density b D d.le) w wd r labels

/-- A boundary vertex outside the five roots cannot have a unique neighbour
on the far side. Otherwise add that vertex to the removed interior. -/
theorem MaximalPiece.two (p : MaximalPiece G D W A)
    (u : Fin G.n) (hu : u ∈ G.boundary A \ D) (uw : u ∉ W) :
    2 ≤ (G.neighbours u ∩ opposite G A).card := by
  obtain ⟨ua,ud⟩ := mem_sdiff.mp hu
  have out := ((mem_vertexBoundary _ _ _).mp ua).1
  apply Classical.byContradiction
  intro few
  have sub : G.boundary (insert u A) \ D ⊆
      (G.boundary A \ D).erase u ∪ (G.neighbours u ∩ opposite G A) := by
    intro x hx
    obtain ⟨m,xd⟩ := mem_sdiff.mp hx
    obtain ⟨n,y,hy,e⟩ := (mem_vertexBoundary _ _ _).mp m
    rw [mem_insert,not_or] at n
    by_cases xa : x ∈ G.boundary A
    · exact mem_union_left _ (mem_erase.mpr ⟨n.1,mem_sdiff.mpr ⟨xa,xd⟩⟩)
    have eq : y = u := (mem_insert.mp hy).resolve_right
      (fun h => xa ((mem_vertexBoundary _ _ _).mpr ⟨n.2,y,h,e⟩))
    subst y
    exact mem_union_right _ (mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr e,
      mem_compl.mpr fun m => xa ((mem_union.mp m).resolve_left n.2)⟩)
  have b := (card_le_card sub).trans (card_union_le _ _)
  rw [card_erase_of_mem hu] at b
  have upper := p.small
  have ok : Piece G D W (insert u A) := by
    refine ⟨insert_nonempty _ _,insert_subset (mem_sdiff.mpr ⟨mem_compl.mpr ud,uw⟩) p.allowed,
      by omega⟩
  exact out (p.maximal _ ok (subset_insert _ _) ▸ mem_insert_self u A)

/-- The contacts used for a putative violation of (4). Vertex x is the
centre and y is the singleton, leaving xz as the other bag. -/
structure Witness (G : Graph) (x y z : Fin G.n) (W : Finset (Fin G.n)) : Prop where
  xy : G.graph.Adj x y
  xz : G.graph.Adj x z
  yz : y ≠ z
  order : W.card = 5
  away : W ⊆ ({x,y,z} : Finset (Fin G.n))ᶜ
  sees : ∀ a ∈ W, G.graph.Adj a y ∧ (G.graph.Adj a x ∨ G.graph.Adj a z)

variable {x y z : Fin G.n}

theorem Witness.three (h : Witness G x y z W) : ({x,y,z} : Finset (Fin G.n)).card = 3 := by
  rw [card_insert_of_not_mem (by simp [h.xy.ne,h.xz.ne]),
    card_insert_of_not_mem (by simp [h.yz])]
  simp

theorem Witness.close (h : Witness G x y z W) (contained : {x,y,z} ⊆ D)
    (wd : W ⊆ Dᶜ) (r : Fin 5 ↪ Fin G.n) (labels : rootSet r = W)
    (M : RootedModel (⊤ : SimpleGraph (Fin 5)) G r (Dᶜ \ rootSet r) id) :
    IsMinor K7 G.graph := by
  have root (i) : r i ∈ W := by rw [← labels]; exact (mem_roots _ _).mpr ⟨i,rfl⟩
  let B := fun (i : Bool) (a : Fin G.n) => if i then a = x ∨ a = z else a = y
  apply add_two M (labels ▸ wd) B
  · rintro (_ | _)
    · exact ⟨y,rfl⟩
    exact ⟨x,Or.inl rfl⟩
  · rintro (_ | _) a ha
    · exact contained (mem_insert.mpr (Or.inr (mem_insert.mpr (Or.inl ha))))
    · apply contained
      simp only [mem_insert,mem_singleton]
      exact Or.imp_right Or.inr (show a = x ∨ a = z from ha)
  · have separate (a) (p : a = y) (q : a = x ∨ a = z) : False :=
      q.elim (fun e => h.xy.ne (e.symm.trans p)) (fun e => h.yz (p.symm.trans e))
    rintro (_ | _) (_ | _) a p q
    · rfl
    · exact (separate a p q).elim
    · exact (separate a q p).elim
    rfl
  · rintro (_ | _) a b p q
    · rw [(show a = y from p).trans (show b = y from q).symm]
      exact .refl q
    change a = x ∨ a = z at p
    change b = x ∨ b = z at q
    have u : B true x := Or.inl rfl
    have v : B true z := Or.inr rfl
    rcases p with rfl | rfl <;> rcases q with rfl | rfl
    · exact .refl u
    · exact (Within.refl u).step h.xz v
    · exact (Within.refl v).step h.xz.symm u
    exact .refl v
  · rintro (_ | _) (_ | _) ne
    · exact (ne rfl).elim
    · exact ⟨y,x,rfl,Or.inl rfl,h.xy.symm⟩
    · exact ⟨x,y,Or.inl rfl,rfl,h.xy⟩
    exact (ne rfl).elim
  · rintro (_ | _) i
    · exact ⟨y,rfl,(h.sees _ (root i)).1.symm⟩
    rcases (h.sees _ (root i)).2 with e | e
    · exact ⟨x,Or.inl rfl,e.symm⟩
    exact ⟨z,Or.inr rfl,e.symm⟩

theorem Witness.first (h : Witness G x y z W) (targets : RootedTargets)
    (facts : SevenCutFacts G) (free : ¬ IsMinor K7 G.graph) :
    ∃ U, MaximalPiece G {x,y,z} W U := by
  obtain ⟨r,labels⟩ := label_set G W h.order
  rcases clique_or_piece targets facts.initial h.three h.order h.away r labels with hm | found
  · obtain ⟨M⟩ := hm
    exact (free (h.close (Subset.refl _) h.away r labels M)).elim
  exact found

/-- Any designated root seeing y,z together with x,y,z would form a
four-cycle on the original seven-cut. -/
theorem Witness.boundary (h : Witness G x y z W) (facts : SevenCutFacts G)
    (p : Piece G {x,y,z} W A) (a) (aw : a ∈ W) (ar : a ∈ G.boundary A) :
    G.graph.Adj a x ∧ ¬ G.graph.Adj a z := by
  obtain ⟨side,sub,_⟩ := p.seven facts.conn h.three h.order h.away
  have avoid := mem_compl.mp (h.away aw)
  simp only [mem_insert,mem_singleton,not_or] at avoid
  have az : ¬ G.graph.Adj a z := by
    intro edge
    apply facts.noSquare A side {x,a} _ {y,z}
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨sub (by simp),sub (by simp)⟩
    · rw [card_insert_of_not_mem (by simp [Ne.symm avoid.1]),card_singleton]
    · rw [card_insert_of_not_mem (by simp [h.yz]),card_singleton]
    · simp [h.xy.ne.symm,h.xz.ne.symm,Ne.symm avoid.2.1,Ne.symm avoid.2.2]
    · intro u hu v hv
      simp only [mem_insert,mem_singleton] at hu hv
      rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
      · exact h.xy
      · exact h.xz
      · exact (h.sees _ aw).1
      exact edge
    · simp only [insert_subset_iff,singleton_subset_iff]
      exact ⟨sub (by simp),ar⟩
  exact ⟨(h.sees _ aw).2.resolve_right az,az⟩

/-- Equation (9), written additively. R is the remaining boundary and
B is the far side. Both inequalities hold at any maximal first choice. -/
theorem Witness.counts (h : Witness G x y z W) (facts : SevenCutFacts G)
    (p : MaximalPiece G {x,y,z} W A) :
    let R := G.boundary A \ {x,y,z}
    let B := opposite G A
    8 ≤ (∑ u ∈ R, (G.neighbours u ∩ B).card) + (R ∩ W).card ∧
      ((G.neighbours x ∩ G.neighbours y) ∩ B).card + (R ∩ W).card ≤ 4 := by
  let R := G.boundary A \ {x,y,z}
  let B := opposite G A
  let C := G.neighbours x ∩ G.neighbours y
  obtain ⟨side,_,four⟩ := p.toPiece.seven facts.conn h.three h.order h.away
  change R.card = 4 at four
  obtain ⟨_,eq⟩ := opposite_side facts.conn side
  have lower (u) (hu : u ∈ R) :
      2 ≤ (G.neighbours u ∩ B).card + (if u ∈ W then 1 else 0) := by
    by_cases uw : u ∈ W
    · have ub : u ∈ G.boundary B := by unfold B; rw [eq]; exact (mem_sdiff.mp hu).1
      obtain ⟨_,a,ab,e⟩ := (mem_vertexBoundary _ _ _).mp ub
      have pos : 0 < (G.neighbours u ∩ B).card :=
        card_pos.mpr ⟨a,mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr e.symm,ab⟩⟩
      rw [if_pos uw]
      omega
    exact (p.two u hu uw).trans (Nat.le_add_right _ _)
  have lo := sum_le_sum lower
  have inter : R.filter (· ∈ W) = R ∩ W := by ext u; simp
  rw [sum_const,smul_eq_mul,four,sum_add_distrib,sum_boole,Nat.cast_id,inter] at lo
  have sub : (C ∩ B) ∪ (R ∩ W) ⊆ C := by
    apply union_subset inter_subset_left
    intro a ha
    obtain ⟨r,w⟩ := mem_inter.mp ha
    have e := (h.boundary facts p.toPiece a w (mem_sdiff.mp r).1).1
    exact mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr e.symm,
      (mem_neighbours _ _ _).mpr (h.sees a w).1.symm⟩
  have sep : Disjoint (C ∩ B) (R ∩ W) := by
    apply disjoint_left.mpr
    intro a ca aw
    have m := (mem_sdiff.mp (mem_inter.mp aw).1).1
    exact mem_compl.mp (mem_inter.mp ca).2 (mem_union_right _ m)
  have bound := (card_le_card sub).trans (facts.localBounds.codegree x y h.xy)
  rw [card_union_of_disjoint sep] at bound
  exact ⟨lo,bound⟩

/-- The initial obstruction for §3, with all earlier arguments composed. -/
theorem first_piece (maderConn : MaderConnectivity) (maderEdges : MaderEdgeBound)
    (rst : RSTDegrees) (dvorak : RootedTargets) (G : Graph)
    (free : ¬ IsMinor K7 G.graph) (critical : CriticalAt 7 G)
    (x y z : Fin G.n) (W : Finset (Fin G.n)) (h : Witness G x y z W) :
    ∃ A, MaximalPiece G {x,y,z} W A ∧ SevenSide G A ∧
      {x,y,z} ⊆ G.boundary A ∧
      (∀ a ∈ W, a ∈ G.boundary A → G.graph.Adj a x ∧ ¬ G.graph.Adj a z) ∧
      let R := G.boundary A \ {x,y,z}
      let B := opposite G A
      R.card = 4 ∧
        8 ≤ (∑ u ∈ R, (G.neighbours u ∩ B).card) + (R ∩ W).card ∧
        ((G.neighbours x ∩ G.neighbours y) ∩ B).card + (R ∩ W).card ≤ 4 := by
  have facts := section_two maderConn maderEdges rst dvorak G free critical
  obtain ⟨U,p⟩ := h.first dvorak facts free
  obtain ⟨s,sub,four⟩ := p.toPiece.seven facts.conn h.three h.order h.away
  exact ⟨U,p,s,sub,h.boundary facts p.toPiece,four,h.counts facts p⟩

#check first_piece
#print axioms first_piece

end SevenColour.Triple
