import SevenColour.EndTransfer

/-! Seven-cut sides and their inclusion-minimal members. -/

namespace SevenColour.EndCount

open C21 C21.Graph C21.Graph.RootedSeparation Finset

variable {G : Graph} {A E : Finset (Fin G.n)}

structure SevenSide (G : Graph) (A : Finset (Fin G.n)) : Prop where
  nonempty : A.Nonempty
  order : (G.boundary A).card = 7
  opposite : ∃ B, B.Nonempty ∧ G.Separated A B

structure IsEnd (G : Graph) (E : Finset (Fin G.n)) : Prop extends SevenSide G E where
  minimal : ∀ D ⊆ E, SevenSide G D → D = E

theorem exists_end (side : SevenSide G A) : ∃ E ⊆ A, IsEnd G E := by
  classical
  let C := A.powerset.filter (SevenSide G)
  have mem (X) : X ∈ C ↔ X ⊆ A ∧ SevenSide G X := by simp [C]
  obtain ⟨E,m,minimal⟩ := C.exists_min_image card ⟨A,(mem A).mpr ⟨Subset.refl _,side⟩⟩
  obtain ⟨sub,good⟩ := (mem E).mp m
  refine ⟨E,sub,good,?_⟩
  intro D de h
  exact eq_of_subset_of_card_le de (minimal D ((mem D).mpr ⟨de.trans sub,h⟩))

theorem end_boundary (conn : KConnected 7 G) (h : IsEnd G E) :
    EndBoundary G.graph E (G.boundary E) := by
  have eq : (fun x y : Fin G.n => Classical.propDecidable (x = y)) =
      (inferInstance : DecidableEq (Fin G.n)) := Subsingleton.elim _ _
  simp only [EndBoundary,outside,eq]
  intro D sub ne
  obtain ⟨B,nb,sep⟩ := h.opposite
  have db : G.Separated D B :=
    ⟨sep.1.mono_left sub,fun x hx => sep.2 x (sub hx)⟩
  have low := conn.2 D B ne nb db
  have incl : G.boundary D ⊆ hit G.graph ((E ∪ G.boundary E) \ D) D := by
    classical
    intro x hx
    obtain ⟨out,y,hy,edge⟩ := (mem_vertexBoundary _ _ _).mp hx
    have w : x ∈ E ∪ G.boundary E := by
      by_cases a : x ∈ E
      · exact mem_union_left _ a
      exact mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨a,y,sub hy,edge⟩)
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨w,out⟩,y,hy,edge⟩
  have less := card_le_card incl
  refine ⟨low.trans less,?_⟩
  intro proper
  have diff : (G.boundary D).card ≠ 7 :=
    fun eq => proper (h.minimal D sub ⟨ne,eq,B,nb,db⟩)
  omega

/-- Ordinary degree is computed inside the closed side. -/
theorem closed_degree (G : Graph) (A : Finset (Fin G.n)) (x) (hx : x ∈ A) :
    (nbr G.graph (A ∪ G.boundary A) x).card = G.deg x := by
  classical
  have eq : nbr G.graph (A ∪ G.boundary A) x = G.neighbours x := by
    ext y
    rw [mem_neighbours]
    refine mem_filter.trans (and_iff_right_of_imp ?_)
    intro e
    by_cases a : y ∈ A
    · exact mem_union_left _ a
    exact mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨a,x,hx,e⟩)
  rw [eq,card_neighbours]

/-- The only degree and common-neighbour information used for side size. -/
structure LocalBounds (G : Graph) : Prop where
  eight : ∀ x, 8 ≤ G.deg x
  high : ∃ w, ∀ x, x ≠ w → 9 ≤ G.deg x
  codegree : ∀ x y, G.graph.Adj x y → (G.neighbours x ∩ G.neighbours y).card ≤ 4

private theorem normal_pair (facts : LocalBounds G) (side : SevenSide G A) :
    ∃ x ∈ A, ∃ y ∈ A, G.graph.Adj x y ∧ 9 ≤ G.deg x ∧ 9 ≤ G.deg y := by
  obtain ⟨w,high⟩ := facts.high
  have size := side.order
  have normal : ∃ x ∈ A, x ≠ w := by
    obtain ⟨u,hu⟩ := side.nonempty
    by_cases ne : u ≠ w
    · exact ⟨u,hu,ne⟩
    by_contra! all
    have s : G.neighbours u ⊆ G.boundary A := by
      intro y hy
      have e := (mem_neighbours _ _ _).mp hy
      exact (mem_vertexBoundary _ _ _).mpr
        ⟨fun h => e.ne ((not_not.mp ne).trans (all y h).symm),u,hu,e⟩
    have b := card_le_card s
    rw [card_neighbours] at b
    have := facts.eight u
    omega
  obtain ⟨x,hx,nx⟩ := normal
  have big := high x nx
  have find : ∃ y ∈ A, G.graph.Adj x y ∧ y ≠ w := by
    by_contra noneFound
    have s : G.neighbours x ⊆ insert w (G.boundary A) := by
      intro y hy
      have e := (mem_neighbours _ _ _).mp hy
      by_cases m : y ∈ A
      · exact mem_insert.mpr (Or.inl (not_not.mp fun n => noneFound ⟨y,m,e,n⟩))
      exact mem_insert.mpr (Or.inr ((mem_vertexBoundary _ _ _).mpr ⟨m,x,hx,e⟩))
    have b := (card_le_card s).trans (card_insert_le _ _)
    rw [card_neighbours] at b
    omega
  obtain ⟨y,hy,e,ny⟩ := find
  exact ⟨x,hx,y,hy,e,big,high y ny⟩

theorem side_size (facts : LocalBounds G) (side : SevenSide G A) : 7 ≤ A.card := by
  obtain ⟨x,hx,y,hy,e,bx,by'⟩ := normal_pair facts side
  have contained (a) (ha : a ∈ A) : G.neighbours a ⊆ A ∪ G.boundary A := by
    intro z hz
    by_cases m : z ∈ A
    · exact mem_union_left _ m
    exact mem_union_right _ ((mem_vertexBoundary _ _ _).mpr
      ⟨m,a,ha,(mem_neighbours _ _ _).mp hz⟩)
  have bound := (card_le_card (union_subset (contained x hx) (contained y hy))).trans
    (card_union_le _ _)
  have sum := card_union_add_card_inter (G.neighbours x) (G.neighbours y)
  rw [card_neighbours,card_neighbours] at sum
  have cap := facts.codegree x y e
  have order := side.order
  omega

/-- For any seven-cut side the terminal labels may be prescribed in advance.
Only the end-specific form of the triple bound is needed here. -/
theorem eight_on_side (targets : RootedTargets) (conn : KConnected 7 G)
    (facts : LocalBounds G)
    (triples : ∀ D, IsEnd G D → ∀ a ∈ G.boundary D, ∀ b ∈ G.boundary D, a ≠ b →
      TripleLimit G.graph D a b)
    (side : SevenSide G A) (r : Fin 5 ↪ Fin G.n) (rs : rootSet r ⊆ G.boundary A)
    (T : SimpleGraph (Fin 5)) (size : edgeCount T ≤ 8) :
    Nonempty (RootedModel T G r A id) := by
  obtain ⟨D,sub,h⟩ := exists_end side
  apply transfer conn sub h.nonempty side.order r rs T
  intro s ss
  have two : (G.boundary D \ rootSet s).card = 2 := by
    rw [card_sdiff ss,h.order,roots_card]
  obtain ⟨a,b,ab,pair⟩ := card_eq_two.mp two
  have ha : a ∈ G.boundary D ∧ a ∉ rootSet s :=
    mem_sdiff.mp (by rw [pair]; simp)
  have hb : b ∈ G.boundary D ∧ b ∉ rootSet s :=
    mem_sdiff.mp (by rw [pair]; simp)
  have sep : Disjoint D (rootSet s) :=
    disjoint_left.mpr fun _ x y => ((mem_vertexBoundary _ _ _).mp (ss y)).1 x
  have union : rootSet s ∪ {a,b} = G.boundary D := by
    rw [← pair, union_sdiff_of_subset ss]
  have large := side_size facts h.toSevenSide
  apply eight_on_end targets G s D a b sep ab
    ((mem_vertexBoundary _ _ _).mp ha.1).1 ((mem_vertexBoundary _ _ _).mp hb.1).1
    ha.2 hb.2 (by omega) _ _ _ _ (triples D h a ha.1 b hb.1 ab) T size
  · rw [union]
    exact end_boundary conn h
  · intro x hx
    rw [union_assoc,union,closed_degree G D x hx]
    exact facts.eight x
  · obtain ⟨w,high⟩ := facts.high
    refine ⟨w,?_⟩
    intro x hx xw
    rw [union_assoc,union,closed_degree G D x hx]
    exact high x xw
  · intro x _ y _ adj Z all
    apply le_trans _ (facts.codegree x y adj)
    apply card_le_card
    intro u hu
    obtain ⟨p,q⟩ := all u hu
    exact mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr p,(mem_neighbours _ _ _).mpr q⟩

#print axioms eight_on_side

end SevenColour.EndCount
