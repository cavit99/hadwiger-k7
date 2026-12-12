import SevenColour.SectionFour

namespace SevenColour.Eight
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset
variable {G : Graph} {A : Finset (Fin G.n)}

private theorem inside (a) (ha : a ∈ A) : G.neighbours a ⊆ A ∪ G.boundary A := by
  intro z hz
  by_cases m : z ∈ A
  · exact mem_union_left _ m
  exact mem_union_right _ ((mem_vertexBoundary _ _ _).mpr
    ⟨m,a,ha,(mem_neighbours _ _ _).mp hz⟩)

private theorem pair_min (facts : LocalBounds G) {x y : Fin G.n} (e : G.graph.Adj x y)
    (a : 9 ≤ G.deg x) : 13 ≤ (G.neighbours x ∪ G.neighbours y).card := by
  have sum := card_union_add_card_inter (G.neighbours x) (G.neighbours y)
  rw [card_neighbours,card_neighbours] at sum
  have cap := facts.codegree x y e
  have low := facts.eight y
  omega

private theorem normal_edge (facts : LocalBounds G) (crit : CriticalAt 7 G)
    (size : 2 ≤ A.card) (bd : (G.boundary A).card ≤ 8) :
    ∃ x ∈ A, ∃ y ∈ A, G.graph.Adj x y ∧ 9 ≤ G.deg x ∧ 9 ≤ G.deg y := by
  obtain ⟨w,high⟩ := facts.high
  have nonempty : (A.erase w).Nonempty := by
    apply card_pos.mp
    have bound := card_le_card (show A ⊆ insert w (A.erase w) by
      intro v m
      by_cases h : v = w
      · exact mem_insert.mpr (Or.inl h)
      exact mem_insert_of_mem (mem_erase.mpr ⟨h,m⟩))
    have small := card_insert_le w (A.erase w)
    omega
  have meet (x) (hx : x ∈ A.erase w) : ∃ y ∈ A, G.graph.Adj x y := by
    by_contra none
    have sub : G.neighbours x ⊆ G.boundary A := by
      intro v hv
      have e := (mem_neighbours _ _ _).mp hv
      exact (mem_vertexBoundary _ _ _).mpr
        ⟨fun h => none ⟨v,h,e⟩,x,(mem_erase.mp hx).2,e⟩
    have big := high x (mem_erase.mp hx).1
    have upper := card_le_card sub
    rw [card_neighbours] at upper
    omega
  by_contra none
  have ind : Independent G (A.erase w) := by
    intro x hx y hy e
    obtain ⟨nx,ax⟩ := mem_erase.mp hx
    obtain ⟨ny,ay⟩ := mem_erase.mp hy
    exact none ⟨x,ax,y,ay,e,high x nx,high y ny⟩
  have sub : A.erase w ⊆ G.neighbours w := by
    intro x hx
    obtain ⟨y,ay,e⟩ := meet x hx
    have yw : y = w := Classical.byContradiction fun n => ind x hx y (mem_erase.mpr ⟨n,ay⟩) e
    exact (mem_neighbours _ _ _).mpr (yw ▸ e.symm)
  obtain ⟨x,hx⟩ := nonempty
  obtain ⟨nx,ax⟩ := mem_erase.mp hx
  obtain ⟨y,ay,e⟩ := meet x hx
  have small : G.deg y < 9 := lt_of_not_ge fun h => none ⟨x,ax,y,ay,e,high x nx,h⟩
  have yw : y = w := Classical.byContradiction fun n => (not_le_of_gt small (high y n))
  subst y
  have lo := pair_min facts e (high x nx)
  have bound := (card_le_card (union_subset (inside (G := G) x ax) (inside w ay))).trans
    (card_union_le _ _)
  have few := dirac crit w (A.erase w) sub ind ⟨x,hx⟩
  rw [card_erase_of_mem ay] at few
  omega

/-- Among the high vertices on a small side, adjacency is transitive
on distinct vertices by the unrestricted contact bound (4). -/
private theorem close_path (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (free : ¬IsMinor K7 G.graph)
    (crit : CriticalAt 7 G) (facts : LocalBounds G)
    (small : A.card ≤ 9) (bd : (G.boundary A).card ≤ 8)
    {x y z : Fin G.n} (ax : x ∈ A) (ay : y ∈ A) (az : z ∈ A)
    (hx : 9 ≤ G.deg x) (hy : 9 ≤ G.deg y) (hz : 9 ≤ G.deg z)
    (xy : G.graph.Adj x y) (xz : G.graph.Adj x z) (ne : y ≠ z) :
    G.graph.Adj y z := by
  by_contra miss
  have b := section_three mc me rst dv G free crit x y z xy xz ne
  let U := G.neighbours x ∪ G.neighbours z
  let T := G.neighbours y ∩ U
  have sub : T ⊆ insert x (T \ {x,y,z}) := by
    intro a m
    by_cases n : a = x
    · exact mem_insert.mpr (Or.inl n)
    have ya := (mem_neighbours _ _ _).mp (mem_inter.mp m).1
    have nz : a ≠ z := fun eq => miss (eq ▸ ya)
    exact mem_insert_of_mem (mem_sdiff.mpr ⟨m,by simp [n,ya.ne.symm,nz]⟩)
  have upper := (card_le_card sub).trans (card_insert_le _ _)
  change (T \ {x,y,z}).card ≤ 4 at b
  have sum := card_union_add_card_inter (G.neighbours x) (G.neighbours z)
  rw [card_neighbours,card_neighbours] at sum
  have cap := facts.codegree x z xz
  have low : 14 ≤ U.card := by unfold U; omega
  have tot : (G.neighbours y ∪ U).card + T.card = G.deg y + U.card :=
    card_union_add_card_inter _ _
  have max : (G.neighbours y ∪ U).card ≤ A.card + (G.boundary A).card :=
    (card_le_card (union_subset (inside y ay) (union_subset (inside x ax) (inside z az)))).trans
      (card_union_le _ _)
  omega

#print axioms close_path

/-- Three high vertices in a triangle have at least 15 neighbours
outside their triple intersection, by inclusion-exclusion. On a small
side there is room for at most 12. -/
theorem side_size (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (free : ¬IsMinor K7 G.graph)
    (crit : CriticalAt 7 G) (size : 2 ≤ A.card) (bd : (G.boundary A).card ≤ 8) :
    10 ≤ A.card := by
  have facts := (section_two mc me rst dv G free crit).localBounds
  by_contra! small
  have tiny : A.card ≤ 9 := by omega
  obtain ⟨x,ax,y,ay,xy,hx,hy⟩ := normal_edge facts crit size bd
  obtain ⟨w,high⟩ := facts.high
  let D := insert w (G.boundary A)
  have d : D.card ≤ 9 := (card_insert_le _ _).trans (by omega)
  have pick (v) (m : v ∈ A) (a) (n : a ∉ D) (e : G.graph.Adj v a) :
      a ∈ A ∧ 9 ≤ G.deg a := by
    have outside := not_or.mp (mt mem_insert.mpr n)
    exact ⟨(mem_union.mp (inside v m ((mem_neighbours _ _ _).mpr e))).resolve_right outside.2,
      high a outside.1⟩
  have existsZ : ¬ G.neighbours x ∪ G.neighbours y ⊆ insert x (insert y D) := by
    intro sub
    have lo := pair_min facts xy hx
    have top := (card_le_card sub).trans (card_insert_le _ _)
    have := card_insert_le y D
    omega
  obtain ⟨z,zm,out⟩ := not_subset.mp existsZ
  simp only [mem_insert,not_or] at out
  have zx := out.1
  have zy := out.2.1
  have zd := out.2.2
  have close (i j k : Fin G.n) := @close_path G A mc me rst dv free crit facts tiny bd i j k
  have triangle : z ∈ A ∧ 9 ≤ G.deg z ∧ G.graph.Adj x z ∧ G.graph.Adj y z := by
    rcases mem_union.mp zm with a | b
    · have xz := (mem_neighbours _ _ _).mp a
      obtain ⟨az,hz⟩ := pick _ ax _ zd xz
      exact ⟨az,hz,xz,close x y z ax ay az hx hy hz xy xz (Ne.symm zy)⟩
    have yz := (mem_neighbours _ _ _).mp b
    obtain ⟨az,hz⟩ := pick _ ay _ zd yz
    exact ⟨az,hz,close y x z ay ax az hy hx hz xy.symm yz (Ne.symm zx),yz⟩
  obtain ⟨az,hz,xz,yz⟩ := triangle
  let X := G.neighbours x
  let Y := G.neighbours y
  let Z := G.neighbours z
  have incl : X ∪ Y ∪ Z ⊆ insert x (insert y (insert z (D ∪ (X ∩ Y ∩ Z)))) := by
    intro a m
    by_cases ex : a = x
    · exact mem_insert.mpr (Or.inl ex)
    apply mem_insert_of_mem
    by_cases ey : a = y
    · exact mem_insert.mpr (Or.inl ey)
    apply mem_insert_of_mem
    by_cases ez : a = z
    · exact mem_insert.mpr (Or.inl ez)
    apply mem_insert_of_mem
    by_cases ad : a ∈ D
    · exact mem_union_left _ ad
    apply mem_union_right
    simp only [X,Y,Z,mem_union,mem_inter,mem_neighbours] at m ⊢
    rcases m with (xa | ya) | za
    · obtain ⟨aa,ha⟩ := pick _ ax a ad xa
      exact ⟨⟨xa,close x y a ax ay aa hx hy ha xy xa (Ne.symm ey)⟩,
        close x z a ax az aa hx hz ha xz xa (Ne.symm ez)⟩
    · obtain ⟨aa,ha⟩ := pick _ ay a ad ya
      exact ⟨⟨close y x a ay ax aa hy hx ha xy.symm ya (Ne.symm ex),ya⟩,
        close y z a ay az aa hy hz ha yz ya (Ne.symm ez)⟩
    obtain ⟨aa,ha⟩ := pick _ az a ad za
    exact ⟨⟨close z x a az ax aa hz hx ha xz.symm za (Ne.symm ex),
      close z y a az ay aa hz hy ha yz.symm za (Ne.symm ey)⟩,za⟩
  have cap : (X ∪ Y ∪ Z).card ≤ (X ∩ Y ∩ Z).card + 12 := by
    have a := (card_le_card incl).trans (card_insert_le _ _)
    have b := card_insert_le y (insert z (D ∪ (X ∩ Y ∩ Z)))
    have c := card_insert_le z (D ∪ (X ∩ Y ∩ Z))
    have f := card_union_le D (X ∩ Y ∩ Z)
    omega
  have s₁ := card_union_add_card_inter X Y
  have s₂ := card_union_add_card_inter (X ∪ Y) Z
  have s₃ := card_union_add_card_inter (X ∩ Z) (Y ∩ Z)
  have eq : (X ∩ Z) ∩ (Y ∩ Z) = X ∩ Y ∩ Z := by ext; simp
  rw [eq,← union_inter_distrib_right] at s₃
  have t₁ : (X ∩ Y).card ≤ 4 := facts.codegree x y xy
  have t₂ : (X ∩ Z).card ≤ 4 := facts.codegree x z xz
  have t₃ : (Y ∩ Z).card ≤ 4 := facts.codegree y z yz
  have sx : X.card = G.deg x := card_neighbours _ _
  have sy : Y.card = G.deg y := card_neighbours _ _
  have sz : Z.card = G.deg z := card_neighbours _ _
  omega

#check side_size
#print axioms side_size
end SevenColour.Eight
