import SevenColour.EightExpand

namespace SevenColour.Eight
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset
open scoped Classical
variable {G : Graph}

theorem no_six (facts : SevenCutFacts G) (free : ¬ IsMinor K7 G.graph)
    (C : Finset (Fin G.n)) (size : C.card = 6)
    (cl : ∀ x ∈ C, ∀ y ∈ C, x ≠ y → G.graph.Adj x y) : False := by
  have touch (x) : ∃ y ∈ Cᶜ, G.graph.Adj x y := by
    by_contra none
    have sub : G.neighbours x ⊆ C := by
      intro y m
      exact by_contra fun h => none ⟨y,mem_compl.mpr h,(mem_neighbours _ _ _).mp m⟩
    have le := card_le_card sub
    rw [card_neighbours] at le
    have := facts.initial.eight x
    omega
  have reach (x) (mx : x ∈ Cᶜ) (y) (my : y ∈ Cᶜ) :
      Within G.graph (· ∈ Cᶜ) x y := by
    let U := univ.filter (Within G.graph (· ∈ Cᶜ) x)
    have mem (v) : v ∈ U ↔ Within G.graph (· ∈ Cᶜ) x v := by simp [U]
    have sub : G.boundary U ⊆ C := by
      intro v h
      obtain ⟨out,u,m,e⟩ := (mem_vertexBoundary _ _ _).mp h
      exact by_contra fun n => out ((mem _).mpr (((mem _).mp m).step e (mem_compl.mpr n)))
    by_contra miss
    have sep : G.Separated U {y} := by
      refine ⟨disjoint_singleton_right.mpr (mt (mem _).mp miss),?_⟩
      intro u m v h e
      obtain rfl := mem_singleton.mp h
      exact miss (((mem _).mp m).step e my)
    have lo := facts.conn.2 U {y} ⟨x,(mem _).mpr (.refl mx)⟩ (singleton_nonempty _) sep
    have := card_le_card sub
    omega
  let B : Option ↥C → Fin G.n → Prop
    | none => (· ∈ Cᶜ)
    | some i => (· = i.val)
  have full : IsMinor (⊤ : SimpleGraph (Option ↥C)) G.graph := by
    refine ⟨{bag := B, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_}⟩
    · rintro (_ | i)
      · obtain ⟨x,_⟩ := card_pos.mp (show 0 < C.card by omega)
        obtain ⟨y,m,_⟩ := touch x
        exact ⟨y,m⟩
      exact ⟨i.val,rfl⟩
    · rintro (_ | i) (_ | j) x a b
      · rfl
      · exact (mem_compl.mp (show x ∈ Cᶜ from a) ((show x = j.val from b).symm ▸ j.property)).elim
      · exact (mem_compl.mp (show x ∈ Cᶜ from b) ((show x = i.val from a).symm ▸ i.property)).elim
      exact congrArg some (Subtype.ext ((show x = i.val from a).symm.trans b))
    · rintro (_ | i) x y a b
      · exact reach x a y b
      change x = i.val at a
      change y = i.val at b
      subst x
      subst y
      exact .refl rfl
    · rintro (_ | i) (_ | j) e
      · exact (e.ne rfl).elim
      · obtain ⟨y,m,t⟩ := touch j.val
        exact ⟨y,j.val,m,rfl,t.symm⟩
      · obtain ⟨y,m,t⟩ := touch i.val
        exact ⟨i.val,y,rfl,m,t⟩
      exact ⟨i.val,j.val,rfl,rfl,cl _ i.property _ j.property
        (fun eq => e.ne (congrArg some (Subtype.ext eq)))⟩
  let f : Fin 7 ≃ Option ↥C := Fintype.equivOfCardEq (by simp [size])
  exact free (IsMinor.trans ⟨Model.ofInjectiveHom f f.injective (fun e => f.injective.ne e.ne)⟩ full)

theorem low_high (facts : SevenCutFacts G) (free : ¬ IsMinor K7 G.graph)
    (crit : CriticalAt 7 G) {x y : Fin G.n} (low : Low G x y) : 9 ≤ G.deg x := by
  by_contra! small
  have yx := (mem_neighbours G x y).mpr low.1
  let S := (G.neighbours x \ G.neighbours y).erase y
  have sub : S ⊆ G.neighbours x := (erase_subset _ _).trans sdiff_subset
  have edge (a) (m : a ∈ S) := (mem_neighbours G x a).mp (sub m)
  have miss (a) (m : a ∈ S) : ¬G.graph.Adj y a :=
    mt (mem_neighbours _ _ _).mpr (mem_sdiff.mp (mem_erase.mp m).2).2
  have inD : y ∈ G.neighbours x \ G.neighbours y :=
    mem_sdiff.mpr ⟨yx,fun m => G.graph.loopless y ((mem_neighbours _ _ _).mp m)⟩
  have five : S.card = 5 := by
    have eq := card_sdiff_add_card_inter (G.neighbours x) (G.neighbours y)
    rw [card_neighbours,low.2] at eq
    have := facts.initial.eight x
    unfold S
    rw [card_erase_of_mem inD]
    omega
  have cl (a) (ha : a ∈ S) (b) (hb : b ∈ S) (ne : a ≠ b) : G.graph.Adj a b := by
    by_contra ab
    have ind : Independent G {y,a,b} := by
      intro i hi j hj e
      simp only [mem_insert,mem_singleton] at hi hj
      rcases hi with rfl | rfl | rfl <;> rcases hj with rfl | rfl | rfl <;>
        first | exact e.ne rfl | exact miss _ ha e | exact miss _ hb e |
          exact miss _ ha e.symm | exact miss _ hb e.symm | exact ab e | exact ab e.symm
    have inc : ({y,a,b} : Finset _) ⊆ G.neighbours x := by
      intro v m
      simp only [mem_insert,mem_singleton] at m
      exact m.elim (fun h => h.symm ▸ yx) fun h => h.elim (fun e => e.symm ▸ sub ha) (fun e => e.symm ▸ sub hb)
    have d := dirac crit x _ inc ind (insert_nonempty _ _)
    have ya := (mem_erase.mp ha).1.symm
    have yb := (mem_erase.mp hb).1.symm
    simp [ya,yb,ne] at d
    omega
  apply no_six facts free (insert x S)
  · rw [card_insert_of_not_mem (fun m => (edge x m).ne rfl),five]
  intro a ha b hb ne
  rcases mem_insert.mp ha with rfl | ma
  · exact edge _ ((mem_insert.mp hb).resolve_left ne.symm)
  rcases mem_insert.mp hb with rfl | mb
  · exact (edge _ ma).symm
  exact cl a ma b mb ne

#print axioms low_high

variable {D A B : Finset (Fin G.n)} (L : Layout G D)

theorem high_incident (facts : SevenCutFacts G) (free : ¬ IsMinor K7 G.graph)
    (crit : CriticalAt 7 G) (s : Shore G D A) (z w : Slot)
    (ends : (z = 0 ∧ w = 1) ∨ (z = 1 ∧ w = 0))
    (cover : G.neighbours (L.t z) ⊆ A ∪ D) :
    4 ≤ incident L A z ∧ incident L A z + incident L A w ≤ (A.card : ℤ) + 2 := by
  have low : Low G (L.t z) (L.t w) := by
    rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact L.low
    exact ⟨L.low.1.symm,by rw [common,inter_comm]; exact L.low.2⟩
  have big := low_high facts free crit low
  have few : (nbr G.graph D (L.t z)).card ≤ 5 := by
    obtain ⟨i,j,zi,zj,ij,mi,mj⟩ : ∃ i j : Slot, z ≠ i ∧ z ≠ j ∧ i ≠ j ∧
        ¬G.graph.Adj (L.t z) (L.t i) ∧ ¬G.graph.Adj (L.t z) (L.t j) := by
      rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · exact ⟨3,5,by decide,by decide,by decide,L.absent.1,L.absent.2.1⟩
      exact ⟨2,4,by decide,by decide,by decide,L.absent.2.2.1,L.absent.2.2.2⟩
    let U : Finset (Fin G.n) := {L.t z,L.t i,L.t j}
    have three : U.card = 3 := by simp [U,zi,zj,ij]
    have inside : U ⊆ D := by
      intro v m
      simp only [U,mem_insert,mem_singleton] at m
      rcases m with rfl | rfl | rfl <;> apply L.mem
    have dis : Disjoint U (nbr G.graph D (L.t z)) := by
      apply disjoint_left.mpr
      intro v m h
      have e := (mem_filter.mp h).2
      simp only [U,mem_insert,mem_singleton] at m
      rcases m with rfl | rfl | rfl
      · exact e.ne rfl
      · exact mi e
      exact mj e
    have count := card_le_card (union_subset inside (filter_subset (G.graph.Adj (L.t z)) D))
    change (U ∪ nbr G.graph D (L.t z)).card ≤ D.card at count
    rw [card_union_of_disjoint dis,three,s.eight] at count
    omega
  have sub : G.neighbours (L.t z) ⊆ nbr G.graph A (L.t z) ∪ nbr G.graph D (L.t z) := by
    intro v m
    have e := (mem_neighbours _ _ _).mp m
    exact mem_union.mpr ((mem_union.mp (cover m)).imp
      (fun a => mem_filter.mpr ⟨a,e⟩) fun d => mem_filter.mpr ⟨d,e⟩)
  have h := (card_le_card sub).trans (card_union_le _ _)
  rw [card_neighbours] at h
  let X := nbr G.graph A (L.t z)
  let Y := nbr G.graph A (L.t w)
  change G.deg (L.t z) ≤ X.card + (nbr G.graph D (L.t z)).card at h
  have union : X ∪ Y ⊆ A := union_subset (filter_subset _ _) (filter_subset _ _)
  have meet : X ∩ Y ⊆ common G (L.t z) (L.t w) := by
    intro v m
    obtain ⟨a,b⟩ := mem_inter.mp m
    exact mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr (mem_filter.mp a).2,
      (mem_neighbours _ _ _).mpr (mem_filter.mp b).2⟩
  have count := card_union_add_card_inter X Y
  have u := card_le_card union
  have t := (card_le_card meet).trans low.2.le
  change 4 ≤ (X.card : ℤ) ∧ (X.card : ℤ) + Y.card ≤ (A.card : ℤ) + 2
  omega

theorem singleton_case (dv : RootedTargets) (facts : SevenCutFacts G)
    (free : ¬ IsMinor K7 G.graph) (crit : CriticalAt 7 G)
    (sa : Shore G D A) (sb : Shore G D B) (dis : Disjoint A B)
    (ea : Expands G A) (z w : Slot) (ends : (z = 0 ∧ w = 1) ∨ (z = 1 ∧ w = 0))
    (cover : G.neighbours (L.t z) ⊆ A ∪ D) (offer : Offers L B z) : False := by
  obtain ⟨high,joint⟩ := high_incident L facts free crit sa z w ends cover
  have ne : A.Nonempty := by
    by_contra empty
    simp [incident,weight,nbr,not_nonempty_iff_eq_empty.mp empty] at high
  obtain ⟨p,out,cost,h⟩ := single_plan _ (incident L A)
    (fun i => weight_pos sa ne ea (L.mem i)) z w ends high joint
  apply free
  apply combine L _ (plans_valid p) sa sb dis _ (offer _ out)
  apply dense L dv facts.initial sa ea (Or.inl cost)
  rw [cost]
  exact h

#print axioms singleton_case
end SevenColour.Eight
