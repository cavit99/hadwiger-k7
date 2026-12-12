import SevenColour.EightLow

namespace SevenColour.Eight
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset
set_option synthInstance.maxSize 2048
variable {G : Graph} {D A B E : Finset (Fin G.n)} (L : Layout G D)

theorem locate {v} (m : v ∈ D) : ∃ i, L.t i = v := by
  obtain ⟨i,_,e⟩ := mem_image.mp (show v ∈ univ.image L.t from L.all.symm ▸ m)
  exact ⟨i,e⟩

theorem intact : ∀ z : Slot, z ≠ 0 → z ≠ 1 →
    ∃ a b : Slot, a ≠ 0 ∧ a ≠ 1 ∧ b ≠ 0 ∧ b ≠ 1 ∧ a ≠ b ∧ a ≠ z ∧ b ≠ z ∧
    (0,a) ∈ known ∧ (1,b) ∈ known ∧ (a,b) ∈ known := by decide +kernel

theorem forced (facts : SevenCutFacts G) (side : SevenSide G E)
    (z : Slot) (eq : G.boundary E = D.erase (L.t z)) : z = 0 ∨ z = 1 := by
  by_contra! h
  obtain ⟨a,b,a0,a1,b0,b1,ab,az,bz,oa,ib,e⟩ := intact z h.1 h.2
  have m (i) (ne : i ≠ z) : L.t i ∈ G.boundary E :=
    eq.symm ▸ mem_erase.mpr ⟨L.t.injective.ne ne,L.mem i⟩
  refine facts.noSquare E side {L.t 0,L.t b} ?_ {L.t 1,L.t a} ?_ ?_ ?_ ?_ ?_
  rotate_left 2
  · simp [Ne.symm b0]
  · simp [Ne.symm a1]
  · simp [disjoint_left, Ne.symm a0,b1,Ne.symm ab]
  · intro x hx y hy
    simp only [mem_insert,mem_singleton] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact L.low.1
    · exact L.edge _ _ oa
    · exact (L.edge _ _ ib).symm
    exact (L.edge _ _ e).symm
  all_goals
    intro v mv
    simp only [mem_insert,mem_singleton] at mv
    rcases mv with rfl | rfl <;> apply m <;> first | exact az | exact bz | exact h.1.symm | exact h.2.symm

def Block (A : Finset (Fin G.n)) (z : Slot) :=
  Disjoint A D ∧ G.boundary A ⊆ D.erase (L.t z)

open scoped Classical
theorem largest (z : Slot) (h : Block L E z) (ne : E.Nonempty) :
    ∃ B, B.Nonempty ∧ Block L B z ∧ ∀ A, Block L A z → A ⊆ B := by
  let B := univ.filter fun v => ∃ A, Block L A z ∧ v ∈ A
  have sub (A) (a : Block L A z) : A ⊆ B :=
    fun v m => mem_filter.mpr ⟨mem_univ _,A,a,m⟩
  refine ⟨B,ne.mono (sub E h),⟨disjoint_left.mpr ?_,?_⟩,sub⟩
  · intro x m d
    obtain ⟨A,a,ma⟩ := (mem_filter.mp m).2
    exact disjoint_left.mp a.1 ma d
  intro x m
  obtain ⟨out,y,my,e⟩ := (mem_vertexBoundary _ _ _).mp m
  obtain ⟨A,a,ma⟩ := (mem_filter.mp my).2
  exact a.2 ((mem_vertexBoundary _ _ _).mpr ⟨fun hx => out (sub A a hx),y,ma,e⟩)

theorem choices (facts : SevenCutFacts G) (sa : Shore G D A) (s : MaxSide G A E) :
    (∃ i j, i ≠ j ∧ Offers L A i ∧ Offers L A j) ∨
    ∃ i, G.boundary E = D.erase (L.t i) ∧ Offers L A i := by
  obtain ⟨give,big | ⟨v,m,eq,bd⟩⟩ := options facts sa s
  · obtain ⟨u,mu,v,mv,ne⟩ := one_lt_card.mp big
    obtain ⟨i,rfl⟩ := locate L (mem_sdiff.mp mu).1
    obtain ⟨j,rfl⟩ := locate L (mem_sdiff.mp mv).1
    exact Or.inl ⟨i,j,fun e => ne (congrArg L.t e),
      offer_of L i (give _ mu),offer_of L j (give _ mv)⟩
  obtain ⟨i,rfl⟩ := locate L m
  exact Or.inr ⟨i,bd,offer_of L i (give _ (eq.symm ▸ mem_singleton_self _))⟩

theorem two_one (sa : Shore G D A) (sb : Shore G D B) (dis : Disjoint A B)
    (a : ∃ i j, i ≠ j ∧ Offers L A i ∧ Offers L A j) {z} (b : Offers L B z) :
    IsMinor K7 G.graph := by
  obtain ⟨i,j,ne,ai,aj⟩ := a
  by_cases e : i = bad z
  · exact both L sa sb dis aj b (fun h => ne (e.trans h.symm))
  exact both L sa sb dis ai b e

theorem complement_shore (sb : Shore G D B) :
    Shore G D (B ∪ D)ᶜ ∧ Disjoint (B ∪ D)ᶜ B ∧ G.Separated (B ∪ D)ᶜ B := by
  let A := (B ∪ D)ᶜ
  have dis : Disjoint A B := disjoint_left.mpr fun x m b => mem_compl.mp m (mem_union_left _ b)
  have sep : G.Separated A B := by
    refine ⟨dis,?_⟩
    intro x a y b e
    exact mem_compl.mp a (sb.closed b e.symm)
  refine ⟨⟨sb.eight,disjoint_left.mpr (fun x m d => mem_compl.mp m (mem_union_right _ d)),?_⟩,dis,sep⟩
  intro v h
  obtain ⟨out,u,m,e⟩ := (mem_vertexBoundary _ _ _).mp h
  exact (mem_union.mp (not_not.mp (mt mem_compl.mpr out))).resolve_left
    (fun b => sep.2 u m v b e)

theorem no_block (dv : RootedTargets) (facts : SevenCutFacts G)
    (free : ¬ IsMinor K7 G.graph) (crit : CriticalAt 7 G)
    (eight : D.card = 8) (side : SevenSide G E) (apart : Disjoint E D)
    (z : Slot) (eq : G.boundary E = D.erase (L.t z)) : False := by
  have ends := forced L facts side z eq
  obtain ⟨B,ne,b,maximal⟩ := largest L z (E := E) ⟨apart,eq.le⟩ side.nonempty
  have sb : Shore G D B := ⟨eight,b.1,b.2.trans (erase_subset _ _)⟩
  have out : L.t z ∉ B := fun m => disjoint_left.mp b.1 m (L.mem z)
  have sep : G.Separated B {L.t z} := by
    refine ⟨disjoint_singleton_right.mpr out,?_⟩
    intro u m v h e
    obtain rfl := mem_singleton.mp h
    exact (mem_erase.mp (b.2 ((mem_vertexBoundary _ _ _).mpr ⟨out,u,m,e⟩))).1 rfl
  have lower := facts.conn.2 B _ ne (singleton_nonempty _) sep
  have full := eq_of_subset_of_card_le b.2 (by rw [card_erase_of_mem (L.mem z),eight]; exact lower)
  have cut : SevenSide G B := ⟨ne,by rw [full,card_erase_of_mem (L.mem z),eight],
    _,singleton_nonempty _,sep⟩
  have offer : Offers L B z := by
    apply offer_of
    intro R sub r hr T size
    apply facts.contacts B cut r _ T size
    rw [hr,full]
    exact sub
  let A := (B ∪ D)ᶜ
  obtain ⟨sa,dis,s⟩ := complement_shore sb
  rcases dichotomy facts.conn s ne with exp | ⟨F,m⟩
  · have cover : G.neighbours (L.t z) ⊆ A ∪ D := by
      intro v h
      by_cases d : v ∈ D
      · exact mem_union_right _ d
      have n : v ∉ B := fun vB => sep.2 v vB _ (mem_singleton_self _) ((mem_neighbours _ _ _).mp h).symm
      exact mem_union_left _ (mem_compl.mpr (fun u => (mem_union.mp u).elim n d))
    rcases ends with e | e
    · exact singleton_case L dv facts free crit sa sb dis exp z 1 (Or.inl ⟨e,rfl⟩) cover offer
    exact singleton_case L dv facts free crit sa sb dis exp z 0 (Or.inr ⟨e,rfl⟩) cover offer
  rcases choices L facts sa m with two | ⟨i,bd,ai⟩
  · exact free (two_one L sa sb dis two offer)
  have same : i = bad z := by_contra fun h => free (both L sa sb dis ai offer h)
  have iz : i = z := same.trans (by rcases ends with e | e <;> rw [e] <;> rfl)
  rw [iz] at bd
  have sub := maximal F ⟨sa.apart.mono_left m.sub,bd.le⟩
  obtain ⟨x,hx⟩ := m.nonempty
  exact disjoint_left.mp dis (m.sub hx) (sub hx)

#print axioms no_block
end SevenColour.Eight
