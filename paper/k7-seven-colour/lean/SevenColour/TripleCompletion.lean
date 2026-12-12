import SevenColour.TriplePiece

/-! Repeated boundary completions. Retain the same vertex names throughout.
D is the set of unavailable vertices, initially the triple and thereafter
also all removed interiors. Edges at the three reserved vertices are kept. -/

namespace SevenColour.Triple

open C21 C21.Graph EndCount Finset

variable {G : Graph} {D W A U : Finset (Fin G.n)}

/-- Isolate A and complete its available boundary. -/
abbrev completeAt (G : Graph) (D A : Finset (Fin G.n)) : Graph where
  n := G.n
  graph := {
    Adj := fun x y => x ∉ A ∧ y ∉ A ∧ (G.graph.Adj x y ∨
      (x ∈ G.boundary A \ D ∧ y ∈ G.boundary A \ D ∧ x ≠ y))
    symm := by
      rintro x y ⟨a,b,e | ⟨m,n,t⟩⟩
      · exact ⟨b,a,Or.inl e.symm⟩
      exact ⟨b,a,Or.inr ⟨n,m,t.symm⟩⟩
    loopless := by
      rintro x ⟨_,_,e | ⟨_,_,ne⟩⟩
      · exact e.ne rfl
      exact ne rfl }

/-- A later interior cannot meet the completed clique. If it did, the
union of the two interiors would contradict the earlier maximality. -/
theorem avoid_completed (p : MaximalPiece G D W A)
    (q : Piece (completeAt G D A) (D ∪ A) W U) :
    Disjoint U (G.boundary A \ D) := by
  have outside (x) (hx : x ∈ U) : x ∉ D ∧ x ∉ A := by
    have m := mem_compl.mp (mem_sdiff.mp (q.allowed hx)).1
    exact not_or.mp (fun h => m (mem_union.mpr h))
  apply disjoint_left.mpr
  intro u hu onR
  have incl : G.boundary (A ∪ U) \ D ⊆ (completeAt G D A).boundary U \ (D ∪ A) := by
    intro x hx
    obtain ⟨b,xd⟩ := mem_sdiff.mp hx
    obtain ⟨out,y,hy,e⟩ := (mem_vertexBoundary _ _ _).mp b
    rw [mem_union,not_or] at out
    refine mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨out.2,?_⟩,
      fun m => (mem_union.mp m).elim xd out.1⟩
    rcases mem_union.mp hy with a | t
    · have xr : x ∈ G.boundary A \ D :=
        mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨out.1,y,a,e⟩,xd⟩
      exact ⟨u,hu,(outside _ hu).2,out.1,Or.inr ⟨onR,xr,ne_of_mem_of_not_mem hu out.2⟩⟩
    exact ⟨y,t,(outside _ t).2,out.1,Or.inl e⟩
  have valid : Piece G D W (A ∪ U) := by
    refine ⟨p.nonempty.mono subset_union_left,union_subset p.allowed ?_,
      (card_le_card incl).trans q.small⟩
    intro x hx
    exact mem_sdiff.mpr ⟨mem_compl.mpr (outside _ hx).1,(mem_sdiff.mp (q.allowed hx)).2⟩
  obtain ⟨x,hx⟩ := q.nonempty
  have m : x ∈ A ∪ U := mem_union_right _ hx
  rw [p.maximal _ valid subset_union_left] at m
  exact (outside x hx).2 m

/-- The complete neighbourhood of each later interior vertex survives
unchanged, even counting contacts to reserved vertices. -/
theorem unchanged (p : MaximalPiece G D W A)
    (q : Piece (completeAt G D A) (D ∪ A) W U) :
    G.Separated U A ∧
    ∀ u ∈ U, ∀ x, (completeAt G D A).graph.Adj u x ↔ G.graph.Adj u x := by
  have out (u) (hu : u ∈ U) : u ∉ D ∧ u ∉ A := by
    have m := mem_compl.mp (mem_sdiff.mp (q.allowed hu)).1
    exact not_or.mp (fun h => m (mem_union.mpr h))
  have noR (u) (hu : u ∈ U) : u ∉ G.boundary A \ D := disjoint_left.mp (avoid_completed p q) hu
  have noEdge (u) (hu : u ∈ U) (x) (hx : x ∈ A) (e : G.graph.Adj u x) : False :=
    noR u hu (mem_sdiff.mpr
      ⟨(mem_vertexBoundary _ _ _).mpr ⟨(out u hu).2,x,hx,e.symm⟩,(out u hu).1⟩)
  refine ⟨⟨disjoint_left.mpr (fun u h => (out u h).2),noEdge⟩,?_⟩
  intro u hu x
  constructor
  · rintro ⟨_,_,e | ⟨r,_⟩⟩
    · exact e
    exact (noR u hu r).elim
  exact fun e => ⟨(out u hu).2,fun h => noEdge u hu x h e,Or.inl e⟩

theorem pull_piece (p : MaximalPiece G D W A)
    (q : Piece (completeAt G D A) (D ∪ A) W U) :
    Piece G D W U ∧ (completeAt G D A).boundary U \ (D ∪ A) = G.boundary U \ D := by
  obtain ⟨sep,adj⟩ := unchanged p q
  have eq : (completeAt G D A).boundary U \ (D ∪ A) = G.boundary U \ D := by
    ext x
    rw [mem_sdiff,mem_sdiff,mem_vertexBoundary,mem_vertexBoundary,mem_union]
    constructor
    · rintro ⟨⟨out,y,hy,e⟩,n⟩
      exact ⟨⟨out,y,hy,(adj y hy x).mp e⟩,fun d => n (Or.inl d)⟩
    rintro ⟨⟨out,y,hy,e⟩,n⟩
    exact ⟨⟨out,y,hy,(adj y hy x).mpr e⟩,fun m => m.elim n (fun a => sep.2 y hy x a e)⟩
  refine ⟨⟨q.nonempty,?_,by rw [← eq]; exact q.small⟩,eq⟩
  intro u hu
  obtain ⟨m,n⟩ := mem_sdiff.mp (q.allowed hu)
  exact mem_sdiff.mpr ⟨mem_compl.mpr (fun d => mem_compl.mp m (mem_union_left _ d)),n⟩

/-- A finite sequence of maximal removals, on fixed vertex names. -/
inductive Completions {n : ℕ} (W : Finset (Fin n)) :
    SimpleGraph (Fin n) → Finset (Fin n) → SimpleGraph (Fin n) → Finset (Fin n) → Prop
  | stop (H D) : Completions W H D H D
  | more {H D A L F} (p : MaximalPiece ⟨n,H⟩ D W A)
      (rest : Completions W (completeAt ⟨n,H⟩ D A).graph (D ∪ A) L F) :
      Completions W H D L F

section Iteration

variable {n : ℕ} {H L : SimpleGraph (Fin n)} {Z S F X : Finset (Fin n)}

/-- Nothing lost by working backwards. Later available boundaries and
all edges at later interior vertices are exactly the original ones. -/
theorem Completions.original (steps : Completions Z H S L F)
    (q : Piece ⟨n,L⟩ F Z X) :
    Piece ⟨n,H⟩ S Z X ∧ (Graph.mk n L).boundary X \ F = (Graph.mk n H).boundary X \ S ∧
      ∀ u ∈ X, ∀ x, L.Adj u x ↔ H.Adj u x := by
  induction steps with
  | stop => exact ⟨q,rfl,fun _ _ _ => Iff.rfl⟩
  | more p _ ih =>
    obtain ⟨a,b,c⟩ := ih q
    obtain ⟨d,e⟩ := pull_piece p a
    exact ⟨d,b.trans e,fun u ux x => (c u ux x).trans ((unchanged p a).2 u ux x)⟩

theorem Completions.roots (steps : Completions Z H S L F) (hs : Z ⊆ Sᶜ) :
    Z ⊆ Fᶜ := by
  induction steps with
  | stop => exact hs
  | more p _ ih =>
    apply ih
    intro x hx
    apply mem_compl.mpr
    intro m
    rcases mem_union.mp m with s | a
    · exact mem_compl.mp (hs hx) s
    exact (mem_sdiff.mp (p.allowed a)).2 hx

/-- An inclusion-maximal choice may be repeated until no piece is left. -/
theorem terminate (Z : Finset (Fin n)) (H : SimpleGraph (Fin n)) (S : Finset (Fin n)) :
    ∃ L F, Completions Z H S L F ∧ ∀ X, ¬ Piece ⟨n,L⟩ F Z X := by
  suffices ∀ k : ℕ, Sᶜ.card ≤ k →
      ∃ L F, Completions Z H S L F ∧ ∀ X, ¬ Piece ⟨n,L⟩ F Z X from this _ le_rfl
  intro k
  induction k generalizing H S with
  | zero =>
    intro small
    refine ⟨H,S,.stop H S,?_⟩
    intro X p
    obtain ⟨x,m⟩ := p.nonempty
    have pos := card_pos.mpr (show Sᶜ.Nonempty from ⟨x,(mem_sdiff.mp (p.allowed m)).1⟩)
    omega
  | succ k ih =>
    intro small
    by_cases possible : ∃ X, Piece ⟨n,H⟩ S Z X
    · obtain ⟨X,q⟩ := possible
      obtain ⟨A,p⟩ := choose_maximal q
      have lt : (S ∪ A)ᶜ ⊂ Sᶜ := by
        refine ⟨fun _ h => mem_compl.mpr fun s => mem_compl.mp h (mem_union_left _ s),?_⟩
        obtain ⟨x,hx⟩ := p.nonempty
        exact fun sub => mem_compl.mp (sub (mem_sdiff.mp (p.allowed hx)).1) (mem_union_right _ hx)
      have := card_lt_card lt
      obtain ⟨L,F,steps,done⟩ := ih (completeAt ⟨n,H⟩ S A).graph (S ∪ A) (by omega)
      exact ⟨L,F,.more p steps,done⟩
    exact ⟨H,S,.stop H S,fun X q => possible ⟨X,q⟩⟩

end Iteration

/-- Four-connectivity on the available vertices in boundary form.
For the application the five roots witness that the order exceeds four. -/
def FourOutside (G : Graph) (D : Finset (Fin G.n)) : Prop :=
  ∀ U ⊆ Dᶜ, ∀ V ⊆ Dᶜ, U.Nonempty → V.Nonempty → G.Separated U V →
    4 ≤ (G.boundary U \ D).card

theorem initial_four (conn : KConnected 7 G) (three : D.card = 3) : FourOutside G D := by
  intro X _ Y _ nx ny sep
  have lo := conn.2 X Y nx ny sep
  have count := card_sdiff_add_card_inter (G.boundary X) D
  have up := card_le_card (show G.boundary X ∩ D ⊆ D from inter_subset_right)
  omega

theorem four_step (four : FourOutside G D) (p : Piece G D W A) :
    FourOutside (completeAt G D A) (D ∪ A) := by
  intro X hx Y hy nx ny sep
  have split (u) (hu : u ∈ (D ∪ A)ᶜ) : u ∉ D ∧ u ∉ A :=
    not_or.mp fun m => mem_compl.mp hu (mem_union.mpr m)
  have xd : X ⊆ Dᶜ := fun _ m => mem_compl.mpr (split _ (hx m)).1
  have yd : Y ⊆ Dᶜ := fun _ m => mem_compl.mpr (split _ (hy m)).1
  have away : G.Separated X Y :=
    ⟨sep.1,fun x a y b e => sep.2 x a y b ⟨(split _ (hx a)).2,(split _ (hy b)).2,Or.inl e⟩⟩
  let R := G.boundary A \ D
  by_cases meets : ∃ x ∈ X, x ∈ R
  · obtain ⟨u,xu,ru⟩ := meets
    have asep : G.Separated A Y := by
      have ya (y) (m : y ∈ Y) := (split _ (hy m)).2
      refine ⟨disjoint_left.mpr fun y a b => ya y b a,?_⟩
      intro z za y yb e
      have yr : y ∈ R := mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr
        ⟨ya y yb,z,za,e⟩,(split _ (hy yb)).1⟩
      have ne : u ≠ y := fun eq => disjoint_left.mp sep.1 (eq ▸ xu) yb
      exact sep.2 u xu y yb ⟨(split _ (hx xu)).2,ya y yb,Or.inr ⟨ru,yr,ne⟩⟩
    have joined : G.Separated (A ∪ X) Y := by
      refine ⟨disjoint_union_left.mpr ⟨asep.1,away.1⟩,?_⟩
      intro a m
      exact (mem_union.mp m).elim (asep.2 a) (away.2 a)
    have sub : A ∪ X ⊆ Dᶜ := union_subset (p.allowed.trans sdiff_subset) xd
    apply (four _ sub _ yd (nx.mono subset_union_right) ny joined).trans
    apply card_le_card
    intro v hv
    obtain ⟨m,n⟩ := mem_sdiff.mp hv
    obtain ⟨out,x,h,e⟩ := (mem_vertexBoundary _ _ _).mp m
    rw [mem_union,not_or] at out
    refine mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨out.2,?_⟩,
      fun r => (mem_union.mp r).elim n out.1⟩
    rcases mem_union.mp h with a | b
    · have vr : v ∈ R := mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr ⟨out.1,x,a,e⟩,n⟩
      exact ⟨u,xu,(split _ (hx xu)).2,out.1,Or.inr ⟨ru,vr,ne_of_mem_of_not_mem xu out.2⟩⟩
    exact ⟨x,b,(split _ (hx b)).2,out.1,Or.inl e⟩
  apply (four _ xd _ yd nx ny away).trans
  apply card_le_card
  intro v hv
  obtain ⟨m,n⟩ := mem_sdiff.mp hv
  obtain ⟨out,x,h,e⟩ := (mem_vertexBoundary _ _ _).mp m
  have va : v ∉ A := fun a => meets ⟨x,h,mem_sdiff.mpr
    ⟨(mem_vertexBoundary _ _ _).mpr ⟨(split _ (hx h)).2,v,a,e.symm⟩,(split _ (hx h)).1⟩⟩
  exact mem_sdiff.mpr ⟨(mem_vertexBoundary _ _ _).mpr
    ⟨out,x,h,(split _ (hx h)).2,va,Or.inl e⟩,fun r => (mem_union.mp r).elim n va⟩

theorem Completions.four {n : ℕ} {H L : SimpleGraph (Fin n)} {Z S F : Finset (Fin n)}
    (steps : Completions Z H S L F) (four : FourOutside ⟨n,H⟩ S) :
    FourOutside ⟨n,L⟩ F := by
  induction steps with
  | stop => exact four
  | more p _ ih => exact ih (four_step four p.toPiece)

#print axioms Completions.original
#print axioms Completions.four
#print axioms terminate

end SevenColour.Triple
