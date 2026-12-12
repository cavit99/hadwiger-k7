import SevenColour.SectionFive

namespace SevenColour.Opponents
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset Eight
variable {G : Graph} {D A : Finset (Fin G.n)} {x y a b c d : Fin G.n}

structure Arm (G : Graph) (x y a b : Fin G.n) : Prop where
  edge : G.graph.Adj a b
  across : Across G x y a b


def Ends (e : Pair G) : Finset (Fin G.n) := {e.1,e.2}

theorem orient {e f : Pair G} (h : Opposite G e f) :
    ∃ a b, Arm G e.1 e.2 a b ∧ Ends (G := G) f = {a,b} := by
  rcases h.2.2.2 with s | s
  · exact ⟨_,_,⟨h.2.2.1,s⟩,rfl⟩
  exact ⟨_,_,⟨h.2.2.1.symm,s⟩,pair_comm _ _⟩

theorem layout (low : Low G x y) (h : Arm G x y a b) (k : Arm G x y c d)
    (inc : ({x,y,a,b,c,d} : Finset _) ⊆ D) (six : ({x,y,a,b,c,d} : Finset _).card = 6)
    (eight : D.card = 8) : Nonempty (Layout G D) := by
  have two : (D \ {x,y,a,b,c,d}).card = 2 := by rw [card_sdiff inc,eight,six]
  obtain ⟨u,v,_,eq⟩ := card_eq_two.mp two
  let t : Slot → Fin G.n := ![x,y,a,b,c,d,u,v]
  have all : univ.image t = D := by
    have cov := sdiff_union_of_subset inc
    rw [eq] at cov
    refine Eq.trans ?_ cov
    rw [slots]
    simp only [image_insert,image_singleton]
    change ({x,y,a,b,c,d,u,v} : Finset _) = _
    ext w
    simp only [mem_insert,mem_singleton,mem_union]
    apply iff_of_eq
    ac_rfl
  have inj : Function.Injective t := by
    have q : Set.InjOn t (↑(univ : Finset Slot) : Set Slot) :=
      card_image_iff.mp (by rw [all,eight,card_univ,Fintype.card_fin])
    exact fun _ _ e => q (mem_univ _) (mem_univ _) e
  refine ⟨⟨⟨t,inj⟩,all,?_,low,h.across.2.2.1,k.across.2.2.1,h.across.2.2.2,k.across.2.2.2⟩⟩
  intro i j m
  simp only [known,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq] at m
  rcases m with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · exact low.1
  · exact h.across.1
  · exact h.across.2.1
  · exact h.edge
  · exact k.across.1
  · exact k.across.2.1
  exact k.edge

variable {e f g : Pair G} {T U : Finset (Pair G)}

structure Fan (G : Graph) (e : Pair G) (T : Finset (Pair G)) : Prop where
  low : Low G e.1 e.2
  dis : DisjointPairs G T
  opp : ∀ f ∈ T, Opposite G e f

def zone (G : Graph) (e : Pair G) (T : Finset (Pair G)) :=
  Ends (G := G) e ∪ T.biUnion (Ends (G := G))

theorem apart_ends (h : Apart (G := G) e f) :
    Disjoint (Ends (G := G) e) (Ends (G := G) f) := by
  simp [Ends,disjoint_left,h.1,h.2.1,h.2.2.1,h.2.2.2]

theorem Fan.sub (h : Fan G e T) (s : U ⊆ T) : Fan G e U :=
  ⟨h.low,fun _ m _ n => h.dis _ (s m) _ (s n),fun _ m => h.opp _ (s m)⟩

theorem Fan.size (h : Fan G e T) : (zone G e T).card = 2 + 2 * T.card := by
  have dis : Disjoint (Ends (G := G) e) (T.biUnion (Ends (G := G))) := by
    apply disjoint_left.mpr
    intro v m n
    obtain ⟨f,mf,vf⟩ := mem_biUnion.mp n
    exact disjoint_left.mp (apart_ends (h.opp f mf).1) m vf
  have pairs : Set.PairwiseDisjoint (↑T : Set (Pair G)) (Ends (G := G)) :=
    fun _ m _ n ne => apart_ends (h.dis _ m _ n ne)
  have two (f) (m : f ∈ T) : (Ends (G := G) f).card = 2 := by
    simp [Ends,(h.opp f m).2.2.1.ne]
  rw [zone,card_union_of_disjoint dis,card_biUnion pairs,sum_congr rfl two]
  simp [Ends,h.low.1.ne,Nat.mul_comm]

theorem Fan.layout (h : Fan G e T) (many : 2 ≤ T.card)
    (s : zone G e T ⊆ D) (eight : D.card = 8) : Nonempty (Layout G D) := by
  obtain ⟨f,m,g,n,ne⟩ := one_lt_card.mp many
  have sub : ({f,g} : Finset _) ⊆ T := by
    intro v a
    rcases mem_insert.mp a with rfl | t
    · exact m
    exact (mem_singleton.mp t).symm ▸ n
  have sub' : zone G e {f,g} ⊆ D := by
    apply Subset.trans _ s
    intro x a
    rcases mem_union.mp a with t | t
    · exact mem_union_left _ t
    obtain ⟨p,hp,vp⟩ := mem_biUnion.mp t
    exact mem_union_right _ (mem_biUnion.mpr ⟨p,sub hp,vp⟩)
  have six := (h.sub sub).size
  obtain ⟨a,b,first,ef⟩ := orient (h.opp _ m)
  obtain ⟨c,d,second,eg⟩ := orient (h.opp _ n)
  have eq : zone G e {f,g} = {e.1,e.2,a,b,c,d} := by
    rw [zone,biUnion_insert,singleton_biUnion,ef,eg]
    ext v
    simp only [Ends,mem_union,mem_insert,mem_singleton]
    apply iff_of_eq
    ac_rfl
  rw [eq] at sub' six
  apply Opponents.layout h.low first second sub' _ eight
  simp [ne] at six
  exact six

theorem Fan.cover (h : Fan G e T) :
    zone G e T ⊆ G.neighbours e.1 ∪ G.neighbours e.2 := by
  intro v hv
  rw [mem_union,mem_neighbours,mem_neighbours]
  rcases mem_union.mp hv with m | m
  · rcases mem_insert.mp m with rfl | a
    · exact Or.inr h.low.1.symm
    rw [mem_singleton.mp a]
    exact Or.inl h.low.1
  obtain ⟨f,n,vf⟩ := mem_biUnion.mp m
  obtain ⟨a,b,p,ef⟩ := orient (h.opp f n)
  rw [ef,mem_insert,mem_singleton] at vf
  rcases vf with rfl | rfl
  · exact Or.inl p.across.1
  exact Or.inr p.across.2.1

theorem Fan.two (h : Fan G e T) (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (free : ¬IsMinor K7 G.graph)
    (crit : CriticalAt 7 G) (facts : CountFacts G)
    (sa : Shore G (zone G e T) A) (ne : A.Nonempty) : 2 ≤ A.card := by
  by_contra! small
  have pos := card_pos.mpr ne
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show A.card = 1 by omega)
  have sub : G.neighbours x ⊆ zone G e T := by
    intro v m
    have a := (mem_neighbours _ _ _).mp m
    exact sa.boundary ((mem_vertexBoundary _ _ _).mpr
      ⟨fun h => a.ne (mem_singleton.mp h).symm,x,mem_singleton_self _,a⟩)
  have eq := eq_of_subset_of_card_le sub (by rw [card_neighbours,sa.eight]; exact facts.initial.eight x)
  have upper := link_union mc me rst dv G free crit x (zone G e T) eq.ge e.1 e.2
    (mem_union_left _ (mem_insert_self _ _))
    (mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))) h.low.1
  rw [inter_eq_left.mpr h.cover,sa.eight] at upper
  omega

theorem Fan.connected (h : Fan G e T) (three : T.card = 3) (mc : MaderConnectivity)
    (me : MaderEdgeBound) (rst : RSTDegrees) (dv : RootedTargets) (free : ¬IsMinor K7 G.graph)
    (crit : CriticalAt 7 G) (facts : CountFacts G)
    (sa : Disjoint A (zone G e T)) (ne : A.Nonempty) (bd : G.boundary A ⊆ zone G e T) :
    A = (zone G e T)ᶜ := by
  have eight : (zone G e T).card = 8 := by rw [h.size,three]
  have s : Shore G (zone G e T) A := ⟨eight,sa,bd⟩
  obtain ⟨t,_,_⟩ := complement_shore s
  obtain ⟨L⟩ := h.layout (by omega) (Subset.refl _) eight
  apply Subset.antisymm
  · exact fun _ m => mem_compl.mpr (disjoint_left.mp sa m)
  intro x m
  by_contra out
  have other : (A ∪ zone G e T)ᶜ.Nonempty :=
    ⟨x,mem_compl.mpr fun v => (mem_union.mp v).elim out (mem_compl.mp m)⟩
  exact section_five mc me rst dv free crit facts L s
    (h.two mc me rst dv free crit facts s ne) (h.two mc me rst dv free crit facts t other)

#print axioms Fan.connected
end SevenColour.Opponents
