import SevenColour.PackingArrows

namespace SevenColour.Packing
open C21 C21.Graph Finset Opponents
open scoped Classical

variable {G : Graph} {M N : Finset (Pair G)} {X S U V : Finset (Fin G.n)}
  {t : Fin G.n → Fin G.n}

def On (G : Graph) (N : Finset (Pair G)) (U : Finset (Fin G.n)) :=
  ∀ e ∈ N, Ends (G := G) e ⊆ U

theorem Fixed.join (m : Fixed G M) (n : Fixed G N) (left : On G M U) (right : On G N V)
    (sep : Disjoint U V) : Fixed G (M ∪ N) ∧ (M ∪ N).card = M.card + N.card := by
  have away (e) (a : e ∈ M) (f) (b : f ∈ N) : Apart (G := G) e f := by
    have d := sep.mono (left e a) (right f b)
    have i := disjoint_left.mp d (mem_insert_self _ _)
    have j := disjoint_left.mp d (mem_insert_of_mem (mem_singleton_self _))
    simp only [Ends,mem_insert,mem_singleton,not_or] at i j
    exact ⟨i.1,i.2,j.1,j.2⟩
  refine ⟨⟨?_,fun f a => (mem_union.mp a).elim (m.low f) (n.low f)⟩,
    card_union_of_disjoint (disjoint_left.mpr fun f a b => (away f a f b).1 rfl)⟩
  intro e a f b ne
  rcases mem_union.mp a with x | x <;> rcases mem_union.mp b with y | y
  · exact m.dis _ x _ y ne
  · exact away _ x _ y
  · exact Matching.apart_symm (away _ y _ x)
  exact n.dis _ x _ y ne

structure Permutes (G : Graph) (S : Finset (Fin G.n)) (t : Fin G.n → Fin G.n) : Prop where
  edge : ∀ v ∈ S, Low G v (t v)
  image : S.image t = S

theorem Permutes.inj (p : Permutes G S t) : Set.InjOn t (↑S : Set (Fin G.n)) :=
  card_image_iff.mp (congrArg card p.image)

theorem Permutes.next (p : Permutes G S t) {x} (m : x ∈ S) : t x ∈ S :=
  p.image ▸ mem_image_of_mem _ m

structure Cover (G : Graph) (X : Finset (Fin G.n)) (M : Finset (Pair G))
    (S : Finset (Fin G.n)) (t : Fin G.n → Fin G.n) : Prop where
  fixed : Fixed G M
  away : On G M Sᶜ
  sub : S ⊆ X
  perm : Permutes G S t
  count : X.card ≤ 2 * M.card + S.card + excess G / 3

structure Optimal (G : Graph) (X : Finset (Fin G.n)) (M : Finset (Pair G))
    (S : Finset (Fin G.n)) (t : Fin G.n → Fin G.n) : Prop extends Cover G X M S t where
  best : ∀ N U f, Cover G X N U f → N.card ≤ M.card

theorem optimize (a : Assignment G X) : ∃ M S t, Optimal G X M S t := by
  obtain ⟨M,S,t,p,eq,_⟩ := permutation a
  have c : Cover G X M S t := by
    refine ⟨p.fixed,?_,p.arrows.sub,⟨p.arrows.edge,eq⟩,p.bound⟩
    exact fun f m v n => mem_compl.mpr fun h => (p.clear _ h f m).1 n
  let P := univ.filter fun N => ∃ U f, Cover G X N U f
  have init : M ∈ P := mem_filter.mpr ⟨mem_univ _,S,t,c⟩
  obtain ⟨N,m,maxi⟩ := P.exists_max_image card ⟨M,init⟩
  obtain ⟨U,f,q⟩ := (mem_filter.mp m).2
  exact ⟨N,U,f,q,fun B W g h => maxi B (mem_filter.mpr ⟨mem_univ _,W,g,h⟩)⟩

def Matched (G : Graph) (U : Finset (Fin G.n)) : Prop :=
  ∃ N, Fixed G N ∧ On G N U ∧ 2 * N.card = U.card

theorem Matched.empty (G : Graph) : Matched G ∅ :=
  ⟨∅,⟨by simp [DisjointPairs],by simp⟩,by simp [On],by simp⟩

theorem Matched.pair {x y} (low : Low G x y) : Matched G {x,y} := by
  refine ⟨{(x,y)},⟨?_,?_⟩,?_,by simp [low.1.ne]⟩
  · simp [DisjointPairs]
  · simpa using low
  simp [On,Ends]

theorem Matched.union (a : Matched G U) (b : Matched G V) (d : Disjoint U V) :
    Matched G (U ∪ V) := by
  obtain ⟨M,m,mu,left⟩ := a
  obtain ⟨N,n,nv,right⟩ := b
  obtain ⟨fixed,size⟩ := m.join n mu nv d
  refine ⟨M ∪ N,fixed,?_,by rw [size,card_union_of_disjoint d]; omega⟩
  intro f h
  exact (mem_union.mp h).elim (fun a => (mu _ a).trans subset_union_left)
    (fun b => (nv _ b).trans subset_union_right)

theorem Optimal.forbid (p : Optimal G X M S t) (sub : U ⊆ S) (ne : U.Nonempty)
    (a : Matched G U) {f} (rem : Permutes G (S \ U) f) : False := by
  obtain ⟨N,n,nu,size⟩ := a
  obtain ⟨fixed,card⟩ := p.fixed.join n p.away nu (disjoint_compl_left.mono_right sub)
  have c : Cover G X (M ∪ N) (S \ U) f := by
    refine ⟨fixed,?_,sdiff_subset.trans p.sub,rem,?_⟩
    · intro e m v b
      apply mem_compl.mpr
      intro h
      obtain ⟨i,j⟩ := mem_sdiff.mp h
      rcases mem_union.mp m with x | x
      · exact mem_compl.mp (p.away e x b) i
      exact j (nu e x b)
    rw [card,card_sdiff sub]
    have := p.count
    omega
  have top := p.best _ _ _ c
  have pos := card_pos.mpr ne
  omega

#print axioms optimize
#print axioms Optimal.forbid
end SevenColour.Packing
