import SevenColour.OpponentBoundary

namespace SevenColour.Opponents
open C21 C21.Graph EndCount Matching Finset
variable {G : Graph} {e f : Pair G} {T : Finset (Pair G)}

def tips (G : Graph) (T : Finset (Pair G)) := T.biUnion (Ends (G := G))
def heads (G : Graph) (T : Finset (Pair G)) := T.image Prod.fst
def tails (G : Graph) (T : Finset (Pair G)) := T.image Prod.snd

theorem tip (m : f ∈ T) : Ends (G := G) f ⊆ tips G T :=
  fun _ b => mem_biUnion.mpr ⟨f,m,b⟩

theorem tips_eq : tips G T = heads G T ∪ tails G T := by
  ext v
  simp only [tips,heads,tails,Ends,mem_biUnion,mem_union,mem_image,mem_insert,mem_singleton]
  constructor
  · rintro ⟨g,m,a | b⟩
    · exact Or.inl ⟨g,m,a.symm⟩
    exact Or.inr ⟨g,m,b.symm⟩
  rintro (⟨g,m,rfl⟩ | ⟨g,m,rfl⟩)
  · exact ⟨g,m,Or.inl rfl⟩
  exact ⟨g,m,Or.inr rfl⟩

theorem Fan.head_inj (h : Fan G e T) : Set.InjOn Prod.fst (↑T : Set (Pair G)) :=
  fun f m g n a => Classical.byContradiction fun ne => (h.dis f m g n ne).1 a

theorem Fan.split (h : Fan G e T) :
    Disjoint (heads G T) (tails G T) ∧ (heads G T).card = T.card ∧ (tails G T).card = T.card := by
  refine ⟨disjoint_left.mpr ?_,card_image_of_injOn h.head_inj,card_image_of_injOn ?_⟩
  · intro x a b
    obtain ⟨f,m,rfl⟩ := mem_image.mp a
    obtain ⟨g,n,t⟩ := mem_image.mp b
    by_cases eq : f = g
    · subst g
      exact (h.opp f m).2.2.1.ne t.symm
    exact (h.dis f m g n eq).2.1 t.symm
  exact fun f m g n a => Classical.byContradiction fun ne => (h.dis f m g n ne).2.2.2 a

/-- Each contracted edge keeps its first vertex name. The second names
are isolated. The vertices x,y stay available for lifting the final model. -/
structure Folded (G : Graph) (T : Finset (Pair G)) (J : SimpleGraph (Fin G.n)) : Prop where
  free : ¬IsMinor K7 J
  support : Supported ⟨G.n,J⟩ (tails G T)ᶜ
  same : ∀ {v w}, v ∉ tips G T → w ∉ tips G T → (J.Adj v w ↔ G.graph.Adj v w)
  send : ∀ f ∈ T, ∀ v, v ∉ tips G T → ∀ w ∈ Ends (G := G) f, G.graph.Adj v w → J.Adj v f.1
  degree : ∀ v, v ∉ tips G T → (Graph.mk G.n J).deg v ≤ G.deg v
  loss : 2 * G.edges ≤ 2 * (Graph.mk G.n J).edges + 9 * T.card + T.card * T.card

theorem merge_degree {x y v : Fin G.n} (ne : x ≠ v) :
    (mergedGraph G x y).deg v ≤ G.deg v := by
  let p := fun z => if z = y then x else z
  have inc : (mergedGraph G x y).neighbours v ⊆ (G.neighbours v).image p := by
    intro u m
    obtain ⟨_,uy,_,a | ⟨t,_⟩ | ⟨t,b⟩⟩ := (mem_neighbours _ _ _).mp m
    · exact mem_image.mpr ⟨u,(mem_neighbours _ _ _).mpr a,if_neg uy⟩
    · exact (ne t.symm).elim
    exact mem_image.mpr ⟨y,(mem_neighbours _ _ _).mpr b.symm,by simp [p,t]⟩
  have bound := (card_le_card inc).trans card_image_le
  rwa [card_neighbours,card_neighbours] at bound

variable {J : SimpleGraph (Fin G.n)}

theorem Folded.codegree (p : Folded G T J) {x y : Fin G.n}
    (a : x ∉ tips G T) (b : y ∉ tips G T) :
    (common ⟨G.n,J⟩ x y).card ≤ (common G x y).card + T.card := by
  have sub : common ⟨G.n,J⟩ x y ⊆ common G x y ∪ heads G T := by
    intro z m
    obtain ⟨u,v⟩ := mem_inter.mp m
    have xz := (mem_neighbours _ _ _).mp u
    have yz := (mem_neighbours _ _ _).mp v
    by_cases zh : z ∈ heads G T
    · exact mem_union_right _ zh
    have out : z ∉ tips G T := by
      rw [tips_eq]
      exact fun h => (mem_union.mp h).elim zh (mem_compl.mp (p.support xz.symm))
    exact mem_union_left _ (mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr ((p.same a out).mp xz),
      (mem_neighbours _ _ _).mpr ((p.same b out).mp yz)⟩)
  exact ((card_le_card sub).trans (card_union_le _ _)).trans (Nat.add_le_add_left card_image_le _)

theorem Fan.fold (h : Fan G e T) (free : ¬IsMinor K7 G.graph) (facts : SevenCutFacts G) :
    ∃ J, Folded G T J := by
  induction T using Finset.induction_on with
  | empty =>
    refine ⟨G.graph,free,?_,fun _ _ => Iff.rfl,?_,fun _ _ => le_rfl,?_⟩
    · intro x y _
      simp [tails]
    · simp
    simp
  | @insert f T out ih =>
    have sub : T ⊆ insert f T := subset_insert _ _
    obtain ⟨J,p⟩ := ih (h.sub sub)
    let H := Graph.mk G.n J
    have m := mem_insert_self f T
    have sep := h.away sub m out
    have old (x) (a : x ∈ Ends (G := G) f) : x ∉ tips G T :=
      fun t => disjoint_left.mp sep a (mem_union_right _ t)
    have a := old _ (mem_insert_self _ _)
    have b := old _ (mem_insert_of_mem (mem_singleton_self _))
    have orig := (h.opp _ m).2.2.1
    have edge : H.graph.Adj f.1 f.2 := (p.same a b).mpr orig
    obtain ⟨lift⟩ := Triple.fold_pair edge
    have clean (x) (n : x ∉ tips G (insert f T)) : f.1 ≠ x ∧ f.2 ≠ x ∧ x ∉ tips G T := by
      rw [tips,biUnion_insert] at n
      have l := not_or.mp (mt mem_union.mpr n)
      exact ⟨fun eq => l.1 (mem_insert.mpr (Or.inl eq.symm)),
        fun eq => l.1 (mem_insert_of_mem (mem_singleton.mpr eq.symm)),l.2⟩
    refine ⟨(mergedGraph H f.1 f.2).graph,fun k => p.free (lift.lift k),?_,?_,?_,?_,?_⟩
    · have eq : (tails G (insert f T))ᶜ = (tails G T)ᶜ.erase f.2 := by
        ext v
        simp [tails,and_comm]
      rw [eq]
      exact support_merge (G := H) (e := f) p.support edge
    · intro v w x y
      obtain ⟨vx,vy,vn⟩ := clean v x
      obtain ⟨wx,wy,wn⟩ := clean w y
      exact (remote (G := H) vx vy wx wy).trans (p.same vn wn)
    · intro g mg v nv w mw vw
      obtain ⟨vx,vy,vn⟩ := clean v nv
      rcases mem_insert.mp mg with rfl | i
      · refine ⟨vy.symm,edge.ne,vx.symm,?_⟩
        rcases mem_insert.mp mw with rfl | m'
        · exact Or.inl ((p.same vn a).mpr vw)
        rw [mem_singleton.mp m'] at vw
        exact Or.inr (Or.inr ⟨rfl,((p.same vn b).mpr vw).symm⟩)
      have apart := h.dis f m g (sub i) (fun t => out (t.symm ▸ i))
      exact (remote (G := H) vx vy apart.1 apart.2.2.1).mpr (p.send g i v vn w mw vw)
    · intro v nv
      obtain ⟨vx,_,vn⟩ := clean v nv
      exact (merge_degree (G := H) (y := f.2) vx).trans (p.degree v vn)
    change 2 * G.edges ≤ 2 * (mergedGraph H f.1 f.2).edges + _ + _
    have lo := p.loss
    have high := p.codegree a b
    have cap : (common G f.1 f.2).card ≤ 4 := facts.localBounds.codegree _ _ orig
    have eq := merge_loss edge
    change H.edges = _ at eq
    rw [card_insert_of_not_mem out,Nat.add_mul,Nat.mul_add,one_mul,Nat.mul_add,mul_one]
    unfold H at *
    omega

#print axioms Fan.fold

def removed (G : Graph) (e : Pair G) (T : Finset (Pair G)) := Ends (G := G) e ∪ tails G T
noncomputable def roots (G : Graph) (e : Pair G) (T : Finset (Pair G)) :=
  heads G T ∪ common G e.1 e.2

theorem zone_eq : zone G e T = removed G e T ∪ heads G T := by
  change Ends (G := G) e ∪ tips G T = _
  rw [tips_eq,removed,union_comm (heads G T),union_assoc]

theorem Fan.clear (h : Fan G e T) : Disjoint (Ends (G := G) e) (tips G T) := by
  apply disjoint_left.mpr
  intro v m n
  obtain ⟨f,a,b⟩ := mem_biUnion.mp n
  exact disjoint_left.mp (apart_ends (h.opp _ a).1) m b

theorem Fan.labels (h : Fan G e T) (three : T.card = 3) :
    (removed G e T).card = 5 ∧ (roots G e T).card = 5 ∧
    roots G e T ⊆ (removed G e T)ᶜ := by
  have clear := h.clear
  have com := h.common_disjoint
  rw [tips_eq,disjoint_union_right] at clear
  rw [zone_eq,disjoint_union_right] at com
  refine ⟨?_,?_,?_⟩
  · rw [removed,card_union_of_disjoint clear.2,h.split.2.2,three]
    simp [Ends,h.low.1.ne]
  · rw [roots,card_union_of_disjoint com.2.symm,h.split.2.1,h.low.2,three]
  intro v m
  apply mem_compl.mpr
  rcases mem_union.mp m with a | a
  · exact disjoint_left.mp (disjoint_union_right.mpr ⟨clear.1.symm,h.split.1⟩) a
  exact disjoint_left.mp com.1 a

theorem Fan.contacts (h : Fan G e T) (p : Folded G T J) :
    J.Adj e.1 e.2 ∧ ∀ v ∈ roots G e T, J.Adj e.1 v ∧ J.Adj e.2 v := by
  have a := disjoint_left.mp h.clear (mem_insert_self _ _)
  have b := disjoint_left.mp h.clear (mem_insert_of_mem (mem_singleton_self _))
  refine ⟨(p.same a b).mpr h.low.1,?_⟩
  intro v m
  rcases mem_union.mp m with f | c
  · obtain ⟨g,n,rfl⟩ := mem_image.mp f
    obtain ⟨u,v,k,eq⟩ := orient (h.opp g n)
    exact ⟨p.send g n _ a u (by rw [eq]; simp) k.across.1,
      p.send g n _ b v (by rw [eq]; simp) k.across.2.1⟩
  have vn : v ∉ tips G T := fun t => disjoint_left.mp h.common_disjoint c (mem_union_right _ t)
  obtain ⟨x,y⟩ := mem_inter.mp c
  exact ⟨(p.same a vn).mpr ((mem_neighbours _ _ _).mp x),
    (p.same b vn).mpr ((mem_neighbours _ _ _).mp y)⟩

#print axioms Fan.contacts
end SevenColour.Opponents
