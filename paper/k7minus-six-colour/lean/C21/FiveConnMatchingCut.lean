import C21.FiveConnSplit

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd FragmentEnd.Region SixConnectivity

variable {G : Graph}

/-- The complement of the graph on the neighbours of v has maximum degree one. -/
def MatchingAt (G : Graph) (v : Fin G.n) : Prop :=
  ∀ {a b c}, G.graph.Adj v a → G.graph.Adj v b → G.graph.Adj v c →
    a ≠ b → a ≠ c → ¬G.graph.Adj a b → ¬G.graph.Adj a c → b = c

/-- A five-cut through v has a single neighbour of v on each open shore
and a single vertex of the separator outside the closed neighbourhood. -/
structure MatchingPartition (G : Graph) (v : Fin G.n) (P : FiveCut G) where
  contact : Bool → Fin G.n
  inside : ∀ i, contact i ∈ P.openSide i
  adjacent : ∀ i, G.graph.Adj v (contact i)
  unique : ∀ i w, w ∈ P.openSide i → G.graph.Adj v w → w = contact i
  exterior : Fin G.n
  extRoot : exterior ∈ rootSet P.roots
  extNe : exterior ≠ v
  extMiss : ¬G.graph.Adj v exterior
  onlyExt : ∀ w ∈ rootSet P.roots, w ≠ v → ¬G.graph.Adj v w → w = exterior

open private boundary_of_shore from C21.SixConnectivity

theorem fewOfMissing {v x y : Fin G.n} (dv : G.deg v = 5) (vx : G.graph.Adj v x)
    (vy : G.graph.Adj v y) (xy : x ≠ y) (miss : ¬G.graph.Adj x y) : G.trianglesOn v x ≤ 3 := by
  classical
  let N := G.neighbours v
  let K := Finset.univ.filter (fun w => G.graph.Adj v w ∧ G.graph.Adj x w)
  have sub : K ⊆ N \ {x,y} := by
    intro w hw
    obtain ⟨vw,xw⟩ := (Finset.mem_filter.mp hw).2
    refine Finset.mem_sdiff.mpr ⟨(mem_neighbours _ _ _).mpr vw,?_⟩
    simp only [Finset.mem_insert,Finset.mem_singleton,not_or]
    exact ⟨xw.ne.symm,fun e => miss (e ▸ xw)⟩
  have inc : ({x,y} : Finset _) ⊆ N := by
    simp [N,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_neighbours,vx,vy]
  have count := Finset.card_sdiff_add_card_eq_card inc
  have two : ({x,y} : Finset _).card = 2 := by simp [xy]
  have size : N.card = 5 := (card_neighbours _ _).trans dv
  exact (Finset.card_le_card sub).trans (by omega)

theorem cutThrough (h : Minimal G) {v x : Fin G.n} (edge : G.graph.Adj v x)
    (few : G.trianglesOn v x ≤ 3) :
    ∃ P : FiveCut G, (∀ i, (P.openSide i).Nonempty) ∧ v ∈ rootSet P.roots ∧ x ∈ rootSet P.roots := by
  obtain ⟨A,frag,hv,hx⟩ := edgeCut h v x edge few
  obtain ⟨P,_,bd,proper⟩ := realize A frag
  rw [← bd,P.labels] at hv hx
  exact ⟨P,proper,hv,hx⟩

theorem matchingPartition (five : KConnected 5 G) {v : Fin G.n} (degree : G.deg v = 5)
    (mat : MatchingAt G v) (P : FiveCut G) (proper : ∀ i, (P.openSide i).Nonempty)
    (vr : v ∈ rootSet P.roots) : Nonempty (MatchingPartition G v P) := by
  classical
  have boundary (i : Bool) : G.boundary (P.openSide i) = rootSet P.roots :=
    (boundary_of_shore five P proper i).trans P.labels
  have meets (i : Bool) : ∃ w ∈ P.openSide i, G.graph.Adj v w := by
    obtain ⟨_,w,hw,wv⟩ := (mem_vertexBoundary _ _ _).mp ((boundary i) ▸ vr)
    exact ⟨w,hw,wv.symm⟩
  choose a ha va using meets
  have unique (i : Bool) (w : Fin G.n) (hw : w ∈ P.openSide i) (vw : G.graph.Adj v w) :
      w = a i := by
    have s := opposite_separated P i
    have other := ha (!i)
    exact mat (va (!i)) vw (va i)
      (fun eq => Finset.disjoint_left.mp s.1 hw (eq ▸ other))
      (fun eq => Finset.disjoint_left.mp s.1 (ha i) (eq ▸ other))
      (fun h => s.2 _ hw _ other h.symm) (fun h => s.2 _ (ha i) _ other h.symm)
  let S := rootSet P.roots
  let N := G.neighbours v
  have ncap : (N \ S) = {a false,a true} := by
    ext w
    constructor
    · intro hw
      have ⟨hn,ns⟩ := Finset.mem_sdiff.mp hw
      have vw := (mem_neighbours _ _ _).mp hn
      cases tag : P.region w with
      | separator => exact (ns (show w ∈ rootSet P.roots by rw [← P.labels]; exact (mem_part _ _ _).mpr tag)).elim
      | shore i =>
        have hw' : w ∈ P.openSide i := (mem_part _ _ _).mpr tag
        cases i
        · simp [unique false w hw' vw]
        · simp [unique true w hw' vw]
    · intro hw
      have inSide (i : Bool) : a i ∈ N \ S := Finset.mem_sdiff.mpr
        ⟨(mem_neighbours _ _ _).mpr (va i),fun hr => Finset.disjoint_left.mp (cutSide P i).disjoint (ha i) hr⟩
      rcases Finset.mem_insert.mp hw with rfl|eq
      · exact inSide false
      · exact (Finset.mem_singleton.mp eq) ▸ inSide true
  have distinct : a false ≠ a true := fun eq =>
    Finset.disjoint_left.mp (opposite_separated P false).1 (ha false) (eq ▸ ha true)
  have two : (N \ S).card = 2 := by rw [ncap]; simp [distinct]
  have cardN : N.card = 5 := (card_neighbours _ _).trans degree
  have cardS : S.card = 5 := roots_card _
  have nn := Finset.card_sdiff_add_card_inter N S
  have ss := Finset.card_sdiff_add_card_inter S N
  rw [Finset.inter_comm S N] at ss
  have vS : v ∈ S \ N := Finset.mem_sdiff.mpr ⟨vr,fun h => G.graph.loopless v ((mem_neighbours _ _ _).mp h)⟩
  have size := Finset.card_erase_add_one vS
  obtain ⟨z,hz⟩ := Finset.card_eq_one.mp (show ((S \ N).erase v).card = 1 by omega)
  have mem : z ∈ (S \ N).erase v := hz ▸ Finset.mem_singleton_self _
  obtain ⟨zv,sz⟩ := Finset.mem_erase.mp mem
  obtain ⟨zs,zn⟩ := Finset.mem_sdiff.mp sz
  refine ⟨⟨a,ha,va,unique,z,zs,zv,fun e => zn ((mem_neighbours _ _ _).mpr e),?_⟩⟩
  intro w ws wv nw
  apply Finset.mem_singleton.mp
  rw [← hz]
  exact Finset.mem_erase.mpr ⟨wv,Finset.mem_sdiff.mpr ⟨ws,fun h => nw ((mem_neighbours _ _ _).mp h)⟩⟩

end C21.Graph.FiveConn
