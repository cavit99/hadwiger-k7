import C21.FiveConnMatchingCut

/-! Two cuts through a vertex with a matching of absent neighbour pairs. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd FragmentEnd.Region BilightGlobal

variable {G : Graph}

private theorem rootRegion (P : FiveCut G) (x : Fin G.n) :
    x ∈ rootSet P.roots ↔ P.region x = separator := by rw [← P.labels,mem_part]

/-- Removing the only neighbour of v from a nonsingleton shore leaves
a component adjacent to all four other vertices of the cut. -/
private theorem removeContact (five : KConnected 5 G) {v : Fin G.n}
    (P : FiveCut G) (frame : MatchingPartition G v P) (vr : v ∈ rootSet P.roots)
    (proper : ∀ b, (P.openSide b).Nonempty) (i : Bool) (large : 2 ≤ (P.openSide i).card) :
    ∃ D ⊆ (P.openSide i).erase (frame.contact i),
      (∀ x ∈ D, ∀ y ∈ D, Within G.graph (· ∈ D) x y) ∧
      ∀ x ∈ rootSet P.roots, x ≠ v → x ∈ G.boundary D := by
  classical
  let S := rootSet P.roots
  let U := (P.openSide i).erase (frame.contact i)
  have sub : U ⊆ P.openSide i := Finset.erase_subset _ _
  have un : U.Nonempty := Finset.card_pos.mp (by
    change 0 < ((P.openSide i).erase (frame.contact i)).card
    rw [Finset.card_erase_of_mem (frame.inside i)]; omega)
  have sep := opposite_separated P i
  have apart : G.Separated U (P.openSide (!i)) := ⟨sep.1.mono_left sub,fun _ hu => sep.2 _ (sub hu)⟩
  let W := insert (frame.contact i) (S.erase v)
  have fiveW : W.card ≤ 5 := by
    have ins := Finset.card_insert_le (frame.contact i) (S.erase v)
    have er := Finset.card_erase_add_one (show v ∈ S from vr)
    have card : S.card = 5 := roots_card _
    change (insert (frame.contact i) (S.erase v)).card ≤ 5
    omega
  have border : G.boundary U ⊆ W := by
    intro x hx
    obtain ⟨out,a,au,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    by_cases eq : x = frame.contact i
    · exact Finset.mem_insert.mpr (.inl eq)
    have notPart : x ∉ P.openSide i := fun h => out (Finset.mem_erase.mpr ⟨eq,h⟩)
    have root := (cutSide P i).boundary ((mem_vertexBoundary _ _ _).mpr ⟨notPart,a,sub au,e⟩)
    have notv : x ≠ v := by
      rintro rfl
      exact (Finset.mem_erase.mp au).1 (frame.unique i a (sub au) e.symm)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨notv,root⟩)
  obtain ⟨D,ds,_,db,dc⟩ := fullComponent five apart un (proper _) border fiveW
  exact ⟨D,ds,dc,fun x hx xv => db ▸ Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨xv,hx⟩)⟩

private theorem cannotBridge (Q : FiveCut G) {D : Finset (Fin G.n)}
    (outside : Disjoint D (rootSet Q.roots))
    (connected : ∀ x ∈ D, ∀ y ∈ D, Within G.graph (· ∈ D) x y)
    {u w : Fin G.n} (ul : u ∈ Q.openSide false) (wr : w ∈ Q.openSide true)
    (ub : u ∈ G.boundary D) (wb : w ∈ G.boundary D) : False := by
  obtain ⟨_,a,ha,au⟩ := (mem_vertexBoundary _ _ _).mp ub
  obtain ⟨_,b,hb,bw⟩ := (mem_vertexBoundary _ _ _).mp wb
  have nons {x} (hx : x ∈ D) : Q.region x ≠ separator :=
    fun eq => Finset.disjoint_left.mp outside hx ((rootRegion _ _).mpr eq)
  have al : Q.region a = shore false := by
    cases eq : Q.region a with
    | separator => exact (nons ha eq).elim
    | shore i => rw [Q.noCross eq ((mem_part _ _ _).mp ul) au]
  have stay {c} (path : Within G.graph (· ∈ D) a c) : Q.region c = shore false := by
    induction path with
    | refl => exact al
    | @step y z _ e hz ih =>
      cases eq : Q.region z with
      | separator => exact (nons hz eq).elim
      | shore i => rw [← Q.noCross ih eq e]
  have bad := Q.noCross (stay (connected _ ha _ hb)) ((mem_part _ _ _).mp wr) bw
  contradiction

/-- The second cut separates a different missing pair. Two nonsingleton
shores of the first cut would supply disjoint connected sets routing this
pair; at most one of them can meet the second cut. -/
private theorem singletonFromCuts (five : KConnected 5 G) {v : Fin G.n}
    (mat : MatchingAt G v) (P Q : FiveCut G) (p : MatchingPartition G v P)
    (q : MatchingPartition G v Q) (vr : v ∈ rootSet P.roots) (pr : ∀ i, (P.openSide i).Nonempty)
    (next : p.contact false ∈ rootSet Q.roots) : ∃ i, (P.openSide i).card = 1 := by
  classical
  by_contra no
  have large (i) : 2 ≤ (P.openSide i).card := by
    have pos := Finset.card_pos.mpr (pr i)
    have neq : (P.openSide i).card ≠ 1 := fun h => no ⟨i,h⟩
    omega
  obtain ⟨D,ds,dc,db⟩ := removeContact five P p vr pr false (large false)
  obtain ⟨E,es,ec,eb⟩ := removeContact five P p vr pr true (large true)
  have ap := opposite_separated P false
  have aq (i : Bool) := opposite_separated Q i
  have missP : ¬G.graph.Adj (p.contact false) (p.contact true) :=
    ap.2 _ (p.inside false) _ (p.inside true)
  have pp : p.contact true ≠ p.contact false := fun eq =>
    Finset.disjoint_left.mp ap.1 (eq ▸ p.inside false) (p.inside true)
  have root (i : Bool) : q.contact i ∈ rootSet P.roots := by
    have qnot (j : Bool) : q.contact j ≠ p.contact false := fun eq =>
      Finset.disjoint_left.mp (cutSide Q j).disjoint (q.inside j) (eq ▸ next)
    have other : q.contact i ≠ p.contact true := by
      intro eq
      have diff : q.contact i ≠ q.contact (!i) := fun same =>
        Finset.disjoint_left.mp (aq i).1 (q.inside i) (same ▸ q.inside (!i))
      have miss := (aq i).2 _ (q.inside i) _ (q.inside (!i))
      have forced := mat (q.adjacent i) (q.adjacent (!i)) (p.adjacent false) diff
        (qnot i) miss (eq ▸ (fun e => missP e.symm))
      exact qnot (!i) forced
    apply (rootRegion _ _).mpr
    cases reg : P.region (q.contact i) with
    | separator => rfl
    | shore b =>
      have same := p.unique b _ ((mem_part _ _ _).mpr reg) (q.adjacent i)
      cases b
      · exact (qnot i same).elim
      · exact (other same).elim
  have avoid (i : Bool) {W : Finset (Fin G.n)} (sub : W ⊆ (P.openSide i).erase (p.contact i))
      (out : q.exterior ∉ W) : Disjoint W (rootSet Q.roots) := by
    refine Finset.disjoint_left.mpr ?_
    intro w hw wr
    obtain ⟨ne,side⟩ := Finset.mem_erase.mp (sub hw)
    have wv : w ≠ v := fun eq => Finset.disjoint_left.mp (cutSide P i).disjoint side (eq ▸ vr)
    have nw : ¬G.graph.Adj v w := fun e => ne (p.unique _ _ side e)
    exact out ((q.onlyExt w wr wv nw) ▸ hw)
  have notBoth := ap.1.mono (ds.trans (Finset.erase_subset _ _)) (es.trans (Finset.erase_subset _ _))
  have step (i : Bool) {W : Finset (Fin G.n)} (sub : W ⊆ (P.openSide i).erase (p.contact i))
      (conn : ∀ a ∈ W, ∀ b ∈ W, Within G.graph (· ∈ W) a b)
      (bd : ∀ x ∈ rootSet P.roots, x ≠ v → x ∈ G.boundary W)
      (out : q.exterior ∉ W) : False :=
    cannotBridge Q (avoid i sub out) conn (q.inside false) (q.inside true)
      (bd _ (root false) (q.adjacent false).ne.symm) (bd _ (root true) (q.adjacent true).ne.symm)
  by_cases hit : q.exterior ∈ D
  · exact step true es ec eb (Finset.disjoint_left.mp notBoth hit)
  · exact step false ds dc db hit

end C21.Graph.FiveConn

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd

variable {G : Graph}

/-- Every five-cut through a degree-five vertex whose absent neighbour
pairs form a matching has a singleton open shore. -/
theorem matchingSingleton (h : Minimal G) {v : Fin G.n} (degree : G.deg v = 5)
    (mat : MatchingAt G v) (P : FiveCut G) (proper : ∀ i, (P.openSide i).Nonempty)
    (vr : v ∈ rootSet P.roots) : ∃ i, (P.openSide i).card = 1 := by
  obtain ⟨p⟩ := matchingPartition h.five degree mat P proper vr
  have sep := opposite_separated P false
  have ne : p.contact false ≠ p.contact true := fun eq =>
    Finset.disjoint_left.mp sep.1 (p.inside false) (eq ▸ p.inside true)
  have few := fewOfMissing degree (p.adjacent false) (p.adjacent true) ne
    (sep.2 _ (p.inside false) _ (p.inside true))
  obtain ⟨Q,pr,vq,aq⟩ := cutThrough h (p.adjacent false) few
  obtain ⟨q⟩ := matchingPartition h.five degree mat Q pr vq
  exact singletonFromCuts h.five mat P Q p q vr proper aq

end C21.Graph.FiveConn
