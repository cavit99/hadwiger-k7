import C21.FiveConnCutMatching
import C21.FiveConnDegFiveUnique
import C21.FiveConnDegFiveNeighbours
import C21.FiveConnBalanced

/-! A degree-five neighbourhood at equality has missing edges with neither
a common end nor maximum degree one. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd SixConnectivity

variable {G : Graph}

private theorem neighbourhoodMissing (h : Minimal G) {v : Fin G.n} (degree : G.deg v = 5) :
    ∃ a b, G.graph.Adj v a ∧ G.graph.Adj v b ∧ a ≠ b ∧ ¬G.graph.Adj a b := by
  classical
  have bd : G.boundary {v} = G.neighbours v := by
    ext x
    rw [mem_vertexBoundary,mem_neighbours]
    simp [and_iff_right_of_imp (fun h : G.graph.Adj v x => h.ne.symm)]
  have size : (G.neighbours v).card = 5 := (card_neighbours _ _).trans degree
  let B := (insert v (G.neighbours v))ᶜ
  have nonv : v ∉ G.neighbours v := fun m => G.graph.loopless _ ((mem_neighbours _ _ _).mp m)
  have nz : B.Nonempty := by
    apply Finset.card_pos.mp
    change 0 < (insert v (G.neighbours v))ᶜ.card
    rw [Finset.card_compl,Fintype.card_fin,Finset.card_insert_of_not_mem nonv,size]
    have := order h; omega
  have frag : ProperFiveFragment G {v} := by
    refine ⟨Finset.singleton_nonempty _,by rwa [bd],B,nz,?_,?_⟩
    · apply Finset.disjoint_left.mpr
      intro w hw hb
      exact Finset.mem_compl.mp hb (Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp hw)))
    · intro w hw z hz e
      have vz : G.graph.Adj v z := (Finset.mem_singleton.mp hw) ▸ e
      exact Finset.mem_compl.mp hz (Finset.mem_insert_of_mem ((mem_neighbours _ _ _).mpr vz))
  obtain ⟨P,_,boundary,proper⟩ := realize _ frag
  have pos := cutMissingPositive h.five h.free P proper
  have roots : rootSet P.roots = G.neighbours v := P.labels.symm.trans (boundary.trans bd)
  have adjroot (i : Fin 5) : G.graph.Adj v (P.roots i) :=
    (mem_neighbours _ _ _).mp (roots ▸ (mem_roots _ _).mpr ⟨i,rfl⟩)
  let F := (rootGraph G P.roots)ᶜ
  have ep : 0 < F.edgeFinset.card := by
    unfold missing edgeCount at pos
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at pos
    exact pos
  obtain ⟨e,he⟩ := Finset.card_pos.mp ep
  induction e using Sym2.inductionOn with
  | _ i j =>
    have pair : F.Adj i j := SimpleGraph.mem_edgeFinset.mp he
    exact ⟨_,_,adjroot i,adjroot j,P.roots.injective.ne pair.1,pair.2⟩

/-- For every prospective centre x, some missing pair in the neighbourhood
avoids x. A cut through vx puts one neighbour distinct from x on each side. -/
theorem missingAwayFrom (h : Minimal G) {v : Fin G.n} (degree : G.deg v = 5)
    (x : Fin G.n) (vx : G.graph.Adj v x) :
    ∃ a b, G.graph.Adj v a ∧ G.graph.Adj v b ∧ a ≠ x ∧ b ≠ x ∧ a ≠ b ∧ ¬G.graph.Adj a b := by
  classical
  by_cases atX : ∃ y, G.graph.Adj v y ∧ x ≠ y ∧ ¬G.graph.Adj x y
  · obtain ⟨y,vy,xy,no⟩ := atX
    obtain ⟨P,proper,vs,xs⟩ := cutThrough h vx (fewOfMissing degree vx vy xy no)
    have bd (i : Bool) : G.boundary (P.openSide i) = rootSet P.roots :=
      Finset.eq_of_subset_of_card_le (cutSide P i).boundary (by
        rw [roots_card]; exact h.five.2 _ _ (proper i) (proper _) (opposite_separated P i))
    have touch (i : Bool) : ∃ a ∈ P.openSide i, G.graph.Adj v a := by
      obtain ⟨_,a,ha,ed⟩ := (mem_vertexBoundary _ _ _).mp ((bd i).symm ▸ vs)
      exact ⟨_,ha,ed.symm⟩
    obtain ⟨a,ha,va⟩ := touch false
    obtain ⟨b,hb,vb⟩ := touch true
    have sep := opposite_separated P false
    have avoids {w : Fin G.n} {k : Bool} (hw : w ∈ P.openSide k) : w ≠ x :=
      fun eq => Finset.disjoint_left.mp (cutSide P k).disjoint hw (eq.symm ▸ xs)
    exact ⟨a,b,va,vb,avoids ha,avoids hb,fun eq => Finset.disjoint_left.mp sep.1 ha (eq.symm ▸ hb),
      sep.2 a ha b hb⟩
  · obtain ⟨a,b,va,vb,ab,no⟩ := neighbourhoodMissing h degree
    exact ⟨a,b,va,vb,fun q => atX ⟨b,vb,q ▸ ab,q ▸ no⟩,
      fun q => atX ⟨a,va,q ▸ ab.symm,q ▸ (fun e => no e.symm)⟩,ab,no⟩

/-- The missing pairs around a degree-five vertex cannot form a matching. -/
theorem notMatchingAt (h : Minimal G) {v : Fin G.n} (degree : G.deg v = 5) :
    ¬MatchingAt G v := by
  classical
  intro matching
  obtain ⟨a,b,va,vb,ab,non⟩ := neighbourhoodMissing h degree
  obtain ⟨P,proper,vs,_⟩ := cutThrough h va (fewOfMissing degree va vb ab non)
  obtain ⟨L⟩ := matchingPartition h.five degree matching P proper vs
  obtain ⟨k,one⟩ := matchingSingleton h degree matching P proper vs
  let y := L.contact k
  let z := L.exterior
  let u := L.contact (!k)
  have hy : y ∈ P.openSide k := L.inside _
  have hu : u ∈ P.openSide (!k) := L.inside _
  have sep := opposite_separated P k
  have single {w : Fin G.n} (hw : w ∈ P.openSide k) : w = y :=
    Finset.card_le_one.mp one.le w hw y hy
  have bd : G.boundary (P.openSide k) = rootSet P.roots :=
    Finset.eq_of_subset_of_card_le (cutSide P k).boundary (by
      rw [roots_card]; exact h.five.2 _ _ (proper _) (proper _) sep)
  have yz : G.graph.Adj y z := by
    obtain ⟨_,w,hw,e⟩ := (mem_vertexBoundary _ _ _).mp (bd.symm ▸ L.extRoot)
    exact single hw ▸ e
  apply noUniqueExterior h degree (L.adjacent k) yz L.extNe L.extMiss
    ⟨u,L.adjacent _,fun q => Finset.disjoint_left.mp sep.1 hy (by simpa only [show u = y from q] using hu),sep.2 _ hy _ hu⟩ _ matching
  intro w yw
  by_cases wv : w = v
  · exact .inl wv
  by_cases vw : G.graph.Adj v w
  · exact .inr (.inl vw)
  have rw' : w ∈ rootSet P.roots := by
    apply (cutSide P k).boundary
    exact (mem_vertexBoundary _ _ _).mpr ⟨fun hw => yw.ne (single hw).symm,y,hy,yw⟩
  exact .inr (.inr (L.onlyExt w rw' wv vw))

theorem eligible (h : Minimal G) {v : Fin G.n} (degree : G.deg v = 5) :
    ∃ x, G.graph.Adj v x ∧ G.trianglesOn v x ≤ 2 := by
  classical
  apply Classical.byContradiction
  intro no
  apply notMatchingAt h degree
  intro a b c va vb vc ab ac nonB nonC
  by_contra bc
  exact no ⟨a,va,fewOfTwoMissing degree va vb vc ab ac bc nonB nonC⟩

end C21.Graph.FiveConn
