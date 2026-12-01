import C21.FiveConnDegFiveDiamond

/-! The two successive high-gain contractions at a degree-five vertex. -/

namespace C21.Graph.FiveConn

open DegreeFive RootedSeparation FragmentEnd
open private frame_of_pair codegree from C21.DegreeFiveCycle

variable {G : Graph}

private noncomputable def Contacts (v : Fin G.n) (A : Finset (Fin G.n)) := G.neighbours v ∩ A

private theorem mem_contacts {v w : Fin G.n} {A : Finset (Fin G.n)} :
    w ∈ Contacts v A ↔ G.graph.Adj v w ∧ w ∈ A := by simp [Contacts,mem_neighbours]

/-- All information about one lifted bifragment is retained, including the
absence of common neighbours on either shore that has density one. -/
private structure Lift (G : Graph) (v x : Fin G.n) where
  U : Bool → Finset (Fin G.n)
  size : ∀ i, 2 ≤ (U i).card
  sep : ∀ i, G.Separated (U i) (U (!i))
  bd : ∀ i, (G.boundary (U i)).card = 5
  ends : ∀ i, v ∈ G.boundary (U i) ∧ x ∈ G.boundary (U i)
  low : density G (U false) ≤ 1
  avoid : ∀ i, density G (U i) ≤ 1 → ∀ w ∈ U i, G.graph.Adj v w → ¬G.graph.Adj x w

private theorem lifted (sharp : Extremal 7) (h : Minimal G) (noHeavy : SixConnectivity.NoSeparatedHeavy G)
    {v x : Fin G.n} (vx : G.graph.Adj v x) (gain : G.trianglesOn v x ≤ 2) : Nonempty (Lift G v x) := by
  obtain ⟨A,B,sa,sb,sep,ba,va,xa,bb,vb,xb,da,_,ua,ub⟩ := highGain sharp h noHeavy vx gain
  let U : Bool → Finset (Fin G.n) := fun i => if i then B else A
  refine ⟨⟨U,?_,?_,?_,?_,by simp [U,da],?_⟩⟩ <;> intro i <;> cases i <;> simp only [U] <;>
    first | exact sa | exact sb | exact sep | exact ⟨sep.1.symm,fun _ hu _ hv e => sep.2 _ hv _ hu e.symm⟩ |
      exact ba | exact bb | exact ⟨va,xa⟩ | exact ⟨vb,xb⟩ | exact fun _ => ua | exact ub

private theorem Lift.ne {v x} (L : Lift G v x) (i : Bool) :
    (Contacts v (L.U i)).Nonempty := by
  obtain ⟨_,w,hw,e⟩ := (mem_vertexBoundary _ _ _).mp (L.ends i).1
  exact ⟨w,mem_contacts.mpr ⟨e.symm,hw⟩⟩

theorem fewOfTwoMissing {v a b c : Fin G.n} (degree : G.deg v = 5)
    (va : G.graph.Adj v a) (vb : G.graph.Adj v b) (vc : G.graph.Adj v c)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) (nb : ¬G.graph.Adj a b) (nc : ¬G.graph.Adj a c) :
    G.trianglesOn v a ≤ 2 := by
  classical
  let D : Finset (Fin G.n) := {a,b,c}
  let K := Finset.univ.filter (fun w => G.graph.Adj v w ∧ G.graph.Adj a w)
  have sub : K ⊆ G.neighbours v \ D := by
    intro w hw
    obtain ⟨vw,aw⟩ := (Finset.mem_filter.mp hw).2
    exact Finset.mem_sdiff.mpr ⟨(mem_neighbours _ _ _).mpr vw,by
      simp only [D,Finset.mem_insert,Finset.mem_singleton,not_or]
      exact ⟨aw.ne.symm,fun h => nb (h ▸ aw),fun h => nc (h ▸ aw)⟩⟩
  have inc : D ⊆ G.neighbours v := by
    simp [D,Finset.insert_subset_iff,Finset.singleton_subset_iff,mem_neighbours,va,vb,vc]
  have count := Finset.card_sdiff_add_card_eq_card inc
  have d : D.card = 3 := by simp [D,ab,ac,bc]
  rw [d,card_neighbours,degree] at count
  exact (Finset.card_le_card sub).trans (by omega)

private theorem uniquePair (sharp : Extremal 7) (h : Minimal G)
    (pairs : ∀ W, ProperFiveFragment G W → W.card = 2 → density G W ≤ 1)
    {v x a} (vx : G.graph.Adj v x) (L : Lift G v x) (i : Bool)
    (singleton : Contacts v (L.U i) = {a}) (few : G.trianglesOn v a ≤ 2) :
    ∃ c, Nonempty (PairFrame G a c v x) := by
  have mem := mem_contacts.mp (singleton ▸ Finset.mem_singleton_self a)
  have only (w) (hw : w ∈ L.U i) (ed : G.graph.Adj v w) : w = a :=
    Finset.mem_singleton.mp (singleton ▸ mem_contacts.mpr ⟨ed,hw⟩)
  have sz := L.size i
  have opp := L.size (!i)
  have size : (L.U i).card = 2 := by
    by_contra three
    obtain ⟨_,_,_,light,_⟩ := LocalRooted.quasiFiveContraction h.five
      (by omega : 3 ≤ (L.U i).card) opp (L.sep i) (L.bd i) (L.ends i).1 mem.2 mem.1 only
    exact notBilight sharp h mem.1 few light
  have frag : ProperFiveFragment G (L.U i) :=
    ⟨⟨a,mem.2⟩,L.bd i,L.U (!i),Finset.card_pos.mp (by omega),L.sep i⟩
  have miss := L.avoid i (pairs _ frag size) a mem.2 mem.1
  obtain ⟨c,_,fr⟩ := frame_of_pair h.five size (L.bd i) (L.ends i).1 mem.2 (L.ends i).2
    vx.ne (fun e => miss e.symm) only
  exact ⟨c,fr⟩

/-- A singleton contact at either side yields another private-neighbour
frame. When both contacts are singletons we use the density-one shore. -/
private theorem splitOrFrame (sharp : Extremal 7) (h : Minimal G)
    (pairs : ∀ W, ProperFiveFragment G W → W.card = 2 → density G W ≤ 1)
    {v x} (deg : G.deg v = 5) (vx : G.graph.Adj v x) (L : Lift G v x) :
    (∀ i, 2 ≤ (Contacts v (L.U i)).card) ∨
    ∃ a c, G.graph.Adj v a ∧ G.trianglesOn v a ≤ 2 ∧ Nonempty (PairFrame G a c v x) := by
  classical
  have go (i : Bool) (size : (Contacts v (L.U i)).card < 2)
      (witness : ∀ a, a ∈ Contacts v (L.U i) → G.trianglesOn v a ≤ 2) :
      ∃ a c, G.graph.Adj v a ∧ G.trianglesOn v a ≤ 2 ∧ Nonempty (PairFrame G a c v x) := by
    have pos := Finset.card_pos.mpr (L.ne i)
    obtain ⟨a,eq⟩ := Finset.card_eq_one.mp (show (Contacts v (L.U i)).card = 1 by omega)
    have ha : a ∈ Contacts v (L.U i) := eq ▸ Finset.mem_singleton_self a
    have few := witness a ha
    obtain ⟨c,fr⟩ := uniquePair sharp h pairs vx L i eq few
    exact ⟨a,c,(mem_contacts.mp ha).1,few,fr⟩
  by_cases left : 2 ≤ (Contacts v (L.U false)).card
  · by_cases right : 2 ≤ (Contacts v (L.U true)).card
    · exact .inl (fun i => by cases i <;> assumption)
    · right
      apply go true (by omega)
      intro a ha
      obtain ⟨va,au⟩ := mem_contacts.mp ha
      obtain ⟨b,hb,c,hc,bc⟩ := Finset.one_lt_card.mp left
      obtain ⟨vb,bu⟩ := mem_contacts.mp hb
      obtain ⟨vc,cu⟩ := mem_contacts.mp hc
      have sep := L.sep true
      apply fewOfTwoMissing deg va vb vc _ _ bc (sep.2 _ au _ bu) (sep.2 _ au _ cu)
      · exact fun eq => Finset.disjoint_left.mp sep.1 (eq ▸ au) bu
      · exact fun eq => Finset.disjoint_left.mp sep.1 (eq ▸ au) cu
  · right
    apply go false (by omega)
    intro a ha
    obtain ⟨va,au⟩ := mem_contacts.mp ha
    obtain ⟨b,hb⟩ := L.ne true
    obtain ⟨vb,bu⟩ := mem_contacts.mp hb
    have sep := L.sep false
    have outA := ((mem_vertexBoundary _ _ _).mp (L.ends false).2).1
    have outB := ((mem_vertexBoundary _ _ _).mp (L.ends true).2).1
    exact fewOfTwoMissing deg va vx vb (fun eq => outA (eq ▸ au))
      (fun eq => Finset.disjoint_left.mp sep.1 (eq ▸ au) bu) (fun eq => outB (eq.symm ▸ bu))
      (fun e => L.avoid false L.low _ au va e.symm) (sep.2 _ au _ bu)

private theorem frameImpossible (targets : RootedTargets) (sharp : Extremal 7) (h : Minimal G)
    (noHeavy : SixConnectivity.NoSeparatedHeavy G)
    (pairs : ∀ W, ProperFiveFragment G W → W.card = 2 → density G W ≤ 1)
    {a c v x} (F : PairFrame G a c v x) (few : G.trianglesOn v a ≤ 2) : False := by
  classical
  have av := (F.atA v).mpr (.inr (.inl rfl))
  have sym : G.trianglesOn a v = G.trianglesOn v a := by
    unfold trianglesOn; congr 1; ext w; simp [and_comm]
  obtain ⟨L⟩ := lifted sharp h noHeavy av (sym ▸ few)
  have cOut (i : Bool) : c ∉ L.U i := by
    intro ci
    obtain ⟨w,hw⟩ := L.ne (!i)
    obtain ⟨aw,wu⟩ := mem_contacts.mp hw
    rcases (F.atA w).mp aw with q | q | wr
    · exact Finset.disjoint_left.mp (L.sep i).1 ci (q ▸ wu)
    · exact ((mem_vertexBoundary _ _ _).mp (L.ends (!i)).2).1 (q ▸ wu)
    · exact (L.sep i).2 _ ci _ wu ((F.atC _).mpr (.inr (.inr wr)))
  have asize : G.deg a = 5 := by
    have eq : G.neighbours a = insert c (insert v F.R) := by
      ext w; rw [mem_neighbours,F.atA]; simp
    rw [← card_neighbours,eq,Finset.card_insert_of_not_mem,Finset.card_insert_of_not_mem,F.card]
    · exact fun hv => (F.free _ hv).2.2.1 rfl
    · simp [F.distinct.2.2.2.2.1,show c ∉ F.R from fun hc => (F.free _ hc).2.1 rfl]
  rcases splitOrFrame sharp h pairs asize av L with both | ⟨r,d,ar,fr,⟨E⟩⟩
  · have sub (i : Bool) : Contacts a (L.U i) ⊆ F.R := by
      intro w hw
      obtain ⟨aw,wu⟩ := mem_contacts.mp hw
      rcases (F.atA _).mp aw with q|q|wr
      · exact (cOut i (q ▸ wu)).elim
      · exact (((mem_vertexBoundary _ _ _).mp (L.ends i).2).1 (q ▸ wu)).elim
      · exact wr
    have dis := (L.sep false).1.mono (Finset.inter_subset_right (s₁ := G.neighbours a))
      (Finset.inter_subset_right (s₁ := G.neighbours a))
    change Disjoint (Contacts a (L.U false)) (Contacts a (L.U true)) at dis
    have bound := Finset.card_le_card (Finset.union_subset (sub false) (sub true))
    rw [Finset.card_union_of_disjoint dis,F.card] at bound
    have p := both false
    have q := both true
    omega
  · have rR : r ∈ F.R := by
      rcases (F.atA r).mp ar with q | q | qr
      · rw [q,codegree F] at fr; omega
      · exact (E.distinct.2.2.2.1 q).elim
      · exact qr
    have cd : c ≠ d := by
      intro q
      have dv := (E.atC v).mpr (.inr (.inl rfl))
      rcases (F.atC v).mp (q ▸ dv) with q|q|q
      · exact F.distinct.2.2.1 q.symm
      · exact F.distinct.2.1 q
      · exact (F.free _ q).2.2.1 rfl
    have cR : c ∈ E.R := by
      rcases (E.atA c).mp ((F.atC r).mpr (.inr (.inr rR))).symm with q|q|q
      · exact (cd q).elim
      · exact (F.distinct.1 q.symm).elim
      · exact q
    have dx : d = x := by
      rcases (F.atC d).mp ((E.atC c).mpr (.inr (.inr cR))).symm with q|q|dr
      · exact (E.distinct.2.2.2.2.1 q).elim
      · exact q
      · rcases (E.atC a).mp ((F.atA d).mpr (.inr (.inr dr))).symm with q|q|q
        · exact (ar.ne q).elim
        · exact (av.ne q).elim
        · exact ((E.free _ q).2.2.1 rfl).elim
    subst d
    have sub : IsMinor k7minus (⊤ : SimpleGraph (Fin 7)) :=
      ⟨Model.ofInjectiveHom id Function.injective_id (fun {i j} edge => edge.1)⟩
    exact h.free (sub.trans (diamondClique targets h F E rR cR))

private theorem sparseAfterDeletion {v x : Fin G.n} (deg : G.deg v = 5) (vx : G.graph.Adj v x)
    (L : Lift G v x) (big : ∀ i, 2 ≤ (Contacts v (L.U i)).card)
    {y : Fin G.n} (vy : G.graph.Adj v y) (xy : x ≠ y) :
    G.trianglesOn v y ≤ 2 ∧ (¬G.graph.Adj y x → G.trianglesOn v y ≤ 1) := by
  classical
  let C := fun i => Contacts v (L.U i)
  have csub (i) : C i ⊆ G.neighbours v := Finset.inter_subset_left
  have dis : Disjoint (C false) (C true) :=
    (L.sep false).1.mono Finset.inter_subset_right Finset.inter_subset_right
  have ex (i) : x ∉ C i := fun q => ((mem_vertexBoundary _ _ _).mp (L.ends i).2).1 (mem_contacts.mp q).2
  have xm : x ∉ C false ∪ C true := by simpa using And.intro (ex false) (ex true)
  have incl : insert x (C false ∪ C true) ⊆ G.neighbours v :=
    Finset.insert_subset ((mem_neighbours _ _ _).mpr vx) (Finset.union_subset (csub false) (csub true))
  have size : (insert x (C false ∪ C true)).card = (C false).card + (C true).card + 1 := by
    rw [Finset.card_insert_of_not_mem xm,Finset.card_union_of_disjoint dis]
  have cb := Finset.card_le_card incl
  have n : (G.neighbours v).card = 5 := (card_neighbours _ _).trans deg
  have l : 2 ≤ (C false).card := big false
  have r : 2 ≤ (C true).card := big true
  have eq := Finset.eq_of_subset_of_card_le incl (by omega)
  have two (i) : (C i).card = 2 := by cases i <;> omega
  have sy : y ∈ C false ∨ y ∈ C true := by
    have := eq.symm ▸ (mem_neighbours _ _ _).mpr vy
    simpa [xy.symm] using this
  let K := Finset.univ.filter (fun w => G.graph.Adj v w ∧ G.graph.Adj y w)
  change K.card ≤ 2 ∧ (¬G.graph.Adj y x → K.card ≤ 1)
  have atSide (i) (yi : y ∈ C i) : K.card ≤ 2 ∧ (¬G.graph.Adj y x → K.card ≤ 1) := by
    have go {w} (wk : w ∈ K) (wx : w ≠ x) : w ∈ (C i).erase y := by
      obtain ⟨vw,yw⟩ := (Finset.mem_filter.mp wk).2
      have either : w ∈ C i ∨ w ∈ C (!i) := by
        have mem := eq.symm ▸ (mem_neighbours _ _ _).mpr vw
        have or : w ∈ C false ∨ w ∈ C true := by simpa [wx] using mem
        cases i <;> first | exact or | exact or.symm
      exact Finset.mem_erase.mpr ⟨yw.ne.symm,either.resolve_right (fun q =>
        (L.sep i).2 y (mem_contacts.mp yi).2 w (mem_contacts.mp q).2 yw)⟩
    have ub := Finset.card_erase_add_one yi
    have si := two i
    have sub : K ⊆ insert x ((C i).erase y) := by
      intro w hw
      exact Finset.mem_insert.mpr (or_iff_not_imp_left.mpr (go hw))
    refine ⟨((Finset.card_le_card sub).trans (Finset.card_insert_le _ _)).trans (by omega),?_⟩
    intro no
    apply (Finset.card_le_card (t := (C i).erase y) _).trans (by omega)
    intro w hw
    exact go hw (fun e => no (e ▸ (Finset.mem_filter.mp hw).2.2))
  exact sy.elim (atSide false) (atSide true)

/-- Once at least one incident edge has at most two triangles, all five
neighbours have degree at most one in the neighbourhood. -/
theorem sparseOfEligible (targets : RootedTargets) (sharp : Extremal 7) (h : Minimal G)
    (noHeavy : SixConnectivity.NoSeparatedHeavy G)
    (pairs : ∀ W, ProperFiveFragment G W → W.card = 2 → density G W ≤ 1)
    {v : Fin G.n} (deg : G.deg v = 5)
    (eligible : ∃ x, G.graph.Adj v x ∧ G.trianglesOn v x ≤ 2) :
    ∀ y, G.graph.Adj v y → G.trianglesOn v y ≤ 1 := by
  classical
  have bound {x y} (vx : G.graph.Adj v x) (few : G.trianglesOn v x ≤ 2)
      (vy : G.graph.Adj v y) (xy : x ≠ y) :
      G.trianglesOn v y ≤ 2 ∧ (¬G.graph.Adj y x → G.trianglesOn v y ≤ 1) := by
    obtain ⟨L⟩ := lifted sharp h noHeavy vx few
    rcases splitOrFrame sharp h pairs deg vx L with big | ⟨a,c,_,f,⟨F⟩⟩
    · exact sparseAfterDeletion deg vx L big vy xy
    · exact (frameImpossible targets sharp h noHeavy pairs F f).elim
  obtain ⟨x,vx,fx⟩ := eligible
  have all {y} (vy : G.graph.Adj v y) : G.trianglesOn v y ≤ 2 := by
    rcases eq_or_ne x y with rfl|xy
    · exact fx
    · exact (bound vx fx vy xy).1
  intro y vy
  have fy := all vy
  let K := Finset.univ.filter (fun w => G.graph.Adj v w ∧ G.graph.Adj y w)
  change K.card ≤ 2 at fy
  have missing : ∃ z, G.graph.Adj v z ∧ z ≠ y ∧ ¬G.graph.Adj y z := by
    by_contra! no
    have sub : G.neighbours v ⊆ insert y K := by
      intro w hw
      by_cases wy : w = y
      · simp [wy]
      have vw := (mem_neighbours _ _ _).mp hw
      exact Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ _,vw,no w vw wy⟩)
    have lo := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
    rw [card_neighbours,deg] at lo
    omega
  obtain ⟨z,vz,zy,yz⟩ := missing
  exact (bound vz (all vz) vy zy).2 yz

end C21.Graph.FiveConn
