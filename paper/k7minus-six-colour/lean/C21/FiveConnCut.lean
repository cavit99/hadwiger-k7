import C21.BilightGlobal

/-! The three five-cut connectivity criteria of Lemma 2.3. -/

namespace C21.Graph.FiveConn

variable {J : Graph}

/-- Internal five-connectivity with the indicated boundary vertices. -/
def InternalFive (J : Graph) (S : Finset (Fin J.n)) : Prop :=
  ∀ X ⊆ Sᶜ, X.Nonempty → 5 ≤ (J.boundary X).card

private structure Partition (J : Graph) where
  L : Finset (Fin J.n)
  R : Finset (Fin J.n)
  Z : Finset (Fin J.n)
  sep : J.Separated L R
  lz : Disjoint L Z
  rz : Disjoint R Z
  cover : ∀ w, w ∈ L ∨ w ∈ R ∨ w ∈ Z

private theorem outside_root_cut (S : Finset (Fin J.n)) (order : 5 < J.n)
    (internal : InternalFive J S)
    (join : ∀ p : Partition J, p.Z.card ≤ 4 → ∀ x ∈ p.L, x ∈ S →
      ∀ y ∈ p.R, y ∈ S → False) : KConnected 5 J := by
  classical
  refine ⟨order,?_⟩
  intro L B hL hB sep
  by_contra small
  let Z := J.boundary L
  let R := (L ∪ Z)ᶜ
  have memR (v) : v ∈ R ↔ v ∉ L ∧ v ∉ Z := by simp [R]
  have hR : R.Nonempty := by
    obtain ⟨b,hb⟩ := hB
    refine ⟨b,(memR _).mpr ⟨fun hl => Finset.disjoint_left.mp sep.1 hl hb,?_⟩⟩
    rintro hz
    obtain ⟨_,a,ha,e⟩ := (mem_vertexBoundary _ _ _).mp hz
    exact sep.2 a ha b hb e
  have ant : J.Separated L R := by
    refine ⟨Finset.disjoint_left.mpr (fun _ hl hr => ((memR _).mp hr).1 hl),?_⟩
    intro a ha b hb e
    exact ((memR _).mp hb).2 ((mem_vertexBoundary _ _ _).mpr ⟨((memR _).mp hb).1,a,ha,e⟩)
  have rbound : J.boundary R ⊆ Z := by
    intro w hw
    obtain ⟨out,b,hb,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    by_contra no
    exact out ((memR _).mpr ⟨fun hl => ant.2 w hl b hb e.symm,no⟩)
  have root (X : Finset (Fin J.n)) (hx : X.Nonempty) (bound : J.boundary X ⊆ Z) :
      ∃ x ∈ X, x ∈ S := by
    by_contra missing
    have low := internal X (fun x hx => Finset.mem_compl.mpr (fun hs => missing ⟨x,hx,hs⟩)) hx
    exact small (low.trans (Finset.card_le_card bound))
  obtain ⟨x,hx,xs⟩ := root L hL (by rfl)
  obtain ⟨y,hy,ys⟩ := root R hR rbound
  let p : Partition J := ⟨L,R,Z,ant,
    Finset.disjoint_left.mpr (fun _ hl hz => ((mem_vertexBoundary _ _ _).mp hz).1 hl),
    Finset.disjoint_left.mpr (fun _ hr hz => ((memR _).mp hr).2 hz),by
      intro w
      by_cases l : w ∈ L
      · exact .inl l
      by_cases z : w ∈ Z
      · exact .inr (.inr z)
      · exact .inr (.inl ((memR _).mpr ⟨l,z⟩))⟩
  exact join p (by change (J.boundary L).card ≤ 4; omega) x hx xs y hy ys

/-- Completing all root pairs gives a five-connected graph. -/
theorem cutFiveClique (S : Finset (Fin J.n)) (_size : S.card = 5) (order : 5 < J.n)
    (internal : InternalFive J S)
    (clique : ∀ x ∈ S, ∀ y ∈ S, x ≠ y → J.graph.Adj x y) : KConnected 5 J := by
  apply outside_root_cut S order internal
  intro p _ x hx xs y hy ys
  exact p.sep.2 x hx y hy (clique x xs y ys (fun eq => Finset.disjoint_left.mp p.sep.1 hx (eq ▸ hy)))

private theorem Partition.no_walk (p : Partition J) {a b : Fin J.n}
    (ha : a ∈ p.L) (hb : b ∈ p.R) (path : Within J.graph (· ∉ p.Z) a b) : False := by
  have stay {c} (w : Within J.graph (· ∉ p.Z) a c) : c ∈ p.L := by
    induction w with
    | refl => exact ha
    | @step y z _ edge hz ih =>
      rcases p.cover z with l | r | h
      · exact l
      · exact (p.sep.2 y ih z r edge).elim
      · exact (hz h).elim
  exact Finset.disjoint_left.mp p.sep.1 (stay path) hb

private theorem outside_count {S Z : Finset (Fin J.n)} {x y : Fin J.n}
    (size : S.card = 5) (small : Z.card ≤ 4) (xs : x ∈ S) (ys : y ∈ S)
    (ne : x ≠ y) (only : ∀ w ∈ S, w ≠ x → w ≠ y → w ∈ Z) : (Z \ S).card ≤ 1 := by
  classical
  let T := (S.erase x).erase y
  have tsub : T ⊆ Z ∩ S := by
    intro w hw
    obtain ⟨ny,hw'⟩ := Finset.mem_erase.mp hw
    obtain ⟨nx,ws⟩ := Finset.mem_erase.mp hw'
    exact Finset.mem_inter.mpr ⟨only w ws nx ny,ws⟩
  have th : T.card = 3 := by
    rw [show T = (S.erase x).erase y from rfl,Finset.card_erase_of_mem
      (Finset.mem_erase.mpr ⟨ne.symm,ys⟩),Finset.card_erase_of_mem xs,size]
  have lower := Finset.card_le_card tsub
  have split := Finset.card_sdiff_add_card_inter Z S
  omega

/-- With a single missing root edge, it suffices that its ends can be joined
through the open side after deletion of any one nonroot. -/
theorem cutFiveMinusEdge (S : Finset (Fin J.n)) (size : S.card = 5) (order : 5 < J.n)
    (internal : InternalFive J S) {x y : Fin J.n} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (almost : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ≠ s(x,y) → J.graph.Adj a b)
    (routes : ∀ Z : Finset (Fin J.n), Disjoint Z S → Z.card ≤ 1 →
      Within J.graph (fun w => w = x ∨ w = y ∨ w ∉ S ∧ w ∉ Z) x y) : KConnected 5 J := by
  classical
  apply outside_root_cut S order internal
  intro p small a al as b br bs
  have pair {i j} (il : i ∈ p.L) (is : i ∈ S) (jr : j ∈ p.R) (js : j ∈ S) :
      s(i,j) = s(x,y) := by
    by_contra diff
    exact p.sep.2 i il j jr (almost i is j js
      (fun eq => Finset.disjoint_left.mp p.sep.1 il (eq ▸ jr)) diff)
  have ab := pair al as br bs
  have only (w) (ws : w ∈ S) (wx : w ≠ x) (wy : w ≠ y) : w ∈ p.Z := by
    rcases p.cover w with l | r | z
    · rcases Sym2.eq_iff.mp (pair l ws br bs) with e | e
      · exact (wx e.1).elim
      · exact (wy e.1).elim
    · rcases Sym2.eq_iff.mp (pair al as r ws) with e | e
      · exact (wy e.2).elim
      · exact (wx e.2).elim
    · exact z
  have path := routes (p.Z \ S) (Finset.disjoint_left.mpr (fun _ h s => (Finset.mem_sdiff.mp h).2 s))
    (outside_count size small hx hy ne only)
  have az := fun h => Finset.disjoint_left.mp p.lz al h
  have bz := fun h => Finset.disjoint_left.mp p.rz br h
  rcases Sym2.eq_iff.mp ab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · apply p.no_walk al br (path.mono ?_)
    rintro w (rfl|rfl|⟨ns,nz⟩)
    · exact az
    · exact bz
    · exact fun h => nz (Finset.mem_sdiff.mpr ⟨h,ns⟩)
  · apply p.no_walk al br (path.reverse.mono ?_)
    rintro w (rfl|rfl|⟨ns,nz⟩)
    · exact bz
    · exact az
    · exact fun h => nz (Finset.mem_sdiff.mpr ⟨h,ns⟩)

end C21.Graph.FiveConn

namespace C21.Graph.FiveConn

variable {J : Graph}

/-- If the absent root pairs are disjoint, a universal nonroot suffices
provided internal five-connectivity survives its deletion and another
nonroot remains. -/
theorem cutFiveMatching (S : Finset (Fin J.n)) (size : S.card = 5) (order : 5 < J.n)
    (internal : InternalFive J S) {v : Fin J.n} (vs : v ∉ S)
    (apex : ∀ s ∈ S, J.graph.Adj v s) (rest : ∃ w, w ∉ S ∧ w ≠ v)
    (after : ∀ X ⊆ Sᶜ.erase v, X.Nonempty → 5 ≤ ((J.boundary X).erase v).card)
    (matching : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k →
      ¬J.graph.Adj i j → ¬J.graph.Adj i k → j = k) : KConnected 5 J := by
  classical
  apply outside_root_cut S order internal
  intro p small x xl xs y yr ys
  have lr {i j} (il : i ∈ p.L) (jr : j ∈ p.R) : i ≠ j :=
    fun eq => Finset.disjoint_left.mp p.sep.1 il (eq ▸ jr)
  have left {w} (wl : w ∈ p.L) (ws : w ∈ S) : w = x :=
    matching y ys w ws x xs (lr wl yr).symm (lr xl yr).symm
      (fun e => p.sep.2 w wl y yr e.symm) (fun e => p.sep.2 x xl y yr e.symm)
  have right {w} (wr : w ∈ p.R) (ws : w ∈ S) : w = y :=
    matching x xs w ws y ys (lr xl wr) (lr xl yr) (p.sep.2 _ xl _ wr) (p.sep.2 _ xl _ yr)
  have vz : v ∈ p.Z := by
    rcases p.cover v with l | r | z
    · exact (p.sep.2 _ l _ yr (apex _ ys)).elim
    · exact (p.sep.2 _ xl _ r (apex _ xs).symm).elim
    · exact z
  have single : (p.Z \ S) = {v} := by
    symm
    apply Finset.eq_of_subset_of_card_le
    · exact Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨vz,vs⟩)
    · rw [Finset.card_singleton]
      apply outside_count size small xs ys (lr xl yr)
      intro w ws wx wy
      rcases p.cover w with l | r | z
      · exact (wx (left l ws)).elim
      · exact (wy (right r ws)).elim
      · exact z
  have blocked (U : Finset (Fin J.n)) (s : Fin J.n) (uz : Disjoint U p.Z)
      (boundary : J.boundary U ⊆ p.Z) (one : ∀ w ∈ U, w ∈ S → w = s)
      (inh : (U \ S).Nonempty) : False := by
    have sub : U \ S ⊆ Sᶜ.erase v := by
      intro w hw
      obtain ⟨hu,ns⟩ := Finset.mem_sdiff.mp hw
      exact Finset.mem_erase.mpr ⟨fun e => Finset.disjoint_left.mp uz hu (e ▸ vz),
        Finset.mem_compl.mpr ns⟩
    have upper : (J.boundary (U \ S)).erase v ⊆ insert s (p.Z.erase v) := by
      intro w hw
      obtain ⟨nv,bw⟩ := Finset.mem_erase.mp hw
      obtain ⟨out,a,ha,edge⟩ := (mem_vertexBoundary _ _ _).mp bw
      by_cases wu : w ∈ U
      · exact Finset.mem_insert.mpr (.inl (one _ wu (by
          by_contra ns
          exact out (Finset.mem_sdiff.mpr ⟨wu,ns⟩))))
      · exact Finset.mem_insert.mpr (.inr (Finset.mem_erase.mpr
          ⟨nv,boundary ((mem_vertexBoundary _ _ _).mpr ⟨wu,a,(Finset.mem_sdiff.mp ha).1,edge⟩)⟩))
    have lo := after _ sub inh
    have le := Finset.card_le_card upper
    have ins := Finset.card_insert_le s (p.Z.erase v)
    have er := Finset.card_erase_of_mem vz
    omega
  obtain ⟨w,ws,nv⟩ := rest
  rcases p.cover w with l | r | z
  · apply blocked p.L x p.lz _ (fun _ => left) ⟨w,Finset.mem_sdiff.mpr ⟨l,ws⟩⟩
    intro b hb
    obtain ⟨nl,a,ha,e⟩ := (mem_vertexBoundary _ _ _).mp hb
    rcases p.cover b with l | r | z
    · exact (nl l).elim
    · exact (p.sep.2 _ ha _ r e).elim
    · exact z
  · apply blocked p.R y p.rz _ (fun _ => right) ⟨w,Finset.mem_sdiff.mpr ⟨r,ws⟩⟩
    intro b hb
    obtain ⟨nr,a,ha,e⟩ := (mem_vertexBoundary _ _ _).mp hb
    rcases p.cover b with l | r | z
    · exact (p.sep.2 _ l _ ha e.symm).elim
    · exact (nr r).elim
    · exact z
  · have h : w ∈ p.Z \ S := Finset.mem_sdiff.mpr ⟨z,ws⟩
    rw [single,Finset.mem_singleton] at h
    exact nv h

end C21.Graph.FiveConn

namespace C21.Graph.FiveConn

variable {J : Graph}

/-- Lemma 2.3(2) in its path form. The two paths use disjoint sets of
interior vertices, all outside the five roots. -/
theorem cutFiveTwoPaths (S : Finset (Fin J.n)) (size : S.card = 5) (order : 5 < J.n)
    (internal : InternalFive J S) {x y : Fin J.n} (hx : x ∈ S) (hy : y ∈ S) (ne : x ≠ y)
    (almost : ∀ a ∈ S, ∀ b ∈ S, a ≠ b → s(a,b) ≠ s(x,y) → J.graph.Adj a b)
    {D E : Finset (Fin J.n)} (ds : D ⊆ Sᶜ) (es : E ⊆ Sᶜ) (apart : Disjoint D E)
    (p : Within J.graph (fun w => w = x ∨ w = y ∨ w ∈ D) x y)
    (q : Within J.graph (fun w => w = x ∨ w = y ∨ w ∈ E) x y) : KConnected 5 J := by
  classical
  apply cutFiveMinusEdge S size order internal hx hy ne almost
  intro Z _ cap
  have lift {W : Finset (Fin J.n)} (out : W ⊆ Sᶜ) (safe : Disjoint W Z)
      (path : Within J.graph (fun w => w = x ∨ w = y ∨ w ∈ W) x y) :
      Within J.graph (fun w => w = x ∨ w = y ∨ w ∉ S ∧ w ∉ Z) x y :=
    path.mono fun _ h => h.imp_right (fun h' => h'.imp_right
      (fun hw => ⟨Finset.mem_compl.mp (out hw),Finset.disjoint_left.mp safe hw⟩))
  by_cases safe : Disjoint D Z
  · exact lift ds safe p
  apply lift es _ q
  obtain ⟨u,ud,uz⟩ := Finset.not_disjoint_iff.mp safe
  exact Finset.disjoint_left.mpr (fun v ve vz =>
    Finset.disjoint_left.mp apart ud (Finset.card_le_one.mp cap u uz v vz ▸ ve))

end C21.Graph.FiveConn
