import C21.FiveConnBalanced

/-! In the two balanced cases either shore may be retained. This symmetry
gives a routable missing pair without contracting a root of internal degree one. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd

variable {G : Graph}

def Joined (G : Graph) (W : Finset (Fin G.n)) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, Within G.graph (· ∈ W) u v

/-- A route through the open shore survives deletion of any one vertex there. -/
def RoutedPair (G : Graph) (B : Finset (Fin G.n)) (x y : Fin G.n) : Prop :=
  ∀ Z : Finset (Fin G.n), Z.card ≤ 1 →
    ∃ u ∈ B \ Z, ∃ v ∈ B \ Z, G.graph.Adj x u ∧ G.graph.Adj y v ∧
      Within G.graph (· ∈ B \ Z) u v

private noncomputable def component (G : Graph) (W : Finset (Fin G.n)) (u : Fin G.n) :=
  by classical exact Finset.univ.filter (fun v => Within G.graph (· ∈ W) u v)

private theorem component_spec (W : Finset (Fin G.n)) {u : Fin G.n} (hu : u ∈ W) :
    u ∈ component G W u ∧ component G W u ⊆ W ∧ Joined G (component G W u) ∧
      G.boundary (component G W u) ⊆ G.boundary W := by
  classical
  have mem (v : Fin G.n) : v ∈ component G W u ↔ Within G.graph (· ∈ W) u v := by
    simp [component]
  refine ⟨(mem _).mpr (.refl hu),fun _ hx => ((mem _).mp hx).finish,?_,?_⟩
  · intro x hx y hy
    exact (((mem _).mp hx).inComponent.reverse.trans ((mem _).mp hy).inComponent).mono
      fun _ => (mem _).mpr
  · intro x hx
    obtain ⟨no,z,hz,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    exact (mem_vertexBoundary _ _ _).mpr
      ⟨fun hw => no ((mem _).mpr (((mem _).mp hz).step e hw)),z,((mem _).mp hz).finish,e⟩

theorem twoComponents {W : Finset (Fin G.n)} (h : ¬ Joined G W) :
    ∃ D ⊆ W, ∃ E ⊆ W, D.Nonempty ∧ E.Nonempty ∧ Disjoint D E ∧
      Joined G D ∧ Joined G E ∧ G.boundary D ⊆ G.boundary W ∧ G.boundary E ⊆ G.boundary W := by
  classical
  unfold Joined at h
  push_neg at h
  obtain ⟨u,hu,v,hv,no⟩ := h
  obtain ⟨du,subD,cD,bD⟩ := component_spec W hu
  obtain ⟨ev,subE,cE,bE⟩ := component_spec W hv
  refine ⟨_,subD,_,subE,⟨u,du⟩,⟨v,ev⟩,?_,cD,cE,bD,bE⟩
  refine Finset.disjoint_left.mpr ?_
  intro w hw ew
  have p : Within G.graph (· ∈ W) u w := (Finset.mem_filter.mp hw).2
  have q : Within G.graph (· ∈ W) v w := (Finset.mem_filter.mp ew).2
  exact no (p.trans q.reverse)

theorem routeOfComponents {B D E : Finset (Fin G.n)} {x y : Fin G.n}
    (subD : D ⊆ B) (subE : E ⊆ B) (dis : Disjoint D E) (cd : Joined G D) (ce : Joined G E)
    (xd : x ∈ G.boundary D) (yd : y ∈ G.boundary D)
    (xe : x ∈ G.boundary E) (ye : y ∈ G.boundary E) : RoutedPair G B x y := by
  classical
  intro Z size
  have safe {U : Finset (Fin G.n)} (sub : U ⊆ B) (conn : Joined G U) (disj : Disjoint U Z)
      (hx : x ∈ G.boundary U) (hy : y ∈ G.boundary U) :
      ∃ u ∈ B \ Z, ∃ v ∈ B \ Z, G.graph.Adj x u ∧ G.graph.Adj y v ∧
        Within G.graph (· ∈ B \ Z) u v := by
    have incl : U ⊆ B \ Z := fun w hw => Finset.mem_sdiff.mpr ⟨sub hw,Finset.disjoint_left.mp disj hw⟩
    obtain ⟨_,u,hu,eu⟩ := (mem_vertexBoundary _ _ _).mp hx
    obtain ⟨_,v,hv,ev⟩ := (mem_vertexBoundary _ _ _).mp hy
    exact ⟨u,incl hu,v,incl hv,eu.symm,ev.symm,(conn u hu v hv).mono fun _ => @incl _⟩
  by_cases dz : Disjoint D Z
  · exact safe subD cd dz xd yd
  apply safe subE ce _ xe ye
  rw [Finset.not_disjoint_iff] at dz
  obtain ⟨u,ud,uz⟩ := dz
  refine Finset.disjoint_left.mpr ?_
  intro v ve vz
  have eq := Finset.card_le_one.mp size u uz v vz
  exact Finset.disjoint_left.mp dis ud (eq ▸ ve)

private theorem disconnectedRoute (P : FiveCut G) (b : Bool) (five : KConnected 5 G)
    (opp : (P.openSide (!b)).Nonempty) (Z : Finset (Fin G.n)) (size : Z.card ≤ 1)
    (disconnected : ¬Joined G (P.openSide b \ Z))
    (pattern : ∀ U ⊆ rootSet P.roots, 3 ≤ U.card →
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ¬G.graph.Adj x y) :
    ∃ x ∈ rootSet P.roots, ∃ y ∈ rootSet P.roots, x ≠ y ∧ ¬G.graph.Adj x y ∧
      RoutedPair G (P.openSide b) x y := by
  classical
  let S := rootSet P.roots
  let B := P.openSide b
  have bnd : G.boundary (B \ Z) ⊆ S ∪ Z := by
    intro x hx
    obtain ⟨out,y,hy,edge⟩ := (mem_vertexBoundary _ _ _).mp hx
    by_cases xz : x ∈ Z
    · exact Finset.mem_union_right _ xz
    · exact Finset.mem_union_left _ ((cutSide P b).boundary ((mem_vertexBoundary _ _ _).mpr
        ⟨fun xb => out (Finset.mem_sdiff.mpr ⟨xb,xz⟩),y,(Finset.mem_sdiff.mp hy).1,edge⟩))
  obtain ⟨D,subD,E,subE,dn,en,de,cd,ce,db,eb⟩ := twoComponents disconnected
  have dB := subD.trans Finset.sdiff_subset
  have eB := subE.trans Finset.sdiff_subset
  have four (U : Finset (Fin G.n)) (sub : U ⊆ B) (ne : U.Nonempty)
      (bound : G.boundary U ⊆ G.boundary (B \ Z)) : 4 ≤ (G.boundary U ∩ S).card := by
    have sep := opposite_separated P b
    have lb := five.2 U _ ne opp ⟨sep.1.mono_left sub,fun x hx => sep.2 x (sub hx)⟩
    have ub : G.boundary U ⊆ (G.boundary U ∩ S) ∪ Z := by
      intro x hx
      rcases Finset.mem_union.mp (bnd (bound hx)) with hs|hz
      · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hx,hs⟩)
      · exact Finset.mem_union_right _ hz
    have le := (Finset.card_le_card ub).trans (Finset.card_union_le _ _)
    omega
  let RD := G.boundary D ∩ S
  let RE := G.boundary E ∩ S
  have d4 : 4 ≤ RD.card := four D dB dn db
  have e4 : 4 ≤ RE.card := four E eB en eb
  have un : RD ∪ RE ⊆ S := Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right
  have n := Finset.card_le_card un
  have total := Finset.card_union_add_card_inter RD RE
  have cs : S.card = 5 := roots_card _
  have ss : RD ∩ RE ⊆ S := Finset.inter_subset_left.trans Finset.inter_subset_right
  obtain ⟨x,hx,y,hy,ne,no⟩ := pattern _ ss (by omega)
  have both {w} (hw : w ∈ RD ∩ RE) : w ∈ G.boundary D ∧ w ∈ G.boundary E :=
    ⟨(Finset.mem_inter.mp (Finset.mem_inter.mp hw).1).1,(Finset.mem_inter.mp (Finset.mem_inter.mp hw).2).1⟩
  exact ⟨x,ss hx,y,ss hy,ne,no,routeOfComponents dB eB de cd ce
    (both hx).1 (both hy).1 (both hx).2 (both hy).2⟩

private theorem balancedColoring (P : FiveCut G) {d : ℤ} (bc : BalancedCase P d) :
    ∃ c : Fin 5 → Bool, ∀ i j, i ≠ j → c i = c j → ¬G.graph.Adj (P.roots i) (P.roots j) := by
  classical
  rcases bc with ⟨_,⟨iso⟩,_⟩ | ⟨full,_⟩
  · refine ⟨fun i => decide ((iso i).val < 3),?_⟩
    intro i j ne same
    have adj : triangleAndEdge.Adj (iso i) (iso j) :=
      ⟨iso.injective.ne ne,by by_cases h : (iso i).val < 3 <;> by_cases h' : (iso j).val < 3 <;> (simp_all; try omega)⟩
    exact (iso.map_rel_iff.mp adj).2
  · refine ⟨fun _ => false,?_⟩
    intro i j _ _ adj
    have le : (rootGraph G P.roots)ᶜ.edgeFinset ⊂ (⊤ : SimpleGraph (Fin 5)).edgeFinset := by
      apply Finset.ssubset_iff_of_subset (SimpleGraph.edgeFinset_mono le_top) |>.mpr
      refine ⟨s(i,j),SimpleGraph.mem_edgeFinset.mpr (show i ≠ j from fun e => adj.ne (congrArg _ e)),?_⟩
      intro h
      have hm : (rootGraph G P.roots)ᶜ.Adj i j := SimpleGraph.mem_edgeFinset.mp h
      exact hm.2 adj
    have n := Finset.card_lt_card le
    rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two] at n
    unfold missing edgeCount at full
    rw [Nat.card_eq_fintype_card,← SimpleGraph.edgeFinset_card] at full
    rw [Fintype.card_fin,show Nat.choose 5 2 = 10 by decide,full] at n
    omega

private theorem colorClass {S : Finset (Fin G.n)} (size : S.card = 5)
    (col : Fin G.n → Bool) :
    ∃ T ⊆ S, 3 ≤ T.card ∧ ∀ x ∈ T, ∀ y ∈ T, col x = col y := by
  classical
  let C (b : Bool) := S.filter (fun x => col x = b)
  have un : C false ∪ C true = S := by
    ext x; cases h : col x <;> simp [C,h]
  have n := Finset.card_union_le (C false) (C true)
  rw [un,size] at n
  obtain ⟨b,good⟩ : ∃ b : Bool, 3 ≤ (C b).card := by
    by_cases h : 3 ≤ (C false).card
    · exact ⟨false,h⟩
    · exact ⟨true,by omega⟩
  exact ⟨C b,Finset.filter_subset _ _,good,fun x hx y hy =>
    (Finset.mem_filter.mp hx).2.trans (Finset.mem_filter.mp hy).2.symm⟩

private theorem routeInConnectedShore {B : Finset (Fin G.n)} {x y : Fin G.n}
    (cs : ∀ Z : Finset (Fin G.n), Z.card ≤ 1 → Joined G (B \ Z))
    (hx : 2 ≤ (G.neighbours x ∩ B).card) (hy : 2 ≤ (G.neighbours y ∩ B).card) :
    RoutedPair G B x y := by
  intro Z zsize
  have survivor (v : Fin G.n) (h : 2 ≤ (G.neighbours v ∩ B).card) :
      ∃ u ∈ B \ Z, G.graph.Adj v u := by
    have no : ¬G.neighbours v ∩ B ⊆ Z := fun sub => by have := Finset.card_le_card sub; omega
    obtain ⟨u,mem,nz⟩ := Finset.not_subset.mp no
    obtain ⟨edge,ub⟩ := Finset.mem_inter.mp mem
    exact ⟨_,Finset.mem_sdiff.mpr ⟨ub,nz⟩,(mem_neighbours _ _ _).mp edge⟩
  obtain ⟨u,hu,eu⟩ := survivor x hx
  obtain ⟨v,hv,ev⟩ := survivor y hy
  exact ⟨u,hu,v,hv,eu,ev,cs Z zsize u hu v hv⟩

/-- In either balanced configuration, one of the two shores routes a missing
pair even after deletion of an arbitrary single interior vertex. -/
theorem balancedRoute (P : FiveCut G) {d : ℤ} (bc : BalancedCase P d)
    (five : KConnected 5 G) (proper : ∀ b, (P.openSide b).Nonempty) :
    ∃ b : Bool, ∃ x ∈ rootSet P.roots, ∃ y ∈ rootSet P.roots,
      x ≠ y ∧ ¬G.graph.Adj x y ∧ RoutedPair G (P.openSide b) x y := by
  classical
  obtain ⟨c,hc⟩ := balancedColoring P bc
  let S := rootSet P.roots
  let col (x : Fin G.n) := if h : ∃ i, P.roots i = x then c (Classical.choose h) else false
  have lift (i : Fin 5) : col (P.roots i) = c i := by
    dsimp [col]; rw [dif_pos ⟨i,rfl⟩]
    exact congrArg c (P.roots.injective (Classical.choose_spec (show ∃ k, P.roots k = P.roots i from ⟨i,rfl⟩)))
  have apart (x : Fin G.n) (hx : x ∈ S) (y : Fin G.n) (hy : y ∈ S)
      (same : col x = col y) : ¬G.graph.Adj x y := by
    obtain ⟨i,rfl⟩ := (mem_roots _ _).mp hx
    obtain ⟨j,rfl⟩ := (mem_roots _ _).mp hy
    by_cases h : i = j
    · subst j; exact G.graph.loopless _
    · exact hc i j h (by simpa only [lift] using same)
  have pattern (U : Finset (Fin G.n)) (sub : U ⊆ S) (size : 3 ≤ U.card) :
      ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧ ¬G.graph.Adj x y := by
    apply Classical.byContradiction
    intro h
    have inj : Set.InjOn col (↑U : Set (Fin G.n)) := by
      intro x hx y hy same
      by_contra diff
      exact h ⟨x,hx,y,hy,diff,apart x (sub hx) y (sub hy) same⟩
    have card := Finset.card_image_of_injOn inj
    have le := Finset.card_le_univ (U.image col)
    simp only [Fintype.card_bool,card] at le
    omega
  apply Classical.byContradiction
  intro no
  have cs (b : Bool) (Z : Finset (Fin G.n)) (zsize : Z.card ≤ 1) : Joined G (P.openSide b \ Z) := by
    by_contra bad
    exact no ⟨b,disconnectedRoute P b five (proper _) Z zsize bad pattern⟩
  obtain ⟨T,subT,t3,same⟩ := colorClass (roots_card P.roots) col
  let H (b : Bool) := T.filter (fun w => 2 ≤ (G.neighbours w ∩ P.openSide b).card)
  have few (b : Bool) : (H b).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro x hx y hy
    by_contra diff
    obtain ⟨xt,hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨yt,hy⟩ := Finset.mem_filter.mp hy
    exact no ⟨b,x,subT xt,y,subT yt,diff,apart x (subT xt) y (subT yt) (same x xt y yt),
      routeInConnectedShore (cs b) hx hy⟩
  have spare : ¬T ⊆ H false ∪ H true := by
    intro sub
    have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
    have := few false; have := few true; omega
  obtain ⟨x,xt,xh⟩ := Finset.not_subset.mp spare
  have low (b : Bool) : (G.neighbours x ∩ P.openSide b).card ≤ 1 := by
    by_contra! h
    have mem : x ∈ H b := Finset.mem_filter.mpr ⟨xt,by omega⟩
    cases b
    · exact xh (Finset.mem_union_left _ mem)
    · exact xh (Finset.mem_union_right _ mem)
  have rest : (S \ T).card + T.card = S.card := Finset.card_sdiff_add_card_eq_card subT
  have ssize : S.card = 5 := roots_card _
  have cover : G.neighbours x ⊆ ((S \ T) ∪ (G.neighbours x ∩ P.openSide false)) ∪
      (G.neighbours x ∩ P.openSide true) := by
    intro y hy
    cases h : P.region y with
    | separator =>
      have ys : y ∈ S := by change y ∈ rootSet P.roots; rw [← P.labels]; exact (FragmentEnd.mem_part _ _ _).mpr h
      exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_sdiff.mpr
        ⟨ys,fun yt => apart x (subT xt) y ys (same x xt y yt) ((mem_neighbours _ _ _).mp hy)⟩))
    | shore b =>
      have mem : y ∈ P.openSide b := (FragmentEnd.mem_part _ _ _).mpr h
      cases b
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy,mem⟩))
      · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hy,mem⟩)
  have n := (Finset.card_le_card cover).trans (Finset.card_union_le _ _)
  have n' := Finset.card_union_le (S \ T) (G.neighbours x ∩ P.openSide false)
  have lo := degree_of_connected five x
  rw [card_neighbours] at n
  have := low false; have := low true; omega

end C21.Graph.FiveConn
