import C21.HelperContraction
import C21.HelperWeighted

/-! Rooted edge contraction and the five-fragment blocking a light contraction. -/

namespace C21.Graph.HelperContraction

open RootedSeparation HelperReductions

variable {G : Graph} {x y : Fin G.n} (e : G.graph.Adj x y)
variable {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}

/-- Root--root edges created by folding a nonroot into a root do not count in
the rooted density. Their loss is included in the completed common-neighbour count. -/
theorem incidentCountExact (side : Side G r A) (hx : x ∈ A) :
    G.incident A = (edgeContraction e).incident (openSide e A) + 1 +
      (rootCompletion G r).trianglesOn x y := by
  classical
  let Q := rootCompletion G r
  let common := Finset.univ.filter (fun z => Q.graph.Adj x z ∧ Q.graph.Adj y z)
  let removed := insert s(x,y) (common.image (fun z => s(x,z)))
  let I := incidentEdges G.graph A
  let J := incidentEdges (edgeContraction e).graph (openSide e A)
  let kept := I \ removed
  have adjacent {a b} (h : s(a,b) ∈ kept) : G.graph.Adj a b :=
    ((mem_incidentEdges _ _ _).mp (Finset.mem_sdiff.mp h).1).1
  have mainRemoved : s(x,y) ∉ kept := fun h =>
    (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_self _ _)
  have duplicate {z} (h : s(x,z) ∈ kept) (other : Q.graph.Adj y z) : False := by
    have hz : z ∈ common := Finset.mem_filter.mpr ⟨Finset.mem_univ _,Or.inl (adjacent h),other⟩
    exact (Finset.mem_sdiff.mp h).2 (Finset.mem_insert_of_mem (Finset.mem_image.mpr ⟨z,hz,rfl⟩))
  have conflict {b d} (hb : s(x,b) ∈ kept) (hd : s(y,d) ∈ kept) (same : (proj e) b = (proj e) d) : False := by
    rcases HelperContraction.same e same with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact duplicate hb (.inl (adjacent hd))
    · exact (adjacent hb).ne rfl
    · exact mainRemoved hb
  have aligned {a b c d} (h : s(a,b) ∈ kept) (h' : s(c,d) ∈ kept)
      (ac : (proj e) a = (proj e) c) (bd : (proj e) b = (proj e) d) : a = c := by
    rcases same e ac with e | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact e
    · exact (conflict h h' bd).elim
    · exact (conflict h' h bd.symm).elim
  have ordered {a b c d} (h : s(a,b) ∈ kept) (h' : s(c,d) ∈ kept)
      (ac : (proj e) a = (proj e) c) (bd : (proj e) b = (proj e) d) : s(a,b) = s(c,d) := by
    refine Sym2.eq_iff.mpr (.inl ⟨aligned h h' ac bd,?_⟩)
    exact aligned (Sym2.eq_swap ▸ h) (Sym2.eq_swap ▸ h') bd ac
  have map_into : ∀ f ∈ kept, Sym2.map (proj e) f ∈ J := by
    intro f
    induction f using Sym2.ind with
    | _ a b =>
      intro h
      apply (mem_incidentEdges _ _ _).mpr
      have ne : (proj e) a ≠ (proj e) b := by
        intro eq
        rcases same e eq with rfl | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (adjacent h).ne rfl
        · exact mainRemoved h
        · exact mainRemoved (Sym2.eq_swap ▸ h)
      refine ⟨(adj e _ _).mpr ⟨ne,a,b,rfl,rfl,adjacent h⟩,?_⟩
      obtain ⟨_,z,hz,ends⟩ := (mem_incidentEdges _ _ _).mp (Finset.mem_sdiff.mp h).1
      have touch (a b : Fin G.n) (h : s(a,b) ∈ kept) (ha : a ∈ A) :
          proj e a ∈ openSide e A ∨ proj e b ∈ openSide e A := by
        by_cases ax : a = x
        · subst a
          by_cases ya : y ∈ A
          · exact .inl ((mem_openSide _ _ _).mpr (by rwa [folded e,rep_proj e e.ne.symm]))
          have edge := adjacent h
          have bx : b ≠ x := edge.ne.symm
          by_cases ba : b ∈ A
          · exact .inr ((mem_openSide _ _ _).mpr (by rwa [rep_proj e bx]))
          have yr := side.boundary ((mem_vertexBoundary _ _ _).mpr ⟨ya,x,hx,e⟩)
          have br := side.boundary ((mem_vertexBoundary _ _ _).mpr ⟨ba,x,hx,edge⟩)
          exact (duplicate h (.inr ⟨yr,br,fun eq => mainRemoved (by rwa [eq])⟩)).elim
        · exact .inl ((mem_openSide _ _ _).mpr (by rwa [rep_proj e ax]))
      have hit : proj e a ∈ openSide e A ∨ proj e b ∈ openSide e A := by
        rcases Sym2.mem_iff.mp ends with rfl | rfl
        · exact touch _ _ h hz
        · exact (touch _ _ (Sym2.eq_swap ▸ h) hz).symm
      rcases hit with h | h
      · exact ⟨_,h,Sym2.mem_mk_left _ _⟩
      · exact ⟨_,h,Sym2.mem_mk_right _ _⟩
  have inj : (kept : Set (Sym2 (Fin G.n))).InjOn (Sym2.map (proj e)) := by
    intro f
    induction f using Sym2.ind with
    | _ a b =>
      intro h f
      induction f using Sym2.ind with
      | _ c d =>
        intro h' eq
        rcases Sym2.eq_iff.mp eq with ⟨ac,bd⟩ | ⟨ad,bc⟩
        · exact ordered h h' ac bd
        · exact (ordered h (Sym2.eq_swap ▸ h') ad bc).trans Sym2.eq_swap
  have fixed : Function.Injective (fun z : Fin G.n => s(x,z)) := by
    intro a b eq
    rcases Sym2.eq_iff.mp eq with eq | eq
    · exact eq.2
    · exact eq.2.trans eq.1
  have removedAt {f} (hf : f ∈ removed) : x ∈ f := by
    rcases Finset.mem_insert.mp hf with rfl | h
    · exact Sym2.mem_mk_left _ _
    · obtain ⟨z,_,rfl⟩ := Finset.mem_image.mp h
      exact Sym2.mem_mk_left _ _
  -- In a quotient edge, first try the two surviving representatives.
  -- This lift cannot have been discarded because neither endpoint is x.
  let B := openSide e A
  let Lifts (i j : Fin (edgeContraction e).n) := ∃ f ∈ kept, Sym2.map (proj e) f = s(i,j)
  have direct {i j} (h : G.graph.Adj (rep e i) (rep e j)) (touch : i ∈ B ∨ j ∈ B) :
      Lifts i j := by
    refine ⟨s(rep e i,rep e j),Finset.mem_sdiff.mpr ⟨(mem_incidentEdges _ _ _).mpr ⟨h,?_⟩,?_⟩,?_⟩
    · rcases touch with t | t
      · exact ⟨rep e i,(mem_openSide _ _ _).mp t,Sym2.mem_mk_left _ _⟩
      · exact ⟨rep e j,(mem_openSide _ _ _).mp t,Sym2.mem_mk_right _ _⟩
    · intro rem
      exact (Sym2.mem_iff.mp (removedAt rem)).elim (rep_ne e i ∘ Eq.symm) (rep_ne e j ∘ Eq.symm)
    · change s(proj e (rep e i),proj e (rep e j)) = s(i,j)
      rw [proj_rep,proj_rep]
  have viaFold {i j} (hi : rep e i = y) (ne : i ≠ j) (xb : G.graph.Adj x (rep e j))
      (touch : i ∈ B ∨ j ∈ B) : Lifts i j := by
    by_cases real : G.graph.Adj y (rep e j)
    · exact direct (i := i) (j := j) (by rwa [hi]) touch
    have notCommon : ¬Q.graph.Adj y (rep (G := G) e j) := by
      rintro (h | ⟨yr,br,_⟩)
      · exact real h
      · rcases touch with t | t
        · exact Finset.disjoint_left.mp side.disjoint ((mem_openSide e A i).mp t) (by rwa [hi])
        · exact Finset.disjoint_left.mp side.disjoint ((mem_openSide _ _ _).mp t) br
    have xi : proj e x = i := (folded e).trans ((congrArg (proj e) hi.symm).trans (proj_rep e i))
    refine ⟨s(x,rep e j),Finset.mem_sdiff.mpr ⟨(mem_incidentEdges _ _ _).mpr
      ⟨xb,x,hx,Sym2.mem_mk_left _ _⟩,?_⟩,?_⟩
    · intro rem
      rcases Finset.mem_insert.mp rem with eq | h
      · have by' := fixed eq
        exact ne ((proj_rep e i).symm.trans ((congrArg (proj e) (hi.trans by'.symm)).trans (proj_rep e j)))
      · obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp h
        exact notCommon ((fixed eq) ▸ (Finset.mem_filter.mp hz).2.2)
    · change s(proj e x,proj e (rep e j)) = s(i,j)
      rw [xi,proj_rep]
  have onto : J ⊆ kept.image (Sym2.map (proj e)) := by
    intro f
    induction f using Sym2.ind with
    | _ i j =>
      intro hf
      obtain ⟨edge,w,hw,hit⟩ := (mem_incidentEdges _ _ _).mp hf
      have h : (edgeContraction e).graph.Adj i j := edge
      have touch : i ∈ B ∨ j ∈ B := by
        rcases Sym2.mem_iff.mp hit with rfl | rfl
        · exact .inl hw
        · exact .inr hw
      apply Finset.mem_image.mpr
      rcases rep_adj e h with old | ⟨yi,xb⟩ | ⟨yj,ax⟩
      · exact direct old touch
      · exact viaFold yi h.ne xb touch
      · obtain ⟨g,hg,eq⟩ := viaFold yj h.ne.symm ax.symm touch.symm
        exact ⟨g,hg,eq.trans Sym2.eq_swap⟩
  have keq : kept.image (Sym2.map (proj e)) = J :=
    Finset.Subset.antisymm (Finset.image_subset_iff.mpr map_into) onto
  have kCard : kept.card = J.card :=
    (Finset.card_image_of_injOn inj).symm.trans (congrArg Finset.card keq)
  have lossSub : removed ⊆ I := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | h
    · exact (mem_incidentEdges _ _ _).mpr ⟨e,x,hx,Sym2.mem_mk_left _ _⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      have xz : Q.graph.Adj x z := (Finset.mem_filter.mp hz).2.1
      exact (mem_incidentEdges _ _ _).mpr ⟨xz.elim id
        (fun hr => (Finset.disjoint_left.mp side.disjoint hx hr.1).elim),x,hx,Sym2.mem_mk_left _ _⟩
  have noLoop : s(x,y) ∉ common.image (fun z => s(x,z)) := by
    intro h
    obtain ⟨z,hz,eq⟩ := Finset.mem_image.mp h
    exact ((Finset.mem_filter.mp hz).2.2 : Q.graph.Adj y z).ne (fixed eq).symm
  have rCard : removed.card = common.card + 1 := by
    dsimp only [removed]
    rw [Finset.card_insert_of_not_mem noLoop,Finset.card_image_of_injective _ fixed]
  have count := Finset.card_sdiff_add_card_eq_card lossSub
  change kept.card + removed.card = I.card at count
  change I.card = J.card + 1 + common.card
  omega

/-- The exact rooted contraction-density identity, including the case where
one endpoint is a root. -/
theorem contractionDensity (side : Side G r A) (hx : x ∈ A) :
    density (edgeContraction e) (openSide e A) =
      density G A + 3 - (rootCompletion G r).trianglesOn x y := by
  have count := incidentCountExact e side hx
  have size := openSide_card e hx
  unfold density
  omega

theorem densityBound (side : Side G r A) (hx : x ∈ A) :
    density G A + 3 - (rootCompletion G r).trianglesOn x y ≤
      density (edgeContraction e) (openSide e A) :=
  (contractionDensity e side hx).ge

/-- In a minimum counterexample a low-triangle edge has a contraction that
fails lightness. The proof lifts a hypothetical helper model with all labels. -/
theorem notLightContraction (min : Minimal G r A) (hx : x ∈ A)
    (few : (rootCompletion G r).trianglesOn x y ≤ 3) :
    ¬Light (edgeContraction e) (openSide e A) := by
  intro light
  have side := min.1.1
  have density := densityBound e side hx
  have dense := min.1.2.2.1
  have size := openSide_card e hx
  obtain ⟨model⟩ := sideMinor e side hx
  exact min.2 _ _ _ (.inl (by omega)) ⟨rootedSide e side hx,light,by omega,
    fun h => min.1.2.2.2 (model.lift h)⟩

include e in
/-- Lemma 4.4. The lifted witness is a strict root-free subset, retains the
five boundary vertices, has density one, and avoids all common neighbours. -/
theorem blocker (min : Minimal G r A) (hx : x ∈ A)
    (internal : ∀ U ⊆ A, U.Nonempty → 5 ≤ (G.boundary U).card)
    (low : ∀ U ⊂ A, (G.boundary U).card = 5 → density G U ≤ 1)
    (few : (rootCompletion G r).trianglesOn x y ≤ 3) :
    ∃ T ⊂ A, T.Nonempty ∧ (G.boundary T).card = 5 ∧ x ∈ G.boundary T ∧
      y ∈ G.boundary T ∧ density G T = 1 ∧
      ∀ w ∈ T, G.graph.Adj x w → ¬G.graph.Adj y w := by
  classical
  have bad := notLightContraction e min hx few
  unfold Light at bad
  push_neg at bad
  obtain ⟨Z,sub,small,pos⟩ := bad
  have nonempty : Z.Nonempty := by
    rcases Z.eq_empty_or_nonempty with rfl | h
    · simp [density,incidentCount,incidentEdges] at pos
    · exact h
  obtain ⟨strict,card,bd,xb,yb⟩ := liftShore e hx internal sub nonempty small
  have upper := low _ strict bd
  have count := incidentLift e Z
  refine ⟨pre e Z,strict,?_,bd,xb,yb,?_,?_⟩
  · obtain ⟨i,hi⟩ := nonempty
    exact ⟨rep e i,by simpa using hi⟩
  · unfold density at *
    omega
  · intro w hw xw yw
    have := count.2 w hw xw yw
    unfold density at *
    omega

end C21.Graph.HelperContraction

#print axioms C21.Graph.HelperContraction.contractionDensity
#print axioms C21.Graph.HelperContraction.densityBound
#print axioms C21.Graph.HelperContraction.blocker
