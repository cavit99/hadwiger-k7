import C21.Linkage
import C21.RootedSeparation
import C21.HelperIsolatorPatterns

/-! Link an isolating boundary to the roots of a helper model carried by a
smaller shore. All paths stay outside the smaller open shore. -/

namespace C21.Graph.HelperIsolator

open RootedSeparation Linkage

variable {G : Graph}

private theorem closedNeighbour {E : Finset (Fin G.n)} {x y : Fin G.n}
    (hx : x ∈ E) (e : G.graph.Adj x y) : y ∈ E ∪ G.boundary E := by
  by_cases he : y ∈ E
  · exact Finset.mem_union_left _ he
  · exact Finset.mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨he,x,hx,e⟩)

/-- If every intermediate shore has boundary at least k, the boundary
vertices of the outer shore admit k disjoint paths to the inner boundary. -/
theorem boundaryLinkage (U E T : Finset (Fin G.n)) (sub : U ⊆ E)
    (dis : Disjoint E T) (out : G.boundary E ⊆ T) (k : ℕ)
    (lower : ∀ D, U ⊆ D → D ⊆ E → k ≤ (G.boundary D).card) :
    ∃ P : Packing G.graph ((E ∪ T) \ U) T (G.boundary U) k,
      ∀ i, Trimmed (P.route i) T (G.boundary U) := by
  classical
  let W := (E ∪ T) \ U
  have close {x y : Fin G.n} (hx : x ∈ E) (e : G.graph.Adj x y) : y ∈ E ∪ T :=
    (Finset.union_subset_union_right out) (closedNeighbour hx e)
  have source : T ⊆ W := fun x hx => Finset.mem_sdiff.mpr
    ⟨Finset.mem_union_right _ hx,fun h => Finset.disjoint_left.mp dis (sub h) hx⟩
  have target : G.boundary U ⊆ W := by
    intro y hy
    obtain ⟨outside,x,hx,e⟩ := (mem_vertexBoundary _ _ _).mp hy
    exact Finset.mem_sdiff.mpr ⟨close (sub hx) e,outside⟩
  apply menger_paths _ _ _ _ _ source target
  intro L R c
  let D := U ∪ (R \ L)
  have su : U ⊆ D := Finset.subset_union_left
  have de : D ⊆ E := by
    intro x hx
    rcases Finset.mem_union.mp hx with hu | hr
    · exact sub hu
    obtain ⟨xr,xl⟩ := Finset.mem_sdiff.mp hr
    have hw : x ∈ W := c.cover ▸ Finset.mem_union_right L xr
    exact (Finset.mem_union.mp (Finset.mem_sdiff.mp hw).1).resolve_right (fun t => xl (c.source t))
  apply (lower D su de).trans (Finset.card_le_card ?_)
  intro y hy
  obtain ⟨outside,x,hx,e⟩ := (mem_vertexBoundary _ _ _).mp hy
  have yu : y ∉ U := fun h => outside (su h)
  have yw : y ∈ W := Finset.mem_sdiff.mpr ⟨close (de hx) e,yu⟩
  have yr : y ∈ R := by
    rcases Finset.mem_union.mp hx with hu | hr
    · exact c.target ((mem_vertexBoundary _ _ _).mpr ⟨yu,x,hu,e⟩)
    obtain ⟨xr,xl⟩ := Finset.mem_sdiff.mp hr
    by_contra yn
    exact c.noCross y ((Finset.mem_union.mp (c.cover.symm ▸ yw)).resolve_right yn) yn x xr xl e.symm
  exact Finset.mem_inter.mpr ⟨by
    by_contra yn
    exact outside (Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨yr,yn⟩)),yr⟩

/-- Extend root bags along disjoint paths meeting the old side only at
their prescribed terminal vertices. Unused bags are retained. -/
theorem attachPaths {U E T S : Finset (Fin G.n)} (sub : U ⊆ E)
    (closed : S ⊆ E ∪ T) {k : ℕ} (P : Packing G.graph ((E ∪ T) \ U) T S k)
    (trim : ∀ i, Trimmed (P.route i) T S) {s : Fin 5 ↪ Fin G.n}
    (inside : rootSet s ⊆ S) (f : Fin k → Fin 5)
    (ends : ∀ i, (P.route i).finish = s (f i)) {a b : Fin 7}
    (M : RootedModel (helperGraph a b) G s U rootSlot) :
    ∃ N : Model (helperGraph a b) G.graph,
      (∀ i, N.bag (rootSlot (f i)) (P.route i).start) ∧
      (∀ j x, N.bag j x → x ∈ E ∪ T) := by
  let bag j x := M.bag j x ∨ ∃ i, rootSlot (f i) = j ∧ (P.route i).visits x
  have atEnd (i) : M.bag (rootSlot (f i)) (P.route i).finish := ends i ▸ M.rooted _
  have meet {j x i} (hx : M.bag j x) (visit : (P.route i).visits x) : j = rootSlot (f i) := by
    have outer := Finset.mem_sdiff.mp (P.support i x visit)
    have t := inside ((M.support j x hx).resolve_left outer.2)
    exact M.exclusive hx ((trim i).last x visit t ▸ atEnd i)
  have glued {j x} (hx : bag j x) : ∃ y, M.bag j y ∧ Within G.graph (bag j) x y := by
    rcases hx with h | ⟨i,rfl,h⟩
    · exact ⟨x,h,.refl (.inl h)⟩
    · have p := (walkWithin (P.route i).walk x h).reverse.trans
        (walkWithin (P.route i).walk _ (P.route i).walk.end_mem_support)
      exact ⟨_,atEnd i,p.mono (fun _ h => Or.inr ⟨i,rfl,h⟩)⟩
  refine ⟨{ bag := bag, inhabited := ?_, exclusive := ?_, connected := ?_, contact := ?_ },?_,?_⟩
  · intro j
    obtain ⟨x,h⟩ := M.inhabited j
    exact ⟨x,.inl h⟩
  · rintro i j x (hx|⟨l,rfl,hx⟩) (hy|⟨m,rfl,hy⟩)
    · exact M.exclusive hx hy
    · exact meet hx hy
    · exact (meet hy hx).symm
    · exact congrArg (fun i => rootSlot (f i)) (P.exclusive _ _ x hx hy)
  · intro j x y hx hy
    obtain ⟨u,hu,pu⟩ := glued hx
    obtain ⟨v,hv,pv⟩ := glued hy
    exact (pu.trans ((M.connected hu hv).mono (fun _ h => Or.inl h))).trans pv.reverse
  · intro i j edge
    obtain ⟨x,y,hx,hy,e⟩ := M.contact edge
    exact ⟨x,y,.inl hx,.inl hy,e⟩
  · exact fun i => Or.inr ⟨i,rfl,(P.route i).walk.start_mem_support⟩
  · rintro j x (hx | ⟨i,_,hx⟩)
    · exact (M.support j x hx).elim (fun h => Finset.mem_union_left _ (sub h)) (fun h => closed (inside h))
    · exact (Finset.mem_sdiff.mp (P.support _ x hx)).1

private def relabel (p : Equiv.Perm (Fin 5)) (i : Fin 7) : Fin 7 :=
  if h : i.val < 5 then rootSlot (p ⟨i.val,h⟩) else i

@[simp] private theorem relabel_root (p : Equiv.Perm (Fin 5)) (i : Fin 5) :
    relabel p (rootSlot i) = rootSlot (p i) := by simp [relabel,rootSlot,i.isLt]

private theorem relabel_inv (p : Equiv.Perm (Fin 5)) (i : Fin 7) :
    relabel p.symm (relabel p i) = i := by
  by_cases h : i.val < 5
  · change relabel p.symm (relabel p (rootSlot ⟨i.val,h⟩)) = _
    simp
    rfl
  · simp [relabel,h]

private noncomputable def permSlots (p : Equiv.Perm (Fin 5)) : Equiv.Perm (Fin 7) where
  toFun := relabel p
  invFun := relabel p.symm
  left_inv := relabel_inv p
  right_inv := relabel_inv p.symm

/-- A permutation of the five root labels permutes the omitted pair as well. -/
theorem permuteHelpers {r s : Fin 5 ↪ Fin G.n} {U : Finset (Fin G.n)} {a b : Fin 7}
    (p : Equiv.Perm (Fin 5)) (labs : ∀ i, s i = r (p i)) (ne : a ≠ b)
    (M : RootedModel (helperGraph a b) G r U rootSlot) :
    ∃ a' b', a' ≠ b' ∧ Nonempty (RootedModel (helperGraph a' b') G s U rootSlot) := by
  let q := permSlots p
  have helper (i : Fin 7) (hi : 5 ≤ i.val) : q i = i := by
    change relabel p i = i
    simp [relabel,show ¬ i.val < 5 by omega]
  refine ⟨q.symm a,q.symm b,q.symm.injective.ne ne,⟨{
    bag := fun i x => M.bag (q i) x
    inhabited := fun i => M.inhabited _
    connected := M.connected
    exclusive := fun hx hy => q.injective (M.exclusive hx hy)
    contact := ?_
    rooted := ?_
    support := ?_ }⟩⟩
  · intro i j edge
    apply M.contact
    refine ⟨⟨q.injective.ne edge.1.1,?_⟩,?_⟩
    · rintro (⟨ii,jj⟩ | ⟨ii,jj⟩)
      · exact edge.1.2 (.inl ⟨q.apply_eq_iff_eq_symm_apply.mp ii,q.apply_eq_iff_eq_symm_apply.mp jj⟩)
      · exact edge.1.2 (.inr ⟨q.apply_eq_iff_eq_symm_apply.mp ii,q.apply_eq_iff_eq_symm_apply.mp jj⟩)
    · rcases edge.2 with h | h
      · exact .inl (by rwa [helper i h])
      · exact .inr (by rwa [helper j h])
  · intro i
    change M.bag (relabel p (rootSlot i)) (s i)
    rw [relabel_root,labs]
    exact M.rooted _
  · intro i x hx
    rcases M.support _ _ hx with h | h
    · exact .inl h
    · obtain ⟨j,rfl⟩ := (mem_roots _ _).mp h
      exact .inr ((mem_roots _ _).mpr ⟨p.symm j,by simp [labs]⟩)

private theorem chooseLabels (S : Finset (Fin G.n)) {k : ℕ} (small : k ≤ 5) (size : 5 ≤ S.card)
    (g : Fin k ↪ Fin G.n) (hg : ∀ i, g i ∈ S) :
    ∃ (s : Fin 5 ↪ Fin G.n) (f : Fin k ↪ Fin 5),
      rootSet s ⊆ S ∧ ∀ i, g i = s (f i) := by
  classical
  let used := Finset.univ.image g
  have subset : used ⊆ S := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
    exact hg i
  have count : used.card = k := by simp [used,Finset.card_image_of_injective _ g.injective]
  obtain ⟨B,ub,bs,bc⟩ := Finset.exists_subsuperset_card_eq subset (count ▸ small) size
  let p : Fin 5 ≃ ↥B := Fintype.equivOfCardEq (by simp [bc])
  let s := p.toEmbedding.trans (Function.Embedding.subtype _)
  have grow (i) : g i ∈ B := ub (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  let f (i) := p.symm ⟨g i,grow i⟩
  have endLabel (i) : g i = s (f i) := by simp [f,s]
  refine ⟨s,⟨f,fun i j eq => g.injective ((endLabel _).trans ((congrArg s eq).trans (endLabel _).symm))⟩,?_,endLabel⟩
  intro x hx
  obtain ⟨i,rfl⟩ := (mem_roots _ _).mp hx
  exact bs (p i).property

/-- A shore has a two-helper model at each selection of five boundary
vertices. At order five this is precisely a model with freely permutable labels. -/
def BoundaryHelpers (G : Graph) (U : Finset (Fin G.n)) : Prop :=
  ∀ s : Fin 5 ↪ Fin G.n, rootSet s ⊆ G.boundary U →
    ∃ a b, a ≠ b ∧ Nonempty (RootedModel (helperGraph a b) G s U rootSlot)

theorem boundaryHelpers_of_five {U : Finset (Fin G.n)} {r : Fin 5 ↪ Fin G.n}
    (roots : rootSet r = G.boundary U) {a b : Fin 7} (ne : a ≠ b)
    (M : RootedModel (helperGraph a b) G r U rootSlot) : BoundaryHelpers G U := by
  classical
  intro s hs
  have sub : rootSet s ⊆ rootSet r := roots ▸ hs
  choose f hf using fun i : Fin 5 => (mem_roots _ _).mp (sub ((mem_roots _ _).mpr ⟨i,rfl⟩))
  have inj : Function.Injective f := fun i j eq => s.injective ((hf i).symm.trans ((congrArg r eq).trans (hf j)))
  let p := Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj)
  exact permuteHelpers p (fun i => (hf i).symm) ne M

private theorem twoInterior {U : Finset (Fin G.n)} {s : Fin 5 ↪ Fin G.n} {a b : Fin 7}
    (M : RootedModel (helperGraph a b) G s U rootSlot) : 2 ≤ U.card := by
  classical
  have interior {i x} (h : 5 ≤ i.val) (hx : M.bag i x) : x ∈ U := by
    apply (M.support i x hx).resolve_right
    intro root
    obtain ⟨j,rfl⟩ := (mem_roots _ _).mp root
    have eq := congrArg Fin.val (M.exclusive hx (M.rooted j))
    change i.val = j.val at eq
    omega
  obtain ⟨x,hx⟩ := M.inhabited 5
  obtain ⟨y,hy⟩ := M.inhabited 6
  have ne : x ≠ y := fun eq => (by decide : (5 : Fin 7) ≠ 6) (M.exclusive hx (eq ▸ hy))
  have sub : ({x,y} : Finset (Fin G.n)) ⊆ U := by
    simpa only [Finset.insert_subset_iff,Finset.singleton_subset_iff] using
      And.intro (interior (by decide) hx) (interior (by decide) hy)
  simpa [ne] using Finset.card_le_card sub

/-- Pull a local helper model to all the vertices of an isolating boundary.
The injection records which of the five root bags each path reaches. -/
private theorem pullToBoundary {U E T : Finset (Fin G.n)}
    (sub : U ⊆ E) (dis : Disjoint E T) (out : G.boundary E ⊆ T)
    (size : 5 ≤ (G.boundary U).card) (small : T.card ≤ 5) (loc : BoundaryHelpers G U)
    (minimal : ∀ D, U ⊆ D → D ⊆ E → T.card ≤ (G.boundary D).card) :
    ∃ (a b : Fin 7) (N : Model (helperGraph a b) G.graph) (f : ↥T ↪ Fin 5),
      a ≠ b ∧ 2 ≤ U.card ∧ (∀ t : ↥T, N.bag (rootSlot (f t)) t.val) ∧
        (∀ j x, N.bag j x → x ∈ E ∪ T) := by
  classical
  obtain ⟨P,tr⟩ := boundaryLinkage U E T sub dis out T.card minimal
  let g : Fin T.card ↪ Fin G.n := ⟨fun i => (P.route i).finish,fun i j eq =>
    P.exclusive _ _ _ (P.route i).walk.end_mem_support (by change (P.route i).finish = (P.route j).finish at eq; rw [eq]; exact (P.route j).walk.end_mem_support)⟩
  obtain ⟨s,f,ss,ends⟩ := chooseLabels _ small size g P.target
  obtain ⟨a,b,ne,⟨M⟩⟩ := loc s ss
  have closed : G.boundary U ⊆ E ∪ T := by
    intro x hx
    obtain ⟨_,y,hy,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    exact Finset.union_subset_union_right out (closedNeighbour (sub hy) e)
  obtain ⟨N,starts,supp⟩ := attachPaths sub closed P tr ss f ends M
  choose j hj using fun t : ↥T => P.start_covers rfl t.val t.property
  have ji : Function.Injective j := fun i l eq => Subtype.ext ((hj i).symm.trans
    ((congrArg (fun m => (P.route m).start) eq).trans (hj l)))
  exact ⟨a,b,N,(⟨j,ji⟩ : ↥T ↪ Fin T.card).trans f,ne,twoInterior M,
    fun t => hj t ▸ starts (j t),supp⟩

/-- The five-root isolator. A model on every five-element selection from the
inner boundary either reaches the five prescribed roots or lies inside a
reducible root-free fragment of the original graph. -/
theorem fiveRootIsolator {A U : Finset (Fin G.n)} {r : Fin 5 ↪ Fin G.n}
    (side : Side G r A) (light : Light G A) (sub : U ⊆ A)
    (size : 5 ≤ (G.boundary U).card) (loc : BoundaryHelpers G U) :
    (∃ a b, a ≠ b ∧ Nonempty (RootedModel (helperGraph a b) G r A rootSlot)) ∨
      ∃ E ⊆ A, U ⊆ E ∧ LocallyReducible G E := by
  classical
  let choices := A.powerset.filter (fun D => U ⊆ D)
  have mem (D) : D ∈ choices ↔ D ⊆ A ∧ U ⊆ D := by simp [choices]
  obtain ⟨E,hE,least⟩ := Finset.exists_min_image choices (fun D => (G.boundary D).card)
    ⟨U,(mem _).mpr ⟨sub,Finset.Subset.rfl⟩⟩
  obtain ⟨ea,ue⟩ := (mem E).mp hE
  let T := G.boundary E
  by_cases small : T.card ≤ 4
  · right
    obtain ⟨a,b,N,f,_,two,rooted,supp⟩ := pullToBoundary ue
      (Finset.disjoint_left.mpr (fun {x} he ht => ((mem_vertexBoundary _ _ _).mp ht).1 he))
      (show G.boundary E ⊆ T from Finset.Subset.rfl) size (by change T.card ≤ 5; omega) loc
      (fun D ud de => least D ((mem D).mpr ⟨de.trans ea,ud⟩))
    have etwo := two.trans (Finset.card_le_card ue)
    refine ⟨E,ea,ue,Finset.card_pos.mp (by omega),small,light E ea small,?_⟩
    by_cases three : T.card ≤ 3
    · left
      let e : Fin T.card ≃ ↥T := Fintype.equivOfCardEq (by simp)
      obtain ⟨K,rk⟩ := restrictClique three (e.toEmbedding.trans f) a b
      let KM := K.comp N
      refine ⟨{ bag := fun t x => KM.bag (e.symm t) x
                inhabited := fun t => KM.inhabited _
                exclusive := fun hx hy => e.symm.injective (KM.exclusive hx hy)
                connected := KM.connected
                contact := fun {i j} ne => KM.contact (show (⊤ : SimpleGraph (Fin T.card)).Adj _ _ from
                  e.symm.injective.ne ne)
                rooted := ?_
                support := fun i x ⟨j,_,hx⟩ => supp j x hx }⟩
      intro t
      refine ⟨rootSlot (f t),?_,rooted t⟩
      simpa using rk (e.symm t)
    · right
      have order : T.card = 4 := by omega
      let e : Fin 4 ≃ ↥T := Fintype.equivOfCardEq (by simp [order])
      obtain ⟨q,K,rk⟩ := restrictDart (e.toEmbedding.trans f) a b
      refine ⟨etwo,e.symm.trans q,⟨{ toModel := K.comp N
                                     rooted := ?_
                                     support := fun i x ⟨j,_,hx⟩ => supp j x hx }⟩⟩
      intro t
      refine ⟨rootSlot (f t),?_,rooted t⟩
      simpa using rk (e.symm t)
  · left
    let T' := rootSet r
    have sz : T'.card = 5 := roots_card _
    obtain ⟨a,b,N,f,ne,_,hr,hs⟩ := pullToBoundary sub side.disjoint side.boundary size (by omega : T'.card ≤ 5)
      loc (fun D ud da => by rw [roots_card]; have := least D ((mem D).mpr ⟨da,ud⟩); change ¬ (G.boundary E).card ≤ 4 at small; omega)
    let g (i : Fin 5) : ↥T' := ⟨r i,(mem_roots _ _).mpr ⟨i,rfl⟩⟩
    let p : Equiv.Perm (Fin 5) := Equiv.ofBijective (fun i => f (g i))
      (Finite.injective_iff_bijective.mp (fun i j eq => r.injective (congrArg Subtype.val (f.injective eq))))
    let s := p.symm.toEmbedding.trans r
    have same (j) : s j = r (p.symm j) := rfl
    have M : RootedModel (helperGraph a b) G s A rootSlot :=
      { toModel := N
        rooted := fun j => by
          have h := hr (g (p.symm j))
          change N.bag (rootSlot (p (p.symm j))) (s j) at h
          simpa using h
        support := fun j x hx => by
          rcases Finset.mem_union.mp (hs j x hx) with ax | tx
          · exact .inl ax
          · obtain ⟨i,rfl⟩ := (mem_roots _ _).mp tx
            exact .inr ((mem_roots _ _).mpr ⟨p i,by simp [same]⟩) }
    apply permuteHelpers p (fun i => by simp [same]) ne M

end C21.Graph.HelperIsolator

#print axioms C21.Graph.HelperIsolator.fiveRootIsolator
