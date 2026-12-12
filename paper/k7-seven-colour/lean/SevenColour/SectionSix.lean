import SevenColour.OpponentCount

namespace SevenColour.Opponents
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Triple Finset

variable {G : Graph} {F W : Finset (Fin G.n)}

/-- When only singletons can still be removed, Dvořák's lightness
condition follows even though five-neighbour expansion may fail. -/
theorem terminal_light (done : ∀ B, Piece G F W B → B.card ≤ 1) :
    Light (restrictTo G Fᶜ) (Fᶜ \ W) := by
  let H := restrictTo G Fᶜ
  intro Z sub small
  by_cases empty : Z = ∅
  · subst Z
    simp [density,Graph.incident,incidentCount,incidentEdges]
  have inc : G.boundary Z \ F ⊆ H.boundary Z := by
    intro v m
    obtain ⟨b,n⟩ := mem_sdiff.mp m
    obtain ⟨out,z,mz,adj⟩ := (mem_vertexBoundary _ _ _).mp b
    exact (mem_vertexBoundary _ _ _).mpr ⟨out,z,mz,adj,(mem_sdiff.mp (sub mz)).1,mem_compl.mpr n⟩
  have ne := nonempty_iff_ne_empty.mpr empty
  have one := done Z ⟨ne,sub,(card_le_card inc).trans small⟩
  have pos := card_pos.mpr ne
  obtain ⟨x,rfl⟩ := card_eq_one.mp (show Z.card = 1 by omega)
  have less : H.neighbours x ⊆ H.boundary {x} := by
    intro v m
    have edge := (mem_neighbours _ _ _).mp m
    exact (mem_vertexBoundary _ _ _).mpr
      ⟨fun a => edge.ne (mem_singleton.mp a).symm,x,mem_singleton_self _,edge⟩
  have d := (card_le_card less).trans small
  rw [card_neighbours] at d
  change density H {x} ≤ 0
  rw [density,BilightGlobal.incident_singleton_eq,card_singleton]
  omega

theorem terminal_model (dv : RootedTargets) (done : ∀ B, Piece G F W B → B.card ≤ 1)
    (total : 4 * Fᶜ.card ≤ (restrictTo G Fᶜ).edges + 10) (r : Fin 5 ↪ Fin G.n)
    (labels : rootSet (G := G) r = W) (sub : W ⊆ Fᶜ) :
    Nonempty (RootedModel (⊤ : SimpleGraph (Fin 5)) G r (Fᶜ \ rootSet r) id) := by
  subst W
  let A := Fᶜ \ rootSet (G := G) r
  have cov : A ∪ rootSet r = Fᶜ := sdiff_union_of_subset sub
  have light : Light (restrictTo G (A ∪ rootSet r)) A := by
    rw [cov]
    exact terminal_light done
  have sep : Disjoint A (rootSet (G := G) r) := sdiff_disjoint
  have budget := root_edge_budget G r A
  have count := edge_partition G sep
  have size := card_union_of_disjoint sep
  rw [cov,roots_card] at size
  obtain ⟨M⟩ := fill_missing dv (restrictTo G (A ∪ rootSet r)) r A (restrictedSide sep) light
    (by unfold density; rw [cov] at count budget ⊢; omega)
  exact ⟨liftRestricted M⟩

variable {e : Pair G} {T : Finset (Pair G)} {J : SimpleGraph (Fin G.n)}

theorem Situation.impossible (s : Situation G e T J) : False := by
  obtain ⟨L,S,st,done⟩ := s.terminal
  let H := Graph.mk G.n L
  obtain ⟨_,five,live⟩ := s.fan.labels s.three
  obtain ⟨r,labels⟩ := label_set H (roots G e T) five
  have sub := st.past.roots live
  obtain ⟨M⟩ := terminal_model (G := H) s.dv done (s.total st) r labels sub
  have keep := st.past.reserve
  have x : e.1 ∈ removed G e T := mem_union_left _ (mem_insert_self _ _)
  have y : e.2 ∈ removed G e T := mem_union_left _ (mem_insert_of_mem (mem_singleton_self _))
  obtain ⟨xy,see⟩ := s.fan.contacts s.fold
  let a : Bool → Fin G.n := fun b => if b then e.1 else e.2
  have inside (b) : a b ∈ removed G e T := by cases b; exact y; exact x
  have injective : Function.Injective a := by
    rintro (_ | _) (_ | _) h
    · rfl
    · exact (xy.ne h.symm).elim
    · exact (xy.ne h).elim
    rfl
  apply st.free
  apply add_two M (by rw [labels]; exact sub) (fun b t => t = a b)
  · exact fun b => ⟨a b,rfl⟩
  · exact fun b _ h => h.symm ▸ st.past.survive.1 (inside b)
  · exact fun _ _ _ h g => injective (h.symm.trans g)
  · rintro i _ _ rfl rfl
    exact .refl rfl
  · intro i j ne
    refine ⟨a i,a j,rfl,rfl,keep _ (mem_union_left _ (inside i)) _ (mem_union_left _ (inside j)) ?_⟩
    cases i <;> cases j
    · exact (ne rfl).elim
    · exact xy.symm
    · exact xy
    exact (ne rfl).elim
  intro i j
  have m : r j ∈ roots G e T := by rw [← labels]; exact (mem_roots _ _).mpr ⟨j,rfl⟩
  refine ⟨a i,rfl,keep _ (mem_union_left _ (inside i)) _ (mem_union_right _ (sub m)) ?_⟩
  cases i
  · exact (see _ m).2
  exact (see _ m).1

#print axioms Situation.impossible
end SevenColour.Opponents

namespace SevenColour
open C21 C21.Graph C21.Graph.RootedSeparation Opponents Finset

theorem section_six (mc : MaderConnectivity) (me : MaderEdgeBound) (rst : RSTDegrees)
    (dv : RootedTargets) (G : Graph) (free : ¬IsMinor K7 G.graph) (crit : CriticalAt 7 G)
    (facts : CountFacts G) : OpponentBound G := by
  intro e low M dis opp
  by_contra! large
  obtain ⟨T,sub,three⟩ := exists_subset_card_eq (show 3 ≤ M.card from large)
  have h : Fan G e T := (show Fan G e M from ⟨low,dis,opp⟩).sub sub
  obtain ⟨J,p⟩ := h.fold free facts.toSevenCutFacts
  exact Situation.impossible (G := G) (e := e) (T := T) (J := J)
    ⟨h,three,p,facts,dv,fun _ => h.connected three mc me rst dv free crit facts,
      fun _ => h.piece three p mc me rst dv free crit facts⟩

#print axioms section_six
end SevenColour
