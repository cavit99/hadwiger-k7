import C21.HelperAtom
import C21.HelperWeighted
import C21.HelperDeletion

/-! The clique-padded auxiliary graph and the final atom argument of Section 4. -/

namespace C21.Graph.HelperFinish

open RootedSeparation HelperReductions HelperAtom

private abbrev Order (G : Graph) := G.n + (G.n + 1)

private noncomputable def old (G : Graph) : Fin G.n ↪ Fin (Order G) :=
  ⟨fun x => ⟨x.val,by have := x.isLt; unfold Order; omega⟩,
   fun _ _ h => Fin.ext (congrArg (Fin.val (n := Order G)) h)⟩

private noncomputable def lift (G : Graph) (Z : Finset (Fin G.n)) := Z.map (old G)

@[simp] private theorem mem_lift {G : Graph} {Z : Finset (Fin G.n)} {x : Fin G.n} :
    old G x ∈ lift G Z ↔ x ∈ Z := Finset.mem_map' _

@[simp] private theorem lift_card {G : Graph} (Z : Finset (Fin G.n)) : (lift G Z).card = Z.card :=
  Finset.card_map _

private theorem pullback {G : Graph} {A : Finset (Fin G.n)} {Z : Finset (Fin (Order G))}
    (sub : Z ⊆ lift G A) : ∃ D ⊆ A, lift G D = Z := by
  let D := A.filter (fun x => old G x ∈ Z)
  refine ⟨D,Finset.filter_subset _ _,?_⟩
  ext x
  constructor
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp h
    exact (Finset.mem_filter.mp hv).2
  · intro h
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp (sub h)
    exact mem_lift.mpr (Finset.mem_filter.mpr ⟨hv,h⟩)

/-- Keep the old graph and add a clique on the complement of the open side.
This clique contains all n+1 new vertices and all five roots. -/
private def padded (G : Graph) (A : Finset (Fin G.n)) : Graph where
  n := Order G
  graph := {
    Adj := fun x y => (∃ u v, old G u = x ∧ old G v = y ∧ G.graph.Adj u v) ∨
      (x ∉ lift G A ∧ y ∉ lift G A ∧ x ≠ y)
    symm := by
      rintro x y (⟨u,v,rfl,rfl,uv⟩ | ⟨hx,hy,ne⟩)
      · exact .inl ⟨v,u,rfl,rfl,uv.symm⟩
      · exact .inr ⟨hy,hx,ne.symm⟩
    loopless := by
      rintro x (⟨u,v,ux,vx,uv⟩ | ⟨_,_,ne⟩)
      · exact uv.ne ((old G).injective (ux.trans vx.symm))
      · exact ne rfl }

variable {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}

private theorem paddedBoundary {D : Finset (Fin G.n)} (da : D ⊆ A) :
    (padded G A).boundary (lift G D) = lift G (G.boundary D) := by
  ext x
  constructor
  · intro hx
    obtain ⟨out,y,hy,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hy
    rcases e with ⟨u,w,uv,rfl,uw⟩ | ⟨bad,_,_⟩
    · obtain rfl := (old G).injective uv
      exact mem_lift.mpr ((mem_vertexBoundary _ _ _).mpr ⟨fun wd => out (mem_lift.mpr wd),_,hv,uw⟩)
    · exact (bad (mem_lift.mpr (da hv))).elim
  · intro hx
    obtain ⟨w,hw,rfl⟩ := Finset.mem_map.mp hx
    obtain ⟨out,v,hv,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    exact (mem_vertexBoundary _ _ _).mpr ⟨fun hd => out (mem_lift.mp hd),old G v,mem_lift.mpr hv,
      Or.inl ⟨v,w,rfl,rfl,e⟩⟩

private theorem paddedConnected (r : Fin 5 ↪ Fin G.n)
    (internal : ∀ D ⊆ A, D.Nonempty → 5 ≤ (G.boundary D).card) :
    KConnected 5 (padded G A) := by
  let Q := padded G A
  have n := Finset.card_le_univ (rootSet r)
  rw [roots_card,Fintype.card_fin] at n
  refine ⟨by change 5 < G.n + (G.n+1); omega,?_⟩
  intro U V hn hv sep
  have lower (Z : Finset (Fin Q.n)) (hs : Z ⊆ lift G A) (hz : Z.Nonempty) :
      5 ≤ (Q.boundary Z).card := by
    obtain ⟨D,da,rfl⟩ := pullback hs
    rw [show Q.boundary _ = _ from paddedBoundary da,lift_card]
    exact internal _ da (Finset.map_nonempty.mp hz)
  by_cases all : U ⊆ lift G A
  · exact lower _ all hn
  obtain ⟨x,hx,off⟩ := Finset.not_subset.mp all
  let D := (U ∪ Q.boundary U)ᶜ
  have mem (y) : y ∈ D ↔ y ∉ U ∧ y ∉ Q.boundary U := by simp [D]
  have ds : D ⊆ lift G A := by
    intro y hy
    obtain ⟨yu,yb⟩ := (mem _).mp hy
    by_contra no
    exact yb ((mem_vertexBoundary _ _ _).mpr ⟨yu,x,hx,
      Or.inr ⟨off,no,fun eq => yu (eq ▸ hx)⟩⟩)
  have dn : D.Nonempty := by
    obtain ⟨v,hv⟩ := hv
    refine ⟨v,(mem _).mpr ⟨fun hu => Finset.disjoint_left.mp sep.1 hu hv,?_⟩⟩
    intro hb
    obtain ⟨_,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hb
    exact sep.2 u hu v hv e
  apply (lower _ ds dn).trans (Finset.card_le_card ?_)
  intro z hz
  obtain ⟨out,y,hy,yz⟩ := (mem_vertexBoundary _ _ _).mp hz
  by_contra no
  have zu : z ∈ U := by
    by_contra zu
    exact out ((mem _).mpr ⟨zu,no⟩)
  have hm := (mem _).mp hy
  exact hm.2 ((mem_vertexBoundary _ _ _).mpr ⟨hm.1,z,zu,yz.symm⟩)

private theorem oppositePadding {D : Finset (Fin G.n)} (da : D ⊆ A) :
    ∃ W : Finset (Fin (padded G A).n), W.Nonempty ∧ (padded G A).Separated (lift G D) W := by
  let w : Fin (Order G) := ⟨G.n,by unfold Order; omega⟩
  have fresh (z : Fin G.n) : old G z ≠ w := by
    intro eq
    have h := congrArg Fin.val eq
    change z.val = G.n at h
    omega
  refine ⟨{w},Finset.singleton_nonempty _,Finset.disjoint_left.mpr ?_,?_⟩
  · rintro x hx hw
    obtain rfl := Finset.mem_singleton.mp hw
    obtain ⟨v,_,eq⟩ := Finset.mem_map.mp hx
    exact fresh _ eq
  · rintro x hx y hy e
    obtain rfl := Finset.mem_singleton.mp hy
    obtain ⟨v,hv,rfl⟩ := Finset.mem_map.mp hx
    rcases e with ⟨_,z,_,eq,_⟩ | ⟨no,_,_⟩
    · exact fresh z eq
    · exact no (mem_lift.mpr (da hv))

private theorem atomInterior (side : Side G r A) {Z : Finset (Fin (padded G A).n)}
    (small : Z.card ≤ A.card) (order : ((padded G A).boundary Z).card = 5) :
    Z ⊆ lift G A := by
  classical
  let Q := padded G A
  let oldSet := lift G Finset.univ
  have full : A.card + 5 ≤ G.n := by
    have h := Finset.card_le_univ (A ∪ rootSet r)
    rwa [Finset.card_union_of_disjoint side.disjoint,roots_card,Fintype.card_fin] at h
  have padSize : oldSetᶜ.card = G.n + 1 := by
    rw [Finset.card_compl,show oldSet.card = G.n from by simp [oldSet],Fintype.card_fin]
    unfold Order
    omega
  intro x hx
  by_contra off
  have sub : oldSetᶜ ⊆ Z ∪ Q.boundary Z := by
    intro y hy
    by_cases yz : y ∈ Z
    · exact Finset.mem_union_left _ yz
    refine Finset.mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨yz,x,hx,Or.inr ⟨off,?_,?_⟩⟩)
    · intro ya
      obtain ⟨u,_,rfl⟩ := Finset.mem_map.mp ya
      exact Finset.mem_compl.mp hy (mem_lift.mpr (Finset.mem_univ _))
    · exact fun eq => yz (eq ▸ hx)
  have le := (Finset.card_le_card sub).trans (Finset.card_union_le _ _)
  change oldSetᶜ.card ≤ Z.card + ((padded G A).boundary Z).card at le
  omega

/-- The degree and blocker conclusions of Section 4 contradict the existence
of a minimum counterexample. All boundary transfers to the padded graph are
equalities, and the atom lies entirely in the original open side. -/
theorem atomContradiction (side : Side G r A)
    (internal : ∀ D ⊆ A, D.Nonempty → 5 ≤ (G.boundary D).card)
    (noHelper : ¬ HasHelpers G r A) (dense : density G A = 2)
    (degree : ∀ x ∈ A, 6 ≤ G.deg x) (proper : ProperDensity G A)
    (blocker : ∀ v ∈ A, ∀ u, G.graph.Adj v u → (rootCompletion G r).trianglesOn v u ≤ 3 →
      ∃ U ⊂ A, U.Nonempty ∧ (G.boundary U).card = 5 ∧ v ∈ G.boundary U ∧ u ∈ G.boundary U) :
    False := by
  classical
  let Q := padded G A
  let V (v u : Fin G.n) : Finset (Fin Q.n) := {old G v,old G u}
  let F : Set (Finset (Fin Q.n)) := fun S => ∃ v ∈ A, ∃ u, G.graph.Adj v u ∧
    (rootCompletion G r).trianglesOn v u ≤ 3 ∧ S = V v u
  have fragment {v u : Fin G.n} (hv : v ∈ A) (e : G.graph.Adj v u)
      (few : (rootCompletion G r).trianglesOn v u ≤ 3) :
      ∃ D ⊂ A, FamilyFragment Q 5 F (lift G D) ∧ V v u ⊆ Q.boundary (lift G D) := by
    obtain ⟨D,strict,inh,order,vd,ud⟩ := blocker v hv u e few
    have da := (Finset.ssubset_iff_subset_ne.mp strict).1
    have bd : Q.boundary (lift G D) = lift G (G.boundary D) := paddedBoundary da
    have sub : V v u ⊆ Q.boundary (lift G D) := by
      rw [bd]
      exact Finset.insert_subset_iff.mpr ⟨mem_lift.mpr vd,Finset.singleton_subset_iff.mpr (mem_lift.mpr ud)⟩
    exact ⟨D,strict,⟨Finset.map_nonempty.mpr inh,by rw [bd,lift_card,order],
      oppositePadding da,⟨V v u,⟨v,hv,u,e,few,rfl⟩,sub⟩⟩,sub⟩
  obtain ⟨v,hv,u,e,few⟩ := existsWeightedEdge r A side internal noHelper dense degree
  obtain ⟨D,da,frag,_⟩ := fragment hv e few
  obtain ⟨Z,atom⟩ := exists_atom frag
  have small := atom.minimum _ frag
  rw [lift_card] at small
  have strictly : Z.card < A.card := small.trans_lt (Finset.card_lt_card da)
  obtain ⟨B,ba,eq⟩ := pullback (atomInterior side strictly.le atom.order)
  subst Z
  have bd : Q.boundary (lift G B) = lift G (G.boundary B) := paddedBoundary ba
  have ltB : B.card < A.card := (lift_card B) ▸ strictly
  have properB : B ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨ba,fun eq =>
    (Nat.ne_of_lt ltB) (congrArg Finset.card eq)⟩
  have ord : (G.boundary B).card = 5 :=
    (lift_card (G.boundary B)).symm.trans ((congrArg Finset.card bd).symm.trans atom.order)
  have low := proper B properB ord
  have nb : B.Nonempty := Finset.map_nonempty.mp atom.nonempty
  have degrees v (h : v ∈ B) := degree v (ba h)
  obtain ⟨w,hw,wt⟩ := LowSide.low_vertex G B nb low degrees
  have subN : G.neighbours w ∩ rootSet r ⊆ G.neighbours w \ B := by
    intro x hx
    obtain ⟨n,t⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨n,fun h => Finset.disjoint_left.mp side.disjoint (ba h) t⟩
  obtain ⟨y,wy,thin⟩ := weightedIncidentEdge r A side internal noHelper (ba hw)
    (by have := Finset.card_le_card subN; omega)
  obtain ⟨D',_,fr,contains⟩ := fragment (ba hw) wy thin
  have close : V w y ⊆ lift G B ∪ Q.boundary (lift G B) := by
    have wB : old G w ∈ lift G B := mem_lift.mpr hw
    apply Finset.insert_subset_iff.mpr ⟨Finset.mem_union_left _ wB,Finset.singleton_subset_iff.mpr ?_⟩
    by_cases yB : y ∈ B
    · exact Finset.mem_union_left _ (mem_lift.mpr yB)
    · rw [bd]
      exact Finset.mem_union_right _ (mem_lift.mpr ((mem_vertexBoundary _ _ _).mpr ⟨yB,w,hw,wy⟩))
  have inCut : (lift G B ∩ Q.boundary (lift G D')).Nonempty :=
    ⟨old G w,Finset.mem_inter.mpr ⟨mem_lift.mpr hw,contains (Finset.mem_insert_self _ _)⟩⟩
  have cut : FragmentEnd.ProperFiveFragment Q (lift G D') := ⟨fr.nonempty,fr.order,fr.opposite⟩
  obtain ⟨_,cap⟩ := maderFiveAtom (paddedConnected r internal) atom cut
    (show V w y ∈ F from ⟨w,ba hw,y,wy,thin,rfl⟩) contains close inCut
  have le := cap.trans (Finset.card_le_card Finset.sdiff_subset)
  rw [lift_card,fr.order] at le
  have pos := Finset.card_pos.mpr nb
  rcases (show B.card = 1 ∨ B.card = 2 by omega) with one | two
  · obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp one
    have high := degrees w (Finset.mem_singleton_self _)
    rw [density,BilightGlobal.incident_singleton_eq,Finset.card_singleton] at low
    omega
  · have high := LowSide.small_heavy B degrees (.inl two)
    omega

end C21.Graph.HelperFinish

#print axioms C21.Graph.HelperFinish.atomContradiction
