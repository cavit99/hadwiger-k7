import C21.HelperComponents
import C21.HelperIsolator

namespace C21.Graph.HelperReductions

open RootedSeparation HelperIsolator

variable {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}

theorem properDensity (red : RootedReduction) (min : Minimal G r A) : ProperDensity G A := by
  classical
  intro Y strict five
  apply le_of_not_gt
  intro high
  have sub := (Finset.ssubset_iff_subset_ne.mp strict).1
  have localModel : BoundaryHelpers G Y := by
    intro s hs
    have eq := Finset.eq_of_subset_of_card_le hs (by rw [five,roots_card])
    have side : Side G s Y := ⟨Finset.disjoint_left.mpr (fun _ hy h => ((mem_vertexBoundary _ _ _).mp
      (eq ▸ h)).1 hy),fun x h => eq ▸ h⟩
    exact smallerSide min strict s side (by omega)
  rcases fiveRootIsolator min.1.1 min.1.2.1 sub five.ge localModel with model|⟨E,ea,_,good⟩
  · exact min.1.2.2.2 model
  · exact noReducible red min E ea good

/-- The only edges lost from the incident count when z alone is removed from
the open side are the edges from z to the exterior of the original side. -/
theorem eraseDensity (side : Side G r A) {z : Fin G.n} (hz : z ∈ A) :
    density G (A.erase z) = density G A + 4 - ((G.neighbours z ∩ rootSet r).card : ℤ) := by
  classical
  let X := rootSet r
  let N := G.neighbours z ∩ X
  let D := N.image (fun w => s(z,w))
  have out {w} (e : G.graph.Adj z w) : w ∉ A ↔ w ∈ X :=
    ⟨fun wa => side.boundary ((mem_vertexBoundary _ _ _).mpr ⟨wa,z,hz,e⟩),
     fun h wa => Finset.disjoint_left.mp side.disjoint wa h⟩
  have diff : incidentEdges G.graph A \ incidentEdges G.graph (A.erase z) = D := by
    ext e
    induction e using Sym2.inductionOn with
    | _ x y =>
      rw [Finset.mem_sdiff,incidentPair,incidentPair]
      constructor
      · rintro ⟨⟨edge,hit⟩,no⟩
        have fresh := fun h => no ⟨edge,h⟩
        rcases hit with hx|hy
        · have xz : x = z := by by_contra ne; exact fresh (.inl (Finset.mem_erase.mpr ⟨ne,hx⟩))
          subst x
          have yo : y ∉ A := fun h => fresh (.inr (Finset.mem_erase.mpr ⟨edge.ne.symm,h⟩))
          exact Finset.mem_image.mpr ⟨y,Finset.mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr edge,(out edge).mp yo⟩,rfl⟩
        · have yz : y = z := by by_contra ne; exact fresh (.inr (Finset.mem_erase.mpr ⟨ne,hy⟩))
          subst y
          have xo : x ∉ A := fun h => fresh (.inl (Finset.mem_erase.mpr ⟨edge.ne,h⟩))
          exact Finset.mem_image.mpr ⟨x,Finset.mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr edge.symm,(out edge.symm).mp xo⟩,Sym2.eq_swap⟩
      · intro h
        obtain ⟨w,hw,eq⟩ := Finset.mem_image.mp h
        obtain ⟨hn,hr⟩ := Finset.mem_inter.mp hw
        have edge := (mem_neighbours _ _ _).mp hn
        have wz : w ∉ A.erase z := fun h => (out edge).mpr hr ((Finset.mem_erase.mp h).2)
        rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩ <;> simp_all [edge.symm]
  have sub : incidentEdges G.graph (A.erase z) ⊆ incidentEdges G.graph A := by
    intro e h
    obtain ⟨adj,v,hv,hit⟩ := (mem_incidentEdges _ _ _).mp h
    exact (mem_incidentEdges _ _ _).mpr ⟨adj,v,(Finset.mem_erase.mp hv).2,hit⟩
  have count := Finset.card_sdiff_add_card_eq_card sub
  have inj : Function.Injective (fun w : Fin G.n => s(z,w)) := by
    intro w t h
    rcases Sym2.eq_iff.mp h with p|p
    · exact p.2
    · exact p.2.trans p.1
  rw [diff,show D.card = N.card from Finset.card_image_of_injective _ inj] at count
  change N.card + G.incident (A.erase z) = G.incident A at count
  have size := Finset.card_erase_add_one hz
  change density G (A.erase z) = density G A + 4 - (N.card : ℤ)
  unfold density
  omega

theorem rootNeighbours (min : Minimal G r A) (proper : ProperDensity G A)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card) {z : Fin G.n} (hz : z ∈ A) :
    (G.neighbours z ∩ rootSet r).card ≤ 3 := by
  classical
  let X := rootSet r
  let S := A.erase z
  let N := G.neighbours z ∩ X
  have nx : X.card = 5 := roots_card _
  have subNX : N ⊆ X := Finset.inter_subset_right
  have upper := Finset.card_le_card subNX
  have d := eraseDensity min.1.1 hz
  have old := min.1.2.2.1
  change density G S = density G A + 4 - (N.card : ℤ) at d
  have ns : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with e|ne
    · rw [e,density_empty] at d
      omega
    · exact ne
  have sb : G.boundary S ⊆ insert z X := by
    intro w hw
    obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    by_cases eq : w = z
    · simp [eq]
    · exact Finset.mem_insert_of_mem (min.1.1.boundary ((mem_vertexBoundary _ _ _).mpr
        ⟨fun h => out (Finset.mem_erase.mpr ⟨eq,h⟩),u,(Finset.mem_erase.mp hu).2,e⟩))
  have onlyOne {B : Finset (Fin G.n)} (five : 5 ≤ B.card) (bd : B ⊆ insert z X) :
      ∃ c : Fin 5, X.erase (r c) ⊆ B := by
    have card : (X \ B).card ≤ 1 := by
      have su : B ⊆ insert z (X ∩ B) := by
        intro w hw
        exact (Finset.mem_insert.mp (bd hw)).elim (fun eq => eq ▸ Finset.mem_insert_self _ _)
          (fun h => Finset.mem_insert_of_mem (Finset.mem_inter.mpr ⟨h,hw⟩))
      have bound := (Finset.card_le_card su).trans (Finset.card_insert_le _ _)
      have split := Finset.card_sdiff_add_card_inter X B
      omega
    by_cases good : X ⊆ B
    · exact ⟨0,(Finset.erase_subset _ _).trans good⟩
    obtain ⟨x,hx,miss⟩ := Finset.not_subset.mp good
    obtain ⟨c,rfl⟩ := (mem_roots _ _).mp hx
    exact ⟨c,fun w hw => by
      by_contra absent
      exact (Finset.mem_erase.mp hw).1 ((Finset.card_le_one.mp card) _ (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_erase.mp hw).2,absent⟩) _ (Finset.mem_sdiff.mpr ⟨hx,miss⟩))⟩
  let Z : Finset (Fin G.n) := {z}
  have zsub : Z ⊆ A := Finset.singleton_subset_iff.mpr hz
  have zconn : ConnectedSet G Z := by rintro x hx y hy; exact
    ((Finset.mem_singleton.mp hx).trans (Finset.mem_singleton.mp hy).symm) ▸ Within.refl hx
  have zn : N ⊆ G.boundary Z := fun w hw => by
    have e := (mem_neighbours _ _ _).mp (Finset.mem_inter.mp hw).1
    exact (mem_vertexBoundary _ _ _).mpr ⟨fun h => e.ne (Finset.mem_singleton.mp h).symm,z,Finset.mem_singleton_self _,e⟩
  have comp (w) (hw : w ∈ S) :
      let C := component G S w
      C ⊆ A ∧ C.Nonempty ∧ ConnectedSet G C ∧ z ∉ C ∧
      (∃ y ∈ C, G.graph.Adj z y) ∧ (∃ c : Fin 5, X.erase (r c) ⊆ G.boundary C) := by
    obtain ⟨wc,cs,cc,bd⟩ := componentFacts (G := G) hw
    have ca := cs.trans (Finset.erase_subset z A)
    have znot : z ∉ component G S w := fun h => Finset.not_mem_erase z A (cs h)
    have touch : z ∈ G.boundary (component G S w) := by
      have walk := connectedSide min internal w (ca wc) z hz
      have step {x} (p : Within G.graph (· ∈ A) w x) (no : z ∉ G.boundary (component G S w)) :
          x ∈ component G S w := by
        induction p with
        | refl => exact wc
        | @step _ t prev e ha ih =>
          by_cases eq : t = z
          · subst_vars
            exact (no ((mem_vertexBoundary _ _ _).mpr ⟨znot,_,ih,e⟩)).elim
          · exact in_comp.mpr ((in_comp.mp ih).step e (Finset.mem_erase.mpr ⟨eq,ha⟩))
      exact Classical.byContradiction fun no => znot (step walk no)
    obtain ⟨_,y,hy,yz⟩ := (mem_vertexBoundary _ _ _).mp touch
    exact ⟨ca,⟨w,wc⟩,cc,znot,⟨y,hy,yz.symm⟩,onlyOne (internal _ ca ⟨w,wc⟩) (bd.trans sb)⟩
  apply le_of_not_gt
  intro high
  change 3 < N.card at high
  by_cases all : X ⊆ N
  · obtain ⟨w,hw⟩ := ns
    obtain ⟨ca,ne,cc,zc,⟨y,hy,edge⟩,c,good⟩ := comp w hw
    exact min.1.2.2.2 (pieces min.1.1 zsub ca (Finset.singleton_nonempty z) ne
      (Finset.disjoint_singleton_left.mpr zc) zconn cc (all.trans zn)
      (.inr ⟨c,good,z,Finset.mem_singleton_self _,y,hy,edge⟩))
  obtain ⟨x,hx,miss⟩ := Finset.not_subset.mp all
  have nfour : N.card = 4 := by
    have lt := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨subNX,fun eq => all (eq ▸ Finset.Subset.rfl)⟩)
    omega
  have nX : insert x N = X := Finset.eq_of_subset_of_card_le
    (Finset.insert_subset hx subNX) (by rw [Finset.card_insert_of_not_mem miss,nfour,nx])
  have xno : ¬G.graph.Adj z x := fun e => miss (Finset.mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr e,hx⟩)
  have xb : x ∈ G.boundary A := fullBoundary min internal ▸ hx
  obtain ⟨xa,w,wa,wx⟩ := (mem_vertexBoundary _ _ _).mp xb
  have ws : w ∈ S := Finset.mem_erase.mpr ⟨fun eq => xno (eq ▸ wx),wa⟩
  let C := component G S w
  obtain ⟨wc,cs,cc,bc⟩ := componentFacts (G := G) ws
  obtain ⟨ca,nc,_,zc,⟨y,yc,zy⟩,_⟩ := comp w ws
  by_cases covers : S ⊆ C
  · have fullC : X ⊆ G.boundary C := by
      apply Classical.byContradiction
      intro no
      obtain ⟨t,tx,tm⟩ := Finset.not_subset.mp no
      have lim : G.boundary C ⊆ (insert z X).erase t := fun p hp =>
        Finset.mem_erase.mpr ⟨fun eq => tm (eq ▸ hp),sb (bc hp)⟩
      have bd := Finset.card_le_card lim
      have cut := Finset.card_erase_add_one (Finset.mem_insert_of_mem tx : t ∈ insert z X)
      have ins := Finset.card_insert_le z X
      have five : (G.boundary C).card = 5 := by have := internal C ca nc; omega
      have strict : C ⊂ A := Finset.ssubset_iff_subset_ne.mpr ⟨ca,fun eq => zc (show z ∈ C from eq ▸ hz)⟩
      have low := proper C strict five
      have eq : S = C := Finset.Subset.antisymm covers cs
      rw [← eq] at low
      omega
    obtain ⟨c,rfl⟩ := (mem_roots _ _).mp hx
    have sub : X.erase (r c) ⊆ G.boundary Z := by
      intro p hp
      have hi : p ∈ insert (r c) N := nX ▸ (Finset.mem_erase.mp hp).2
      exact zn ((Finset.mem_insert.mp hi).resolve_left (Finset.mem_erase.mp hp).1)
    exact min.1.2.2.2 (pieces min.1.1 ca zsub nc (Finset.singleton_nonempty z)
      (Finset.disjoint_singleton_right.mpr zc) cc zconn fullC
      (.inr ⟨c,sub,y,yc,z,Finset.mem_singleton_self _,zy.symm⟩))
  · obtain ⟨t,ts,tc⟩ := Finset.not_subset.mp covers
    let D := component G S t
    obtain ⟨da,nd,cd,zd,⟨u,ud,zu⟩,c,saw⟩ := comp t ts
    let U := insert z C
    have ua : U ⊆ A := Finset.insert_subset hz ca
    have cu : ConnectedSet G U := by
      have join (p) (hp : p ∈ U) : Within G.graph (· ∈ U) z p := by
        rcases Finset.mem_insert.mp hp with rfl|pc
        · exact .refl (Finset.mem_insert_self _ _)
        · exact ((Within.refl (Finset.mem_insert_self _ _)).step zy (Finset.mem_insert_of_mem yc)).trans
            ((cc y yc p pc).mono fun _ => Finset.mem_insert_of_mem)
      exact fun p hp q hq => (join p hp).reverse.trans (join q hq)
    have allU : X ⊆ G.boundary U := by
      intro p px
      have out : p ∉ U := fun pu => Finset.disjoint_left.mp min.1.1.disjoint (ua pu) px
      apply (mem_vertexBoundary _ _ _).mpr
      refine ⟨out,?_⟩
      rcases Finset.mem_insert.mp (nX ▸ px) with rfl|pn
      · exact ⟨w,Finset.mem_insert_of_mem wc,wx⟩
      · exact ⟨z,Finset.mem_insert_self _ _,(mem_neighbours _ _ _).mp (Finset.mem_inter.mp pn).1⟩
    exact min.1.2.2.2 (pieces min.1.1 ua da ⟨z,Finset.mem_insert_self _ _⟩ nd
      (Finset.disjoint_insert_left.mpr ⟨zd,comp_disjoint tc⟩) cu cd allU
      (.inr ⟨c,saw,z,Finset.mem_insert_self _ _,u,ud,zu⟩))

/-- Each root has at least two neighbours in the open side. -/
theorem rootDegree (min : Minimal G r A) (proper : ProperDensity G A)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card)
    (x : Fin G.n) (hx : x ∈ rootSet r) : 2 ≤ (G.neighbours x ∩ A).card := by
  classical
  apply Nat.le_of_not_lt
  intro low
  have bx : x ∈ G.boundary A := fullBoundary min internal ▸ hx
  obtain ⟨out,v,hv,edge⟩ := (mem_vertexBoundary _ _ _).mp bx
  have hit : v ∈ G.neighbours x ∩ A := Finset.mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr edge.symm,hv⟩
  have small := Finset.card_le_one.mp (show (G.neighbours x ∩ A).card ≤ 1 by omega)
  let S := A.erase v
  have diff := eraseDensity min.1.1 hv
  have maxN := rootNeighbours min proper internal hv
  have old := min.1.2.2.1
  have dense : 3 ≤ density G S := by change 3 ≤ density G (A.erase v); omega
  have ns : S.Nonempty := by
    rcases S.eq_empty_or_nonempty with eq|ne
    · rw [eq,density_empty] at dense; omega
    · exact ne
  have sub : G.boundary S ⊆ insert v ((rootSet r).erase x) := by
    intro t ht
    by_cases tv : t = v
    · simp [tv]
    obtain ⟨away,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp ht
    have ua := (Finset.mem_erase.mp hu).2
    have tx : t ≠ x := by
      rintro rfl
      exact (Finset.mem_erase.mp hu).1 (small _ (Finset.mem_inter.mpr ⟨(mem_neighbours _ _ _).mpr e.symm,ua⟩) _ hit)
    exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨tx,min.1.1.boundary ((mem_vertexBoundary _ _ _).mpr
      ⟨fun ta => away (Finset.mem_erase.mpr ⟨tv,ta⟩),u,ua,e⟩)⟩)
  have up := (Finset.card_le_card sub).trans (Finset.card_insert_le _ _)
  have sz := Finset.card_erase_add_one hx
  rw [roots_card] at sz
  have lo := internal S (Finset.erase_subset _ _) ns
  have h := proper S (Finset.erase_ssubset hv) (by omega)
  omega

/-- The edge-minimal instance has density exactly two. We delete an interior
edge so that restoring it cannot enlarge the boundary of the whole open side. -/
theorem densityTwo (min : Minimal G r A) (proper : ProperDensity G A)
    (internal : ∀ Z ⊆ A, Z.Nonempty → 5 ≤ (G.boundary Z).card) : density G A = 2 := by
  classical
  obtain ⟨x,hx⟩ := nonemptySide min
  obtain ⟨y,hy,edge⟩ : ∃ y ∈ A, G.graph.Adj x y := by
    apply Classical.byContradiction
    intro no
    have sub : G.neighbours x ⊆ G.neighbours x ∩ rootSet r := by
      intro w hw
      have e := (mem_neighbours _ _ _).mp hw
      exact Finset.mem_inter.mpr ⟨hw,min.1.1.boundary ((mem_vertexBoundary _ _ _).mpr
        ⟨fun h => no ⟨w,h,e⟩,x,hx,e⟩)⟩
    have le := Finset.card_le_card sub
    rw [card_neighbours] at le
    have d := degreeFive min proper x hx
    have n := rootNeighbours min proper internal hx
    omega
  apply le_antisymm _ min.1.2.2.1
  apply le_of_not_gt
  intro high
  let D : Finset (Sym2 (Fin G.n)) := {s(x,y)}
  let H := eraseEdges G D
  have adj {a b : Fin G.n} : H.graph.Adj a b ↔ G.graph.Adj a b ∧ s(a,b) ≠ s(x,y) := by
    simp [H,eraseEdges,D]
  have drop (Z : Finset (Fin G.n)) : incidentEdges H.graph Z = (incidentEdges G.graph Z).erase s(x,y) := by
    rw [show incidentEdges H.graph Z = _ from erased_incident D Z,Finset.sdiff_singleton_eq_erase]
  have count : H.incident A + 1 = G.incident A := by
    change (incidentEdges H.graph A).card + 1 = _
    rw [drop]
    exact Finset.card_erase_add_one (incidentPair.mpr ⟨edge,.inl hx⟩)
  have den : 2 ≤ density H A := by unfold density at high ⊢; omega
  have less : H.edges < G.edges := by
    change (G.graph.deleteEdges (D : Set _)).edgeFinset.card < G.graph.edgeFinset.card
    rw [SimpleGraph.edgeFinset_deleteEdges]
    simpa [D,Finset.sdiff_singleton_eq_erase] using Finset.card_erase_lt_of_mem
      (SimpleGraph.mem_edgeFinset.mpr edge : s(x,y) ∈ G.graph.edgeFinset)
  have bound (Z : Finset (Fin G.n)) : G.boundary Z ⊆ insert (if x ∈ Z then y else x) (H.boundary Z) := by
    intro w hw
    obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    by_cases eq : s(u,w) = s(x,y)
    · rcases Sym2.eq_iff.mp eq with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · simp [hu]
      · simp [out]
    · exact Finset.mem_insert_of_mem ((mem_vertexBoundary _ _ _).mpr ⟨out,u,hu,adj.mpr ⟨e,eq⟩⟩)
  have light : Light H A := by
    intro Z sub small
    apply le_of_not_gt
    intro pos
    have inc : H.incident Z ≤ G.incident Z := by
      change (incidentEdges H.graph Z).card ≤ _
      rw [drop]
      exact Finset.card_le_card (Finset.erase_subset _ _)
    have gp : 0 < density G Z := by unfold density at pos ⊢; omega
    have lo : ¬(G.boundary Z).card ≤ 4 := fun le => (not_le.mpr gp) (min.1.2.1 Z sub le)
    have hi := (Finset.card_le_card (bound Z)).trans (Finset.card_insert_le _ _)
    have five : (G.boundary Z).card = 5 := by omega
    have witness : ∃ w ∈ G.boundary Z, w ∉ H.boundary Z := by
      apply Finset.not_subset.mp
      exact fun le => lo ((Finset.card_le_card le).trans small)
    obtain ⟨w,hw,miss⟩ := witness
    obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    have eq : s(u,w) = s(x,y) := Classical.byContradiction fun ne =>
      miss ((mem_vertexBoundary _ _ _).mpr ⟨out,u,hu,adj.mpr ⟨e,ne⟩⟩)
    have touched : s(x,y) ∈ incidentEdges G.graph Z := eq ▸ incidentPair.mpr ⟨e,.inl hu⟩
    have step : H.incident Z + 1 = G.incident Z := by
      change (incidentEdges H.graph Z).card + 1 = _
      rw [drop]
      exact Finset.card_erase_add_one touched
    have wa : w ∈ A := by
      rcases Sym2.eq_iff.mp eq with h|h
      · exact h.2 ▸ hy
      · exact h.2 ▸ hx
    have low := proper Z (Finset.ssubset_iff_subset_ne.mpr ⟨sub,fun same => out (same ▸ wa)⟩) five
    unfold density at pos low
    omega
  have side : Side H r A := by
    refine ⟨min.1.1.disjoint,?_⟩
    intro w hw
    obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    exact min.1.1.boundary ((mem_vertexBoundary _ _ _).mpr ⟨out,u,hu,(adj.mp e).1⟩)
  exact min.2 H r A (.inr ⟨rfl,less⟩)
    ⟨side,light,den,fun h => min.1.2.2.2 ((eraseMinor (fun _ h => h)).lift h)⟩

end C21.Graph.HelperReductions
