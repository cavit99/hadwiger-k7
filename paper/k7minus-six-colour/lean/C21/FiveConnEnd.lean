import C21.FiveConnSplit
import C21.FiveConnCutDegree
import C21.FiveConnBalancedRoute

/-! Eliminate the last proper five-cuts at the equality threshold. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd FragmentEnd.Region SixConnectivity
open private boundary_of_shore shore_fragment from C21.SixConnectivity
open private cut_shore_fragment from C21.FragmentEnd

variable {G : Graph}

private theorem commonCard (x y : Fin G.n) :
    (G.neighbours x ∩ G.neighbours y).card = G.trianglesOn x y := by
  classical
  unfold trianglesOn
  congr 1
  ext w
  simp [mem_neighbours]

private theorem boundaryOne (w : Fin G.n) : G.boundary {w} = G.neighbours w := by
  ext z
  rw [mem_vertexBoundary,mem_neighbours]
  simp [and_iff_right_of_imp (fun h : G.graph.Adj w z => h.ne.symm)]

/-- If every edge incident to a degree-five vertex lies in at most one
triangle, an isolated vertex in its neighbourhood gives a triangle-free edge. -/
private theorem zeroEdge {v : Fin G.n} (deg : G.deg v = 5)
    (atMost : ∀ x, G.graph.Adj v x → G.trianglesOn v x ≤ 1) :
    ∃ x, G.graph.Adj v x ∧ G.trianglesOn v x = 0 := by
  classical
  let N := G.neighbours v
  let J := G.graph.induce (N : Set (Fin G.n))
  have card : Fintype.card ↥N = 5 := by rw [Fintype.card_coe,card_neighbours,deg]
  have localDegree (u : ↥N) : J.degree u = G.trianglesOn v u.val := by
    have eq : (J.neighborFinset u).image Subtype.val = N ∩ G.neighbours u.val := by
      ext w
      simp only [Finset.mem_image,SimpleGraph.mem_neighborFinset,Finset.mem_inter,mem_neighbours]
      constructor
      · rintro ⟨i,adj,rfl⟩
        exact ⟨i.property,adj⟩
      · rintro ⟨hn,adj⟩
        exact ⟨⟨w,hn⟩,adj,rfl⟩
    have count := congrArg Finset.card eq
    rw [Finset.card_image_of_injective _ Subtype.val_injective,commonCard] at count
    exact count
  by_contra none
  have one (w : ↥N) : J.degree w = 1 := by
    have e := (mem_neighbours _ _ _).mp w.property
    have le := atMost _ e
    have nz : G.trianglesOn v w ≠ 0 := fun z => none ⟨w,e,z⟩
    rw [localDegree]
    omega
  have sum := J.sum_degrees_eq_twice_card_edges
  simp only [one,Finset.sum_const,Finset.card_univ,smul_eq_mul,mul_one,card] at sum
  change Fintype.card ↥N = 2 * J.edgeFinset.card at sum
  rw [card] at sum
  omega

/-- In a closed shore of order at most eight, the neighbourhoods of any
two interior vertices of degree at least five overlap in at least two vertices. -/
private theorem commonInSmallShore {A : Finset (Fin G.n)} (bd : (G.boundary A).card = 5)
    (small : A.card ≤ 3) {v w : Fin G.n} (hv : v ∈ A) (hw : w ∈ A)
    (dv : 5 ≤ G.deg v) (dw : 5 ≤ G.deg w) : 2 ≤ G.trianglesOn v w := by
  classical
  have sub {x : Fin G.n} (hx : x ∈ A) : G.neighbours x ⊆ A ∪ G.boundary A := by
    intro y hy
    by_cases h : y ∈ A
    · exact Finset.mem_union_left _ h
    · exact Finset.mem_union_right _ ((mem_vertexBoundary _ _ _).mpr ⟨h,x,hx,(mem_neighbours _ _ _).mp hy⟩)
  have cap := (Finset.card_le_card (Finset.union_subset (sub hv) (sub hw))).trans (Finset.card_union_le _ _)
  have sum := Finset.card_union_add_card_inter (G.neighbours v) (G.neighbours w)
  rw [commonCard,card_neighbours,card_neighbours] at sum
  omega

private theorem largeNonSingleton (h : Minimal G)
    (ori : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) → Oriented P)
    (joined : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) → ∀ b, Joined G (P.openSide b))
    (diamond : ∀ v, G.deg v = 5 → ∀ x, G.graph.Adj v x → G.trianglesOn v x ≤ 1)
    (A : Finset (Fin G.n)) (frag : ProperFiveFragment G A) (size : 2 ≤ A.card) : 4 ≤ A.card := by
  classical
  by_cases high : ∀ v ∈ A, 6 ≤ G.deg v
  · exact largeShore h.five h.dense h.free ori A frag high
  push_neg at high
  obtain ⟨v,hv,less⟩ := high
  have dv := degree_of_connected h.five v
  obtain ⟨P,pa,_,proper⟩ := realize A frag
  have conn : Joined G A := pa ▸ joined P proper false
  obtain ⟨w,hw,diff⟩ := Finset.exists_mem_ne (show 1 < A.card by omega) v
  have p := (conn w hw v hv)
  have touching {a b : Fin G.n} (path : Within G.graph (· ∈ A) a b) (ne : a ≠ b) :
      ∃ z ∈ A, G.graph.Adj b z := by
    cases path with
    | refl => exact (ne rfl).elim
    | step past adj _ => exact ⟨_,past.finish,adj.symm⟩
  obtain ⟨u,hu,adj⟩ := touching p diff
  by_contra small
  have ub := diamond v (by omega) u adj
  have lb := commonInSmallShore frag.2.1 (by omega) hv hu dv (degree_of_connected h.five u)
  omega

private theorem noSingleton {x y : Fin G.n}
    (no : ∀ w, G.deg w = 5 → G.graph.Adj x w → ¬G.graph.Adj y w)
    {A : Finset (Fin G.n)} (proper : ProperFiveFragment G A)
    (hx : x ∈ G.boundary A) (hy : y ∈ G.boundary A) : 2 ≤ A.card := by
  by_contra small
  have pos := Finset.card_pos.mpr proper.1
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
  have sz := proper.2.1
  rw [boundaryOne,card_neighbours] at sz
  rw [boundaryOne,mem_neighbours] at hx hy
  exact no w sz hx.symm hy.symm

private def LargeCut (G : Graph) (x y : Fin G.n) : Prop :=
  ∃ Q : Cut G, (Q.part separator).card = 5 ∧ (∀ b, 4 ≤ (Q.part (shore b)).card) ∧
    Q.region x = separator ∧ Q.region y = separator

private theorem largeCutOfNoSingleton (h : Minimal G)
    (large : ∀ A, ProperFiveFragment G A → 2 ≤ A.card → 4 ≤ A.card)
    {x y : Fin G.n} (edge : G.graph.Adj x y) (few : G.trianglesOn x y ≤ 3)
    (no : ∀ w, G.deg w = 5 → G.graph.Adj x w → ¬G.graph.Adj y w) : LargeCut G x y := by
  obtain ⟨A,frag,hx,hy⟩ := edgeCut h x y edge few
  obtain ⟨P,_,bd,proper⟩ := realize A frag
  refine ⟨P.toCut,P.labels ▸ roots_card _,?_,(mem_part _ _ _).mp (bd ▸ hx),(mem_part _ _ _).mp (bd ▸ hy)⟩
  intro b
  have pr := shore_fragment h.five P proper b
  exact large _ pr (noSingleton no pr ((boundary_of_shore h.five P proper b) ▸ (bd ▸ hx))
    ((boundary_of_shore h.five P proper b) ▸ (bd ▸ hy)))

private theorem largeCutOfHighGain (sharp : Extremal 7) (h : Minimal G) (nh : NoSeparatedHeavy G)
    (large : ∀ A, ProperFiveFragment G A → 2 ≤ A.card → 4 ≤ A.card)
    {x y : Fin G.n} (edge : G.graph.Adj x y) (few : G.trianglesOn x y ≤ 2) : LargeCut G x y := by
  obtain ⟨U,V,su,sv,sep,bd,hx,hy,_⟩ := highGain sharp h nh edge few
  have nu : U.Nonempty := Finset.card_pos.mp (by omega)
  have nv : V.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨P,left,roots,right⟩ := LocalRooted.realize_separated U V nu nv sep bd
  have size : (P.part separator).card = 5 := roots ▸ bd
  have pr : ∀ b, (P.part (shore b)).Nonempty := by
    rintro (_|_)
    · exact left ▸ nu
    · exact nv.mono right
  refine ⟨P,size,?_,(mem_part _ _ _).mp (roots ▸ hx),(mem_part _ _ _).mp (roots ▸ hy)⟩
  intro b
  apply large _ (cut_shore_fragment h.five P size pr b)
  cases b
  · exact left ▸ su
  · exact sv.trans (Finset.card_le_card right)

private theorem heavySize {A : Finset (Fin G.n)} (frag : ProperFiveFragment G A)
    (heavy : 2 ≤ density G A) : 2 ≤ A.card := by
  by_contra small
  have pos := Finset.card_pos.mpr frag.1
  obtain ⟨w,rfl⟩ := Finset.card_eq_one.mp (show A.card = 1 by omega)
  have size := frag.2.1
  rw [boundaryOne,card_neighbours] at size
  unfold density at heavy
  rw [BilightGlobal.incident_singleton_eq,size,Finset.card_singleton] at heavy
  norm_num at heavy

/-- With the orientation and the degree-five neighbourhood lemma, a minimum
nonsingleton low fragment contradicts the local four-shore crossing lemma. -/
theorem eliminateEnds (sharp : Extremal 7) (targets : RootedTargets) (h : Minimal G)
    (ori : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) → Oriented P)
    (joined : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) → ∀ b, Joined G (P.openSide b))
    (nh : NoSeparatedHeavy G) (d5 : ∃ v, G.deg v = 5)
    (diamond : ∀ v, G.deg v = 5 → ∀ x, G.graph.Adj v x → G.trianglesOn v x ≤ 1) : False := by
  classical
  let F : Set (Sym2 (Fin G.n)) := {e | ∃ x y, G.graph.Adj x y ∧ G.trianglesOn x y ≤ 3 ∧ e = s(x,y)}
  have member {x y : Fin G.n} (edge : G.graph.Adj x y) (few : G.trianglesOn x y ≤ 3) :
      s(x,y) ∈ F := ⟨x,y,edge,few,rfl⟩
  let candidate (n : ℕ) := ∃ A : Finset (Fin G.n), A.card = n ∧ 2 ≤ n ∧
    FamilyFragment G F A ∧ density G A ≤ 1
  have seed : ∃ n, candidate n := by
    obtain ⟨v,dv⟩ := d5
    obtain ⟨x,edge,zero⟩ := zeroEdge dv (diamond v dv)
    obtain ⟨U,V,su,sv,sep,bd,hv,hx,_,_,_,den,_⟩ := highGain sharp h nh edge (by omega)
    exact ⟨_,U,rfl,su,⟨⟨Finset.card_pos.mp (by omega),bd,V,Finset.card_pos.mp (by omega),sep⟩,
      v,hv,x,hx,edge,member edge (by omega)⟩,by omega⟩
  obtain ⟨A,cardA,bigA,fam,lo⟩ := Nat.find_spec seed
  obtain ⟨P,left,bd,proper⟩ := realize A fam.1
  obtain ⟨pos,b,other,hi⟩ := ori P proper
  have heavy : 2 ≤ density G (P.openSide true) := by
    cases b
    · rw [left] at hi; omega
    · omega
  have large := largeNonSingleton h ori joined diamond
  have side : ∀ b, 4 ≤ (P.openSide b).card := by
    intro b
    cases b with
    | false => rw [left]; exact large A fam.1 (by omega)
    | true =>
      exact large _ (shore_fragment h.five P proper true)
        (heavySize (shore_fragment h.five P proper true) heavy)
  have minA (W : Finset (Fin G.n)) (strict : W ⊂ A) (pr : ProperFiveFragment G W)
      (family : FamilyFragment G F W) (big : 2 ≤ W.card) : False := by
    have sub := (Finset.ssubset_iff_subset_ne.mp strict).1
    have s : G.Separated A (P.openSide true) := left ▸ opposite_separated P false
    have apart : G.Separated W (P.openSide true) :=
      ⟨s.1.mono_left sub,fun _ hm _ ht => s.2 _ (sub hm) _ ht⟩
    have low : density G W ≤ 1 := by
      by_contra high
      exact nh _ _ pr (shore_fragment h.five P proper true) apart (by omega) heavy
    have bound := Nat.find_min' seed (show candidate W.card from ⟨W,rfl,big,family,low⟩)
    have lt := Finset.card_lt_card strict
    omega
  have finish {x y : Fin G.n} (hx : x ∈ A) (e : G.graph.Adj x y) (few : G.trianglesOn x y ≤ 3)
      (cut : LargeCut G x y)
      (ns : ∀ W ⊆ A, ProperFiveFragment G W → x ∈ G.boundary W → y ∈ G.boundary W → 2 ≤ W.card) :
      False := by
    obtain ⟨Q,sz,big,qx,qy⟩ := cut
    have px : P.region x = shore false := (mem_part _ _ _).mp (show x ∈ P.openSide false by rwa [left])
    have py : P.region y = shore false ∨ P.region y = separator := by
      by_cases inside : y ∈ A
      · exact .inl ((mem_part _ _ _).mp (show y ∈ P.openSide false by rwa [left]))
      · exact .inr ((mem_part _ _ _).mp (bd ▸ (mem_vertexBoundary _ _ _).mpr ⟨inside,x,hx,e⟩))
    apply no_edge_through_end G h.five P.toCut Q (P.labels ▸ roots_card _) sz side big x y e px py qx qy
    intro W ne strict opp card ux uy
    change W ⊂ P.openSide false at strict
    rw [left] at strict
    have pr : ProperFiveFragment G W := ⟨ne,card,opp⟩
    exact minA W strict pr ⟨pr,x,ux,y,uy,e,member e few⟩
      (ns W (Finset.ssubset_iff_subset_ne.mp strict).1 pr ux uy)
  by_cases contains : ∃ v ∈ A, G.deg v = 5
  · obtain ⟨v,va,dv⟩ := contains
    obtain ⟨x,e,zero⟩ := zeroEdge dv (diamond v dv)
    have no (w : Fin G.n) (_ : G.deg w = 5) (vw : G.graph.Adj v w) (xw : G.graph.Adj x w) : False := by
      have mem : w ∈ G.neighbours v ∩ G.neighbours x := Finset.mem_inter.mpr
        ⟨(mem_neighbours _ _ _).mpr vw,(mem_neighbours _ _ _).mpr xw⟩
      have pos := Finset.card_pos.mpr (show (G.neighbours v ∩ G.neighbours x).Nonempty from ⟨w,mem⟩)
      rw [commonCard,zero] at pos
      omega
    exact finish va e (by omega) (largeCutOfNoSingleton h large e (by omega) no)
      (fun _ _ pr hx hy => noSingleton no pr hx hy)
  · have degree (v : Fin G.n) (hv : v ∈ A) : 6 ≤ G.deg v := by
      have := degree_of_connected h.five v
      have ne : G.deg v ≠ 5 := fun d => contains ⟨v,hv,d⟩
      omega
    have ns {x y : Fin G.n} (W : Finset (Fin G.n)) (sub : W ⊆ A) (pr : ProperFiveFragment G W)
        (_ : x ∈ G.boundary W) (_ : y ∈ G.boundary W) : 2 ≤ W.card := by
      by_cases big : 2 ≤ W.card
      · exact big
      have pos := Finset.card_pos.mpr pr.1
      obtain ⟨w,eq⟩ := Finset.card_eq_one.mp (show W.card = 1 by omega)
      have deg := degree w (sub (eq ▸ Finset.mem_singleton_self w))
      have size := pr.2.1
      rw [eq,boundaryOne,card_neighbours] at size
      omega
    obtain ⟨a,ha,z,az,few⟩ := lowEdgeOnShore targets h.five h.dense h.free ori fam.1 lo degree
    by_cases has : ∃ w, G.deg w = 5 ∧ G.graph.Adj a w ∧ G.graph.Adj z w
    · obtain ⟨w,dw,aw,_⟩ := has
      have low := diamond w dw a aw.symm
      rw [← commonCard,Finset.inter_comm,commonCard] at low
      exact finish ha aw (by omega) (largeCutOfHighGain sharp h nh large aw (by omega)) ns
    · have none : ∀ w, G.deg w = 5 → G.graph.Adj a w → ¬G.graph.Adj z w :=
        fun w d ea ez => has ⟨w,d,ea,ez⟩
      exact finish ha az few (largeCutOfNoSingleton h large az few none) ns

end C21.Graph.FiveConn
