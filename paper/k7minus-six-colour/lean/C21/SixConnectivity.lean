import C21.RootedSeparation

/-! Elimination of five-cuts by a minimum low fragment. This is the
five-to-six connectivity step before the terminal degree argument. -/

namespace C21.Graph.SixConnectivity

open FragmentEnd FragmentEnd.Region RootedSeparation

variable {G : Graph}

/-- Lemma 5.1: a proper low five-fragment contains an end of an actual
edge with at most three common neighbours. -/
def LowSideEdge (G : Graph) : Prop :=
  ∀ A, ProperFiveFragment G A → density G A ≤ 1 →
    ∃ x ∈ A, ∃ y, G.graph.Adj x y ∧ G.trianglesOn x y ≤ 3

/-- The consequence of the low-triangle edge contraction used here. The
two specified ends must lie together on the actual boundary of a fragment. -/
def EdgeInFiveBoundary (G : Graph) : Prop :=
  ∀ x y, G.graph.Adj x y → G.trianglesOn x y ≤ 3 →
    ∃ A, ProperFiveFragment G A ∧ x ∈ G.boundary A ∧ y ∈ G.boundary A

/-- The two-heavy-fragment exclusion obtained from the rooted linkage argument. -/
def NoSeparatedHeavy (G : Graph) : Prop :=
  ∀ A B, ProperFiveFragment G A → ProperFiveFragment G B → G.Separated A B →
    2 ≤ density G A → 2 ≤ density G B → False

private noncomputable def locate (G : Graph) (A : Finset (Fin G.n)) (v : Fin G.n) : Region := by
  classical exact if v ∈ A then shore false else if v ∈ G.boundary A then separator else shore true

private theorem locate_left (A : Finset (Fin G.n)) (v : Fin G.n) :
    locate G A v = shore false ↔ v ∈ A := by
  classical
  by_cases a : v ∈ A <;> by_cases s : v ∈ G.boundary A <;> simp [locate,a,s]

private theorem locate_sep (A : Finset (Fin G.n)) (v : Fin G.n) :
    locate G A v = separator ↔ v ∈ G.boundary A := by
  classical
  by_cases s : v ∈ G.boundary A
  · simp [locate,((mem_vertexBoundary _ _ _).mp s).1,s]
  · by_cases a : v ∈ A <;> simp [locate,a,s]

private theorem locate_right (A : Finset (Fin G.n)) (v : Fin G.n) :
    locate G A v = shore true ↔ v ∉ A ∧ v ∉ G.boundary A := by
  classical
  by_cases a : v ∈ A <;> by_cases s : v ∈ G.boundary A <;> simp [locate,a,s]

private noncomputable def cutAt (G : Graph) (A : Finset (Fin G.n)) : Cut G where
  region := locate G A
  noCross := by
    intro x y i j hx hy e
    cases i <;> cases j <;> try rfl
    · obtain ⟨outside,missing⟩ := (locate_right _ _).mp hy
      exact (missing ((mem_vertexBoundary _ _ _).mpr ⟨outside,x,(locate_left _ _).mp hx,e⟩)).elim
    · obtain ⟨outside,missing⟩ := (locate_right _ _).mp hx
      exact (missing ((mem_vertexBoundary _ _ _).mpr ⟨outside,y,(locate_left _ _).mp hy,e.symm⟩)).elim

private theorem part_iff (P : Cut G) (s : Region) (v : Fin G.n) :
    v ∈ P.part s ↔ P.region v = s := by simp [Cut.part]

/-- The separator labelling preserves the fragment, its prescribed external
neighbours, and a nonempty opposite shore. -/
private theorem realize (A : Finset (Fin G.n)) (h : ProperFiveFragment G A) :
    ∃ P : FiveCut G, P.openSide false = A ∧ P.toCut.part separator = G.boundary A ∧
      ∀ b, (P.openSide b).Nonempty := by
  classical
  let C := cutAt G A
  have left : C.part (shore false) = A := by
    ext v
    exact (part_iff C _ v).trans (locate_left A v)
  have root : C.part separator = G.boundary A := by
    ext v
    exact (part_iff C _ v).trans (locate_sep A v)
  obtain ⟨P,eq⟩ := label_five_cut C (by rw [root]; exact h.2.1)
  have eqSide (b : Bool) : P.openSide b = C.part (shore b) :=
    congrArg (fun Q : Cut G => Q.part (shore b)) eq
  refine ⟨P,(eqSide false).trans left,(congrArg (fun Q : Cut G => Q.part separator) eq).trans root,?_⟩
  intro b
  rw [eqSide]
  cases b with
  | false => exact left.symm ▸ h.1
  | true =>
    obtain ⟨W,⟨w,hw⟩,sep⟩ := h.2.2
    have outside : w ∉ A := fun ha => (Finset.disjoint_left.mp sep.1 ha) hw
    have missing : w ∉ G.boundary A := by
      rintro hn
      obtain ⟨_,a,ha,e⟩ := (mem_vertexBoundary _ _ _).mp hn
      exact sep.2 _ ha _ hw e
    exact ⟨w,(part_iff C _ w).mpr ((locate_right A w).mpr ⟨outside,missing⟩)⟩

private theorem boundary_of_shore (conn : KConnected 5 G) (P : FiveCut G)
    (proper : ∀ b, (P.openSide b).Nonempty) (b : Bool) :
    G.boundary (P.openSide b) = P.toCut.part separator := by
  have subset := (cutSide P b).boundary
  have lower := conn.2 _ _ (proper b) (proper (!b)) (opposite_separated P b)
  have same := Finset.eq_of_subset_of_card_le subset (by rw [roots_card]; exact lower)
  exact same.trans P.labels.symm

private theorem shore_fragment (conn : KConnected 5 G) (P : FiveCut G)
    (proper : ∀ b, (P.openSide b).Nonempty) (b : Bool) : ProperFiveFragment G (P.openSide b) := by
  refine ⟨proper b,?_,_,proper (!b),opposite_separated P b⟩
  rw [boundary_of_shore conn P proper b, P.labels,roots_card]

private def fewTriangles (G : Graph) : Set (Sym2 (Fin G.n)) :=
  {e | ∃ x y, G.graph.Adj x y ∧ G.trianglesOn x y ≤ 3 ∧ e = s(x,y)}

/-- Five-connectivity strengthens to six-connectivity from the proved end
lemma and the manuscript's local inputs. The cut orientation selects an
actual shore. The graph, all edges and all fragment densities stay fixed. -/
theorem of_oriented_fragments (G : Graph) (order : 6 < G.n) (conn : KConnected 5 G)
    (large : ∀ A, ProperFiveFragment G A → 4 ≤ A.card)
    (oriented : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) →
      ∃ b, 2 ≤ density G (P.openSide b) ∧ density G (P.openSide (!b)) ≤ 1)
    (noHeavy : NoSeparatedHeavy G) (lowEdge : LowSideEdge G) (edgeCut : EdgeInFiveBoundary G) :
    KConnected 6 G := by
  classical
  refine ⟨order,?_⟩
  intro X W hx hw sep
  by_contra small
  have lower := conn.2 X W hx hw sep
  have old : ProperFiveFragment G X := ⟨hx,by omega,W,hw,sep⟩
  obtain ⟨P,_,_,properP⟩ := realize X old
  obtain ⟨b,_,lo⟩ := oriented P properP
  obtain ⟨x,_,y,edge,tri⟩ := lowEdge _ (shore_fragment conn P properP (!b)) lo
  obtain ⟨Y,properY,xY,yY⟩ := edgeCut x y edge tri
  obtain ⟨Q,_,boundaryQ,properQ⟩ := realize Y properY
  obtain ⟨c,_,lowQ⟩ := oriented Q properQ
  let F := fewTriangles G
  have few {u v} (adj : G.graph.Adj u v) (t : G.trianglesOn u v ≤ 3) : s(u,v) ∈ F :=
    ⟨u,v,adj,t,rfl⟩
  have fq : FamilyFragment G F (Q.openSide (!c)) := by
    refine ⟨shore_fragment conn Q properQ (!c),x,?_,y,?_,edge,few edge tri⟩
    · rwa [boundary_of_shore conn Q properQ, boundaryQ]
    · rwa [boundary_of_shore conn Q properQ, boundaryQ]
  let candidate (n : ℕ) := ∃ A : Finset (Fin G.n),
    A.card = n ∧ FamilyFragment G F A ∧ density G A ≤ 1
  have existsCandidate : ∃ n, candidate n := ⟨_,Q.openSide (!c),rfl,fq,lowQ⟩
  obtain ⟨A,cardA,familyA,lowA⟩ := Nat.find_spec existsCandidate
  obtain ⟨R,leftR,_,properR⟩ := realize A familyA.1
  obtain ⟨d,heavyD,_⟩ := oriented R properR
  have heavyR : 2 ≤ density G (R.openSide true) := by
    cases d with
    | true => exact heavyD
    | false => rw [leftR] at heavyD; omega
  have sepR : G.Separated A (R.openSide true) := leftR ▸ opposite_separated R false
  have endA : IsFamilyEnd G F A := by
    refine ⟨familyA,?_⟩
    intro U strict familyU
    have sub := Finset.ssubset_iff_subset_ne.mp strict
    have nested : G.Separated U (R.openSide true) :=
      ⟨sepR.1.mono_left sub.1,fun v hv w hw => sepR.2 v (sub.1 hv) w hw⟩
    have lowU : density G U ≤ 1 := by
      by_contra high
      exact noHeavy _ _ familyU.1 (shore_fragment conn R properR true) nested (by omega) heavyR
    have minimum := Nat.find_min' existsCandidate (show candidate U.card from ⟨U,rfl,familyU,lowU⟩)
    have less := Finset.card_lt_card strict
    omega
  obtain ⟨u,hu,v,uv,nt⟩ := lowEdge A familyA.1 lowA
  obtain ⟨Z,properZ,uZ,vZ⟩ := edgeCut u v uv nt
  obtain ⟨T,_,boundaryT,properT⟩ := realize Z properZ
  have closed : v ∈ A ∨ v ∈ G.boundary A :=
    (em (v ∈ A)).imp_right (fun h => (mem_vertexBoundary _ _ _).mpr ⟨h,u,hu,uv⟩)
  have leftPart : R.toCut.part (shore false) = A := leftR
  have posU := (part_iff R.toCut (shore false) u).mp (leftPart.symm ▸ hu)
  have posV : R.region v = shore false ∨ R.region v = separator := by
    rcases closed with inA|inN
    · exact Or.inl ((part_iff _ _ _).mp (leftPart.symm ▸ inA))
    · have boundaryR := boundary_of_shore conn R properR false
      rw [leftR] at boundaryR
      exact Or.inr ((part_iff _ _ _).mp (boundaryR ▸ inN))
  exact no_family_edge_through_end G conn large F R.toCut T.toCut
    (by rw [R.labels,roots_card]) (by rw [T.labels,roots_card]) properR properT
    (leftPart.symm ▸ endA) u v uv (few uv nt) posU posV
    ((part_iff T.toCut _ u).mp (boundaryT.symm ▸ uZ))
    ((part_iff T.toCut _ v).mp (boundaryT.symm ▸ vZ))

theorem minBad_edgeInFiveBoundary (G : Graph) (minimal : MinBad 7 G)
    (conn : KConnected 5 G) : EdgeInFiveBoundary G := by
  intro x y edge few
  rcases contractEdgeBilightOrBoundary edge conn with smaller | cut
  · obtain ⟨H,order,minor,bilight,count⟩ := smaller
    have dense := minimal.1.2.2.1
    have size := conn.1
    exact (minimal.2 H (.inl (by omega)) ⟨by omega,bilight,by omega,
      fun model => minimal.1.2.2.2 (model.trans minor)⟩).elim
  · obtain ⟨A,B,ha,hb,sep,card,xa,ya⟩ := cut
    exact ⟨A,⟨ha,card,B,hb,sep⟩,xa,ya⟩

/-- Apply the checked rooted orientation at the manuscript's coefficient
and threshold. Only the preceding fragment-size, edge and linkage lemmas
are required in addition to the rooted inputs and five-connectivity. -/
theorem minBad_six_connected (G : Graph) (minimal : MinBad 7 G)
    (conn : KConnected 5 G) (targets : RootedTargets) (helpers : RootedHelpers)
    (large : ∀ A, ProperFiveFragment G A → 4 ≤ A.card)
    (noHeavy : NoSeparatedHeavy G) (lowEdge : LowSideEdge G) :
    KConnected 6 G := by
  have order : 6 < G.n := by
    classical
    by_contra small
    have six : G.n = 6 := by have := conn.1; omega
    have maxEdges := G.graph.card_edgeFinset_le_card_choose_two
    change G.edges ≤ (Fintype.card (Fin G.n)).choose 2 at maxEdges
    rw [Fintype.card_fin,six] at maxEdges
    have atMost : G.edges ≤ 15 := maxEdges
    have enough := minimal.1.2.2.1
    omega
  apply of_oriented_fragments G order conn large _ noHeavy lowEdge (minBad_edgeInFiveBoundary G minimal conn)
  intro P proper
  have lower := minimal.1.2.2.1
  have dense : -7 ≤ globalDensity G := by unfold globalDensity; omega
  obtain ⟨b,heavy,low,_⟩ := orientation_of_five_connected P targets helpers minimal.1.2.2.2
    dense conn proper
  exact ⟨b,heavy,low⟩

end C21.Graph.SixConnectivity
