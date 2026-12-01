import C21.FiveConnBalancedRoute

/-! Exactly two components survive deletion of a proper five-cut at equality. -/

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd BilightGlobal

variable {G : Graph}

private theorem sepFlip {X Y : Finset (Fin G.n)} (h : G.Separated X Y) : G.Separated Y X :=
  ⟨h.1.symm,fun _ hy _ hx e => h.2 _ hx _ hy e.symm⟩

/-- Incident-edge counts add across an anticomplete partition, since no
edge can be incident to both open parts. -/
private theorem density_add {X Y : Finset (Fin G.n)} (sep : G.Separated X Y) :
    density G (X ∪ Y) = density G X + density G Y := by
  classical
  have un : incidentEdges G.graph (X ∪ Y) = incidentEdges G.graph X ∪ incidentEdges G.graph Y := by
    ext e
    simp only [mem_incidentEdges,Finset.mem_union]
    aesop
  have dis : Disjoint (incidentEdges G.graph X) (incidentEdges G.graph Y) := by
    refine Finset.disjoint_left.mpr ?_
    intro e
    induction e using Sym2.inductionOn with
    | _ a b =>
      intro hx hy
      obtain ⟨adj,x,xx,xe⟩ := (mem_incidentEdges _ _ _).mp hx
      obtain ⟨_,y,yy,ye⟩ := (mem_incidentEdges _ _ _).mp hy
      rcases Sym2.mem_iff.mp xe with rfl | rfl <;> rcases Sym2.mem_iff.mp ye with rfl | rfl
      · exact Finset.disjoint_left.mp sep.1 xx yy
      · exact sep.2 _ xx _ yy adj
      · exact sep.2 _ xx _ yy adj.symm
      · exact Finset.disjoint_left.mp sep.1 xx yy
  unfold density incident incidentCount
  rw [un,Finset.card_union_of_disjoint dis,Finset.card_union_of_disjoint sep.1]
  omega

/-- If three nonempty anticomplete shores all have boundary in the same
five roots, no one of them can supply a rooted clique. This excludes both
a heavy shore and a positive shore when at most one root pair is missing. -/
private theorem threeShoreBound (five : KConnected 5 G) (free : ¬IsMinor k7minus G.graph)
    (targets : RootedTargets)
    (orient : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) → Oriented P)
    (r : Fin 5 ↪ Fin G.n) {X Y Z : Finset (Fin G.n)}
    (nx : X.Nonempty) (ny : Y.Nonempty) (nz : Z.Nonempty)
    (sx : G.boundary X ⊆ rootSet r) (sy : G.boundary Y ⊆ rootSet r)
    (sz : G.boundary Z ⊆ rootSet r) (xy : G.Separated X Y) (xz : G.Separated X Z)
    (yz : G.Separated Y Z) :
    density G X ≤ 1 ∧ (missing G r ≤ 1 → density G X ≤ 0) := by
  classical
  have bx := Finset.eq_of_subset_of_card_le sx (by rw [roots_card]; exact five.2 _ _ nx ny xy)
  have frag : ProperFiveFragment G X := ⟨nx,by rw [bx,roots_card],Y,ny,xy⟩
  obtain ⟨P,pa,pb,proper⟩ := SixConnectivity.realize X frag
  let Q : FiveCut G := ⟨P.toCut,r,pb.trans bx⟩
  have qa : Q.openSide false = X := pa
  obtain ⟨pos,b,lo,hi⟩ := orient Q proper
  have light : Light G X := qa ▸ cut_light_of_five_connected Q five false (proper true)
  have side : Side G r X := qa ▸ cutSide Q false
  obtain ⟨D,ds,dn,db,dc⟩ := fullComponent five (sepFlip xy) ny nx sy (le_of_eq (roots_card r))
  obtain ⟨E,es,en,eb,ec⟩ := fullComponent five (sepFlip xz) nz nx sz (le_of_eq (roots_card r))
  obtain ⟨helper⟩ := helpersOfFullComponents r D E dn en (yz.1.mono ds es) db eb dc ec
  have noglue (K : RootedModel (⊤ : SimpleGraph (Fin 5)) G r X id) : False :=
    free (glue (Finset.disjoint_union_right.mpr ⟨xy.1.mono_right ds,xz.1.mono_right es⟩)
      (by decide : (5 : Fin 7) ≠ 6) K helper)
  constructor
  · by_contra heavy
    cases b with
    | false =>
      change (missing G r : ℤ) + 1 ≤ density G (Q.openSide false) at hi
      change 1 ≤ missing G r at pos
      rw [qa] at hi
      obtain ⟨K⟩ := rootedClique targets r X side light (by omega)
      exact noglue K
    | true =>
      change density G (Q.openSide false) ≤ 1 at lo
      rw [qa] at lo; omega
  · intro one
    by_contra positive
    obtain ⟨M⟩ := targets G r X side light (rootGraph G r)ᶜ (.inr (.inl ⟨by omega,one⟩))
    apply noglue
    refine { toModel := { M.toModel with contact := ?_ }, rooted := M.rooted, support := M.support }
    intro i j ne
    by_cases adj : G.graph.Adj (r i) (r j)
    · exact ⟨_,_,M.rooted i,M.rooted j,adj⟩
    · exact M.contact ⟨ne,adj⟩

/-- Lemma 7.3. Every partition at a five-cut into two nonempty open sides
has connected shores. In particular its open sides are the two components
after deletion of the separator. -/
theorem cutJoined (five : KConnected 5 G) (free : ¬IsMinor k7minus G.graph)
    (eqn : globalDensity G = -8) (targets : RootedTargets)
    (orient : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) → Oriented P)
    (P : FiveCut G) (proper : ∀ b, (P.openSide b).Nonempty) (b : Bool) :
    Joined G (P.openSide b) := by
  classical
  by_contra disconnected
  let A := P.openSide b
  let B := P.openSide (!b)
  obtain ⟨D,ds,E,es,dn,en,de,_,_,db,_⟩ := twoComponents disconnected
  let R := A \ D
  have un : D ∪ R = A := Finset.union_sdiff_of_subset ds
  have rs : R ⊆ A := Finset.sdiff_subset
  have rn : R.Nonempty := en.mono (fun w hw => Finset.mem_sdiff.mpr
    ⟨es hw,fun d => Finset.disjoint_left.mp de d hw⟩)
  have sepDR : G.Separated D R := by
    refine ⟨Finset.disjoint_sdiff,?_⟩
    intro a ha c hc edge
    have bound := db ((mem_vertexBoundary _ _ _).mpr ⟨(Finset.mem_sdiff.mp hc).2,a,ha,edge⟩)
    exact ((mem_vertexBoundary _ _ _).mp bound).1 (rs hc)
  have rb : G.boundary R ⊆ G.boundary A := by
    intro x hx
    obtain ⟨out,a,ha,e⟩ := (mem_vertexBoundary _ _ _).mp hx
    exact (mem_vertexBoundary _ _ _).mpr
      ⟨fun ax => out (Finset.mem_sdiff.mpr ⟨ax,fun dx => sepDR.2 x dx a ha e.symm⟩),a,rs ha,e⟩
  have sepAB : G.Separated A B := opposite_separated P b
  have dB : G.Separated D B := ⟨sepAB.1.mono_left ds,fun _ hd => sepAB.2 _ (ds hd)⟩
  have rB : G.Separated R B := ⟨sepAB.1.mono_left rs,fun _ hr => sepAB.2 _ (rs hr)⟩
  have sd := db.trans (cutSide P b).boundary
  have sr := rb.trans (cutSide P b).boundary
  have sb := (cutSide P (!b)).boundary
  have hD := threeShoreBound five free targets orient P.roots dn rn (proper _) sd sr sb sepDR dB rB
  have hR := threeShoreBound five free targets orient P.roots rn dn (proper _) sr sd sb
    (sepFlip sepDR) rB dB
  have hB := threeShoreBound five free targets orient P.roots (proper _) dn rn sb sd sr
    (sepFlip dB) (sepFlip rB) sepDR
  have add := density_add sepDR
  rw [un] at add
  have sum := density_sum P b
  change density G A + density G B = _ at sum
  rw [eqn] at sum
  have posB : density G B ≤ 1 := hB.1
  have positive := (orient P proper).1
  have one : missing G P.roots ≤ 1 := by omega
  have last : density G B ≤ 0 := hB.2 one
  omega

end C21.Graph.FiveConn
