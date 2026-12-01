import C21.QuasiContraction

/-! Exact density by deleting one edge in the five-connected graph. -/
namespace C21.Graph.BilightGlobal

open FragmentEnd RootedSeparation SixConnectivity

variable {G : Graph}

private theorem positive_after_deletion (J : SimpleGraph (Fin G.n)) {A : Finset (Fin G.n)}
    (positive : 4*A.card < incidentCount J A) (sub : J ≤ G.graph)
    {x y : Fin G.n} (hx : x ∈ A) (edge : G.graph.Adj x y) (missing : ¬J.Adj x y) :
    2 ≤ density G A := by
  classical
  have incl : incidentEdges J A ⊆ incidentEdges G.graph A := by
    intro e h
    obtain ⟨adj,t,ht,he⟩ := (mem_incidentEdges _ _ _).mp h
    induction e using Sym2.inductionOn with
    | _ u v => exact (mem_incidentEdges _ _ _).mpr ⟨sub adj,t,ht,he⟩
  have more : incidentEdges J A ≠ incidentEdges G.graph A := by
    intro eq
    have fresh : s(x,y) ∈ incidentEdges G.graph A :=
      (mem_incidentEdges _ _ _).mpr ⟨edge,x,hx,Sym2.mem_mk_left _ _⟩
    exact missing ((mem_incidentEdges _ _ _).mp (eq ▸ fresh)).1
  have c := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨incl,more⟩)
  change incidentCount J A < G.incident A at c
  unfold density
  omega

private theorem incident_erase (A : Finset (Fin G.n)) (x : Fin G.n) :
    G.incident A ≤ G.incident (A.erase x) + (G.boundary A).card := by
  classical
  let extra := (G.boundary A).image (fun t => s(x,t))
  have atEdge (U : Finset (Fin G.n)) (u v : Fin G.n) :
      s(u,v) ∈ incidentEdges G.graph U ↔ G.graph.Adj u v ∧ (u ∈ U ∨ v ∈ U) := by
    rw [mem_incidentEdges]
    change (G.graph.Adj u v ∧ _) ↔ _
    simp only [Sym2.mem_iff]
    aesop
  have sub : incidentEdges G.graph A ⊆ incidentEdges G.graph (A.erase x) ∪ extra := by
    intro e h
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨edge,uv⟩ := (atEdge _ _ _).mp h
      by_cases t : u ∈ A.erase x ∨ v ∈ A.erase x
      · exact Finset.mem_union_left _ ((atEdge _ _ _).mpr ⟨edge,t⟩)
      apply Finset.mem_union_right _
      simp only [Finset.mem_erase,not_or] at t
      rcases uv with hu | hv
      · have eq : u = x := by by_contra diff; exact t.1 ⟨diff,hu⟩
        subst u
        have outside : v ∉ A := fun hv => t.2 ⟨edge.ne.symm,hv⟩
        exact Finset.mem_image.mpr ⟨v,(mem_vertexBoundary _ _ _).mpr ⟨outside,x,hu,edge⟩,rfl⟩
      · have eq : v = x := by by_contra diff; exact t.2 ⟨diff,hv⟩
        subst v
        have outside : u ∉ A := fun hu => t.1 ⟨edge.ne,hu⟩
        exact Finset.mem_image.mpr ⟨u,(mem_vertexBoundary _ _ _).mpr ⟨outside,x,hv,edge.symm⟩,
          Sym2.eq_swap⟩
  exact (Finset.card_le_card sub).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

private theorem exact_oriented (minimal : MinBad 7 G) (five : KConnected 5 G)
    (noHeavy : NoSeparatedHeavy G) (targets : RootedTargets) (helpers : RootedHelpers)
    (slack : -6 ≤ globalDensity G) (J : SimpleGraph (Fin G.n)) (x y : Fin G.n)
    (adj : ∀ u v, J.Adj u v ↔ G.graph.Adj u v ∧ s(u,v) ≠ s(x,y))
    (edge : G.graph.Adj x y) (A B : Finset (Fin G.n)) (apart : Disjoint A B)
    (sep : ∀ u ∈ A, ∀ v ∈ B, ¬J.Adj u v)
    (smallA : (vertexBoundary J A).card ≤ 4) (smallB : (vertexBoundary J B).card ≤ 4)
    (posA : 4*A.card < incidentCount J A) (posB : 4*B.card < incidentCount J B)
    (xa : x ∈ A) (yb : y ∈ B) : False := by
  classical
  have split {S T : Finset (Fin G.n)} {i j : Fin G.n} (si : i ∈ S) (tj : j ∈ T)
      (ij : s(i,j) = s(x,y)) (st : Disjoint S T) (antic : ∀ u ∈ S, ∀ v ∈ T, ¬J.Adj u v)
      (cs : (vertexBoundary J S).card ≤ 4) (ct : (vertexBoundary J T).card ≤ 4)
      (pt : 4*T.card < incidentCount J T) :
      (G.boundary S).card ≤ 5 ∧ (G.boundary (S.erase i)).card ≤ 5 ∧
      G.Separated S (T.erase j) ∧ (T.erase j).Nonempty := by
    have up : G.boundary S ⊆ insert j (vertexBoundary J S) := by
      intro w hw
      obtain ⟨outside,z,hz,e⟩ := (mem_vertexBoundary _ _ _).mp hw
      by_cases hit : s(z,w) = s(i,j)
      · rcases Sym2.eq_iff.mp hit with ⟨_,rfl⟩ | ⟨rfl,_⟩
        · exact Finset.mem_insert_self _ _
        · exact (Finset.disjoint_left.mp st hz tj).elim
      · exact Finset.mem_insert_of_mem ((mem_vertexBoundary _ _ _).mpr ⟨outside,z,hz,(adj _ _).mpr
          ⟨e,fun h => hit (h.trans ij.symm)⟩⟩)
    have after : G.boundary (S.erase i) ⊆ insert i (vertexBoundary J S) := by
      intro w hw
      obtain ⟨outside,z,hz,e⟩ := (mem_vertexBoundary _ _ _).mp hw
      obtain ⟨zi,zs⟩ := Finset.mem_erase.mp hz
      by_cases wi : w = i
      · simp [wi]
      · have out : w ∉ S := fun h => outside (Finset.mem_erase.mpr ⟨wi,h⟩)
        apply Finset.mem_insert_of_mem
        apply (mem_vertexBoundary _ _ _).mpr
        refine ⟨out,z,zs,(adj _ _).mpr ⟨e,?_⟩⟩
        intro h
        exact (Sym2.eq_iff.mp (h.trans ij.symm)).elim (fun p => zi p.1) (fun p => wi p.2)
    have anti : G.Separated S (T.erase j) := by
      refine ⟨st.mono_right (Finset.erase_subset _ _),?_⟩
      intro u hu v hv e
      obtain ⟨vj,vt⟩ := Finset.mem_erase.mp hv
      apply antic u hu v vt ((adj _ _).mpr ⟨e,?_⟩)
      intro h
      exact (Sym2.eq_iff.mp (h.trans ij.symm)).elim (fun p => vj p.2)
        (fun p => Finset.disjoint_left.mp st hu (p.1 ▸ tj))
    have nonempty : (T.erase j).Nonempty := by
      have two := LocalRooted.two_of_positive (G := ⟨G.n,J⟩) T ⟨j,tj⟩ ct pt
      have erased := Finset.card_erase_add_one tj
      exact Finset.card_pos.mp (by omega)
    have cs' := Finset.card_le_card up
    have cs'' := Finset.card_le_card after
    have u := Finset.card_insert_le i (vertexBoundary J S)
    have v := Finset.card_insert_le j (vertexBoundary J S)
    exact ⟨by omega,by omega,anti,nonempty⟩
  obtain ⟨up,boundA,sepA,nb⟩ := split xa yb rfl apart sep smallA smallB posB
  obtain ⟨upB,_,sepB,na⟩ := split yb xa Sym2.eq_swap apart.symm
    (fun u hu v hv e => sep v hv u hu e.symm) smallB smallA posA
  have fragA : ProperFiveFragment G A := ⟨⟨x,xa⟩,Nat.le_antisymm up
    (five.2 _ _ ⟨x,xa⟩ nb sepA),_,nb,sepA⟩
  have fragB : ProperFiveFragment G B := ⟨⟨y,yb⟩,Nat.le_antisymm upB
    (five.2 _ _ ⟨y,yb⟩ na sepB),_,na,sepB⟩
  have symSep : G.Separated (A.erase x) B := ⟨sepB.1.symm,fun _ ha _ hb e => sepB.2 _ hb _ ha e.symm⟩
  have frag : ProperFiveFragment G (A.erase x) := ⟨na,Nat.le_antisymm boundA
    (five.2 _ _ na ⟨y,yb⟩ symSep),B,⟨y,yb⟩,symSep⟩
  have sub : J ≤ G.graph := fun {a b} h => ((adj _ _).mp h).1
  have denA := positive_after_deletion J posA sub xa edge (fun e => ((adj _ _).mp e).2 rfl)
  have denB := positive_after_deletion J posB sub yb edge.symm (fun e => ((adj _ _).mp e).2 Sym2.eq_swap)
  obtain ⟨P,aP,_,proper⟩ := SixConnectivity.realize A fragA
  obtain ⟨b,_,lo,big⟩ := orientation_of_five_connected P targets helpers minimal.1.2.2.2
    (by omega) five proper
  have strong : 3 ≤ density G A := by
    cases b with
    | true => change density G (P.openSide false) ≤ 1 at lo; rw [aP] at lo; omega
    | false => rw [aP] at big; omega
  have lost := incident_erase (G := G) A x
  have card := Finset.card_erase_add_one xa
  apply noHeavy _ _ frag fragB symSep _ denB
  unfold density at strong ⊢
  omega

/-- At five-connectivity, excess density lets us delete an edge. A new
positive pair must contain its opposite endpoints; erasing one of them gives
two separated heavy five-fragments in the original graph. -/
theorem exact_edges_of_five (minimal : MinBad 7 G) (five : KConnected 5 G)
    (noHeavy : NoSeparatedHeavy G) (targets : RootedTargets) (helpers : RootedHelpers) :
    4 * G.n = G.edges + 7 := by
  classical
  have dense := minimal.1.2.2.1
  by_contra diff
  have slack : -6 ≤ globalDensity G := by unfold globalDensity; omega
  let x : Fin G.n := ⟨0,by have := five.1; omega⟩
  have high : 5 ≤ G.graph.degree x := degree_of_connected five x
  obtain ⟨y,edge⟩ := (G.graph.degree_pos_iff_exists_adj x).mp (by omega)
  let E : Finset (Sym2 (Fin G.n)) := {s(x,y)}
  let H : Graph := ⟨G.n,G.graph.deleteEdges (E : Set _)⟩
  let J := H.graph
  have adj (a b : Fin G.n) : J.Adj a b ↔ G.graph.Adj a b ∧ s(a,b) ≠ s(x,y) := by simp [J,H,E]
  have count : H.edges + 1 = G.edges := by
    change (G.graph.deleteEdges (E : Set _)).edgeFinset.card + 1 = G.graph.edgeFinset.card
    rw [SimpleGraph.edgeFinset_deleteEdges]
    simpa [E,Finset.sdiff_singleton_eq_erase] using
      (Finset.card_erase_add_one (SimpleGraph.mem_edgeFinset.mpr edge : s(x,y) ∈ G.graph.edgeFinset))
  have light : H.Bilight := by
    intro A B ha hb sep smallA smallB posA posB
    have touches (S T : Finset (Fin G.n)) (ns : S.Nonempty) (nt : T.Nonempty) (st : Disjoint S T)
        (anti : ∀ u ∈ S, ∀ v ∈ T, ¬ J.Adj u v) (sm : (vertexBoundary J S).card ≤ 4) :
        x ∈ S ∨ y ∈ S := by
      apply Classical.byContradiction
      intro outside
      have neither := not_or.mp outside
      have old {u v} (hu : u ∈ S) (e : G.graph.Adj u v) : J.Adj u v := by
        apply (adj _ _).mpr ⟨e,?_⟩
        intro eq
        exact (Sym2.eq_iff.mp eq).elim (fun h => neither.1 (h.1 ▸ hu)) (fun h => neither.2 (h.1 ▸ hu))
      have bound := five.2 S T ns nt ⟨st,fun u hu v hv e => anti u hu v hv (old hu e)⟩
      have incl : G.boundary S ⊆ vertexBoundary J S := by
        intro w hw
        obtain ⟨nw,z,hz,ze⟩ := (mem_vertexBoundary _ _ _).mp hw
        exact (mem_vertexBoundary _ _ _).mpr ⟨nw,z,hz,old hz ze⟩
      have le := Finset.card_le_card incl
      omega
    have first := touches A B ha hb sep.1 sep.2 smallA
    have second := touches B A hb ha sep.1.symm (fun u hu v hv e => sep.2 v hv u hu e.symm) smallB
    rcases first with ax | ay <;> rcases second with bx | by'
    · exact Finset.disjoint_left.mp sep.1 ax bx
    · exact exact_oriented minimal five noHeavy targets helpers slack J x y adj edge A B
        sep.1 sep.2 smallA smallB posA posB ax by'
    · exact exact_oriented minimal five noHeavy targets helpers slack J x y adj edge B A
        sep.1.symm (fun u hu v hv e => sep.2 v hv u hu e.symm) smallB smallA posB posA bx ay
    · exact Finset.disjoint_left.mp sep.1 ay by'
  have minor : H.Minor G := ⟨Model.ofInjectiveHom id Function.injective_id (fun {a b} h => ((adj a b).mp h).1)⟩
  exact minimal.2 H (.inr ⟨rfl,by omega⟩) ⟨minimal.1.1,light,
    (show 4*G.n ≤ H.edges+7 by omega),fun m => minimal.1.2.2.2 (m.trans minor)⟩

end C21.Graph.BilightGlobal
