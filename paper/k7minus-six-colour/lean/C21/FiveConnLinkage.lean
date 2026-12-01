import C21.FiveConnBalanced

namespace C21.Graph.FiveConn

open RootedSeparation FragmentEnd Linkage
open private boundary_middle disjointBoundary separated_symm labelled_side transportClique
  from C21.HeavyLinkage

variable {G : Graph} {A B : Finset (Fin G.n)}

/-- A cut obstructing linkage between two fragment boundaries separates
the two fragments in the original graph with the same separator. -/
private theorem middleCutBound (five : KConnected 5 G) (sep : G.Separated A B)
    (ha : A.Nonempty) (hb : B.Nonempty) :
    CutBound G.graph (A ∪ B)ᶜ (G.boundary A) (G.boundary B) 5 := by
  classical
  intro L R cut
  let X := L ∩ R
  let E := B ∪ (R \ L)
  have rmid : R ⊆ (A ∪ B)ᶜ := fun x hx => cut.cover ▸ Finset.mem_union_right _ hx
  have lmid : L ⊆ (A ∪ B)ᶜ := fun x hx => cut.cover ▸ Finset.mem_union_left _ hx
  have info {x : Fin G.n} (d : x ∈ E) : x ∉ A ∧ x ∉ G.boundary A := by
    rcases Finset.mem_union.mp d with hb | hx
    · exact ⟨fun ha => Finset.disjoint_left.mp sep.1 ha hb,
        fun hs => Finset.disjoint_left.mp (disjointBoundary sep) hs hb⟩
    · obtain ⟨r,nl⟩ := Finset.mem_sdiff.mp hx
      exact ⟨fun ha => Finset.mem_compl.mp (rmid r) (Finset.mem_union_left _ ha),
        fun hs => nl (cut.source hs)⟩
  have bound : G.boundary E ⊆ X := by
    intro x hx
    obtain ⟨outside,y,hy,edge⟩ := (mem_vertexBoundary _ _ _).mp hx
    have nb : x ∉ B := fun m => outside (Finset.mem_union_left _ m)
    have na : x ∉ A := by
      intro ax
      exact (info hy).2 ((mem_vertexBoundary _ _ _).mpr ⟨(info hy).1,x,ax,edge.symm⟩)
    have mid : x ∈ L ∪ R := cut.cover.symm ▸ Finset.mem_compl.mpr
      (fun hu => (Finset.mem_union.mp hu).elim na nb)
    have xl : x ∈ L := by
      by_contra nL
      exact outside (Finset.mem_union_right _ (Finset.mem_sdiff.mpr
        ⟨(Finset.mem_union.mp mid).resolve_left nL,nL⟩))
    refine Finset.mem_inter.mpr ⟨xl,?_⟩
    rcases Finset.mem_union.mp hy with yb | yt
    · exact cut.target ((mem_vertexBoundary _ _ _).mpr ⟨nb,y,yb,edge⟩)
    · by_contra nR
      obtain ⟨yr,ny⟩ := Finset.mem_sdiff.mp yt
      exact cut.noCross x xl nR y yr ny edge.symm
  have apart : G.Separated E A := by
    refine ⟨Finset.disjoint_left.mpr (fun {_} hx => (info hx).1),?_⟩
    intro x hx a ha' e
    exact (info hx).2 ((mem_vertexBoundary _ _ _).mpr ⟨(info hx).1,a,ha',e.symm⟩)
  exact (five.2 E A (hb.mono Finset.subset_union_left) ha apart).trans (Finset.card_le_card bound)

/-- Use the orientation on the first heavy shore to get its rooted clique,
then carry the clique across five vertex-disjoint paths to the second shore. -/
theorem noHeavyOfOrientation (five : KConnected 5 G) (free : ¬IsMinor k7minus G.graph)
    (targets : RootedTargets) (helpers : RootedHelpers)
    (orient : ∀ P : FiveCut G, (∀ b, (P.openSide b).Nonempty) → Oriented P) :
    SixConnectivity.NoSeparatedHeavy G := by
  classical
  intro A B hA hB sep denA denB
  have light {U : Finset (Fin G.n)} (frag : ProperFiveFragment G U) : Light G U := by
    obtain ⟨P,left,_,proper⟩ := SixConnectivity.realize U frag
    exact left ▸ cut_light_of_five_connected P five false (proper true)
  have bound := middleCutBound five sep hA.1 hB.1
  have bmid : G.boundary B ⊆ (A ∪ B)ᶜ := by
    simpa [Finset.union_comm] using boundary_middle (separated_symm sep)
  obtain ⟨P⟩ := menger G.graph (A ∪ B)ᶜ (G.boundary A) (G.boundary B) 5 (boundary_middle sep) bmid bound
  let r : Fin 5 ↪ Fin G.n := ⟨fun i => (P.route i).start,by
    intro i j eq
    change (P.route i).start = (P.route j).start at eq
    exact P.exclusive i j _ (P.route i).walk.start_mem_support (eq ▸ (P.route j).walk.start_mem_support)⟩
  let t : Fin 5 ↪ Fin G.n := ⟨fun i => (P.route i).finish,by
    intro i j eq
    change (P.route i).finish = (P.route j).finish at eq
    exact P.exclusive i j _ (P.route i).walk.end_mem_support (eq ▸ (P.route j).walk.end_mem_support)⟩
  have rSet : rootSet r = G.boundary A := by
    ext x
    rw [mem_roots]
    exact ⟨fun ⟨i,e⟩ => e ▸ P.source i,P.start_covers hA.2.1 x⟩
  have tSet : rootSet t = G.boundary B := by
    ext x
    rw [mem_roots]
    exact ⟨fun ⟨i,e⟩ => e ▸ P.target i,P.finish_covers hB.2.1 x⟩
  obtain ⟨R,pA,pS,proper⟩ := SixConnectivity.realize A hA
  let Q : FiveCut G := ⟨R.toCut,r,pS.trans rSet.symm⟩
  have hfalse : Q.openSide false = A := pA
  obtain ⟨many,b,low,high⟩ := orient Q proper
  change 1 ≤ missing G r at many
  change (missing G r : ℤ) + 1 ≤ density G (Q.openSide b) at high
  have sufficient : (missing G r : ℤ) + 3 ≤ 2 * density G A := by
    cases b with
    | false => rw [hfalse] at high; omega
    | true => change density G (Q.openSide false) ≤ 1 at low; rw [hfalse] at low; omega
  obtain ⟨K⟩ := rootedClique targets r A (labelled_side rSet) (light hA) sufficient
  obtain ⟨K'⟩ := transportClique sep rSet tSet P (fun _ => rfl) (fun _ => rfl) K
  obtain ⟨a,b,ab,⟨H'⟩⟩ := helpers G t B (labelled_side tSet) (light hB) denB
  have dis : Disjoint (B ∪ G.boundary B)ᶜ B := Finset.disjoint_left.mpr
    (fun {x} hx hb => Finset.mem_compl.mp hx (Finset.mem_union_left _ hb))
  exact free (glue dis ab K' H')


end C21.Graph.FiveConn
