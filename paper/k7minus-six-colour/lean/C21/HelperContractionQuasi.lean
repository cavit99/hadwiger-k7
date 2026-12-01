import C21.HelperContractionBlocker

/-! Root completion, nonroot contractions, and four-lightness. -/

namespace C21.Graph.HelperContraction

open RootedSeparation HelperReductions

variable {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}

/-- A root with a surviving nonroot neighbour has at least five neighbours
after completion. Hence a small cut isolating a positive root-free set has
at least two vertices on the opposite side. -/
theorem lightOfQuasi (side : Side G r A)
    (quasi : LocalRooted.QuasiFiveConnected (rootCompletion G r))
    (neigh : ∀ z ∈ rootSet r, ∃ v, v ∉ rootSet r ∧ G.graph.Adj z v) :
    Light G A := by
  classical
  intro U sub small
  by_contra! pos
  have nr {v} (hv : v ∈ U) : v ∉ rootSet r := Finset.disjoint_left.mp side.disjoint (sub hv)
  have nonempty : U.Nonempty := by
    rcases U.eq_empty_or_nonempty with rfl | h
    · simp [density,incidentCount,incidentEdges] at pos
    · exact h
  have two := LocalRooted.two_of_positive U nonempty small (by unfold density at pos; omega)
  let Q := rootCompletion G r
  have ordinary {v w : Fin G.n} (hv : v ∈ U) (e : Q.graph.Adj v w) : G.graph.Adj v w :=
    e.elim id (fun h => (nr hv h.1).elim)
  have bd : Q.boundary U = G.boundary U := by
    ext w
    rw [mem_vertexBoundary,mem_vertexBoundary]
    constructor
    · rintro ⟨out,v,hv,e⟩
      exact ⟨out,v,hv,ordinary hv e⟩
    · rintro ⟨out,v,hv,e⟩
      exact ⟨out,v,hv,.inl e⟩
  have miss : ¬rootSet r ⊆ G.boundary U := by
    intro h
    have c := Finset.card_le_card h
    rw [roots_card] at c
    omega
  obtain ⟨z,zr,zo⟩ := Finset.not_subset.mp miss
  have zu : z ∉ U := fun h => nr h zr
  obtain ⟨v,vr,zv⟩ := neigh z zr
  let N := insert v ((rootSet r).erase z)
  have nsz : N.card = 5 := by
    have rem := Finset.card_erase_add_one zr
    rw [roots_card] at rem
    have out : v ∉ (rootSet r).erase z := fun h => vr (Finset.mem_of_mem_erase h)
    rw [show N = _ from rfl,Finset.card_insert_of_not_mem out]
    omega
  have nei {w} (hw : w ∈ N) : Q.graph.Adj z w := by
    rcases Finset.mem_insert.mp hw with rfl | h
    · exact .inl zv
    · exact .inr ⟨zr,(Finset.mem_erase.mp h).2,(Finset.mem_erase.mp h).1.symm⟩
  have missN : ¬N ⊆ G.boundary U := by
    intro h
    have c := Finset.card_le_card h
    omega
  obtain ⟨w,wn,wo⟩ := Finset.not_subset.mp missN
  have zw := nei wn
  have wu : w ∉ U := fun h => zo ((mem_vertexBoundary _ _ _).mpr ⟨zu,w,h,ordinary h zw.symm⟩)
  have sep : Q.Separated U {z,w} := by
    refine ⟨Finset.disjoint_left.mpr ?_,?_⟩
    · intro t ht hm
      simp only [Finset.mem_insert,Finset.mem_singleton] at hm
      rcases hm with rfl | rfl
      · exact zu ht
      · exact wu ht
    · intro a ha b hb ab
      simp only [Finset.mem_insert,Finset.mem_singleton] at hb
      rcases hb with rfl | rfl
      · exact zo ((mem_vertexBoundary _ _ _).mpr ⟨zu,a,ha,ordinary ha ab⟩)
      · exact wo ((mem_vertexBoundary _ _ _).mpr ⟨wu,a,ha,ordinary ha ab⟩)
  have bound := quasi.2 U {z,w} two (by simp [zw.ne]) sep
  change 5 ≤ (Q.boundary U).card at bound
  rw [bd] at bound
  omega

variable {x y : Fin G.n} (e : G.graph.Adj x y)

/-- Completing the roots commutes with contracting the chosen edge whose
deleted endpoint is a nonroot, including when its other endpoint is a root. -/
theorem completion_commutes (nx : x ∉ rootSet r) :
    edgeContraction (show (rootCompletion G r).graph.Adj x y from .inl e) =
    rootCompletion (edgeContraction e) (roots e r nx) := by
  let f : (rootCompletion G r).graph.Adj x y := .inl e
  have map_eq (v : Fin G.n) : proj f v = proj e v := rfl
  have ext : (edgeContraction f).graph =
      (rootCompletion (edgeContraction e) (roots e r nx)).graph := by
    ext i j
    constructor
    · intro h
      obtain ⟨ne,a,b,ai,bj,ab⟩ := (adj f i j).mp h
      rw [map_eq] at ai bj
      rcases ab with ab | ⟨ar,br,_⟩
      · exact .inl ((adj e _ _).mpr ⟨ne,a,b,ai,bj,ab⟩)
      · obtain ⟨c,rfl⟩ := (mem_roots _ _).mp ar
        obtain ⟨d,rfl⟩ := (mem_roots _ _).mp br
        exact .inr ⟨(mem_roots _ _).mpr ⟨c,ai⟩,(mem_roots _ _).mpr ⟨d,bj⟩,ne⟩
    · rintro (h | ⟨ir,jr,ne⟩)
      · obtain ⟨d,a,b,ai,bj,ab⟩ := (adj e _ _).mp h
        exact (adj f _ _).mpr ⟨d,a,b,ai,bj,.inl ab⟩
      · obtain ⟨a,rfl⟩ := (mem_roots _ _).mp ir
        obtain ⟨b,rfl⟩ := (mem_roots _ _).mp jr
        exact (adj f _ _).mpr ⟨ne,r a,r b,rfl,rfl,.inr ⟨(mem_roots _ _).mpr ⟨a,rfl⟩,
          (mem_roots _ _).mpr ⟨b,rfl⟩,fun eq => ne (congrArg (proj e) eq)⟩⟩
  exact congrArg (Graph.mk _) ext

/-- Lemma 4.6. Nonroot contractions of the completed host which are
quasi-five-connected give four-light rooted quotients. -/
theorem quasiLight (side : Side G r A) (hx : x ∈ A) (hy : y ∈ A)
    (neigh : ∀ z ∈ rootSet r, ∃ v, v ∉ rootSet r ∧ G.graph.Adj z v)
    (quasi : LocalRooted.QuasiFiveConnected
      (edgeContraction (show (rootCompletion G r).graph.Adj x y from .inl e))) :
    Light (edgeContraction e) (openSide e A) := by
  have nx := Finset.disjoint_left.mp side.disjoint hx
  have ny := Finset.disjoint_left.mp side.disjoint hy
  rw [completion_commutes e nx] at quasi
  apply lightOfQuasi (rootedSide e side hx) quasi
  intro i hi
  have ri := (mem_newRoots _ _).mp hi
  obtain ⟨v,vr,iv⟩ := neigh _ ri
  refine ⟨proj e v,?_,(adj e _ _).mpr ⟨?_,rep e i,v,proj_rep e _,rfl,iv⟩⟩
  · rw [mem_newRoots]
    by_cases vx : v = x
    · rwa [vx,folded e,rep_proj e e.ne.symm]
    · rwa [rep_proj e vx]
  · intro eq
    have fibres := same e ((proj_rep e i).trans eq)
    rcases fibres with q | ⟨q,_⟩ | ⟨q,_⟩
    · exact iv.ne q
    · exact nx (q ▸ ri)
    · exact ny (q ▸ ri)

end C21.Graph.HelperContraction

#print axioms C21.Graph.HelperContraction.quasiLight
