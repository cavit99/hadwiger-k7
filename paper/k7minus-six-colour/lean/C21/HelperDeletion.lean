import C21.HelperInduced

/-! Edge and vertex deletion in a minimum rooted counterexample. We keep
the ambient labels and isolate a deleted vertex, omitting it from the side. -/

namespace C21.Graph.HelperReductions

open RootedSeparation BilightGlobal

variable {G : Graph} {r : Fin 5 ↪ Fin G.n} {A : Finset (Fin G.n)}

def eraseEdges (G : Graph) (D : Finset (Sym2 (Fin G.n))) : Graph :=
  ⟨G.n,G.graph.deleteEdges (D : Set _)⟩

private theorem adj_erase {D : Finset (Sym2 (Fin G.n))} {x y : Fin G.n} :
    (eraseEdges G D).graph.Adj x y ↔ G.graph.Adj x y ∧ s(x,y) ∉ D := by simp [eraseEdges]

theorem incidentPair {Z : Finset (Fin G.n)} {x y : Fin G.n} :
    s(x,y) ∈ incidentEdges G.graph Z ↔ G.graph.Adj x y ∧ (x ∈ Z ∨ y ∈ Z) := by
  rw [mem_incidentEdges]
  change (G.graph.Adj x y ∧ _) ↔ _
  simp only [Sym2.mem_iff]
  constructor
  · rintro ⟨e,v,h,rfl|rfl⟩
    · exact ⟨e,.inl h⟩
    · exact ⟨e,.inr h⟩
  · rintro ⟨e,h|h⟩
    · exact ⟨e,x,h,.inl rfl⟩
    · exact ⟨e,y,h,.inr rfl⟩

theorem erased_incident (D : Finset (Sym2 (Fin G.n))) (Z : Finset (Fin G.n)) :
    incidentEdges (eraseEdges G D).graph Z = incidentEdges G.graph Z \ D := by
  ext e
  induction e using Sym2.inductionOn with
  | _ x y =>
    simp only [Finset.mem_sdiff,incidentPair,adj_erase]
    tauto

private theorem erased_boundary (D : Finset (Sym2 (Fin G.n))) (Z : Finset (Fin G.n)) :
    (eraseEdges G D).boundary Z ⊆ G.boundary Z := by
  intro w hw
  obtain ⟨out,a,ha,aw⟩ := (mem_vertexBoundary _ _ _).mp hw
  exact (mem_vertexBoundary _ _ _).mpr ⟨out,a,ha,(adj_erase.mp aw).1⟩

def eraseMinor {D : Finset (Sym2 (Fin G.n))} {B : Finset (Fin G.n)} (sub : B ⊆ A) :
    SideMinor (eraseEdges G D) r B G r A where
  toModel := Model.ofInjectiveHom id Function.injective_id (fun h => (adj_erase.mp h).1)
  roots := fun _ => rfl
  supported := by rintro j (hj|hj) x rfl; exact .inl (sub hj); exact .inr hj

theorem density_empty : density G ∅ = 0 := by
  simp [density,incidentCount,incidentEdges]

def ProperDensity (G : Graph) (A : Finset (Fin G.n)) : Prop :=
  ∀ Y ⊂ A, (G.boundary Y).card = 5 → density G Y ≤ 1

/-- Each edge of an edge-minimal rooted instance has an end in its open side. -/
theorem allEdgesIncident (min : Minimal G r A) {x y : Fin G.n} (edge : G.graph.Adj x y) :
    x ∈ A ∨ y ∈ A := by
  classical
  by_contra! away
  let D : Finset (Sym2 (Fin G.n)) := {s(x,y)}
  let H := eraseEdges G D
  have keep {u w : Fin G.n} (hu : u ∈ A) (e : G.graph.Adj u w) : H.graph.Adj u w := by
    refine adj_erase.mpr ⟨e,?_⟩
    intro h
    rcases Sym2.eq_iff.mp (Finset.mem_singleton.mp h) with ⟨rfl,_⟩|⟨rfl,_⟩
    · exact away.1 hu
    · exact away.2 hu
  have same (Z : Finset (Fin G.n)) (sub : Z ⊆ A) : density H Z = density G Z := by
    have no : s(x,y) ∉ incidentEdges G.graph Z := fun h =>
      ((incidentPair.mp h).2).elim (fun z => away.1 (sub z)) (fun z => away.2 (sub z))
    simp [density,incidentCount,H,erased_incident,D,Finset.sdiff_singleton_eq_erase,
      Finset.erase_eq_of_not_mem no]
  have small : H.edges < G.edges := by
    change (G.graph.deleteEdges (D : Set _)).edgeFinset.card < G.graph.edgeFinset.card
    rw [SimpleGraph.edgeFinset_deleteEdges]
    simpa [D,Finset.sdiff_singleton_eq_erase] using
      Finset.card_erase_lt_of_mem (SimpleGraph.mem_edgeFinset.mpr edge : s(x,y) ∈ G.graph.edgeFinset)
  apply min.2 H r A (.inr ⟨rfl,small⟩)
  refine ⟨⟨min.1.1.disjoint,(erased_boundary D A).trans min.1.1.boundary⟩,?_,?_,
    fun h => min.1.2.2.2 ((eraseMinor (fun _ h => h)).lift h)⟩
  · intro Z sub tiny
    rw [same Z sub]
    apply min.1.2.1 Z sub
    refine (Finset.card_le_card (show G.boundary Z ⊆ H.boundary Z from ?_)).trans tiny
    intro w hw
    obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    exact (mem_vertexBoundary _ _ _).mpr ⟨out,u,hu,keep (sub hu) e⟩
  · rw [same A (fun _ h => h)]
    exact min.1.2.2.1

/-- The prescribed roots of a minimum counterexample are independent. -/
theorem rootsIndependent (min : Minimal G r A) {x y : Fin G.n}
    (hx : x ∈ rootSet r) (hy : y ∈ rootSet r) : ¬G.graph.Adj x y := by
  intro e
  rcases allEdgesIncident min e with h|h
  · exact Finset.disjoint_left.mp min.1.1.disjoint h hx
  · exact Finset.disjoint_left.mp min.1.1.disjoint h hy

/-- Nonroots have degree at least five once proper five-fragments have density at most one. -/
theorem degreeFive (min : Minimal G r A) (proper : ProperDensity G A) :
    ∀ v ∈ A, 5 ≤ G.deg v := by
  classical
  intro v hv
  by_contra low
  let D := G.graph.incidenceFinset v
  let H := eraseEdges G D
  let B := A.erase v
  have keep {u w : Fin G.n} (uv : u ≠ v) (wv : w ≠ v) (edge : G.graph.Adj u w) :
      H.graph.Adj u w := by
    apply adj_erase.mpr
    exact ⟨edge,fun h => (Sym2.mem_iff.mp ((G.graph.mem_incidenceFinset v _).mp h).2).elim
      (fun eq => uv eq.symm) (fun eq => wv eq.symm)⟩
  have no {u : Fin G.n} (edge : H.graph.Adj u v) : False :=
    (adj_erase.mp edge).2 ((G.graph.mem_incidenceFinset v _).mpr ⟨(adj_erase.mp edge).1,Sym2.mem_mk_right _ _⟩)
  have sub : B ⊆ A := Finset.erase_subset _ _
  have side : Side H r B := by
    refine ⟨min.1.1.disjoint.mono_left sub,?_⟩
    intro w hw
    obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
    have diff : w ≠ v := fun eq => no (eq ▸ e)
    exact min.1.1.boundary ((mem_vertexBoundary _ _ _).mpr
      ⟨fun wa => out (Finset.mem_erase.mpr ⟨diff,wa⟩),u,sub hu,(adj_erase.mp e).1⟩)
  have smaller : B.card < A.card := Finset.card_erase_lt_of_mem hv
  have count : H.incident B + G.deg v = G.incident A := by
    have eq : incidentEdges H.graph B = incidentEdges G.graph A \ D := by
      rw [show incidentEdges H.graph B = _ from erased_incident D B]
      ext e
      induction e using Sym2.inductionOn with
      | _ u w =>
        simp only [Finset.mem_sdiff,incidentPair,B,Finset.mem_erase]
        by_cases eu : u = v <;> by_cases ew : w = v
        all_goals simp_all [D,SimpleGraph.mem_incidenceFinset,SimpleGraph.incidenceSet,Sym2.mem_iff]
    have subD : D ⊆ incidentEdges G.graph A := fun _ h => (mem_incidentEdges _ _ _).mpr
      ⟨((G.graph.mem_incidenceFinset v _).mp h).1,v,hv,((G.graph.mem_incidenceFinset v _).mp h).2⟩
    change (incidentEdges H.graph B).card + G.graph.degree v = _
    rw [eq,← G.graph.card_incidenceFinset_eq_degree v]
    exact Finset.card_sdiff_add_card_eq_card subD
  have dense : 2 ≤ density H B := by
    have old := min.1.2.2.1
    have n : B.card + 1 = A.card := Finset.card_erase_add_one hv
    unfold density at old ⊢
    omega
  have light : Light H B := by
    intro Z zB tiny
    apply le_of_not_gt
    intro bad
    have upper : G.boundary Z ⊆ insert v (H.boundary Z) := by
      intro w hw
      by_cases wv : w = v
      · simp [wv]
      · obtain ⟨out,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp hw
        exact Finset.mem_insert_of_mem ((mem_vertexBoundary _ _ _).mpr
          ⟨out,u,hu,keep (Finset.mem_erase.mp (zB hu)).1 wv e⟩)
    have inc : incidentEdges H.graph Z ⊆ incidentEdges G.graph Z := by
      rw [show incidentEdges H.graph Z = _ from erased_incident D Z]
      exact Finset.sdiff_subset
    have le : H.incident Z ≤ G.incident Z := Finset.card_le_card inc
    have hz : 0 < density G Z := by unfold density at bad ⊢; omega
    have za := zB.trans sub
    have large : ¬(G.boundary Z).card ≤ 4 := fun h => (not_le.mpr hz) (min.1.2.1 Z za h)
    have up := (Finset.card_le_card upper).trans (Finset.card_insert_le _ _)
    have five : (G.boundary Z).card = 5 := by omega
    have vbd : v ∈ G.boundary Z := by
      apply Classical.byContradiction
      intro absent
      exact large ((Finset.card_le_card (show G.boundary Z ⊆ H.boundary Z from fun w hw =>
        (Finset.mem_insert.mp (upper hw)).resolve_left fun eq => absent (eq ▸ hw))).trans tiny)
    obtain ⟨_,u,hu,e⟩ := (mem_vertexBoundary _ _ _).mp vbd
    have strict : H.incident Z < G.incident Z := by
      apply Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨inc,?_⟩)
      intro eq
      have h : s(u,v) ∈ incidentEdges H.graph Z := eq ▸ incidentPair.mpr ⟨e,.inl hu⟩
      exact no (incidentPair.mp h).1
    have high := proper Z (Finset.ssubset_iff_subset_ne.mpr ⟨za,fun eq =>
      (Finset.mem_erase.mp (zB (eq ▸ hv))).1 rfl⟩) five
    unfold density at bad high
    omega
  exact min.2 H r B (.inl smaller) ⟨side,light,dense,
    fun m => min.1.2.2.2 ((eraseMinor sub).lift m)⟩

end C21.Graph.HelperReductions
