import SevenColour.LinkCensus
import SevenColour.SectionThree
import SevenColour.Nine

namespace SevenColour
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset Kempe

variable {G : Graph} {u : Fin G.n}

theorem link_restrictions (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (free : ¬ IsMinor K7 G.graph)
    (crit : CriticalAt 7 G) (hu : u ∈ goodNine G) : Census.Restrictions G (G.neighbours u) := by
  classical
  have facts := section_two mc me rst dv G free crit
  obtain ⟨deg,no⟩ := (mem_filter.mp hu).2
  refine ⟨?_,fun S sub a ha b hb e => link_union mc me rst dv G free crit u S sub a b ha hb e,?_⟩
  · intro S sub a ha
    exact (card_le_card (inter_subset_inter sub (Subset.refl _))).trans
      (facts.localBounds.codegree u a ((mem_neighbours _ _ _).mp (sub ha)))
  intro a ha b hb c hc d hd ab ac ad bc bd cd P eab eac ead ebc ebd ecd
  let Q : Finset (Fin G.n) := {a,b,c,d}
  have size : Q.card = 4 := by
    unfold Q
    rw [card_insert_of_not_mem (by simp [ab,ac,ad]),card_insert_of_not_mem (by simp [bc,bd]),
      card_insert_of_not_mem (by simp [cd]),card_singleton]
  have sub : Q ⊆ G.neighbours u := by
    intro v hv
    simp only [Q,mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl | rfl | rfl <;> assumption
  have eq (x) (mx : x ∈ Q) (y) (my : y ∈ Q) (ne : x ≠ y) : G.graph.Adj x y ↔ P := by
    simp only [Q,mem_insert,mem_singleton] at mx my
    rcases mx with rfl | rfl | rfl | rfl <;> rcases my with rfl | rfl | rfl | rfl <;>
      first | contradiction | assumption | (rw [G.graph.adj_comm]; assumption)
  have adjacent (x) (m : x ∈ Q) := (mem_neighbours _ _ _).mp (sub m)
  by_cases t : P
  · have out : u ∉ Q := fun h => (adjacent _ h).ne rfl
    apply no
    refine ⟨insert u Q,by rw [card_insert_of_not_mem out,size],mem_insert_self _ _,?_⟩
    intro x hx y hy ne
    rcases mem_insert.mp hx with xu | xq <;> rcases mem_insert.mp hy with yu | yq
    · exact (ne (xu.trans yu.symm)).elim
    · rw [xu]; exact adjacent _ yq
    · rw [yu]; exact (adjacent _ xq).symm
    exact (eq _ xq _ yq ne).mpr t
  have ind : Independent G Q := fun x hx y hy e => t ((eq x hx y hy e.ne).mp e)
  have bound := dirac crit u Q sub ind (card_pos.mp (by omega))
  omega

/-- Section 4, finite lemma. The classification and its application
are proved here, with only the two small rooted-minor results added. -/
theorem finite_lemma (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (five : FiveTargets) (leaf : AddLeaf)
    (G : Graph) (free : ¬ IsMinor K7 G.graph) (crit : CriticalAt 7 G) :
    TwoTriangles G (goodNine G) ∧ ThreeChoices G (goodNine G) := by
  have localFacts (v) (hv : v ∈ goodNine G) :=
    Census.local_result five leaf crit free (goodNine_degree G v hv)
      (link_restrictions mc me rst dv free crit hv)
  exact ⟨fun v hv => (localFacts v hv).1,fun v hv => (localFacts v hv).2⟩

#check finite_lemma
#print axioms finite_lemma
end SevenColour
