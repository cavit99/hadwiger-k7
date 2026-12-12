import SevenColour.MatchingBudget

namespace SevenColour
open C21 C21.Graph C21.Graph.RootedSeparation Finset Matching Kempe

variable {G : Graph} {X : Finset (Fin G.n)}

theorem two_low_edges (large : 3 ≤ X.card) (choices : ThreeChoices G X) :
    ∃ e f : Pair G, Apart (G := G) e f ∧ Low G e.1 e.2 ∧ Low G f.1 f.2 := by
  obtain ⟨a,ax⟩ := card_pos.mp (show 0 < X.card by omega)
  obtain ⟨U,u,au⟩ := choices a ax
  obtain ⟨b,bu⟩ := card_pos.mp (show 0 < U.card by omega)
  have edge := (au b bu).1
  have pair : ({a,b} : Finset (Fin G.n)).card = 2 := by simp [edge.1.ne]
  obtain ⟨c,cx,out⟩ := not_subset.mp
    (show ¬ X ⊆ {a,b} from fun h => by have := card_le_card h; omega)
  obtain ⟨V,v,cv⟩ := choices c cx
  obtain ⟨d,dv,avoid⟩ := not_subset.mp
    (show ¬ V ⊆ {a,b} from fun h => by have := card_le_card h; omega)
  simp only [mem_insert,mem_singleton,not_or] at out avoid
  exact ⟨(a,b),(c,d),⟨Ne.symm out.1,Ne.symm avoid.1,Ne.symm out.2,Ne.symm avoid.2⟩,
    edge,(cv d dv).1⟩

theorem slack_three {p : ℕ} (large : 3 ≤ X.card) (choices : ThreeChoices G X)
    (budget : MatchingBudget G p) : 3 ≤ p := by
  classical
  obtain ⟨e,f,apart,a,b⟩ := two_low_edges large choices
  have ne : e ≠ f := fun h => apart.1 (congrArg Prod.fst h)
  have dis : DisjointPairs G {e,f} := by
    intro i mi j mj diff
    simp only [mem_insert,mem_singleton] at mi mj
    rcases mi with rfl | rfl <;> rcases mj with rfl | rfl
    · contradiction
    · exact apart
    · exact apart_symm apart
    contradiction
  have result := budget {e,f} dis (by
    intro i mi
    simp only [mem_insert,mem_singleton] at mi
    rcases mi with rfl | rfl <;> assumption)
  have zero (g : Pair G) : charge G g g = 0 := if_neg fun h => h.1.1 rfl
  have small (i j : Pair G) : charge G i j ≤ 1 := by unfold charge; split <;> decide
  have bound : conflicts G {e,f} ≤ 2 := by
    rw [sum_conflicts,sum_insert (by simp [ne]),sum_singleton,
      sum_insert (by simp [ne]),sum_singleton,sum_insert (by simp [ne]),sum_singleton,zero,zero]
    have := small e f
    have := small f e
    omega
  rw [card_insert_of_not_mem (by simp [ne]),card_singleton] at result
  omega

structure CountFacts (G : Graph) : Prop extends SevenCutFacts G where
  large : 2 * slack G + excess G + 16 ≤ (goodNine G).card
  two : TwoTriangles G (goodNine G)
  choices : ThreeChoices G (goodNine G)
  budget : MatchingBudget G (slack G)
  three : 3 ≤ slack G

theorem section_four (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (kt : ThreeCliques)
    (five : FiveTargets) (leaf : AddLeaf)
    (G : Graph) (free : ¬ IsMinor K7 G.graph) (crit : CriticalAt 7 G) : CountFacts G := by
  have facts := section_two mc me rst dv G free crit
  have large := lower_count kt facts free
  obtain ⟨two,choices⟩ := finite_lemma mc me rst dv five leaf G free crit
  have budget := matching_budget me facts free
  exact ⟨facts,large,two,choices,budget,slack_three (by omega) choices budget⟩

#check section_four
#print axioms section_four
end SevenColour
