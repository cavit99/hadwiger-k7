import SevenColour.FiveCover
import SevenColour.FiniteLemma

namespace SevenColour
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset Kempe

/-- The nonnegative slack in Mader's bound. -/
noncomputable def slack (G : Graph) := 5 * G.n - (G.edges + 15)

variable {G : Graph}

theorem slack_eq (facts : SevenCutFacts G) :
    slack G + G.edges + 15 = 5 * G.n := by
  have h := facts.initial.extremal
  unfold slack
  omega

theorem lower_count (kt : ThreeCliques) (facts : SevenCutFacts G)
    (free : ¬ IsMinor K7 G.graph) :
    2 * slack G + excess G + 16 ≤ (goodNine G).card := by
  classical
  obtain ⟨U,small,cover⟩ := cover_fives kt facts free
  obtain ⟨w,high⟩ := facts.initial.high
  have point (v : Fin G.n) (_ : v ∈ univ) :
      10 + (G.deg v - 10) ≤ G.deg v +
        (if v ∈ goodNine G then 1 else 0) + (if v ∈ U then 1 else 0) +
        (if v = w then 2 else 0) := by
    have low := facts.initial.eight v
    by_cases vw : v = w
    · rw [if_pos vw]; omega
    rw [if_neg vw]
    have h := high v vw
    by_cases nine : G.deg v = 9
    · by_cases inside : InFive G v
      · rw [if_pos (cover v inside)]; omega
      have m : v ∈ goodNine G := mem_filter.mpr ⟨mem_univ _,nine,inside⟩
      rw [if_pos m]; omega
    omega
  have count := sum_le_sum point
  have hand : (∑ v : Fin G.n, G.deg v) = 2 * G.edges := G.graph.sum_degrees_eq_twice_card_edges
  have eq (A : Finset (Fin G.n)) : univ.filter (· ∈ A) = A := by ext; simp
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib,sum_add_distrib,hand,sum_const,
    smul_eq_mul,card_univ,Fintype.card_fin,sum_boole,sum_boole,eq,eq,Nat.cast_id,Nat.cast_id,
    sum_ite_eq',if_pos (mem_univ w)] at count
  have s := slack_eq facts
  unfold excess
  omega

theorem lower_bound (mc : MaderConnectivity) (me : MaderEdgeBound)
    (rst : RSTDegrees) (dv : RootedTargets) (kt : ThreeCliques)
    (G : Graph) (free : ¬ IsMinor K7 G.graph) (crit : CriticalAt 7 G) :
    2 * slack G + excess G + 16 ≤ (goodNine G).card :=
  lower_count kt (section_two mc me rst dv G free crit) free

#check lower_bound
#print axioms lower_bound
end SevenColour
