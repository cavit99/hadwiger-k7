import SevenColour.EightPlans

namespace SevenColour.Eight
open C21 C21.Graph C21.Graph.RootedSeparation EndCount Finset

theorem slots : (univ : Finset Slot) = {0,1,2,3,4,5,6,7} := by decide +kernel

set_option maxHeartbeats 1000000 in
theorem choose_plan (a b n : ℕ) (f g : Slot → ℤ) (la : 10 ≤ a) (lb : 10 ≤ b)
    (total : a + b + 8 = n) (pf : ∀ i, 1 ≤ f i) (pg : ∀ i, 1 ≤ g i)
    (pair : ∀ i j, i ≠ j → f i + g i + f j + g j + 17 ≤ n) :
    ∃ p, (plan p).cost = 6 ∧ 7 ≤ score a f (ls p) ∧ 9 ≤ score b g (rs p) := by
  have f0 := pf 0
  have g0 := pg 0
  have f1 := pf 1
  have g1 := pg 1
  have f2 := pf 2
  have g2 := pg 2
  have f3 := pf 3
  have g3 := pg 3
  have f4 := pf 4
  have g4 := pg 4
  have f5 := pf 5
  have g5 := pg 5
  have f6 := pf 6
  have g6 := pg 6
  have f7 := pf 7
  have g7 := pg 7
  have p03 := pair 0 3 (by decide)
  have p12 := pair 1 2 (by decide)
  have p67 := pair 6 7 (by decide)
  rcases four_signs ((a : ℤ)-1+f 4+f 5) ((b : ℤ)-1+g 4+g 5)
    (f 0+f 3-f 1-f 2) (g 0+g 3-g 1-g 2) (f 6-f 7) (g 6-g 7) n
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    with win | win | win | win
  · refine ⟨0,rfl,?_⟩
    rw [show ls 0 = {0,3,4,5,6} by decide +kernel, show rs 0 = {1,2,4,5,6} by decide +kernel]
    simp (disch := decide) only [score,slots,sum_insert,sum_singleton]
    omega
  · refine ⟨1,rfl,?_⟩
    rw [show ls 1 = {0,3,4,5,7} by decide +kernel, show rs 1 = {1,2,4,5,7} by decide +kernel]
    simp (disch := decide) only [score,slots,sum_insert,sum_singleton]
    omega
  · refine ⟨4,rfl,?_⟩
    rw [show ls 4 = {1,2,4,5,6} by decide +kernel, show rs 4 = {0,3,4,5,6} by decide +kernel]
    simp (disch := decide) only [score,slots,sum_insert,sum_singleton]
    omega
  · refine ⟨5,rfl,?_⟩
    rw [show ls 5 = {1,2,4,5,7} by decide +kernel, show rs 5 = {0,3,4,5,7} by decide +kernel]
    simp (disch := decide) only [score,slots,sum_insert,sum_singleton]
    omega

variable {G : Graph} {D A B : Finset (Fin G.n)} (L : Layout G D)

include L in
theorem expanding (dv : RootedTargets) (facts : CountFacts G)
    (sa : Shore G D A) (sb : Shore G D B) (dis : Disjoint A B)
    (ea : Expands G A) (eb : Expands G B) (la : 10 ≤ A.card) (lb : 10 ≤ B.card)
    (total : A.card + B.card + 8 = G.n) : IsMinor K7 G.graph := by
  have pair (i j : Slot) (ne : i ≠ j) :
      incident L A i + incident L B i + incident L A j + incident L B j + 17 ≤ G.n := by
    have bound := pair_degree facts (L.t.injective.ne ne)
    have x := weight_split dis (L.t i)
    have y := weight_split dis (L.t j)
    unfold incident
    omega
  obtain ⟨p,cost,a,b⟩ := choose_plan _ _ _ _ _ la lb total
    (fun i => weight_pos sa (card_pos.mp (by omega)) ea (L.mem i))
    (fun i => weight_pos sb (card_pos.mp (by omega)) eb (L.mem i)) pair
  apply combine L _ (plans_valid p) sa sb dis
  · apply dense L dv facts.initial sa ea (Or.inl cost)
    rw [cost]
    exact a
  exact dense L dv facts.initial sb eb (Or.inr rfl) b

theorem single_plan (n : ℕ) (f : Slot → ℤ) (pos : ∀ i, 1 ≤ f i)
    (z w : Slot) (ends : (z = 0 ∧ w = 1) ∨ (z = 1 ∧ w = 0))
    (high : 4 ≤ f z) (joint : f z + f w ≤ (n : ℤ) + 2) :
    ∃ p, z ∉ rs p ∧ (plan p).cost = 6 ∧ 7 ≤ score n f (ls p) := by
  rcases ends with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
  · have first := pos 3
    have second := pos 5
    have win : 7 ≤ score n f (ls 0) ∨ 7 ≤ score n f (ls 9) := by
      rw [show ls 0 = {0,3,4,5,6} by decide +kernel, show ls 9 = {0,5,2,3,7} by decide +kernel]
      simp (disch := decide) only [score,slots,sum_insert,sum_singleton]
      omega
    exact win.elim (fun h => ⟨0,by decide +kernel,rfl,h⟩) (fun h => ⟨9,by decide +kernel,rfl,h⟩)
  · have first := pos 2
    have second := pos 4
    have win : 7 ≤ score n f (ls 4) ∨ 7 ≤ score n f (ls 13) := by
      rw [show ls 4 = {1,2,4,5,6} by decide +kernel, show ls 13 = {1,4,2,3,7} by decide +kernel]
      simp (disch := decide) only [score,slots,sum_insert,sum_singleton]
      omega
    exact win.elim (fun h => ⟨4,by decide +kernel,rfl,h⟩) (fun h => ⟨13,by decide +kernel,rfl,h⟩)

#print axioms expanding
#print axioms single_plan
end SevenColour.Eight
