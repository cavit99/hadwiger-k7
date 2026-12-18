import PaperFour.ThreeScore

namespace PaperFour.RowTies
open C21 C21.Graph Finset
open scoped Classical
theorem row_ties : ∀ N : Fin 3 → Finset (Fin 4), let score := fun i : Fin 3 => ∑ j : Fin 3, (N i ∩ N j).card; ∀ p : Fin 3 ≃ Fin 3, (∀ i j : Fin 3, i < j → (N (p i)).card ≤ (N (p j)).card ∧ ((N (p i)).card = (N (p j)).card → score (p j) ≤ score (p i))) → let A := N (p 0); let B := N (p 1); let C := N (p 2); (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) ∧ (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card) := by
  intro N
  dsimp only
  intro p hp
  let score := fun i : Fin 3 => ∑ j : Fin 3, (N i ∩ N j).card
  let A := N (p 0)
  let B := N (p 1)
  let C := N (p 2)
  have d01 : p 0 ≠ p 1 := fun e =>
    (by decide : (0 : Fin 3) ≠ 1) (p.injective e)
  have d02 : p 0 ≠ p 2 := fun e =>
    (by decide : (0 : Fin 3) ≠ 2) (p.injective e)
  have d12 : p 1 ≠ p 2 := fun e =>
    (by decide : (1 : Fin 3) ≠ 2) (p.injective e)
  have s0 : score (p 0) = A.card + (A ∩ B).card + (A ∩ C).card :=
    PaperFour.ThreeScore.three_score N (p 0) (p 1) (p 2) d01 d02 d12
  have s1 : score (p 1) = B.card + (B ∩ A).card + (B ∩ C).card :=
    PaperFour.ThreeScore.three_score N (p 1) (p 0) (p 2) (Ne.symm d01) d12 d02
  have s2 : score (p 2) = C.card + (C ∩ A).card + (C ∩ B).card :=
    PaperFour.ThreeScore.three_score N (p 2) (p 0) (p 1) (Ne.symm d02) (Ne.symm d12) d01
  change (A.card = B.card → (B ∩ C).card ≤ (A ∩ C).card) ∧
    (B.card = C.card → (A ∩ C).card ≤ (A ∩ B).card)
  constructor
  · intro hAB
    have h : score (p 1) ≤ score (p 0) := (hp 0 1 (by decide)).2 hAB
    rw [s1, s0, inter_comm B A] at h
    omega
  · intro hBC
    have h : score (p 2) ≤ score (p 1) := (hp 1 2 (by decide)).2 hBC
    rw [s2, s1, inter_comm C A, inter_comm C B, inter_comm B A] at h
    omega

end PaperFour.RowTies

#print axioms PaperFour.RowTies.row_ties
