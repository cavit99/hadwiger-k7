import PaperFour.CliquePartner
import PaperFour.CountPartners

namespace PaperFour.CliqueCap
open C21 C21.Graph Finset
open scoped Classical
theorem distinct_five_inter_card_le {G : Graph} {A B : Finset (Fin G.n)}
    (hA : A.card = 5) (hB : B.card = 5) (hneq : A ≠ B) : (A ∩ B).card ≤ 4 := by
  by_contra hgt
  have hge : 5 ≤ (A ∩ B).card := Nat.succ_le_of_lt (Nat.not_le.mp hgt)
  have hle : (A ∩ B).card ≤ A.card := card_le_card (inter_subset_left : A ∩ B ⊆ A)
  have hgeA : A.card ≤ (A ∩ B).card := by
    rw [hA]
    exact hge
  have heqc : (A ∩ B).card = A.card := le_antisymm hle hgeA
  have hinter : A ∩ B = A :=
    eq_of_subset_of_card_le (inter_subset_left : A ∩ B ⊆ A) (le_of_eq heqc.symm)
  have hsub : A ⊆ B := by
    rw [← hinter]
    exact inter_subset_right
  have hleBA : B.card ≤ A.card := by
    rw [hA, hB]
  exact hneq (eq_of_subset_of_card_le hsub hleBA)
theorem inter_ne_four_le_three {G : Graph} {A B : Finset (Fin G.n)}
    (hA : A.card = 5) (hB : B.card = 5) (hneq : A ≠ B)
    (hne : (A ∩ B).card ≠ 4) : (A ∩ B).card ≤ 3 := by
  exact Nat.le_of_lt_succ (lt_of_le_of_ne (distinct_five_inter_card_le hA hB hneq) hne)
theorem clique_cap : ∀ (G : Graph) (F : Finset (Finset (Fin G.n))), (∀ X ∈ F, X.card = 5 ∧ (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v)) →
    (∀ X : Finset (Fin G.n), X.card = 3 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) →
      ∀ Y : Finset (Fin G.n), (∀ y ∈ Y, ∀ x ∈ X, G.graph.Adj y x) → Y.card ≤ 3) →
    (∀ X : Finset (Fin G.n), X.card = 6 → (∀ u ∈ X, ∀ v ∈ X, u ≠ v → G.graph.Adj u v) → False) →
    (∀ A ∈ F, ∀ B ∈ F, ∀ C ∈ F, A ≠ B → A ≠ C → B ≠ C →
      (A ∩ B).card ≤ 3 → (A ∩ C).card ≤ 3 → (B ∩ C).card ≤ 3 → False) →
    F.card ≤ 4 := by
  intro G F hF htri h6 hcap
  refine CountPartners.count_partners (Finset (Fin G.n)) F (fun A B => (A ∩ B).card = 4) ?_ ?_ ?_
  · intro x _ y _ hxy
    rw [inter_comm] at hxy
    exact hxy
  · intro x hx y hy z hz hxy hxz hyz rxy rxz
    exact CliquePartner.unique_partner G F hF htri h6 x hx y hy z hz hxy hxz hyz rxy rxz
  · intro x hx y hy z hz hxy hxz hyz nxy nxz nyz
    exact hcap x hx y hy z hz hxy hxz hyz
      (inter_ne_four_le_three (hF x hx).1 (hF y hy).1 hxy nxy)
      (inter_ne_four_le_three (hF x hx).1 (hF z hz).1 hxz nxz)
      (inter_ne_four_le_three (hF y hy).1 (hF z hz).1 hyz nyz)

end PaperFour.CliqueCap

#print axioms PaperFour.CliqueCap.clique_cap
