import PaperFour.OnePin

namespace PaperFour.EqualNormalize
open C21 C21.Graph Finset
open scoped Classical
theorem equal_normalize : ∀ (G : Graph) (q : ℕ) (U : Finset (Fin G.n)) (f : Fin G.n → Fin q) (a i j h : Fin q), 6 ≤ q →
    ((U.image f).erase a).card ≤ q - 3 →
    ∃ e : Equiv.Perm (Fin q), e a = h ∧
      ∀ x ∈ U, f x ≠ a → e (f x) ≠ i ∧ e (f x) ≠ j ∧ e (f x) ≠ h := by
  intro G q U f a i j h hq hcard
  let S : Finset (Fin q) := (U.image f).erase a
  let tail : Finset (Fin q) := insert h (∅ : Finset (Fin q))
  let pair : Finset (Fin q) := insert j tail
  let F : Finset (Fin q) := insert i pair
  have ha : a ∉ S := fun haS => (Finset.mem_erase.mp haS).1 rfl
  have hhtail : h ∈ tail := Finset.mem_insert_self h (∅ : Finset (Fin q))
  have hh : h ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hhtail)
  have htail : tail.card ≤ 1 := by
    calc
      tail.card ≤ (∅ : Finset (Fin q)).card + 1 :=
        Finset.card_insert_le h (∅ : Finset (Fin q))
      _ = 0 + 1 := by rw [Finset.card_empty]
      _ = 1 := rfl
  have hpair : pair.card ≤ 2 := by
    calc
      pair.card ≤ tail.card + 1 := Finset.card_insert_le j tail
      _ ≤ 1 + 1 := Nat.add_le_add_right htail 1
      _ = 2 := rfl
  have hFcard : F.card ≤ 3 := by
    calc
      F.card ≤ pair.card + 1 := Finset.card_insert_le i pair
      _ ≤ 2 + 1 := Nat.add_le_add_right hpair 1
      _ = 3 := rfl
  have hsum : S.card + F.card ≤ q := by
    have h3 : 3 ≤ q :=
      Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_refl 3)))) hq
    exact Nat.le_trans (Nat.add_le_add hcard hFcard) (Nat.le_of_eq (Nat.sub_add_cancel h3))
  obtain ⟨e, hea, heS⟩ := OnePin.rename_one_pin q S F a h ha hh hsum
  refine ⟨e, hea, ?_⟩
  intro x hx hxa
  have hxS : f x ∈ S := Finset.mem_erase.mpr ⟨hxa, Finset.mem_image_of_mem f hx⟩
  have hnot : e (f x) ∉ F := heS (f x) hxS
  refine ⟨?_, ?_, ?_⟩
  · intro hi
    have hiF : i ∈ F := Finset.mem_insert_self i pair
    rw [← hi] at hiF
    exact hnot hiF
  · intro hj
    have hjF : j ∈ F := Finset.mem_insert_of_mem (Finset.mem_insert_self j tail)
    rw [← hj] at hjF
    exact hnot hjF
  · intro hh'
    rw [← hh'] at hh
    exact hnot hh

end PaperFour.EqualNormalize

#print axioms PaperFour.EqualNormalize.equal_normalize
