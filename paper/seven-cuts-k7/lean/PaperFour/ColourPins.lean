import PaperFour.TwoPins

namespace PaperFour.ColourPins
open C21 C21.Graph Finset
open scoped Classical
theorem pin_residual : ∀ (G : Graph) (q : ℕ) (U : Finset (Fin G.n)) (f : Fin G.n → Fin q) (a b i j h : Fin q),
    a ≠ b → i ≠ j → ((U.image f) \ ({a,b} : Finset (Fin q))).card ≤ q - 3 → 3 ≤ q →
    ∃ e : Equiv.Perm (Fin q), e a = i ∧ e b = j ∧
      ∀ x ∈ U, f x ≠ a → f x ≠ b → e (f x) ≠ i ∧ e (f x) ≠ j ∧ e (f x) ≠ h := by
  intro G q U f a b i j h hab hij hcard hq
  let S : Finset (Fin q) := (U.image f) \ ({a, b} : Finset (Fin q))
  let F : Finset (Fin q) := ({i, j, h} : Finset (Fin q))
  have haS : a ∉ S := by
    intro ha
    exact (Finset.mem_sdiff.mp ha).2 (Finset.mem_insert_self a ({b} : Finset (Fin q)))
  have hbS : b ∉ S := by
    intro hb
    exact (Finset.mem_sdiff.mp hb).2 (Finset.mem_insert_of_mem (Finset.mem_singleton_self b))
  have hiF : i ∈ F := Finset.mem_insert_self i ({j, h} : Finset (Fin q))
  have hjF : j ∈ F :=
    Finset.mem_insert_of_mem (Finset.mem_insert_self j ({h} : Finset (Fin q)))
  have hc : ({h} : Finset (Fin q)).card = 1 := Finset.card_singleton h
  have hjc : ({j, h} : Finset (Fin q)).card ≤ 1 + 1 :=
    (congrArg (fun n : ℕ => n + 1) hc) ▸ Finset.card_insert_le j ({h} : Finset (Fin q))
  have hFcard : F.card ≤ 3 :=
    Nat.le_trans (Finset.card_insert_le i ({j, h} : Finset (Fin q)))
      (Nat.add_le_add_right hjc 1)
  have hsum : S.card + F.card ≤ q :=
    Nat.le_trans (Nat.add_le_add hcard hFcard) (Nat.le_of_eq (Nat.sub_add_cancel hq))
  obtain ⟨e, hea, heb, he⟩ :=
    PaperFour.TwoPins.rename_two_pins q S F a b i j hab hij haS hbS hiF hjF hsum
  refine ⟨e, hea, heb, ?_⟩
  intro x hx hfa hfb
  have hxS : f x ∈ S := by
    rw [Finset.mem_sdiff]
    refine ⟨?_, ?_⟩
    · rw [Finset.mem_image]
      exact ⟨x, hx, rfl⟩
    · intro hmem
      rw [Finset.mem_insert, Finset.mem_singleton] at hmem
      rcases hmem with h | h
      · exact hfa h
      · exact hfb h
  have hnot : e (f x) ∉ F := he (f x) hxS
  refine ⟨?_, ?_, ?_⟩
  · intro hEq
    apply hnot
    rw [hEq]
    exact Finset.mem_insert_self i ({j, h} : Finset (Fin q))
  · intro hEq
    apply hnot
    rw [hEq]
    exact Finset.mem_insert_of_mem (Finset.mem_insert_self j ({h} : Finset (Fin q)))
  · intro hEq
    apply hnot
    rw [hEq]
    exact Finset.mem_insert_of_mem
      (Finset.mem_insert_of_mem (Finset.mem_singleton_self h))

end PaperFour.ColourPins

#print axioms PaperFour.ColourPins.pin_residual
