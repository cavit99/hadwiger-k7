import PaperFour

namespace PaperFour.FourPinCyclicColourBlocks
open C21 C21.Graph Finset
open scoped Classical
private def four_pin_near (i j : Fin 4) : Prop :=
  i + 1 = j ∨ j + 1 = i

private theorem four_pin_positions (i x y : Fin 4) :
    x = y ∨ four_pin_near x y ∨
      ((x = i ∨ y = i) ∧ four_pin_near x (i + 1) ∧ four_pin_near (i + 1) y) ∨
      ((x = i + 1 ∨ y = i + 1) ∧ four_pin_near x i ∧ four_pin_near i y) := by
  unfold four_pin_near
  first
  | revert i x y
    decide
  | fin_cases i <;> fin_cases x <;> fin_cases y <;> decide

private theorem four_pin_blocks_of_equal_edge (p : Fin 4 → Fin 4) (i : Fin 4)
    (hp : p i = p (i + 1)) :
    ((univ : Finset (Fin 4)).image p).card ≤ 3 ∧
    (∀ x y, p x = p y → x = y ∨ four_pin_near x y ∨
      (∃ k, p k = p x ∧ four_pin_near x k ∧ four_pin_near k y)) ∧
    (∀ a ∈ (univ : Finset (Fin 4)).image p,
      ∀ b ∈ (univ : Finset (Fin 4)).image p, a ≠ b →
        ∃ x y, p x = a ∧ p y = b ∧ four_pin_near x y) := by
  have hcover : ∀ k j : Fin 4, j = k ∨ j = k + 1 ∨ j = k + 2 ∨ j = k + 3 := by
    first
    | decide
    | intro k j
      fin_cases k <;> fin_cases j <;> decide
  have himage : ∀ a ∈ (univ : Finset (Fin 4)).image p,
      a = p i ∨ a = p (i + 2) ∨ a = p (i + 3) := by
    intro a ha
    obtain ⟨j, _, hj⟩ := Finset.mem_image.mp ha
    rcases hcover i j with h | h | h | h
    · exact Or.inl (hj.symm.trans (congrArg p h))
    · exact Or.inl (hj.symm.trans ((congrArg p h).trans hp.symm))
    · exact Or.inr (Or.inl (hj.symm.trans (congrArg p h)))
    · exact Or.inr (Or.inr (hj.symm.trans (congrArg p h)))
  have hedges : ∀ j : Fin 4, four_pin_near (j + 1) (j + 2) ∧
      four_pin_near (j + 2) (j + 3) ∧ four_pin_near (j + 3) j := by
    unfold four_pin_near
    first
    | decide
    | intro j
      fin_cases j <;> decide
  obtain ⟨h12, h23, h30⟩ := hedges i
  have flip {x y : Fin 4} (h : four_pin_near x y) : four_pin_near y x := by
    rcases h with h | h
    · exact Or.inr h
    · exact Or.inl h
  refine ⟨?_, ?_, ?_⟩
  · have hsub : (univ : Finset (Fin 4)).image p ⊆ {p i, p (i + 2), p (i + 3)} := by
      intro a ha
      simpa only [Finset.mem_insert, Finset.mem_singleton] using himage a ha
    calc
      _ ≤ ({p i, p (i + 2), p (i + 3)} : Finset (Fin 4)).card :=
        Finset.card_le_card hsub
      _ ≤ ({p (i + 2), p (i + 3)} : Finset (Fin 4)).card + 1 :=
        Finset.card_insert_le _ _
      _ ≤ (({p (i + 3)} : Finset (Fin 4)).card + 1) + 1 :=
        Nat.add_le_add_right (Finset.card_insert_le _ _) 1
      _ = 3 := by simp
  · intro x y hxy
    rcases four_pin_positions i x y with h | h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · obtain ⟨hx, h₁, h₂⟩ := h
      refine Or.inr (Or.inr ⟨i + 1, ?_, h₁, h₂⟩)
      rcases hx with hx | hy
      · exact hp.symm.trans (congrArg p hx).symm
      · exact hp.symm.trans ((congrArg p hy).symm.trans hxy.symm)
    · obtain ⟨hx, h₁, h₂⟩ := h
      refine Or.inr (Or.inr ⟨i, ?_, h₁, h₂⟩)
      rcases hx with hx | hy
      · exact hp.trans (congrArg p hx).symm
      · exact hp.trans ((congrArg p hy).symm.trans hxy.symm)
  · intro a ha b hb hab
    rcases himage a ha with hA | hA | hA <;> rcases himage b hb with hB | hB | hB
    · exact (hab (hA.trans hB.symm)).elim
    · exact ⟨i + 1, i + 2, hp.symm.trans hA.symm, hB.symm, h12⟩
    · exact ⟨i, i + 3, hA.symm, hB.symm, flip h30⟩
    · exact ⟨i + 2, i + 1, hA.symm, hp.symm.trans hB.symm, flip h12⟩
    · exact (hab (hA.trans hB.symm)).elim
    · exact ⟨i + 2, i + 3, hA.symm, hB.symm, h23⟩
    · exact ⟨i + 3, i, hA.symm, hB.symm, h30⟩
    · exact ⟨i + 3, i + 2, hA.symm, hB.symm, flip h23⟩
    · exact (hab (hA.trans hB.symm)).elim

theorem four_pin_cyclic_colour_blocks : ∀ (S : Finset (Fin 4)) (g : Fin 4 → Fin 4), (S.card ≤ 3 ∨ (∃ i : Fin 4, i ∈ S ∧ i + 1 ∈ S ∧ g i = g (i + 1))) → let near := fun i j : Fin 4 => i + 1 = j ∨ j + 1 = i; ∃ p : Fin 4 → Fin 4, (∀ i ∈ S, p i = g i) ∧ ((univ : Finset (Fin 4)).image p).card ≤ 3 ∧ (∀ i j, p i = p j → i = j ∨ near i j ∨ (∃ k, p k = p i ∧ near i k ∧ near k j)) ∧ (∀ a ∈ (univ : Finset (Fin 4)).image p, ∀ b ∈ (univ : Finset (Fin 4)).image p, a ≠ b → ∃ i j, p i = a ∧ p j = b ∧ near i j) := by
  intro S g h
  rcases h with hS | ⟨i, _, _, hp⟩
  · have hex : ∃ i : Fin 4, i ∉ S := by
      by_contra! hall
      have hfull : S = Finset.univ := Finset.eq_univ_of_forall hall
      have hs4 : S.card = 4 := by simp [hfull]
      omega
    obtain ⟨i, hi⟩ := hex
    let p : Fin 4 → Fin 4 := fun j => if j ∈ S then g j else g (i + 1)
    have hp : p i = p (i + 1) := by simp [p, hi]
    refine ⟨p, ?_, four_pin_blocks_of_equal_edge p i hp⟩
    intro j hj
    simp [p, hj]
  · exact ⟨g, fun _ _ => rfl, four_pin_blocks_of_equal_edge g i hp⟩

end PaperFour.FourPinCyclicColourBlocks

#print axioms PaperFour.FourPinCyclicColourBlocks.four_pin_cyclic_colour_blocks
