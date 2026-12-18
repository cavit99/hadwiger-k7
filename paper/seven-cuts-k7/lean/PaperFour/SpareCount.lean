import PaperFour

namespace PaperFour.SpareCount
open C21 C21.Graph Finset
open scoped Classical
theorem forced_full_palette : ∀ (G : Graph) (q : ℕ) (U : Finset (Fin G.n)) (f : Fin G.n → Fin q) (i j : Fin q),
    6 ≤ q → U.card + 2 ≤ q →
    q - 3 < ((U.image f) \ ({i,j} : Finset (Fin q))).card →
    U.card + 2 = q ∧ Set.InjOn f (↑U : Set (Fin G.n)) ∧
      (∀ u ∈ U, f u ≠ i ∧ f u ≠ j) ∧
      ∀ R : Finset (Fin G.n), (∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → f x = f y) →
      ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Within G.graph (fun v => v ∈ R) x y := by
  intro G q U f i j hq hU himg
  have h2 : 2 ≤ q := (Nat.le_add_right 2 4).trans hq
  have h3q : 3 ≤ q := (Nat.le_add_right 3 3).trans hq
  have hUle : U.card ≤ q - 2 := by
    have h := Nat.sub_le_sub_right hU 2
    rwa [Nat.add_sub_cancel] at h
  have hs_le_im : ((U.image f) \ ({i,j} : Finset (Fin q))).card ≤ (U.image f).card :=
    card_le_card sdiff_subset
  have him_le_U : (U.image f).card ≤ U.card := card_image_le
  have hsub1 : 1 ≤ q - 2 := by
    have h := Nat.sub_le_sub_right h3q 2
    have h1 : (3 : ℕ) - 2 = 1 := rfl
    rwa [h1] at h
  have hsplit : q - 3 = q - 2 - 1 := (Nat.sub_sub q 2 1).symm
  have h32 : q - 3 + 1 = q - 2 := by
    rw [hsplit]
    exact Nat.sub_add_cancel hsub1
  have hq_le_s : q - 2 ≤ ((U.image f) \ ({i,j} : Finset (Fin q))).card := by
    rw [← h32]
    exact Nat.succ_le_of_lt himg
  have hsdiff_card : ((U.image f) \ ({i,j} : Finset (Fin q))).card = q - 2 :=
    le_antisymm (hs_le_im.trans (him_le_U.trans hUle)) hq_le_s
  have him_card : (U.image f).card = q - 2 :=
    le_antisymm (him_le_U.trans hUle) (hq_le_s.trans hs_le_im)
  have hUcard : U.card = q - 2 :=
    le_antisymm hUle (hq_le_s.trans (hs_le_im.trans him_le_U))
  have hadd : U.card + 2 = q := by
    rw [hUcard]
    exact Nat.sub_add_cancel h2
  have himU : (U.image f).card = U.card := him_card.trans hUcard.symm
  have hinj : Set.InjOn f (↑U : Set (Fin G.n)) := (card_image_iff).mp himU
  have hfin : (U.image f) \ ({i,j} : Finset (Fin q)) = U.image f :=
    eq_of_subset_of_card_le sdiff_subset (le_of_eq (him_card.trans hsdiff_card.symm))
  have havoid : ∀ u ∈ U, f u ≠ i ∧ f u ≠ j := by
    intro u hu
    have hmem : f u ∈ U.image f := mem_image_of_mem f hu
    rw [← hfin] at hmem
    have hnot : f u ∉ ({i,j} : Finset (Fin q)) := (mem_sdiff.mp hmem).2
    rw [mem_insert, mem_singleton] at hnot
    push_neg at hnot
    exact hnot
  refine ⟨hadd, hinj, havoid, ?_⟩
  intro R hmon x hx y hy hxy hW
  have hpath : ∀ {a b : Fin G.n}, Within G.graph (fun v => v ∈ R) a b → f a = f b := by
    intro a b hab
    induction hab with
    | refl => rfl
    | step w adj hz ih =>
      exact Eq.trans ih (hmon _ (Within.finish w) _ hz adj)
  exact hxy (hinj hx hy (hpath hW))

end PaperFour.SpareCount

#print axioms PaperFour.SpareCount.forced_full_palette
