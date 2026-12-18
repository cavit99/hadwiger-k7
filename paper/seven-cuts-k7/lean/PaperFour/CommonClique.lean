import PaperFour

namespace PaperFour.CommonClique
open C21 C21.Graph Finset
open scoped Classical
def witnessImage {G : Graph} {T : Finset (Fin G.n)} {F : Finset (Finset (Fin G.n))}
    (f : ↥F → ↥T) : Finset (Fin G.n) :=
  (univ : Finset (↥F)).image (fun A => (f A).val)

lemma witnessImage_card {G : Graph} {T : Finset (Fin G.n)} {F : Finset (Finset (Fin G.n))}
    {f : ↥F → ↥T} (hf : Function.Injective f) : (witnessImage f).card = F.card := by
  have hfi : Function.Injective (fun A : ↥F => (f A).val) :=
    fun A B h => hf (Subtype.val_injective h)
  rw [witnessImage, card_image_of_injective _ hfi, card_univ, Fintype.card_coe]
lemma witnessImage_adj {G : Graph} {T : Finset (Fin G.n)}
    {F : Finset (Finset (Fin G.n))} {f : ↥F → ↥T}
    (hmem : ∀ A B : ↥F, (f A).val ∈ B.val ↔ A ≠ B)
    (hcl : ∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y)
    (hcard : 3 ≤ F.card) {x y : Fin G.n}
    (hx : x ∈ witnessImage f) (hy : y ∈ witnessImage f) (hxy : x ≠ y) :
    G.graph.Adj x y := by
  simp only [witnessImage, Finset.mem_image] at hx hy
  rcases hx with ⟨A, _, rfl⟩
  rcases hy with ⟨B, _, rfl⟩
  have hAB : A ≠ B := by
    intro h
    subst h
    exact hxy rfl
  obtain ⟨C, hCA, hCB⟩ : ∃ C : ↥F, C ≠ A ∧ C ≠ B := by
    by_contra h
    have hpair : ∀ C : ↥F, C = A ∨ C = B := by
      intro C
      by_contra hC
      apply h
      exact ⟨C, fun hCA => hC (Or.inl hCA), fun hCB => hC (Or.inr hCB)⟩
    let g : ↥F → Bool := fun C => decide (C = A)
    have hga : g A = true := by
      dsimp [g]
      rw [decide_eq_true]
      rfl
    have hgb : g B = false := by
      dsimp [g]
      rw [decide_eq_false]
      exact hAB.symm
    have hg : Function.Injective g := by
      intro C D hCD
      rcases hpair C with hC | hC
      · rcases hpair D with hD | hD
        · exact hC.trans hD.symm
        · subst hC
          subst hD
          rw [hga, hgb] at hCD
          cases hCD
      · rcases hpair D with hD | hD
        · subst hC
          subst hD
          rw [hgb, hga] at hCD
          cases hCD
        · exact hC.trans hD.symm
    have him : ((univ : Finset (↥F)).image g).card = F.card := by
      rw [card_image_of_injective _ hg, card_univ, Fintype.card_coe]
    have hle : ((univ : Finset (↥F)).image g).card ≤ 2 := by
      have hcu : (univ : Finset Bool).card = 2 := by
        rw [card_univ, Fintype.card_bool]
      exact le_trans (card_le_card (subset_univ _)) (le_of_eq hcu)
    have hleF : F.card ≤ 2 := by
      rw [← him]
      exact hle
    exact Nat.not_le.mpr (Nat.lt_of_lt_of_le (Nat.lt_succ_self 2) hcard) hleF
  exact hcl C.val C.property (f A).val ((hmem A C).mpr hCA.symm) (f B).val
    ((hmem B C).mpr hCB.symm) hxy
theorem witness_clique : ∀ (G : Graph) (T : Finset (Fin G.n)) (F : Finset (Finset (Fin G.n))) (f : ↥F → ↥T),
    Function.Injective f → (∀ A B : ↥F, (f A).val ∈ B.val ↔ A ≠ B) →
    (∀ A ∈ F, ∀ x ∈ A, ∀ y ∈ A, x ≠ y → G.graph.Adj x y) →
    (∀ I ⊆ T, (∀ x ∈ I, ∀ y ∈ I, x ≠ y → G.graph.Adj x y) → I.card ≤ 3) →
    3 ≤ F.card → F.card = 3 := by
  intro G T F f hf hmem hcl hbound h3
  have hsub : witnessImage f ⊆ T := by
    rw [witnessImage]
    exact image_subset_iff.mpr fun A _ => (f A).property
  have hle : (witnessImage f).card ≤ 3 :=
    hbound (witnessImage f) hsub (fun x hx y hy hxy =>
      witnessImage_adj hmem hcl h3 hx hy hxy)
  rw [witnessImage_card hf] at hle
  exact le_antisymm hle h3

end PaperFour.CommonClique

#print axioms PaperFour.CommonClique.witness_clique
