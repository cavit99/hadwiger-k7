import PaperFour

namespace PaperFour.SinglePalette
open C21 C21.Graph Finset
open scoped Classical
theorem injOn_delete_b (G : Graph) (T : Finset (Fin G.n)) (f : Fin G.n → Fin 6)
    (a b : Fin G.n)
    (h : ∀ x ∈ T, ∀ y ∈ T,
      f x = f y ↔ x = y ∨ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) :
    Set.InjOn f (↑(T \ {b}) : Set (Fin G.n)) := by
  intro x hx y hy hxy
  simp only [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_singleton] at hx hy
  cases (h x hx.1 y hy.1).mp hxy with
  | inl hxy => exact hxy
  | inr hpair =>
    cases hpair with
    | inl hp => exact absurd hp.2 hy.2
    | inr hp => exact absurd hp.1 hx.2
theorem single_palette : ∀ (G : Graph) (D T : Finset (Fin G.n)) (f : (Fin G.n → Fin 6)) (a b : Fin G.n), T ⊆ D → (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → f x ≠ f y) → a ∈ T → b ∈ T → a ≠ b → (∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ x = y ∨ ((x = a ∧ y = b) ∨ (x = b ∧ y = a))) →
T.card = 7 → T.image f = univ ∧ Set.BijOn f (↑(T \ {a,b}) : Set (Fin G.n)) {c | c ≠ f a} := by
  intro G D T f a b _ _ ha hb hab hcol hcard
  have hinj : Set.InjOn f (↑(T \ {b}) : Set (Fin G.n)) := injOn_delete_b G T f a b hcol
  have hcardb : (T \ {b}).card = 6 := by
    rw [card_sdiff, inter_eq_left.mpr (singleton_subset_iff.mpr hb), card_singleton, hcard]
  have himb : (T \ {b}).image f = univ :=
    eq_of_subset_of_card_le (subset_univ ((T \ {b}).image f)) (by
      rw [card_univ, card_image_of_injOn hinj, hcardb, Fintype.card_fin])
  have hTb : T \ {b} ⊆ T := fun x hx => (mem_sdiff.mp hx).1
  have himT : T.image f = univ :=
    le_antisymm (subset_univ (T.image f)) (by
      rw [← himb]
      exact image_mono f hTb)
  have hnot : a ∉ ({b} : Finset (Fin G.n)) := by
    rw [mem_singleton]
    exact hab
  have hcardPair : ({a, b} : Finset (Fin G.n)).card = 2 := by
    rw [card_insert_of_notMem hnot, card_singleton]
  have hpair : ({a, b} : Finset (Fin G.n)) ⊆ T := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with hxa | hxb
    · rw [hxa]
      exact ha
    · rw [hxb]
      exact hb
  have hcardab : (T \ {a, b}).card = 5 := by
    rw [card_sdiff, inter_eq_left.mpr hpair, hcardPair, hcard]
  have hsub : (↑(T \ {a, b}) : Set (Fin G.n)) ⊆ ↑(T \ {b}) := by
    intro x hx
    rw [mem_coe, mem_sdiff, mem_insert, mem_singleton] at hx
    rw [mem_coe, mem_sdiff, mem_singleton]
    exact ⟨hx.1, fun hxb => hx.2 (Or.inr hxb)⟩
  have hinjab : Set.InjOn f (↑(T \ {a, b}) : Set (Fin G.n)) := Set.InjOn.mono hsub hinj
  have hmaps : Set.MapsTo f (↑(T \ {a, b}) : Set (Fin G.n)) {c | c ≠ f a} := by
    intro x hx
    rw [mem_coe, mem_sdiff, mem_insert, mem_singleton] at hx
    rcases hx with ⟨hxT, hxne⟩
    intro hfeq
    rcases (hcol x hxT a ha).mp hfeq with hxa | hrest
    · exact hxne (Or.inl hxa)
    · rcases hrest with ⟨hxa, _⟩ | ⟨hxb, _⟩
      · exact hxne (Or.inl hxa)
      · exact hxne (Or.inr hxb)
  have htarget : (univ.erase (f a)).card = 5 := by
    rw [card_erase_of_mem (mem_univ (f a)), card_univ, Fintype.card_fin]
  have himErase : (T \ {a, b}).image f = univ.erase (f a) := by
    apply eq_of_subset_of_card_le
    · intro c hc
      rw [mem_image] at hc
      rcases hc with ⟨x, hx, hfx⟩
      rw [mem_erase, ← hfx]
      exact ⟨hmaps (mem_coe.mpr hx), mem_univ _⟩
    · rw [card_image_of_injOn hinjab, hcardab, htarget]
  have hsurj : Set.SurjOn f (↑(T \ {a, b}) : Set (Fin G.n)) {c | c ≠ f a} := by
    intro c hc
    have hcmem : c ∈ univ.erase (f a) := by
      rw [mem_erase]
      exact ⟨hc, mem_univ _⟩
    rw [← himErase, mem_image] at hcmem
    rcases hcmem with ⟨x, hx, hfx⟩
    exact ⟨x, mem_coe.mpr hx, hfx⟩
  exact ⟨himT, ⟨hmaps, hinjab, hsurj⟩⟩

end PaperFour.SinglePalette

#print axioms PaperFour.SinglePalette.single_palette
