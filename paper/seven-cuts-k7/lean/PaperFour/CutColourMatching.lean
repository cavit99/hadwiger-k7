import PaperFour.RepeatedPair

namespace PaperFour.CutColourMatching
open C21 C21.Graph Finset
open scoped Classical
theorem cut_colour_matching : ∀ (G : Graph) (T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6), Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → f x ≠ f y) → let m := E.filter (fun e => f (t e.1) = f (t e.2)); 1 ≤ m.card ∧ m.card ≤ 3 ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint ({e.1,e.2} : Finset (Fin 7)) {p.1,p.2}) ∧ (∀ i j : Fin 7, i ≠ j → (f (t i) = f (t j) ↔ (i,j) ∈ m ∨ (j,i) ∈ m)) := by
  intro G T t E f ht hT hE hI hf
  let m := E.filter (fun e => f (t e.1) = f (t e.2))
  have htmem (i : Fin 7) : t i ∈ T := (hT (t i)).2 ⟨i, rfl⟩
  have hm (i j : Fin 7) : (i,j) ∈ m ↔ i < j ∧ f (t i) = f (t j) := by
    change (i,j) ∈ E.filter (fun e => f (t e.1) = f (t e.2)) ↔ _
    rw [Finset.mem_filter, hE i j]
    constructor
    · rintro ⟨⟨hlt, _⟩, hc⟩
      exact ⟨hlt, hc⟩
    · rintro ⟨hlt, hc⟩
      exact ⟨⟨hlt, fun ha => hf (t i) (htmem i) (t j) (htmem j) ha hc⟩, hc⟩
  have hmatch (i j : Fin 7) (hij : i ≠ j) :
      f (t i) = f (t j) ↔ (i,j) ∈ m ∨ (j,i) ∈ m := by
    constructor
    · intro hc
      rcases lt_or_gt_of_ne hij with hlt | hgt
      · exact Or.inl ((hm i j).2 ⟨hlt, hc⟩)
      · exact Or.inr ((hm j i).2 ⟨hgt, hc.symm⟩)
    · rintro (h | h)
      · exact ((hm i j).1 h).2
      · exact ((hm j i).1 h).2.symm
  have hpartner (i j k : Fin 7) (hij : i ≠ j) (hik : i ≠ k)
      (hcj : f (t i) = f (t j)) (hck : f (t i) = f (t k)) : j = k := by
    by_contra hjk
    let I : Finset (Fin G.n) := {t i, t j, t k}
    have hcases (x : Fin G.n) (hx : x ∈ I) :
        x = t i ∨ x = t j ∨ x = t k := by
      simpa only [I, Finset.mem_insert, Finset.mem_singleton] using hx
    have hIT : I ⊆ T := by
      intro x hx
      rcases hcases x hx with hx | hx | hx
      · exact hx.symm ▸ htmem i
      · exact hx.symm ▸ htmem j
      · exact hx.symm ▸ htmem k
    have hcolour (x : Fin G.n) (hx : x ∈ I) : f x = f (t i) := by
      rcases hcases x hx with hx | hx | hx
      · exact congrArg f hx
      · exact (congrArg f hx).trans hcj.symm
      · exact (congrArg f hx).trans hck.symm
    have hind : G.graph.IsIndepSet (↑I : Set (Fin G.n)) := by
      intro a ha b hb _ hab
      exact hf a (hIT ha) b (hIT hb) hab
        ((hcolour a ha).trans (hcolour b hb).symm)
    have hij' : t i ≠ t j := fun h => hij (ht h)
    have hik' : t i ≠ t k := fun h => hik (ht h)
    have hjk' : t j ≠ t k := fun h => hjk (ht h)
    have hi : t i ∉ ({t j, t k} : Finset (Fin G.n)) := by
      simp [hij', hik']
    have hj : t j ∉ ({t k} : Finset (Fin G.n)) := by
      simp [hjk']
    have hcard : I.card = 3 := by
      change ({t i, t j, t k} : Finset (Fin G.n)).card = 3
      first
      | rw [Finset.card_insert_of_notMem hi, Finset.card_insert_of_notMem hj,
          Finset.card_singleton]
      | rw [Finset.card_insert_of_not_mem hi, Finset.card_insert_of_not_mem hj,
          Finset.card_singleton]
    have hsmall := hI I hIT hind
    omega
  have hdisj : ∀ e ∈ m, ∀ p ∈ m, e ≠ p →
      Disjoint ({e.1,e.2} : Finset (Fin 7)) {p.1,p.2} := by
    intro e he p hp hne
    have he' := (hm e.1 e.2).1 he
    have hp' := (hm p.1 p.2).1 hp
    rw [Finset.disjoint_left]
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · have h₁ : e.1 = p.1 := hx.symm.trans hy
      have h₂ : e.2 = p.2 := hpartner e.1 e.2 p.2 (ne_of_lt he'.1)
        (by rw [h₁]; exact ne_of_lt hp'.1) he'.2 (by rw [h₁]; exact hp'.2)
      exact hne (Prod.ext h₁ h₂)
    · have h₁ : e.1 = p.2 := hx.symm.trans hy
      have h₂ : e.2 = p.1 := hpartner e.1 e.2 p.1 (ne_of_lt he'.1)
        (by rw [h₁]; exact ne_of_gt hp'.1) he'.2 (by rw [h₁]; exact hp'.2.symm)
      exact (not_lt_of_ge (le_of_lt hp'.1)) (by simpa only [h₁, h₂] using he'.1)
    · have h₂ : e.2 = p.1 := hx.symm.trans hy
      have h₁ : e.1 = p.2 := hpartner e.2 e.1 p.2 (ne_of_gt he'.1)
        (by rw [h₂]; exact ne_of_lt hp'.1) he'.2.symm (by rw [h₂]; exact hp'.2)
      exact (not_lt_of_ge (le_of_lt hp'.1)) (by simpa only [h₁, h₂] using he'.1)
    · have h₂ : e.2 = p.2 := hx.symm.trans hy
      have h₁ : e.1 = p.1 := hpartner e.2 e.1 p.1 (ne_of_gt he'.1)
        (by rw [h₂]; exact ne_of_gt hp'.1) he'.2.symm (by rw [h₂]; exact hp'.2.symm)
      exact hne (Prod.ext h₁ h₂)
  have hlower : 1 ≤ m.card := by
    have hninj : ¬ Function.Injective (fun i : Fin 7 => f (t i)) := by
      intro hinj
      have hle : (7 : ℕ) ≤ 6 := by
        simpa using Fintype.card_le_of_injective (fun i : Fin 7 => f (t i)) hinj
      omega
    have hex : ∃ i j : Fin 7, i ≠ j ∧ f (t i) = f (t j) := by
      by_contra h
      apply hninj
      intro i j hc
      by_contra hne
      exact h ⟨i, j, hne, hc⟩
    obtain ⟨i, j, hne, hc⟩ := hex
    have hnon : m.Nonempty := by
      rcases (hmatch i j hne).1 hc with h | h
      · exact ⟨(i,j), h⟩
      · exact ⟨(j,i), h⟩
    exact Finset.card_pos.mpr hnon
  have hupper : m.card ≤ 3 := by
    let g : (↥m × Bool) → Fin 7 := fun x =>
      if x.2 then x.1.val.1 else x.1.val.2
    have hgmem (x : ↥m × Bool) :
        g x ∈ ({x.1.val.1, x.1.val.2} : Finset (Fin 7)) := by
      rcases x with ⟨e, b⟩
      cases b <;> simp [g]
    have hginj : Function.Injective g := by
      rintro ⟨e, b⟩ ⟨p, c⟩ h
      have hep : e = p := by
        apply Subtype.ext
        by_contra hne
        have hp := hgmem (p, c)
        rw [← h] at hp
        exact (Finset.disjoint_left.mp (hdisj e.val e.property p.val p.property hne))
          (hgmem (e, b)) hp
      subst p
      have hlt := ((hm e.val.1 e.val.2).1 e.property).1
      cases b <;> cases c
      · rfl
      · exact ((ne_of_gt hlt) (by simpa [g] using h)).elim
      · exact ((ne_of_lt hlt) (by simpa [g] using h)).elim
      · rfl
    have hcount : m.card * 2 ≤ 7 := by
      simpa [Fintype.card_prod] using Fintype.card_le_of_injective g hginj
    omega
  exact ⟨hlower, hupper, hdisj, hmatch⟩

end PaperFour.CutColourMatching

#print axioms PaperFour.CutColourMatching.cut_colour_matching
