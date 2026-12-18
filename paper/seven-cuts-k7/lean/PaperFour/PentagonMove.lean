import PaperFour

namespace PaperFour.PentagonMove
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_move : ∀ (A B : Finset (Fin 5)) (e : Bool), ∀ p : Fin 5 ≃ Fin 5, (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x))) → (∀ x ∈ B, ∀ y ∈ B, ¬ ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x)) → A.card ≤ B.card → (e = true → Disjoint A B) → (∀ x ∈ (B.image p), ∀ y ∈ (B.image p), ¬ ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x)) ∧ (A.image p).card ≤ (B.image p).card ∧ (e = true → Disjoint (A.image p) (B.image p)) := by
  intro A B e p hAdj hIndependent hCard hDisjoint
  refine ⟨?_, ?_, ?_⟩
  · intro x hx y hy hxy
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hby⟩ := Finset.mem_image.mp hy
    rw [← hax, ← hby] at hxy
    exact hIndependent a ha b hb ((hAdj a b).mpr hxy)
  · simpa only [Finset.card_image_of_injective A p.injective,
      Finset.card_image_of_injective B p.injective] using hCard
  · intro he
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    obtain ⟨a, ha, hax⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, hbx⟩ := Finset.mem_image.mp hy
    have hab : a = b := p.injective (hax.trans hbx.symm)
    rw [hab] at ha
    exact Finset.disjoint_left.mp (hDisjoint he) ha hb

end PaperFour.PentagonMove

#print axioms PaperFour.PentagonMove.pentagon_move
