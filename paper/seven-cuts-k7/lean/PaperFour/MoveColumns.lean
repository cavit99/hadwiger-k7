import PaperFour

namespace PaperFour.MoveColumns
open C21 C21.Graph Finset
open scoped Classical
theorem move_columns : ∀ (A B C : Finset (Fin 4)), ∀ p : Fin 4 ≃ Fin 4, (A.image p ∩ B.image p).card = (A ∩ B).card ∧ (A.image p ∪ B.image p).card = (A ∪ B).card ∧ (A.image p ∪ B.image p ∪ C.image p).card = (A ∪ B ∪ C).card ∧ (A.image p).card = A.card := by
  intro A B C p
  have hcard (S : Finset (Fin 4)) : (S.image p).card = S.card := by
    apply Finset.card_image_of_injective <;> exact p.injective
  have hinter : (A ∩ B).image p = A.image p ∩ B.image p := by
    ext z
    simp only [Finset.mem_image, Finset.mem_inter]
    constructor
    · rintro ⟨x, ⟨hxA, hxB⟩, hxz⟩
      exact ⟨⟨x, hxA, hxz⟩, ⟨x, hxB, hxz⟩⟩
    · rintro ⟨⟨x, hxA, hxz⟩, ⟨y, hyB, hyz⟩⟩
      have hxy : x = y := p.injective (hxz.trans hyz.symm)
      have hxB : x ∈ B := by
        rw [hxy]
        exact hyB
      exact ⟨x, ⟨hxA, hxB⟩, hxz⟩
  refine ⟨?_, ?_, ?_, hcard A⟩
  · simpa only [hinter] using hcard (A ∩ B)
  · simpa only [Finset.image_union] using hcard (A ∪ B)
  · simpa only [Finset.image_union] using hcard (A ∪ B ∪ C)

end PaperFour.MoveColumns

#print axioms PaperFour.MoveColumns.move_columns
