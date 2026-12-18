import PaperFour

namespace PaperFour.DiskTripleImage
open C21 C21.Graph Finset
open scoped Classical
theorem disk_triple_image : ∀ (n : ℕ) (W I : Finset (Fin n)) (g : Fin n → Fin 6) (i : Fin 6), I ⊆ W → W.card = 4 → I.card = 3 → (∀ x ∈ I, g x = i) → (W.image g).card ≤ 2 := by
  intro n W I g i hIW hW hI hg
  have hsub : W.image g ⊆ insert i ((W \ I).image g) := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := Finset.mem_image.mp hy
    by_cases hxI : x ∈ I
    · exact Finset.mem_insert.mpr (Or.inl (hxy.symm.trans (hg x hxI)))
    · exact Finset.mem_insert.mpr
        (Or.inr (Finset.mem_image.mpr ⟨x, Finset.mem_sdiff.mpr ⟨hx, hxI⟩, hxy⟩))
  have hinter : I ∩ W = I := by
    ext x
    exact ⟨fun hx => (Finset.mem_inter.mp hx).1,
      fun hx => Finset.mem_inter.mpr ⟨hx, hIW hx⟩⟩
  have hdiff : (W \ I).card = 1 := by
    rw [Finset.card_sdiff, hinter, hW, hI]
  have himage : ((W \ I).image g).card ≤ (W \ I).card :=
    Finset.card_image_le
  calc
    (W.image g).card ≤ (insert i ((W \ I).image g)).card :=
      Finset.card_le_card hsub
    _ ≤ ((W \ I).image g).card + 1 := by apply Finset.card_insert_le
    _ ≤ 2 := by omega

end PaperFour.DiskTripleImage

#print axioms PaperFour.DiskTripleImage.disk_triple_image
