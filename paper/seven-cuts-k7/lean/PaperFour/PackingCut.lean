import PaperFour
import C21.Linkage

namespace PaperFour.PackingCut
open C21 C21.Graph Finset
open scoped Classical
theorem packing_cut : ∀ (G : Graph) (W X Y : Finset (Fin G.n)), ∀ (k : ℕ) (H : SimpleGraph (Fin G.n)), (∀ S : Finset (Fin G.n), S.card < k → ∃ x ∈ X \ S, ∃ y ∈ Y \ S, Within H (fun z => z ∈ W \ S) x y) → C21.Linkage.CutBound H W X Y k := by
  classical
  intro G W X Y k H hpath L R h
  apply le_of_not_gt
  intro hsmall
  obtain ⟨x, hx, y, hy, p⟩ := hpath (L ∩ R) hsmall
  have staysLeft : ∀ {a b : Fin G.n},
      Within H (fun z => z ∈ W \ (L ∩ R)) a b →
      a ∈ L ∧ a ∉ R → b ∈ L ∧ b ∉ R := by
    intro a b q
    induction q with
    | refl _ =>
        intro ha
        exact ha
    | step q adj hz ih =>
        intro ha
        obtain ⟨hl, hr⟩ := ih ha
        obtain ⟨hzW, hzI⟩ := Finset.mem_sdiff.mp hz
        rw [← h.cover] at hzW
        rcases Finset.mem_union.mp hzW with hzL | hzR
        · exact ⟨hzL, fun hzR => hzI (Finset.mem_inter.mpr ⟨hzL, hzR⟩)⟩
        · have hzL : _ ∉ L := fun hm => hzI (Finset.mem_inter.mpr ⟨hm, hzR⟩)
          exact (h.noCross _ hl hr _ hzR hzL adj).elim
  obtain ⟨hxX, hxI⟩ := Finset.mem_sdiff.mp hx
  have hxL : x ∈ L := h.source hxX
  have hxR : x ∉ R := fun hm => hxI (Finset.mem_inter.mpr ⟨hxL, hm⟩)
  exact (staysLeft p ⟨hxL, hxR⟩).2 (h.target (Finset.mem_sdiff.mp hy).1)

end PaperFour.PackingCut

#print axioms PaperFour.PackingCut.packing_cut
