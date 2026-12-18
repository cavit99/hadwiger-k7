import PaperFour.PentagonFirst
import PaperFour.PentagonMove
import PaperFour.PentagonSecond
import PaperFour.PentagonSets

namespace PaperFour.PentagonRows
open C21 C21.Graph Finset
open scoped Classical
theorem pentagon_rows : ∀ (A B : Finset (Fin 5)) (e : Bool), (∀ x ∈ A, ∀ y ∈ A, ¬ ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x)) → (∀ x ∈ B, ∀ y ∈ B, ¬ ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x)) → A.card ≤ B.card → (e = true → Disjoint A B) → ∃ p : Fin 5 ≃ Fin 5, (∀ x y : Fin 5, ((x : Fin 5) + 1 = y ∨ (y : Fin 5) + 1 = x) ↔ (((p x) : Fin 5) + 1 = (p y) ∨ ((p y) : Fin 5) + 1 = (p x))) ∧ (A.image p,B.image p,e) ∈ [((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),((∅ : Finset (Fin 5)),(∅ : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0} : Finset (Fin 5)),true),((∅ : Finset (Fin 5)),({0,2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({0} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),false),(({0} : Finset (Fin 5)),({1} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({2} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true),(({0} : Finset (Fin 5)),({1,4} : Finset (Fin 5)),true),(({0,2} : Finset (Fin 5)),({0,2} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({2,4} : Finset (Fin 5)),false),(({0,2} : Finset (Fin 5)),({1,3} : Finset (Fin 5)),true)] := by
  intro A B e hA hB hcard hdisj
  obtain ⟨p, hp, hpA⟩ := PaperFour.PentagonFirst.pentagon_first A
    (PaperFour.PentagonSets.pentagon_sets A hA)
  obtain ⟨hpB, hpcard, hpdisj⟩ :=
    PaperFour.PentagonMove.pentagon_move A B e p hp hB hcard hdisj
  obtain ⟨q, hq, hrow⟩ := PaperFour.PentagonSecond.pentagon_second
    (A.image p) (B.image p) e hpA
    (PaperFour.PentagonSets.pentagon_sets (B.image p) hpB) hpcard hpdisj
  have himage (S : Finset (Fin 5)) :
      (S.image p).image q = S.image (p.trans q) := by
    rw [Finset.image_image] <;> rfl
  refine ⟨p.trans q, fun x y => (hp x y).trans (hq (p x) (p y)), ?_⟩
  simpa only [himage] using hrow

end PaperFour.PentagonRows

#print axioms PaperFour.PentagonRows.pentagon_rows
