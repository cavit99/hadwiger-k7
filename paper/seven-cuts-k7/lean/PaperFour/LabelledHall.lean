import PaperFour.ShoreNeighbours
import PaperFour.HallRows

namespace PaperFour.LabelledHall
open C21 C21.Graph Finset
open scoped Classical
theorem labelled_hall : ∀ (G : Graph) (R C : Finset (Fin G.n)), Disjoint R C → (∀ x ∈ R, ∀ y ∈ R, ¬ G.graph.Adj x y) → (∀ x ∈ C, ∀ y ∈ C, ¬ G.graph.Adj x y) → (∀ U ⊆ R ∪ C, (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) → U.card ≤ 4) → C.card = 4 → ∀ (r : Fin 3 → Fin G.n) (c : Fin 4 → Fin G.n), Function.Injective r → Function.Injective c → (∀ x, x ∈ R ↔ ∃ i, r i = x) → (∀ x, x ∈ C ↔ ∃ i, c i = x) → let N := fun i => univ.filter (fun j => G.graph.Adj (r i) (c j)); ∀ S : Finset (Fin 3), S.card ≤ (S.biUnion N).card := by
  intro G R C hdisj hRR hCC hind hcard r c hr hc hR hC
  dsimp only
  intro S
  have hsub : S.image r ⊆ R := by
    intro x hx
    obtain ⟨i, _, hix⟩ := Finset.mem_image.mp hx
    exact (hR x).2 ⟨i, hix⟩
  have hHall := (PaperFour.HallRows.hall_rows G R C hdisj hcard hRR hCC).mp hind
  have hbound := hHall (S.image r) hsub
  have hneigh := PaperFour.ShoreNeighbours.shore_neighbours G R C r c hr hc hR hC S
  rw [← hneigh, Finset.card_image_of_injective _ hr,
    Finset.card_image_of_injective _ hc] at hbound
  exact hbound

end PaperFour.LabelledHall

#print axioms PaperFour.LabelledHall.labelled_hall
