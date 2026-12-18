import PaperFour

namespace PaperFour.ShoreNeighbours
open C21 C21.Graph Finset
open scoped Classical
theorem shore_neighbours : ∀ (G : Graph) (R C : Finset (Fin G.n)), ∀ (r : Fin 3 → Fin G.n) (c : Fin 4 → Fin G.n), Function.Injective r → Function.Injective c → (∀ x, x ∈ R ↔ ∃ i, r i = x) → (∀ x, x ∈ C ↔ ∃ i, c i = x) → let N := fun i => univ.filter (fun j => G.graph.Adj (r i) (c j)); ∀ S : Finset (Fin 3), (S.biUnion N).image c = C.filter (fun y => ∃ x ∈ S.image r, G.graph.Adj x y) := by
  intro G R C r c hr hc hR hC
  dsimp only
  intro S
  apply Finset.ext
  intro y
  simp only [Finset.mem_image, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, ⟨i, hi, hij⟩, hj⟩
    rw [← hj]
    exact ⟨(hC (c j)).2 ⟨j, rfl⟩, r i, ⟨i, hi, rfl⟩, hij⟩
  · rintro ⟨hy, x, ⟨i, hi, hix⟩, hxy⟩
    obtain ⟨j, hjy⟩ := (hC y).1 hy
    exact ⟨j, ⟨i, hi, by simpa only [hix, hjy] using hxy⟩, hjy⟩

end PaperFour.ShoreNeighbours

#print axioms PaperFour.ShoreNeighbours.shore_neighbours
