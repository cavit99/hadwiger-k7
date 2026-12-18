import PaperFour.LinkInsert

namespace PaperFour.LinkTwo
open C21 C21.Graph Finset
open scoped Classical
theorem link_two : ∀ (G : Graph) (x y : Fin G.n) (A : Finset (Fin G.n)), (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → (∃ u ∈ A, G.graph.Adj x u) → (∃ u ∈ A, G.graph.Adj y u) → (∀ u ∈ (insert x (insert y A)), ∀ v ∈ (insert x (insert y A)), Within G.graph (fun z => z ∈ (insert x (insert y A))) u v) ∧ (G.graph.Adj x y → (∀ u ∈ ({x,y} : Finset (Fin G.n)), ∀ v ∈ ({x,y} : Finset (Fin G.n)), Within G.graph (fun z => z ∈ ({x,y} : Finset (Fin G.n))) u v)) := by
  intro G x y A hA hx hy
  constructor
  · refine PaperFour.LinkInsert.link_insert G x y (insert y A)
      (PaperFour.LinkInsert.link_insert G y x A hA hy) ?_
    obtain ⟨u, hu, hxu⟩ := hx
    exact ⟨u, Finset.mem_insert_of_mem hu, hxu⟩
  · intro hxy
    refine PaperFour.LinkInsert.link_insert G x y ({y} : Finset (Fin G.n)) ?_ ?_
    · intro u hu v hv
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hv]
      exact Within.refl (by simp)
    · exact ⟨y, by simp, hxy⟩

end PaperFour.LinkTwo

#print axioms PaperFour.LinkTwo.link_two
