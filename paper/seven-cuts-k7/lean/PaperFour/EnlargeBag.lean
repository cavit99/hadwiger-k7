import PaperFour

namespace PaperFour.EnlargeBag
open C21 C21.Graph Finset
open scoped Classical
theorem enlarge_bag : ∀ (G : Graph) (X : Finset (Fin G.n)) (u v : Fin G.n), (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) → u ∈ X → G.graph.Adj u v → (∀ x ∈ (insert v X), ∀ y ∈ (insert v X), Within G.graph (fun z => z ∈ (insert v X)) x y) := by
  intro G X u v h hu huv
  have liftMem : ∀ z : Fin G.n, z ∈ X → z ∈ insert v X :=
    fun z hz => Finset.mem_insert.mpr (Or.inr hz)
  have fromU : ∀ x ∈ insert v X, Within G.graph (fun z => z ∈ insert v X) u x := by
    intro x hx
    rcases Finset.mem_insert.mp hx with he | hx'
    · rw [he]
      exact Within.step (Within.refl (liftMem u hu)) huv
        (Finset.mem_insert.mpr (Or.inl rfl))
    · exact Within.mono liftMem (h u hu x hx')
  intro x hx y hy
  exact (fromU x hx).reverse.trans (fromU y hy)

end PaperFour.EnlargeBag

#print axioms PaperFour.EnlargeBag.enlarge_bag
