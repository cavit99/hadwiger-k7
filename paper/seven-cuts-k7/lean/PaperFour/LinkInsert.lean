import PaperFour

namespace PaperFour.LinkInsert
open C21 C21.Graph Finset
open scoped Classical
theorem link_insert : ∀ (G : Graph) (x y : Fin G.n) (A : Finset (Fin G.n)), (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → (∃ u ∈ A, G.graph.Adj x u) → (∀ u ∈ (insert x A), ∀ v ∈ (insert x A), Within G.graph (fun z => z ∈ (insert x A)) u v) := by
  intro G x y A hconn hlink
  obtain ⟨a, ha, hxa⟩ := hlink
  have hx : x ∈ insert x A := Finset.mem_insert.mpr (Or.inl rfl)
  have hmem : ∀ z, z ∈ A → z ∈ insert x A := by
    intro z hz
    exact Finset.mem_insert.mpr (Or.inr hz)
  have hstep : Within G.graph (fun z => z ∈ insert x A) x a :=
    Within.step (Within.refl hx) hxa (hmem a ha)
  have hreach : ∀ w ∈ insert x A,
      Within G.graph (fun z => z ∈ insert x A) x w := by
    intro w hw
    rcases Finset.mem_insert.mp hw with heq | hwA
    · rw [heq]
      exact Within.refl hx
    · exact hstep.trans (Within.mono hmem (hconn a ha w hwA))
  intro u hu v hv
  exact (hreach u hu).reverse.trans (hreach v hv)

end PaperFour.LinkInsert

#print axioms PaperFour.LinkInsert.link_insert
