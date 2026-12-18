import PaperFour

namespace PaperFour.LinkFlip
open C21 C21.Graph Finset
open scoped Classical
theorem link_flip : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A : Finset (Fin G.n)), let linked := fun a b c d : Fin 7 => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) A) ∧ Y ⊆ insert (t c) (insert (t d) A) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); ∀ a b c d, linked a b c d → linked c d a b ∧ linked b a c d ∧ linked a b d c := by
  intro G t A
  dsimp only
  intro a b c d h
  rcases h with ⟨X, Y, hdis, ha, hb, hc, hd, hX, hY, hconnX, hconnY⟩
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨Y, X, hdis.symm, hc, hd, ha, hb, hY, hX, hconnY, hconnX⟩
  · refine ⟨X, Y, hdis, hb, ha, hc, hd, ?_, hY, hconnX, hconnY⟩
    simpa only [Finset.insert_comm] using hX
  · refine ⟨X, Y, hdis, ha, hb, hd, hc, hX, ?_, hconnX, hconnY⟩
    simpa only [Finset.insert_comm] using hY

end PaperFour.LinkFlip

#print axioms PaperFour.LinkFlip.link_flip
