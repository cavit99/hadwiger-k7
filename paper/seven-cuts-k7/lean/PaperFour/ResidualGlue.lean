import PaperFour.RestoreMatch
import PaperFour.ResidualSelect

namespace PaperFour.ResidualGlue
open C21 C21.Graph Finset
open scoped Classical
theorem residual_glue : ∀ (G : Graph) (q : ℕ) (A B R U : Finset (Fin G.n)) (c g : Fin G.n → Fin q) (s : Fin q),
    SevenColour.CriticalAt q G → G.Separated A B → Disjoint R B →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y) → (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → g x ≠ g y) →
    U ⊆ R → (∀ x ∉ A, x ∉ B → x ∈ R → x ∈ U ∧ c x = s) →
    (∀ x ∉ A, x ∉ B → x ∉ R → c x = g x) →
    (∀ x ∈ R, ∀ y ∈ R, G.graph.Adj x y → g x = g y) →
    (∀ x ∈ R, ∀ y ∉ R, y ∉ B → G.graph.Adj x y → s ≠ c y ∧ (g x ∈ U.image g → g x ≠ c y)) → False := by
  intro G q A B R U c g s hcrit hsep hRB hc hg hUR hmem hcOut hgMono hbd
  rcases ResidualSelect.select_prescriptions G q U R g s hUR hgMono with ⟨t, htU, htMono, hsplit⟩
  refine RestoreMatch.restore_match G q A B R c g t s hcrit hsep hRB hc hg ?_ hcOut htMono ?_
  · intro x hxA hxB hxR
    rcases hmem x hxA hxB hxR with ⟨hxU, hcs⟩
    exact ⟨hcs, htU x hxU⟩
  · intro x hxR y hyR hyB hxy
    rcases hbd x hxR y hyR hyB hxy with ⟨hsy, hguard⟩
    refine ⟨hsy, ?_⟩
    rcases hsplit x hxR with ht | ⟨htg, hgin⟩
    · rw [ht]
      exact hsy
    · rw [htg]
      exact hguard hgin

end PaperFour.ResidualGlue

#print axioms PaperFour.ResidualGlue.residual_glue
