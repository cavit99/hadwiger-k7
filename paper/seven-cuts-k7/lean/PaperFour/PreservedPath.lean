import PaperFour

namespace PaperFour.PreservedPath
open C21 C21.Graph Finset
open scoped Classical
theorem preserved_path : ∀ (G : Graph) (D : Finset (Fin G.n)) (f g : (Fin G.n → Fin 6)) (a v u w : Fin G.n), (∀ z ∈ D, f z ≠ f a → f z ≠ f v → g z = f z) → f u ≠ f a → f u ≠ f v → f w ≠ f a → f w ≠ f v → Within G.graph (fun z => z ∈ D ∧ (f z = f u ∨ f z = f w)) u w → Within G.graph (fun z => z ∈ D ∧ (g z = g u ∨ g z = g w)) u w := by
  intro G D f g a v u w hpres hua huv hwa hwv p
  have hu := Within.start p
  have hw := Within.finish p
  have hgu : g u = f u := hpres u hu.1 hua huv
  have hgw : g w = f w := hpres w hw.1 hwa hwv
  exact Within.mono (by
    intro z hz
    obtain ⟨hzD, hcol⟩ := hz
    have hza : f z ≠ f a := by
      rcases hcol with h | h
      · rw [h]; exact hua
      · rw [h]; exact hwa
    have hzv : f z ≠ f v := by
      rcases hcol with h | h
      · rw [h]; exact huv
      · rw [h]; exact hwv
    have hgz : g z = f z := hpres z hzD hza hzv
    refine ⟨hzD, ?_⟩
    rcases hcol with h | h
    · left
      rw [hgz, h, hgu]
    · right
      rw [hgz, h, hgw]
  ) p

end PaperFour.PreservedPath

#print axioms PaperFour.PreservedPath.preserved_path
