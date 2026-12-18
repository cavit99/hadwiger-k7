import PaperFour

namespace PaperFour.ExceptionChoice
open C21 C21.Graph Finset
open scoped Classical
theorem exception_choice : ∀ (G : Graph) (W J : Finset (Fin G.n)), Disjoint W J → (∀ z ∈ J, G.deg z = 7 ∧ ∃ K : Finset (Fin G.n), K.card = 5 ∧ z ∈ K ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b) ∧ (∀ v ∈ K, v ∉ W → G.deg v = 7 → v = z)) → let family := (univ : Finset (Finset (Fin G.n))).filter (fun K => K.card = 5 ∧ (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b)); ∃ f : Fin G.n → Finset (Fin G.n), (∀ z ∈ J, f z ∈ family) ∧ Set.InjOn f (↑J : Set (Fin G.n)) := by
  classical
  intro G W J hdis h
  let K (z : Fin G.n) (hz : z ∈ J) : Finset (Fin G.n) :=
    Classical.choose (h z hz).2
  have hK (z : Fin G.n) (hz : z ∈ J) :
      (K z hz).card = 5 ∧ z ∈ K z hz ∧
        (∀ a ∈ K z hz, ∀ b ∈ K z hz, a ≠ b → G.graph.Adj a b) ∧
        (∀ v ∈ K z hz, v ∉ W → G.deg v = 7 → v = z) :=
    Classical.choose_spec (h z hz).2
  let f (z : Fin G.n) : Finset (Fin G.n) :=
    if hz : z ∈ J then K z hz else ∅
  have hf (z : Fin G.n) (hz : z ∈ J) : f z = K z hz := by
    simp [f, hz]
  refine ⟨f, ?_, ?_⟩
  · intro z hz
    rw [hf z hz]
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hK z hz).1, (hK z hz).2.2.1⟩
  · intro x hx y hy heq
    change x ∈ J at hx
    change y ∈ J at hy
    have hxy : K x hx = K y hy := (hf x hx).symm.trans (heq.trans (hf y hy))
    have hyK : y ∈ K x hx := by
      rw [hxy]
      exact (hK y hy).2.1
    have hyW : y ∉ W := fun hyW => Finset.disjoint_left.mp hdis hyW hy
    exact ((hK x hx).2.2.2 y hyK hyW (h y hy).1).symm

end PaperFour.ExceptionChoice

#print axioms PaperFour.ExceptionChoice.exception_choice
