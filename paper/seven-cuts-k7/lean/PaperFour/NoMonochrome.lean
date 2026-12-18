import PaperFour.ResidualColour
import PaperFour.MonoNormalize

namespace PaperFour.NoMonochrome
open C21 C21.Graph Finset
open scoped Classical
theorem rename_residual : ∀ (G : Graph) (q : ℕ) (D C U : Finset (Fin G.n)) (f : Fin G.n → Fin q) (a i j : Fin q),
    U ⊆ D \ C → U.card + 2 ≤ q → C ⊆ D → C.Nonempty →
    (∀ x ∈ D, ∀ y ∈ D, Within G.graph (fun z => z ∈ D) x y) →
    (∀ x ∈ C, f x = a) → (∀ x ∈ D \ C, ∀ y ∈ D \ C, G.graph.Adj x y → f x = f y) →
    (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → f x ≠ f y) →
    ∃ e : Equiv.Perm (Fin q), (∀ x ∈ C, e (f x) = i) ∧ ∀ x ∈ U, e (f x) ≠ i ∧ e (f x) ≠ j := by
  intro G q D C U f a i j hU hcard hCD hCne hconn hfC hmono htouch
  have hres : ∀ x ∈ D \ C, f x ≠ a :=
    ResidualColour.touch_colour G D C q f a hCD hCne hconn hfC hmono htouch
  obtain ⟨e, hea, heU⟩ :=
    MonoNormalize.mono_normalize G q U f a i j hcard (fun x hx => hres x (hU hx))
  refine ⟨e, ?_, heU⟩
  intro x hx
  rw [hfC x hx]
  exact hea

end PaperFour.NoMonochrome

#print axioms PaperFour.NoMonochrome.rename_residual
