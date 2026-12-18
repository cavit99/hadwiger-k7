import PaperFour.ResidualTouch

namespace PaperFour.ResidualColour
open C21 C21.Graph Finset
open scoped Classical
theorem residual_same_colour {G : Graph} {D C : Finset (Fin G.n)} {q : ℕ}
    {f : Fin G.n → Fin q} {x y : Fin G.n}
    (hcol : ∀ a ∈ D \ C, ∀ b ∈ D \ C, G.graph.Adj a b → f a = f b)
    (p : Within G.graph (fun z => z ∈ D \ C) x y) : f x = f y := by
  induction p with
  | refl _ => rfl
  | step q adj hz ih =>
      exact ih.trans (hcol _ q.finish _ hz adj)

theorem touch_colour : ∀ (G : Graph) (D C : Finset (Fin G.n)) (q : ℕ) (f : Fin G.n → Fin q) (i : Fin q),
    C ⊆ D → C.Nonempty → (∀ x ∈ D, ∀ y ∈ D, Within G.graph (fun z => z ∈ D) x y) →
    (∀ x ∈ C, f x = i) →
    (∀ x ∈ D \ C, ∀ y ∈ D \ C, G.graph.Adj x y → f x = f y) →
    (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → f x ≠ f y) →
    ∀ x ∈ D \ C, f x ≠ i := by
  intro G D C q f i hCD hC hW hCcol hmono hcut x hx
  obtain ⟨y, hy, p, z, hz, hadj⟩ :=
    ResidualTouch.residual_touches G D C hCD hC hW x hx
  have hxy : f x = f y := residual_same_colour hmono p
  intro hfx
  apply hcut z hz y (mem_sdiff.mp hy).2 hadj.symm
  exact (hCcol z hz).trans (hfx.symm.trans hxy)

end PaperFour.ResidualColour

#print axioms PaperFour.ResidualColour.touch_colour
