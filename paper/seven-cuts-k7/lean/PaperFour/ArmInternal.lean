import PaperFour.ArmComponent

namespace PaperFour.ArmInternal
open C21 C21.Graph Finset
open scoped Classical
theorem arm_internal : ∀ (G : Graph) (A S : Finset (Fin G.n)), ∀ a ∈ A \ S, let C := (A \ S).filter (fun u => Within G.graph (fun z => z ∈ A \ S) a u); ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ C) x y := by
  intro G A S a ha
  let C := (A \ S).filter (fun u => Within G.graph (fun z => z ∈ A \ S) a u)
  change ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun z => z ∈ C) x y
  have liftWithin : ∀ {u}, Within G.graph (fun z => z ∈ A \ S) a u →
      Within G.graph (fun z => z ∈ C) a u := by
    intro u p
    induction p with
    | refl h =>
        exact Within.refl (Finset.mem_filter.mpr ⟨h, Within.refl h⟩)
    | step q adj hz ih =>
        exact Within.step ih adj (Finset.mem_filter.mpr ⟨hz, Within.step q adj hz⟩)
  intro x hx y hy
  have px : Within G.graph (fun z => z ∈ C) a x :=
    liftWithin (Finset.mem_filter.mp hx).2
  have py : Within G.graph (fun z => z ∈ C) a y :=
    liftWithin (Finset.mem_filter.mp hy).2
  exact px.reverse.trans py

end PaperFour.ArmInternal

#print axioms PaperFour.ArmInternal.arm_internal
