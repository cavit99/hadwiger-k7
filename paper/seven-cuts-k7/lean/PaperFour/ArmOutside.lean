import PaperFour.ArmComponent
import PaperFour.ArmInternal
import PaperFour.FirstExit

namespace PaperFour.ArmOutside
open C21 C21.Graph Finset
open scoped Classical
theorem arm_outside : ∀ (G : Graph) (A S : Finset (Fin G.n)), (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → S ⊆ A → S.Nonempty → ∀ a ∈ A \ S, ∃ Z ⊆ A \ S, a ∈ Z ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∃ a ∈ Z, ∃ b ∈ S, G.graph.Adj a b) := by
  classical
  intro G A S hA hSA hS a ha
  let Z := (A \ S).filter (fun u => Within G.graph (fun z => z ∈ A \ S) a u)
  have hcomp :
      a ∈ Z ∧ Z ⊆ A \ S ∧
        (∀ x ∈ Z, ∀ y ∈ Z, Within G.graph (fun z => z ∈ A \ S) x y) ∧
        (∀ x ∈ Z, ∀ y ∈ A \ S, G.graph.Adj x y → y ∈ Z) :=
    ArmComponent.arm_component G A S a ha
  obtain ⟨haZ, hZ, _, hclosed⟩ := hcomp
  have hZA : Z ⊆ A := by
    intro x hx
    exact (Finset.mem_sdiff.mp (hZ hx)).1
  have hnot : ¬ A ⊆ Z := by
    intro hAZ
    obtain ⟨s, hs⟩ := hS
    exact (Finset.mem_sdiff.mp (hZ (hAZ (hSA hs)))).2 hs
  have hne : Z ≠ A := by
    intro h
    apply hnot
    intro x hx
    rw [h]
    exact hx
  have hstrict : Z ⊂ A := by
    first
    | exact lt_of_le_not_ge hZA hnot
    | exact Finset.ssubset_iff_subset_ne.mpr ⟨hZA, hne⟩
    | exact ssubset_iff_subset_ne.mpr ⟨hZA, hne⟩
    | exact ⟨hZA, hnot⟩
  have hinternal : ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v :=
    ArmInternal.arm_internal G A S a ha
  obtain ⟨x, hx, y, hy, hxy⟩ :=
    FirstExit.first_exit G A Z hA ⟨a, haZ⟩ hstrict
  have hyS : y ∈ S := by
    obtain ⟨hyA, hyZ⟩ := Finset.mem_sdiff.mp hy
    by_contra hyS
    exact hyZ (hclosed x hx y (Finset.mem_sdiff.mpr ⟨hyA, hyS⟩) hxy)
  exact ⟨Z, hZ, haZ, hinternal, x, hx, y, hyS, hxy⟩

end PaperFour.ArmOutside

#print axioms PaperFour.ArmOutside.arm_outside
