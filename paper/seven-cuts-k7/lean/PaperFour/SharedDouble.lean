import PaperFour

namespace PaperFour.SharedDouble
open C21 C21.Graph Finset
open scoped Classical
theorem shared_double : ∀ (V : Type) (T : Finset (Finset V)) (x y q : Finset V), (∀ x ∈ T, x.card = 3) → x ∈ T → y ∈ T → x ≠ y → q ⊆ x → q ⊆ y → q.card = 2 → x ∩ y = q := by
  classical
  intro V T x y q hT hx hy hxy hqx hqy hq
  have hcx := hT x hx
  have hcy := hT y hy
  have proper {a b : Finset V} (hab : a ⊆ b) (hne : a ≠ b) : a ⊂ b := by
    first
    | exact Finset.ssubset_iff_subset_ne.mpr ⟨hab, hne⟩
    | exact lt_of_le_of_ne hab hne
  have hix : x ∩ y ⊆ x := fun _ hv => (Finset.mem_inter.mp hv).1
  have hne : x ∩ y ≠ x := by
    intro he
    have hsub : x ⊆ y := by
      intro v hv
      have hi : v ∈ x ∩ y := by
        rw [he]
        exact hv
      exact (Finset.mem_inter.mp hi).2
    have hlt := Finset.card_lt_card (proper hsub hxy)
    omega
  have hupper := Finset.card_lt_card (proper hix hne)
  have hqi : q ⊆ x ∩ y :=
    fun _ hv => Finset.mem_inter.mpr ⟨hqx hv, hqy hv⟩
  by_contra hneq
  have hlower := Finset.card_lt_card (proper hqi (Ne.symm hneq))
  omega

end PaperFour.SharedDouble

#print axioms PaperFour.SharedDouble.shared_double
