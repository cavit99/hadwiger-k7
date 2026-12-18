import PaperFour

namespace PaperFour.SortLabels
open C21 C21.Graph Finset
open scoped Classical
theorem sort_labels : ∀ (n : ℕ) (key : Fin n → ℕ), ∃ p : Fin n ≃ Fin n, ∀ i j, p i < p j → key i ≤ key j := by
  intro n key
  classical
  let f : Fin n → ℕ := fun i => key i * (n + 1) + i.val
  have hlt (i j : Fin n) (h : key i < key j) : f i < f j := by
    calc
      f i < (key i + 1) * (n + 1) := by
        have hi := i.isLt
        change key i * (n + 1) + i.val < (key i + 1) * (n + 1)
        rw [Nat.add_mul, Nat.one_mul]
        omega
      _ ≤ key j * (n + 1) :=
        Nat.mul_le_mul_right (n + 1) (Nat.succ_le_of_lt h)
      _ ≤ f j := by
        change key j * (n + 1) ≤ key j * (n + 1) + j.val
        omega
  have hf : Function.Injective f := by
    intro i j h
    have hk : key i = key j := by
      rcases lt_trichotomy (key i) (key j) with hij | hij | hij
      · exact ((ne_of_lt (hlt i j hij)) h).elim
      · exact hij
      · exact ((ne_of_lt (hlt j i hij)) h.symm).elim
    apply Fin.ext
    change key i * (n + 1) + i.val = key j * (n + 1) + j.val at h
    rw [hk] at h
    omega
  let s : Finset ℕ := Finset.univ.image f
  have hs : s.card = n := by
    change (Finset.univ.image f).card = n
    rw [Finset.card_image_of_injective _ hf] <;> simp
  let g : Fin n → ↥s := fun i => ⟨f i, by
    change f i ∈ Finset.univ.image f
    exact Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩
  have hg : Function.Bijective g := by
    constructor
    · intro i j h
      apply hf
      exact congrArg Subtype.val h
    · intro y
      have hy : y.val ∈ Finset.univ.image f := y.property
      obtain ⟨i, _, hi⟩ := Finset.mem_image.mp hy
      exact ⟨i, Subtype.ext hi⟩
  let e : Fin n ≃ ↥s := Equiv.ofBijective g hg
  let o : Fin n ≃o ↥s := s.orderIsoOfFin hs
  let p : Fin n ≃ Fin n := e.trans o.symm.toEquiv
  refine ⟨p, ?_⟩
  intro i j hij
  have hp (a : Fin n) : o (p a) = g a := by
    change o (o.symm (g a)) = g a
    simp
  have h : o (p i) < o (p j) := o.strictMono hij
  rw [hp i, hp j] at h
  change f i < f j at h
  exact le_of_not_gt (fun hji => (not_lt_of_ge (le_of_lt (hlt j i hji))) h)

end PaperFour.SortLabels

#print axioms PaperFour.SortLabels.sort_labels
