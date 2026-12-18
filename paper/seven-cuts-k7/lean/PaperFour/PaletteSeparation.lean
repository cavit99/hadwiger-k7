import PaperFour.SpareCount

namespace PaperFour.PaletteSeparation
open C21 C21.Graph Finset
open scoped Classical
theorem spare_separation : ∀ (G : Graph) (q : ℕ) (B U : Finset (Fin G.n)) (I : Finset (Fin q)) (D : Fin q → Finset (Fin G.n)),
    6 ≤ q → U.card + 2 ≤ q → I.Nonempty → I.card = q - 3 →
    (∀ h ∈ I, ∃ (f : Fin G.n → Fin q) (i j : Fin q),
       q - 3 < ((U.image f) \ ({i,j} : Finset (Fin q))).card ∧
       ∀ x ∉ B, x ∉ D h → ∀ y ∉ B, y ∉ D h → G.graph.Adj x y → f x = f y) →
    U.card = I.card + 1 ∧
    (∀ h ∈ I, ∀ x ∈ U, ∀ y ∈ U, x ≠ y → ¬ Within G.graph (fun z => z ∉ B ∧ z ∉ D h) x y) := by
  intro G q B U I D hq hUle hIne hIcard hfam
  obtain ⟨h0, hh0⟩ := hIne
  obtain ⟨f0, i0, j0, himg0, _⟩ := hfam h0 hh0
  obtain ⟨hsize, _, _, _⟩ :=
    PaperFour.SpareCount.forced_full_palette G q U f0 i0 j0 hq hUle himg0
  have h3 : (3 : ℕ) ≤ q :=
    Nat.le_trans (Nat.le_succ_of_le (Nat.le_succ_of_le (Nat.le_succ 3))) hq
  have hsub : q - 2 = U.card := by
    rw [← hsize]
    exact Nat.add_sub_cancel _ _
  have hstep : q - 3 + 1 = q - 2 := by
    have hsum : q - 3 + 1 + 2 = q := by
      rw [Nat.add_assoc]
      exact Nat.sub_add_cancel h3
    have hcancel : q - 3 + 1 + 2 - 2 = q - 2 := congrArg (fun n => n - 2) hsum
    rw [Nat.add_sub_cancel] at hcancel
    exact hcancel
  have hUeq : U.card = I.card + 1 :=
    Eq.trans (Eq.trans (Eq.symm hsub) (Eq.symm hstep))
      (congrArg (fun n => n + 1) (Eq.symm hIcard))
  refine ⟨hUeq, ?_⟩
  intro h hh x hx y hy hxy hw
  obtain ⟨f, i, j, himg, hmono⟩ := hfam h hh
  obtain ⟨_, _, _, hsep⟩ :=
    PaperFour.SpareCount.forced_full_palette G q U f i j hq hUle himg
  let R : Finset (Fin G.n) := Finset.univ.filter (fun z => z ∉ B ∧ z ∉ D h)
  have hAdj : ∀ a ∈ R, ∀ b ∈ R, G.graph.Adj a b → f a = f b := by
    intro a ha b hb hab
    rw [Finset.mem_filter] at ha hb
    exact hmono a ha.2.1 ha.2.2 b hb.2.1 hb.2.2 hab
  exact hsep R hAdj x hx y hy hxy
    (Within.mono (fun v hv => Finset.mem_filter.mpr ⟨Finset.mem_univ v, hv⟩) hw)

end PaperFour.PaletteSeparation

#print axioms PaperFour.PaletteSeparation.spare_separation
