import PaperFour.Labels

namespace PaperFour.SideContract
open C21 C21.Graph Finset
open scoped Classical
def sideLabel {n : ℕ} (C R : Finset (Fin n)) (x : Fin n) : ℕ :=
  if x ∈ C then 0 else if x ∈ R then 1 else 2

theorem induce_pair_connected {V : Type*} (G : SimpleGraph V) {x y : V}
    (hxy : G.Adj x y) : (G.induce ({x, y} : Set V)).Connected := by
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨x, Set.mem_insert x ({y} : Set V)⟩⟩⟩
  intro a b
  have ha : a.1 = x ∨ a.1 = y := by
    have hmem := a.2
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem
  have hb : b.1 = x ∨ b.1 = y := by
    have hmem := b.2
    rw [Set.mem_insert_iff, Set.mem_singleton_iff] at hmem
    exact hmem
  rcases ha with ha | ha <;> rcases hb with hb | hb
  · have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    exact SimpleGraph.Reachable.refl _
  · have hadj : (G.induce ({x, y} : Set V)).Adj a b := by
      rw [SimpleGraph.induce_adj, ha, hb]
      exact hxy
    exact hadj.reachable
  · have hadj : (G.induce ({x, y} : Set V)).Adj a b := by
      rw [SimpleGraph.induce_adj, ha, hb]
      exact hxy.symm
    exact hadj.reachable
  · have hab : a = b := Subtype.ext (ha.trans hb.symm)
    subst hab
    exact SimpleGraph.Reachable.refl _
theorem sideLabel_eq_of_mem {n : ℕ} {C R : Finset (Fin n)} {x y : Fin n}
    (hC : x ∈ C ↔ y ∈ C) (hR : x ∈ R ↔ y ∈ R) :
    sideLabel C R x = sideLabel C R y := by
  unfold sideLabel
  by_cases hxC : x ∈ C
  · rw [ite_eq_left hxC, ite_eq_left (hC.mp hxC)]
  · rw [ite_eq_right hxC, ite_eq_right (mt hC.mpr hxC)]
    by_cases hxR : x ∈ R
    · rw [ite_eq_left hxR, ite_eq_left (hR.mp hxR)]
    · rw [ite_eq_right hxR, ite_eq_right (mt hR.mpr hxR)]
theorem side_prescription : ∀ (G : Graph) (q : ℕ) (A B C R : Finset (Fin G.n)), SevenColour.CriticalAt q G →
    Disjoint C R → Disjoint C B → Disjoint R B →
    (G.graph.induce (↑C : Set (Fin G.n))).Connected →
    (∃ a ∈ C, ∃ b ∈ C, a ≠ b) →
    (∀ x ∉ A, x ∉ B → ∀ y ∉ A, y ∉ B → G.graph.Adj x y →
      (if x ∈ C then 0 else if x ∈ R then 1 else 2 : ℕ) ≠
      (if y ∈ C then 0 else if y ∈ R then 1 else 2 : ℕ)) →
    ∃ f : Fin G.n → Fin q, (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ C, ∀ y ∈ C, f x = f y) ∧
      (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → (x ∈ C ↔ y ∈ C) → (x ∈ R ↔ y ∈ R) → f x = f y) ∧
      (∀ x ∈ C, ∀ y ∉ C, G.graph.Adj x y → f x ≠ f y) ∧
      (∀ x ∈ R, ∀ y ∉ R, G.graph.Adj x y → f x ≠ f y) := by
  intro G q A B C R hcrit hCR hCB _ hCconn hCpair hAdj
  let label := sideLabel C R
  let X : Set (Fin G.n) := {v | v ∉ B}
  let Y : Set (Fin G.n) := {v | v ∉ A}
  have hCX : (↑C : Set (Fin G.n)) ⊆ X := by
    intro x hx hxB
    have hxC : x ∈ C := by simpa using hx
    have hxmem : x ∈ C ∩ B := Finset.mem_inter.mpr ⟨hxC, hxB⟩
    simp [Finset.disjoint_iff_inter_eq_empty.mp hCB] at hxmem
  have hlabC : ∀ u ∈ (↑C : Set (Fin G.n)), ∀ v ∈ (↑C : Set (Fin G.n)), label u = label v := by
    intro u hu v hv
    have hu0 : label u = 0 := by
      dsimp only [label, sideLabel]
      exact if_pos hu
    have hv0 : label v = 0 := by
      dsimp only [label, sideLabel]
      exact if_pos hv
    exact hu0.trans hv0.symm
  have hsep : ∀ u ∈ X ∩ Y, ∀ v ∈ X ∩ Y, G.graph.Adj u v → label u ≠ label v := by
    intro u hu v hv hadj
    rcases hu with ⟨huB, huA⟩
    rcases hv with ⟨hvB, hvA⟩
    simpa [label, sideLabel] using hAdj u huA huB v hvA hvB hadj
  obtain ⟨f, hfconst, hfdiff, hfY⟩ :=
    PaperFour.Labels.colour_labels G q hcrit ℕ label X Y (↑C : Set (Fin G.n)) hCX hCconn hCpair
      hlabC hsep
  refine ⟨f, ?_, ?_, ?_, ?_, ?_⟩
  · intro x hx y hy hadj
    exact hfY x hx y hy hadj
  · intro x hx y hy
    exact hfconst (↑C) hCX hCconn hlabC x hx y hy
  · intro x hxB y hyB hadj hCiff hRiff
    have hlab : label x = label y := sideLabel_eq_of_mem hCiff hRiff
    have hDsub : ({x, y} : Set (Fin G.n)) ⊆ X := by
      intro z hz
      change z ∉ B
      have hz' : z = x ∨ z = y := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hz
      cases hz' with
      | inl h =>
        rw [h]
        exact hxB
      | inr h =>
        rw [h]
        exact hyB
    have hDlab : ∀ u ∈ ({x, y} : Set (Fin G.n)), ∀ v ∈ ({x, y} : Set (Fin G.n)),
        label u = label v := by
      intro u hu v hv
      have hu' : u = x ∨ u = y := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hu
      have hv' : v = x ∨ v = y := by
        simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hv
      have huto : label u = label x := by
        cases hu' with
        | inl h => exact congrArg label h
        | inr h => exact (congrArg label h).trans hlab.symm
      have hvto : label v = label x := by
        cases hv' with
        | inl h => exact congrArg label h
        | inr h => exact (congrArg label h).trans hlab.symm
      exact huto.trans hvto.symm
    exact hfconst ({x, y} : Set (Fin G.n)) hDsub (induce_pair_connected G.graph hadj) hDlab
      x (by rw [Set.mem_insert_iff]; exact Or.inl rfl)
      y (by rw [Set.mem_insert_iff, Set.mem_singleton_iff]; exact Or.inr rfl)
  · intro x hx y hy hadj
    have hx0 : label x = 0 := by
      dsimp only [label, sideLabel]
      exact if_pos hx
    have hy0 : label y ≠ 0 := by
      dsimp only [label, sideLabel]
      rw [if_neg hy]
      by_cases hyR : y ∈ R
      · rw [if_pos hyR]
        exact Nat.zero_ne_one.symm
      · rw [if_neg hyR]
        exact Nat.succ_ne_zero 1
    exact hfdiff x y hadj (hx0.symm ▸ hy0.symm)
  · intro x hx y hy hadj
    have hxC : x ∉ C := by
      intro hxC
      have hxmem : x ∈ C ∩ R := Finset.mem_inter.mpr ⟨hxC, hx⟩
      simp [Finset.disjoint_iff_inter_eq_empty.mp hCR] at hxmem
    have hx1 : label x = 1 := by
      dsimp only [label, sideLabel]
      rw [if_neg hxC]
      exact if_pos hx
    have hy1 : label y ≠ 1 := by
      by_cases hyC : y ∈ C
      · dsimp only [label, sideLabel]
        rw [if_pos hyC]
        exact Nat.zero_ne_one
      · dsimp only [label, sideLabel]
        rw [if_neg hyC, if_neg hy]
        exact Nat.succ_ne_self 1
    exact hfdiff x y hadj (hx1.symm ▸ hy1.symm)

end PaperFour.SideContract

#print axioms PaperFour.SideContract.side_prescription
