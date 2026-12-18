import PaperFour.Labels
import PaperFour.Bundle

namespace PaperFour.AnyExact
open C21 C21.Graph Finset
open scoped Classical
theorem exact_for_palette : ∀ (G : Graph) (q : ℕ) (T U : Finset (Fin G.n)), SevenColour.CriticalAt q G →
    PaperFour.Cut G T → (∀ S ⊂ T, ¬ PaperFour.Cut G S) →
    U ⊆ T → U.Nonempty → G.graph.IsIndepSet (↑U : Set (Fin G.n)) →
    ∀ a ∉ T, ∃ (f : Fin G.n → Fin q) (i : Fin q),
      (∀ x, ¬ Within G.graph (fun v => v ∉ T) a x →
        ∀ y, ¬ Within G.graph (fun v => v ∉ T) a y → G.graph.Adj x y → f x ≠ f y) ∧
      ∀ v ∈ T, (f v = i ↔ v ∈ U) := by
  intro G q T U hcrit hcut hmin hUT hUne hindep a ha
  let B : Fin G.n → Prop := fun v => v ∉ T
  let X : Set (Fin G.n) := {v | Within G.graph B a v} ∪ (↑U : Set (Fin G.n))
  let Y : Set (Fin G.n) := {v | ¬ Within G.graph B a v}
  let label : Fin G.n → Bool := fun v => decide (v ∈ X)
  obtain ⟨A, hA, hbnd⟩ := PaperFour.Cuts.full_boundary G T hcut hmin a ha
  have hattach : ∀ ⦃u : Fin G.n⦄, u ∈ (↑U : Set (Fin G.n)) →
      ∃ w, Within G.graph B a w ∧ G.graph.Adj w u := by
    intro u hu
    have hub : u ∈ G.boundary A := by
      rw [hbnd]
      exact hUT (Finset.mem_coe.mp hu)
    rw [PaperFour.Bundle.boundary_mem_iff] at hub
    rcases hub with ⟨_, w, hw, hadj⟩
    exact ⟨w, (hA w).mp hw, hadj⟩
  have hconn : (SimpleGraph.induce X G.graph).Connected :=
    PaperFour.Bundle.within_union_attached_connected (G := G.graph) (B := B) ha hattach
  have hmemL : ∀ ⦃z : Fin G.n⦄, z ∈ X → label z = true := by
    intro z hz
    simp [label, hz]
  have hnotL : ∀ ⦃z : Fin G.n⦄, z ∉ X → label z = false := by
    intro z hz
    simp [label, hz]
  have hsame : ∀ u ∈ X, ∀ v ∈ X, label u = label v := by
    intro u hu v hv
    rw [hmemL hu, hmemL hv]
  have hxy : ∀ u ∈ X ∩ Y, ∀ v ∈ X ∩ Y, G.graph.Adj u v → label u ≠ label v := by
    intro u hu v hv hadj
    exfalso
    rcases hu with ⟨huX, huY⟩
    rcases hv with ⟨hvX, hvY⟩
    have huU : u ∈ (↑U : Set (Fin G.n)) := by
      rcases huX with hC | hU
      · exact absurd hC huY
      · exact hU
    have hvU : v ∈ (↑U : Set (Fin G.n)) := by
      rcases hvX with hC | hU
      · exact absurd hC hvY
      · exact hU
    exact hindep huU hvU hadj.ne hadj
  obtain ⟨p, hp⟩ := Finset.coe_nonempty.mpr hUne
  have htwo : ∃ b ∈ X, ∃ c ∈ X, b ≠ c := by
    refine ⟨a, Or.inl (Within.refl ha), p, Or.inr hp, ?_⟩
    intro heq
    have hpT : p ∈ T := hUT (Finset.mem_coe.mp hp)
    rw [← heq] at hpT
    exact ha hpT
  obtain ⟨f, hmono, hcross, hproper⟩ :=
    PaperFour.Labels.colour_labels G q hcrit Bool label X Y X (le_refl X) hconn htwo hsame hxy
  have haX : a ∈ X := Or.inl (Within.refl ha)
  have hconst : ∀ u, u ∈ X → f u = f a :=
    fun u hu => hmono X (le_refl X) hconn hsame u hu a haX
  refine ⟨f, f a, ?_, ?_⟩
  · intro x hx y hy hadj
    exact hproper x hx y hy hadj
  · intro v hv
    constructor
    · intro hfi
      have hvX : v ∈ X := by
        cases Classical.em (v ∈ X) with
        | inl hvX => exact hvX
        | inr hvX =>
            exfalso
            have hvB : v ∈ G.boundary A := by
              rw [hbnd]
              exact hv
            rw [PaperFour.Bundle.boundary_mem_iff] at hvB
            rcases hvB with ⟨_, w, hw, hadj⟩
            have hwX : w ∈ X := Or.inl ((hA w).mp hw)
            have hlabne : label w ≠ label v := by
              rw [hmemL hwX, hnotL hvX]
              intro h
              cases h
            exact hcross w v hadj hlabne ((hconst w hwX).trans hfi.symm)
      rcases hvX with hC | hU
      · have hW : Within G.graph B a v := Set.mem_setOf.mp hC
        exact (Within.finish hW hv).elim
      · exact Finset.mem_coe.mp hU
    · intro hvU
      exact hconst v (Or.inr (Finset.mem_coe.mpr hvU))

end PaperFour.AnyExact

#print axioms PaperFour.AnyExact.exact_for_palette
