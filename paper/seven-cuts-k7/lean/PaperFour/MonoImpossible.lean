import PaperFour.FixedContract
import PaperFour.MonoMinor
import PaperFour.ResidualGlue

namespace PaperFour.MonoImpossible
open C21 C21.Graph Finset
open scoped Classical
theorem mono_impossible : ∀ (G : Graph) (q : ℕ) (A B U W : Finset (Fin G.n)) (f : Fin G.n → Fin q) (s i j : Fin q),
    SevenColour.CriticalAt q G → G.Separated A B → (∀ x, x ∈ U ∪ W ↔ x ∉ A ∧ x ∉ B) →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) → U.card + 2 ≤ q → s ≠ i → s ≠ j → W.card = 3 →
    (∀ x ∈ U, f x = s) → (∀ x ∈ W, f x = i) →
    (∀ x ∉ B, ∀ y ∉ B, Within G.graph (fun z => z ∉ B) x y) →
    ¬ ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun v => v ∉ B ∧ (f v = i ∨ f v = j)) x y := by
  intro G q A B U W f s i j hcrit hsep hpart hprop hcard hsi hsj hw hu hwi hconn hwithin
  have hWB : Disjoint W B := by
    apply disjoint_left.mpr
    intro x hx
    exact ((hpart x).1 (mem_union.mpr (Or.inr hx))).2
  obtain ⟨C, hWC, hCB, hCU, hCconn, hCtwo, hCcol, _⟩ :=
    FixedContract.fixed_contract G q B U W f s i j hsi hsj hw hWB hu hwi hwithin
  obtain ⟨g, hgprop, hgC, hgU, hgglue⟩ :=
    MonoMinor.mono_minor G q A B U W C f s i j hcrit hsep hpart hprop hcard hsi hsj hw hu hwi hWC hCB hCU hCconn hCtwo hconn
  let R : Finset (Fin G.n) := (B ∪ C)ᶜ
  have hRmem : ∀ x, x ∈ R ↔ x ∉ B ∧ x ∉ C := by
    intro x
    constructor
    · intro hx
      have hx' : x ∉ B ∪ C := mem_compl.mp hx
      exact ⟨fun hxB => hx' (mem_union.mpr (Or.inl hxB)), fun hxC => hx' (mem_union.mpr (Or.inr hxC))⟩
    · intro hx
      apply mem_compl.mpr
      intro hxBC
      rcases mem_union.mp hxBC with hxB | hxC
      · exact hx.1 hxB
      · exact hx.2 hxC
  apply ResidualGlue.residual_glue G q A B R U f g s hcrit hsep
  · apply disjoint_left.mpr
    intro x hx
    exact ((hRmem x).1 hx).1
  · exact hprop
  · exact hgprop
  · intro x hx
    exact (hRmem x).2 ⟨((hpart x).1 (mem_union.mpr (Or.inl hx))).2, disjoint_right.mp hCU hx⟩
  · intro x hxA hxB hxR
    have hxC : x ∉ C := ((hRmem x).1 hxR).2
    have hxU : x ∈ U := by
      rcases mem_union.mp ((hpart x).2 ⟨hxA, hxB⟩) with hU | hW
      · exact hU
      · exact absurd hW (fun h => hxC (hWC h))
    exact ⟨hxU, hu x hxU⟩
  · intro x hxA hxB hxR
    have hxC : x ∈ C := by
      by_contra hxC
      exact hxR ((hRmem x).2 ⟨hxB, hxC⟩)
    have hxW : x ∈ W := by
      rcases mem_union.mp ((hpart x).2 ⟨hxA, hxB⟩) with hU | hW
      · exact absurd hU (disjoint_left.mp hCU hxC)
      · exact hW
    exact (hwi x hxW).trans (hgC x hxC).symm
  · intro x hx y hy hadj
    exact hgglue x ((hRmem x).1 hx).1 y ((hRmem y).1 hy).1 hadj ((hRmem x).1 hx).2 ((hRmem y).1 hy).2
  · intro x hx y hyR hyB _
    have hyC : y ∈ C := by
      by_contra hyC
      exact hyR ((hRmem y).2 ⟨hyB, hyC⟩)
    refine ⟨?_, ?_⟩
    · rcases hCcol y hyC with hyi | hyj
      · rwa [hyi]
      · rwa [hyj]
    · intro hmem
      obtain ⟨u, huU, heq⟩ := mem_image.mp hmem
      have hne : g x ≠ i ∧ g x ≠ j := by
        rw [← heq]
        exact hgU u huU
      rcases hCcol y hyC with hyi | hyj
      · rw [hyi]
        exact hne.1
      · rw [hyj]
        exact hne.2

end PaperFour.MonoImpossible

#print axioms PaperFour.MonoImpossible.mono_impossible
