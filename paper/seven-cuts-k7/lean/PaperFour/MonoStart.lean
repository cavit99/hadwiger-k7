import PaperFour.MonoImpossible
import PaperFour.SideReverse

namespace PaperFour.MonoStart
open C21 C21.Graph Finset
open scoped Classical
theorem mono_start : ∀ (G : Graph) (q : ℕ) (A B U W : Finset (Fin G.n)) (f : Fin G.n → Fin q) (s i j : Fin q),
    SevenColour.CriticalAt q G → G.Separated A B → (∀ x, x ∈ U ∪ W ↔ x ∉ A ∧ x ∉ B) →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) → U.card + 2 ≤ q → s ≠ i → s ≠ j → W.card = 3 →
    (∀ x ∈ U, f x = s) → (∀ x ∈ W, f x = i) →
    i ≠ j → (∀ x ∉ B, ∀ y ∉ B, Within G.graph (fun z => z ∉ B) x y) →
    ∃ (d : Fin G.n → Fin q) (z : Fin G.n), z ∈ W ∧ d z = j ∧ (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ x ∈ W, x ≠ z → d x = i) ∧ (∀ x ∈ U, d x = s) ∧
      ∀ e : Fin G.n → Fin q, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → e x ≠ e y) →
        (∀ x, e x = i ↔ d x = i) → (∀ x, e x = j ↔ d x = j) →
        ∃ f : Fin G.n → Fin q, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) ∧
          (∀ x ∈ W, f x = i) ∧ ∀ x, e x ≠ i → e x ≠ j → f x = e x := by
  intro G q A B U W f s i j hcrit hsep hUW hprop hcard hsi hsj hW hU hWi hij hconn
  have hdis : Disjoint W B := by
    rw [Finset.disjoint_left]
    intro x hxW
    exact ((hUW x).mp (Finset.mem_union_right U hxW)).2
  have hnot :=
    MonoImpossible.mono_impossible G q A B U W f s i j hcrit hsep hUW hprop hcard hsi hsj hW hU hWi hconn
  rcases SideReverse.reverse_on_side G B q f i j W hij hW hdis hprop hWi hnot with
    ⟨d, z, hz, hdz, hdprop, hdW, hpres, hext⟩
  refine ⟨d, z, hz, hdz, hdprop, hdW, ?_, hext⟩
  intro x hxU
  have hxcol : f x = s := hU x hxU
  have hni : f x ≠ i := by
    rw [hxcol]
    exact hsi
  have hnj : f x ≠ j := by
    rw [hxcol]
    exact hsj
  rw [← hxcol]
  exact hpres x hni hnj

end PaperFour.MonoStart

#print axioms PaperFour.MonoStart.mono_start
