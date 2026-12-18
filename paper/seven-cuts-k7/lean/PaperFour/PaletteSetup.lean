import PaperFour.PaletteStart
import PaperFour.SideSplit

namespace PaperFour.PaletteSetup
open C21 C21.Graph Finset
open scoped Classical
theorem palette_setup : ∀ (G : Graph) (q : ℕ) (T I : Finset (Fin G.n)), SevenColour.CriticalAt q G → KConnected 7 G →
    PaperFour.Cut G T → T.card ≤ q + 1 → I ⊆ T →
    (∀ x ∈ I, ∀ y ∈ I, ¬ G.graph.Adj x y) → T.card < I.card + 4 →
    ∃ S ⊆ T, PaperFour.Cut G S ∧ (∀ R ⊂ S, ¬ PaperFour.Cut G R) ∧
      ∃ U W : Finset (Fin G.n), U ∪ W = S ∧ Disjoint U W ∧ W.card = 3 ∧
      4 ≤ U.card ∧ U.card + 2 ≤ q ∧ (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) ∧
    ∃ A B : Finset (Fin G.n), A.Nonempty ∧ B.Nonempty ∧ G.Separated A B ∧
      (∀ x, x ∈ S ↔ x ∉ A ∧ x ∉ B) ∧
      (∃ (f : Fin G.n → Fin q) (i : Fin q),
        (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ S, f x = i ↔ x ∈ U)) ∧
      (∀ (f : Fin G.n → Fin q) (i : Fin q),
        (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → f x ≠ f y) →
        (∀ x ∈ S, f x = i ↔ x ∈ U) →
        ∃ x ∈ W, ∃ y ∈ W, x ≠ y ∧ f x = f y) := by
  intro G q T I hcrit hk hcut hTcard hI hind hIcard
  rcases PaletteStart.palette_obstruction G q T I hk hcut hTcard hI hind hIcard with
    ⟨S, hSsub, hScut, hmin, U, W, hunion, hdisj, hWcard, hUge, hUq, hUind⟩
  have hUS : U ⊆ S := by
    intro x hx
    rw [← hunion]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hUne : U.Nonempty :=
    Finset.card_pos.mp (lt_of_lt_of_le (Nat.zero_lt_succ 3) hUge)
  have hIndep : G.graph.IsIndepSet ↑U := by
    show (↑U : Set (Fin G.n)).Pairwise fun x y => ¬ G.graph.Adj x y
    intro x hx y hy _
    exact hUind x (by simpa using hx) y (by simpa using hy)
  have hWU : S \ U = W := by
    ext x
    constructor
    · intro hx
      obtain ⟨hxS, hxnU⟩ := Finset.mem_sdiff.mp hx
      rw [← hunion] at hxS
      obtain hxU | hxW := Finset.mem_union.mp hxS
      · exact absurd hxU hxnU
      · exact hxW
    · intro hx
      refine Finset.mem_sdiff.mpr ⟨?_, ?_⟩
      · rw [← hunion]
        exact Finset.mem_union.mpr (Or.inr hx)
      · exact Finset.disjoint_right.mp hdisj hx
  rcases SideSplit.palette_side G q S U hcrit hScut hmin hUS hUne hIndep with
    ⟨A, B, hA, hB, hsep, hTS, ⟨f, i, hf, hfi⟩, hforce⟩
  refine ⟨S, hSsub, hScut, hmin, U, W, hunion, hdisj, hWcard, hUge, hUq, hUind, A, B, hA, hB, hsep, hTS, ⟨f, i, hf, hfi⟩, ?_⟩
  intro f' i' hf' hfi'
  obtain ⟨x, hx, y, hy, hne, heq⟩ := hforce f' i' hf' hfi'
  rw [hWU] at hx hy
  exact ⟨x, hx, y, hy, hne, heq⟩

end PaperFour.PaletteSetup

#print axioms PaperFour.PaletteSetup.palette_setup
