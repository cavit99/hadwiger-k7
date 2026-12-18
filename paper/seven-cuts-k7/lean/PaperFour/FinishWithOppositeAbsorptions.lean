import PaperFour.TwoCompletions

namespace PaperFour.FinishWithOppositeAbsorptions
open C21 C21.Graph Finset
open scoped Classical
theorem finish_with_opposite_absorptions : ∀ (G : Graph) (A B H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (q : Finset (Fin 7)) (u v : Fin 7) (X : Fin 7 → Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → u ≠ v → H ⊆ B → L ⊆ B → Disjoint H L → (∀ W ∈ [H,L], ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun z => z ∈ W) x y) → (∀ i, t i ∈ X i ∧ X i ⊆ insert (t i) A) → (∀ i j, i ≠ j → Disjoint (X i) (X j)) → (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) → let sees := fun (W : Finset (Fin G.n)) (i : Fin 7) => ∃ x ∈ W, G.graph.Adj x (t i); sees H u → sees L v → (∃ h ∈ H, ∃ l ∈ L, G.graph.Adj h l) → (∀ i j, i ≠ j → i ∉ q → j ∉ q → ¬ G.graph.Adj (t i) (t j) → ∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y) → (∀ i j, i ≠ j → (i ∈ q ∨ j ∈ q) → ¬ G.graph.Adj (t i) (t j) → (i = u ∧ sees H j) ∨ (j = u ∧ sees H i) ∨ (i = v ∧ sees L j) ∨ (j = v ∧ sees L i) ∨ (i = u ∧ j = v) ∨ (i = v ∧ j = u)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G A B H L t q u v X ht hAB htAB huv hHB hLB hHL hconn hX hXdisj hXconn
  try dsimp only
  intro hHu hLv hbridge hout hin
  let D : Fin 7 → Finset (Fin G.n) := fun i =>
    if i = u then H else if i = v then L else ∅
  let Y : Fin 7 → Finset (Fin G.n) := fun i => insert (t i) (D i)
  have hvu : v ≠ u := Ne.symm huv
  have hYu : Y u = insert (t u) H := by simp [Y, D]
  have hYv : Y v = insert (t v) L := by simp [Y, D, hvu]
  have hDsub (i : Fin 7) : D i ⊆ B := by
    by_cases hi : i = u
    · simpa [D, hi] using hHB
    · by_cases hiv : i = v
      · simpa [D, hiv, hvu] using hLB
      · simp [D, hi, hiv]
  have hDdisj (i j : Fin 7) (hij : i ≠ j) : Disjoint (D i) (D j) := by
    by_cases hi : i = u
    · by_cases hj : j = u
      · exact (hij (hi.trans hj.symm)).elim
      · by_cases hjv : j = v
        · simpa [D, hi, hjv, hvu] using hHL
        · simp [D, hi, hj, hjv]
    · by_cases hiv : i = v
      · by_cases hj : j = u
        · simpa [D, hiv, hvu, hj] using hHL.symm
        · by_cases hjv : j = v
          · exact (hij (hiv.trans hjv.symm)).elim
          · simp [D, hiv, hvu, hj, hjv]
      · simp [D, hi, hiv]
  have hYroot (i : Fin 7) : t i ∈ Y i := by simp [Y]
  have hYsub (i : Fin 7) : Y i ⊆ insert (t i) B := by
    intro x hx
    change x ∈ insert (t i) (D i) at hx
    rcases Finset.mem_insert.mp hx with he | hd
    · exact Finset.mem_insert.mpr (Or.inl he)
    · exact Finset.mem_insert.mpr (Or.inr (hDsub i hd))
  have hYdisj (i j : Fin 7) (hij : i ≠ j) : Disjoint (Y i) (Y j) := by
    apply Finset.disjoint_left.mpr
    intro x hxi hxj
    change x ∈ insert (t i) (D i) at hxi
    change x ∈ insert (t j) (D j) at hxj
    rcases Finset.mem_insert.mp hxi with hi | hi <;>
      rcases Finset.mem_insert.mp hxj with hj | hj
    · exact hij (ht (hi.symm.trans hj))
    · exact (htAB i).2 (hi ▸ hDsub j hj)
    · exact (htAB j).2 (hj ▸ hDsub i hi)
    · exact Finset.disjoint_left.mp (hDdisj i j hij) hi hj
  have hinsert (W : Finset (Fin G.n)) (r : Fin G.n)
      (hW : ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun z => z ∈ W) x y)
      (hr : ∃ a ∈ W, G.graph.Adj a r) :
      ∀ x ∈ insert r W, ∀ y ∈ insert r W,
        Within G.graph (fun z => z ∈ insert r W) x y := by
    obtain ⟨a, ha, har⟩ := hr
    have hrmem : r ∈ insert r W := by simp
    have hto (x : Fin G.n) (hx : x ∈ insert r W) :
        Within G.graph (fun z => z ∈ insert r W) x r := by
      rcases Finset.mem_insert.mp hx with he | hxW
      · rw [he]
        exact .refl hrmem
      · have hxa : Within G.graph (fun z => z ∈ insert r W) x a :=
          Within.mono (fun _ hz => Finset.mem_insert.mpr (Or.inr hz)) (hW x hxW a ha)
        exact .step hxa har hrmem
    intro x hx y hy
    exact (hto x hx).trans (hto y hy).reverse
  have hYconn (i : Fin 7) :
      ∀ x ∈ Y i, ∀ y ∈ Y i, Within G.graph (fun z => z ∈ Y i) x y := by
    by_cases hi : i = u
    · rw [hi, hYu]
      exact hinsert H (t u) (hconn H (by simp)) hHu
    · by_cases hiv : i = v
      · rw [hiv, hYv]
        exact hinsert L (t v) (hconn L (by simp)) hLv
      · intro x hx y hy
        have hxe : x = t i := by simpa [Y, D, hi, hiv] using hx
        have hye : y = t i := by simpa [Y, D, hi, hiv] using hy
        rw [hxe, hye]
        exact .refl (hYroot i)
  have hHmem {x : Fin G.n} (hx : x ∈ H) : x ∈ Y u := by
    rw [hYu]
    exact Finset.mem_insert.mpr (Or.inr hx)
  have hLmem {x : Fin G.n} (hx : x ∈ L) : x ∈ Y v := by
    rw [hYv]
    exact Finset.mem_insert.mpr (Or.inr hx)
  let edgeY := fun i j : Fin 7 => ∃ x ∈ Y i, ∃ y ∈ Y j, G.graph.Adj x y
  have hflip {i j : Fin 7} (h : edgeY i j) : edgeY j i := by
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    exact ⟨y, hy, x, hx, hxy.symm⟩
  have hHedge (j : Fin 7) (h : ∃ x ∈ H, G.graph.Adj x (t j)) : edgeY u j := by
    obtain ⟨x, hx, hxj⟩ := h
    exact ⟨x, hHmem hx, t j, hYroot j, hxj⟩
  have hLedge (j : Fin 7) (h : ∃ x ∈ L, G.graph.Adj x (t j)) : edgeY v j := by
    obtain ⟨x, hx, hxj⟩ := h
    exact ⟨x, hLmem hx, t j, hYroot j, hxj⟩
  have hHLedge : edgeY u v := by
    obtain ⟨h, hh, l, hl, hadj⟩ := hbridge
    exact ⟨h, hHmem hh, l, hLmem hl, hadj⟩
  refine TwoCompletions.two_completions G t X Y ht A B hAB htAB
    (fun i => ⟨(hX i).2, hYsub i⟩) (fun i => ⟨(hX i).1, hYroot i⟩)
    (fun i j hij => ⟨hXdisj i j hij, hYdisj i j hij⟩)
    (fun i => ⟨hXconn i, hYconn i⟩) ?_
  intro i j hij
  by_cases hadj : G.graph.Adj (t i) (t j)
  · exact Or.inr ⟨t i, hYroot i, t j, hYroot j, hadj⟩
  · by_cases hq : i ∈ q ∨ j ∈ q
    · right
      change edgeY i j
      rcases hin i j hij hq hadj with h | h | h | h | h | h
      · rw [h.1]
        exact hHedge j h.2
      · rw [h.1]
        exact hflip (hHedge i h.2)
      · rw [h.1]
        exact hLedge j h.2
      · rw [h.1]
        exact hflip (hLedge i h.2)
      · rw [h.1, h.2]
        exact hHLedge
      · rw [h.1, h.2]
        exact hflip hHLedge
    · exact Or.inl (hout i j hij (fun hi => hq (Or.inl hi))
        (fun hj => hq (Or.inr hj)) hadj)

end PaperFour.FinishWithOppositeAbsorptions

#print axioms PaperFour.FinishWithOppositeAbsorptions.finish_with_opposite_absorptions
