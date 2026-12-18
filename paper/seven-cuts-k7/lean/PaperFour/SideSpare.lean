import PaperFour.Spare

namespace PaperFour.SideSpare
open C21 C21.Graph Finset
open scoped Classical
theorem side_third_spare_classes : ∀ (G : Graph) (B : Finset (Fin G.n)) (q : ℕ) (c : Fin G.n → Fin q)
    (s : Fin q) (I : Finset (Fin q)) (u : Fin q → Fin G.n)
    (w : Fin G.n) (D : Fin q → Finset (Fin G.n)),
    (∀ i ∈ I, u i ∉ B) → w ∉ B →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y) →
    s ∉ I → 3 ≤ I.card → (∀ i ∈ I, c (u i) = s) → c w = s →
    (∀ h ∈ I, ∀ x ∈ D h, c x ≠ s ∧ ∀ i ∈ I, i ≠ h → c x ≠ i) →
    (∀ h ∈ I, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ¬ Within G.graph (fun x => x ∉ B ∧ x ∉ D h) (u i) (u j)) →
    (∀ h ∈ I, ∀ i ∈ I, ¬ Within G.graph (fun x => x ∉ B ∧ x ∉ D h) (u i) w) →
    ∃ d : Fin G.n → Fin q, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ i ∈ I, d (u i) = i) ∧ d w = s ∧ (∀ r, r ≠ s → r ∉ I → ∀ x, d x = r ↔ c x = r) ∧
      ∀ x, c x ≠ s → c x ∉ I → d x = c x := by
  intro G B q c s I u w D huB hwB hc hs hcard hu hw hD hpath hwpath
  let H : Graph := ⟨G.n, {
    Adj := fun x y => G.graph.Adj x y ∧ x ∉ B ∧ y ∉ B
    symm := by constructor; intro a b e; exact ⟨e.1.symm, e.2.2, e.2.1⟩
    loopless := by constructor; intro x e; exact e.1.ne rfl }⟩
  have lift (h : Fin q) {x y : Fin G.n}
      (p : Within H.graph (fun z => z ∉ D h) x y) :
      x ∉ B → Within G.graph (fun z => z ∉ B ∧ z ∉ D h) x y := by
    induction p with
    | refl hx => intro hxb; exact .refl ⟨hxb,hx⟩
    | step p e hz ih => intro hxb; exact .step (ih hxb) e.1 ⟨e.2.2,hz⟩
  obtain ⟨d,hd,rest⟩ := Spare.third_spare_classes H q c s I u w D
    (fun x y e => hc x e.2.1 y e.2.2 e.1) hs hcard hu hw hD
    (fun h hh i hi j hj hij p => hpath h hh i hi j hj hij (lift h p (huB i hi)))
    (fun h hh i hi p => hwpath h hh i hi (lift h p (huB i hi)))
  exact ⟨d, fun x hx y hy e => hd x y ⟨e,hx,hy⟩, rest⟩

theorem side_third_spare : ∀ (G : Graph) (B : Finset (Fin G.n)) (q : ℕ) (c : Fin G.n → Fin q)
    (s : Fin q) (I : Finset (Fin q)) (u : Fin q → Fin G.n)
    (w : Fin G.n) (D : Fin q → Finset (Fin G.n)),
    (∀ i ∈ I, u i ∉ B) → w ∉ B →
    (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → c x ≠ c y) →
    s ∉ I → 3 ≤ I.card → (∀ i ∈ I, c (u i) = s) → c w = s →
    (∀ h ∈ I, ∀ x ∈ D h, c x ≠ s ∧ ∀ i ∈ I, i ≠ h → c x ≠ i) →
    (∀ h ∈ I, ∀ i ∈ I, ∀ j ∈ I, i ≠ j →
      ¬ Within G.graph (fun x => x ∉ B ∧ x ∉ D h) (u i) (u j)) →
    (∀ h ∈ I, ∀ i ∈ I, ¬ Within G.graph (fun x => x ∉ B ∧ x ∉ D h) (u i) w) →
    ∃ d : Fin G.n → Fin q, (∀ x ∉ B, ∀ y ∉ B, G.graph.Adj x y → d x ≠ d y) ∧
      (∀ i ∈ I, d (u i) = i) ∧ d w = s ∧ ∀ x, c x ≠ s → c x ∉ I → d x = c x := by
  intro G B q c s I u w D huB hwB hc hs hcard hu hw hD hpath hwpath
  obtain ⟨d, ha, hb, hc1, _, hd⟩ := side_third_spare_classes G B q c s I u w D huB hwB hc hs hcard hu hw hD hpath hwpath
  exact ⟨d, ha, hb, hc1, hd⟩

end PaperFour.SideSpare

#print axioms PaperFour.SideSpare.side_third_spare

#print axioms PaperFour.SideSpare.side_third_spare_classes
