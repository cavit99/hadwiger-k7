import PaperFour

namespace PaperFour.StarWithin
open C21 C21.Graph Finset
open scoped Classical
theorem within_star_of_center
    (G : Graph) (n : ℕ)
    (B : Fin n → Finset (Fin G.n))
    (Z : Finset (Fin n)) (r : Fin n)
    (hBag : ∀ i, ∀ x ∈ B i, ∀ y ∈ B i,
      Within G.graph (fun v => v ∈ B i) x y)
    (hr : r ∈ Z)
    (hLink : ∀ j ∈ Z, j ≠ r → ∃ a ∈ B r, ∃ b ∈ B j, G.graph.Adj a b)
    {c : Fin G.n} (hc : c ∈ B r)
    {y : Fin G.n} (hy : y ∈ Z.biUnion B) :
    Within G.graph (fun v => v ∈ Z.biUnion B) c y := by
  obtain ⟨j, hj, hyj⟩ := Finset.mem_biUnion.mp hy
  by_cases hjr : j = r
  · rw [hjr] at hyj
    exact Within.mono (fun v hv => Finset.mem_biUnion.mpr ⟨r, hr, hv⟩)
      (hBag r c hc y hyj)
  · obtain ⟨a, ha, b, hb, hab⟩ := hLink j hj hjr
    have hca : Within G.graph (fun v => v ∈ Z.biUnion B) c a :=
      Within.mono (fun v hv => Finset.mem_biUnion.mpr ⟨r, hr, hv⟩)
        (hBag r c hc a ha)
    exact (hca.step hab (Finset.mem_biUnion.mpr ⟨j, hj, hb⟩)).trans
      (Within.mono (fun v hv => Finset.mem_biUnion.mpr ⟨j, hj, hv⟩)
        (hBag j b hb y hyj))
theorem star_within : ∀ (G : Graph) (n : ℕ) (B : Fin n → Finset (Fin G.n)) (Z : Finset (Fin n)) (r : Fin n), (∀ i, (B i).Nonempty) → (∀ i, ∀ x ∈ B i, ∀ y ∈ B i, Within G.graph (fun v => v ∈ B i) x y) → r ∈ Z → (∀ j ∈ Z, j ≠ r → (∃ a ∈ B (r), ∃ b ∈ B (j), G.graph.Adj a b)) → ∀ x ∈ Z.biUnion B, ∀ y ∈ Z.biUnion B, Within G.graph (fun v => v ∈ Z.biUnion B) x y := by
  intro G n B Z r hNE hBag hr hLink x hx y hy
  obtain ⟨c, hc⟩ := hNE r
  exact ((within_star_of_center G n B Z r hBag hr hLink hc hx).reverse).trans
    (within_star_of_center G n B Z r hBag hr hLink hc hy)

end PaperFour.StarWithin

#print axioms PaperFour.StarWithin.star_within
