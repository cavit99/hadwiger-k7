import PaperFour.SideBoundary

namespace PaperFour.SpareOrdering
open C21 C21.Graph Finset
open scoped Classical
theorem spare_ordering : ∀ (G : Graph) (T A B X Y : Finset (Fin G.n)) (r : Fin G.n), KConnected 7 G → (G.Separated A B ∧ 3 ≤ A.card ∧ 3 ≤ B.card ∧
      (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) ∧
      (∀ x ∈ A, ∀ y ∈ A, Within G.graph (fun z => z ∈ A) x y) ∧
      (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) ∧
      (∀ t ∈ T, ∃ x ∈ A, G.graph.Adj x t) ∧ (∀ t ∈ T, ∃ y ∈ B, G.graph.Adj y t)) → (X.card = 3 ∧ Y.card = 4 ∧ Disjoint X Y ∧ X ∪ Y = T ∧ (∀ x ∈ X, ∀ y ∈ X, x ≠ y → G.graph.Adj x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, x ≠ y → G.graph.Adj x y) ∧ r ∈ Y ∧ ∀ x ∈ X, ∀ y ∈ Y, G.graph.Adj x y → y = r) → ∀ (x y : Fin 3 → Fin G.n) (C : Fin 3 → Finset (Fin G.n)), (Function.Injective x ∧ Function.Injective y ∧ (∀ u, u ∈ X ↔ ∃ i, x i = u) ∧ (∀ u, u ∈ Y.erase r ↔ ∃ i, y i = u) ∧ (∀ i, (C i) ⊆ A ∧ (C i).Nonempty ∧ (∀ u ∈ (C i), ∀ v ∈ (C i), Within G.graph (fun z => z ∈ (C i)) u v) ∧ (∃ a ∈ (C i), G.graph.Adj (x i) a) ∧ (∃ a ∈ (C i), G.graph.Adj (y i) a)) ∧ (∀ i j, i ≠ j → Disjoint (C i) (C j)) ∧ ∃ i, (∃ a ∈ (C i), G.graph.Adj r a)) → ∀ i j k : Fin 3, [i,j,k].Nodup → [x k,y k,r,x i,y i,x j,y j].Nodup ∧ ({x k,y k,r,x i,y i,x j,y j} : Finset (Fin G.n)) = G.boundary B := by
  intro G T A B X Y r _ hside hpartition x y C hdata i j k hijk
  have hboundary : G.boundary B = T :=
    (PaperFour.SideBoundary.side_boundary G T A B hside).2
  rcases hpartition with ⟨_, _, hdis, hunion, _, _, hr, _⟩
  rcases hdata with ⟨hxinj, hyinj, hX, hY, _, _, _⟩
  have hx (a : Fin 3) : x a ∈ X := (hX (x a)).2 ⟨a, rfl⟩
  have hyErase (a : Fin 3) : y a ∈ Y.erase r := (hY (y a)).2 ⟨a, rfl⟩
  have hy (a : Fin 3) : y a ∈ Y := (Finset.mem_erase.mp (hyErase a)).2
  have hxy (a b : Fin 3) : x a ≠ y b := by
    intro e
    exact Finset.disjoint_left.mp hdis (hx a) (e.symm ▸ hy b)
  have hyx (a b : Fin 3) : y a ≠ x b := (hxy b a).symm
  have hxr (a : Fin 3) : x a ≠ r := by
    intro e
    exact Finset.disjoint_left.mp hdis (hx a) (e.symm ▸ hr)
  have hrx (a : Fin 3) : r ≠ x a := (hxr a).symm
  have hyr (a : Fin 3) : y a ≠ r := (Finset.mem_erase.mp (hyErase a)).1
  have hry (a : Fin 3) : r ≠ y a := (hyr a).symm
  have hne : i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hijk
  obtain ⟨hij, hik, hjk⟩ := hne
  have hxx {a b : Fin 3} (h : a ≠ b) : x a ≠ x b := fun e => h (hxinj e)
  have hyy {a b : Fin 3} (h : a ≠ b) : y a ≠ y b := fun e => h (hyinj e)
  constructor
  · simp [List.nodup_cons, List.mem_cons, hxy, hyx, hxr, hrx, hyr, hry,
      hxx hik.symm, hxx hjk.symm, hxx hij, hyy hik.symm, hyy hjk.symm, hyy hij]
  · have hcover : ∀ a b c : Fin 3, [a, b, c].Nodup →
        ∀ l : Fin 3, l = a ∨ l = b ∨ l = c := by decide
    rw [hboundary, ← hunion]
    ext u
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.mem_union]
    constructor
    · rintro (e | e | e | e | e | e | e)
      · rw [e]
        exact Or.inl (hx k)
      · rw [e]
        exact Or.inr (hy k)
      · rw [e]
        exact Or.inr hr
      · rw [e]
        exact Or.inl (hx i)
      · rw [e]
        exact Or.inr (hy i)
      · rw [e]
        exact Or.inl (hx j)
      · rw [e]
        exact Or.inr (hy j)
    · rintro (hu | hu)
      · obtain ⟨l, hl⟩ := (hX u).1 hu
        rcases hcover i j k hijk l with e | e | e <;> subst l <;> simp [← hl]
      · by_cases hur : u = r
        · simp [hur]
        · obtain ⟨l, hl⟩ := (hY u).1 (Finset.mem_erase.mpr ⟨hur, hu⟩)
          rcases hcover i j k hijk l with e | e | e <;> subst l <;> simp [← hl]

end PaperFour.SpareOrdering

#print axioms PaperFour.SpareOrdering.spare_ordering
