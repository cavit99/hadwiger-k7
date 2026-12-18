import PaperFour

namespace PaperFour.HeptMergeExtras
open C21 C21.Graph Finset
open scoped Classical
theorem hept_merge_extras : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (A B W : Finset (Fin G.n)) (P Q : Fin 7 → Finset (Fin G.n)) (X Y Z R : Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → let side := fun (A : Finset (Fin G.n)) (M : Fin 7 → Finset (Fin G.n)) (X Y : Finset (Fin G.n)) => (∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) A ∧ (t i ∈ W → M i = {t i})) ∧ (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧ (∀ i, (∀ u ∈ (M i), ∀ v ∈ (M i), Within G.graph (fun z => z ∈ (M i)) u v)) ∧ X ⊆ A ∧ Y ⊆ A ∧ X.Nonempty ∧ Y.Nonempty ∧ Disjoint X Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∃ a ∈ X, ∃ b ∈ Y, G.graph.Adj a b) ∧ (∀ i, Disjoint (M i) X ∧ Disjoint (M i) Y) ∧ (∀ i, (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∨ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)) ∧ (∀ i, t i ∉ W → (∃ a ∈ (M i), ∃ b ∈ X, G.graph.Adj a b) ∧ (∃ a ∈ (M i), ∃ b ∈ Y, G.graph.Adj a b)); side A P X Y → side B Q Z R → let M := fun i => P i ∪ Q i; (X.Nonempty ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ i, Disjoint (M i) X)) ∧ (Y.Nonempty ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v) ∧ (∀ i, Disjoint (M i) Y)) ∧ (Z.Nonempty ∧ (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧ (∀ i, Disjoint (M i) Z)) ∧ (R.Nonempty ∧ (∀ u ∈ R, ∀ v ∈ R, Within G.graph (fun z => z ∈ R) u v) ∧ (∀ i, Disjoint (M i) R)) ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint X R ∧ Disjoint Y Z ∧ Disjoint Y R ∧ Disjoint Z R := by
  intro G t A B W P Q X Y Z R _ht hAB hout
  dsimp only
  intro hA hB
  rcases hA with ⟨hP, _, _, hXA, hYA, hX, hY, hXY, hcX, hcY, _, hdP, _⟩
  rcases hB with ⟨hQ, _, _, hZB, hRB, hZ, hR, hZR, hcZ, hcR, _, hdQ, _⟩
  have cross {U V H D : Finset (Fin G.n)} {r : Fin G.n}
      (hUV : Disjoint U V) (hH : H ⊆ insert r U) (hD : D ⊆ V)
      (hr : r ∉ V) : Disjoint H D := by
    apply Finset.disjoint_left.mpr
    intro v hv hd
    have hvV := hD hd
    rcases Finset.mem_insert.mp (hH hv) with he | hvU
    · rw [he] at hvV
      exact hr hvV
    · exact Finset.disjoint_left.mp hUV hvU hvV
  have join {U V D : Finset (Fin G.n)} (hu : Disjoint U D) (hv : Disjoint V D) :
      Disjoint (U ∪ V) D := by
    apply Finset.disjoint_left.mpr
    intro v hm hd
    rcases Finset.mem_union.mp hm with hmU | hmV
    · exact Finset.disjoint_left.mp hu hmU hd
    · exact Finset.disjoint_left.mp hv hmV hd
  have extras {U V : Finset (Fin G.n)} (hu : U ⊆ A) (hv : V ⊆ B) :
      Disjoint U V := by
    apply Finset.disjoint_left.mpr
    intro v hvU hvV
    exact Finset.disjoint_left.mp hAB (hu hvU) (hv hvV)
  exact
    ⟨⟨hX, hcX, fun i => join (hdP i).1 (cross hAB.symm (hQ i).2.1 hXA (hout i).1)⟩,
      ⟨hY, hcY, fun i => join (hdP i).2 (cross hAB.symm (hQ i).2.1 hYA (hout i).1)⟩,
      ⟨hZ, hcZ, fun i => join (cross hAB (hP i).2.1 hZB (hout i).2) (hdQ i).1⟩,
      ⟨hR, hcR, fun i => join (cross hAB (hP i).2.1 hRB (hout i).2) (hdQ i).2⟩,
      hXY, extras hXA hZB, extras hXA hRB, extras hYA hZB, extras hYA hRB, hZR⟩

end PaperFour.HeptMergeExtras

#print axioms PaperFour.HeptMergeExtras.hept_merge_extras
