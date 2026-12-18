import PaperFour.Labels

namespace PaperFour.DiskLinkage
open C21 C21.Graph Finset
open scoped Classical
def pathPairLabel {n : ℕ} (X Y : Finset (Fin n)) (v : Fin n) : Option (Option (Fin n)) :=
  if v ∈ X then none else if v ∈ Y then some none else some (some v)

theorem pathPairLabel_mem_left {n : ℕ} {X Y : Finset (Fin n)} {v : Fin n} (hv : v ∈ X) :
    pathPairLabel X Y v = none := by
  unfold pathPairLabel
  exact if_pos hv

theorem pathPairLabel_mem_right {n : ℕ} {X Y : Finset (Fin n)} {v : Fin n}
    (hvX : v ∉ X) (hvY : v ∈ Y) : pathPairLabel X Y v = some none := by
  unfold pathPairLabel
  rw [if_neg hvX]
  exact if_pos hvY

theorem pathPairLabel_mem_out {n : ℕ} {X Y : Finset (Fin n)} {v : Fin n}
    (hvX : v ∉ X) (hvY : v ∉ Y) : pathPairLabel X Y v = some (some v) := by
  unfold pathPairLabel
  rw [if_neg hvX, if_neg hvY]

theorem pathPairLabel_on_right {n : ℕ} {X Y : Finset (Fin n)} (hXY : Disjoint X Y) {v : Fin n}
    (hv : v ∈ Y) : pathPairLabel X Y v = some none := by
  exact pathPairLabel_mem_right (disjoint_right.mp hXY hv) hv
theorem pathPairLabel_ne_of_adj_terminals
    (G : Graph) (T X Y : Finset (Fin G.n)) (a b c d u v : Fin G.n)
    (hXT : X ∩ T = {a, b}) (hYT : Y ∩ T = {c, d})
    (hnab : ¬ G.graph.Adj a b) (hncd : ¬ G.graph.Adj c d)
    (hu : u ∈ T) (hv : v ∈ T) (hadj : G.graph.Adj u v) :
    pathPairLabel X Y u ≠ pathPairLabel X Y v := by
  have hne : u ≠ v := by
    intro h
    exact G.graph.loopless.irrefl u (h.symm ▸ hadj)
  by_cases huX : u ∈ X
  · by_cases hvX : v ∈ X
    · have huXT : u ∈ ({a, b} : Finset (Fin G.n)) := by
        rw [← hXT]
        exact Finset.mem_inter.mpr ⟨huX, hu⟩
      have hvXT : v ∈ ({a, b} : Finset (Fin G.n)) := by
        rw [← hXT]
        exact Finset.mem_inter.mpr ⟨hvX, hv⟩
      rcases Finset.mem_insert.mp huXT with rfl | huXT
      · rcases Finset.mem_insert.mp hvXT with rfl | hvXT
        · exact (hne rfl).elim
        · rcases Finset.mem_singleton.mp hvXT with rfl
          exact (hnab hadj).elim
      · rcases Finset.mem_singleton.mp huXT with rfl
        rcases Finset.mem_insert.mp hvXT with rfl | hvXT
        · exact (hnab (G.graph.symm.symm _ _ hadj)).elim
        · rcases Finset.mem_singleton.mp hvXT with rfl
          exact (hne rfl).elim
    · intro h
      by_cases hvY : v ∈ Y
      · rw [pathPairLabel_mem_left huX, pathPairLabel_mem_right hvX hvY] at h
        cases h
      · rw [pathPairLabel_mem_left huX, pathPairLabel_mem_out hvX hvY] at h
        cases h
  · by_cases hvX : v ∈ X
    · intro h
      by_cases huY : u ∈ Y
      · rw [pathPairLabel_mem_right huX huY, pathPairLabel_mem_left hvX] at h
        cases h
      · rw [pathPairLabel_mem_out huX huY, pathPairLabel_mem_left hvX] at h
        cases h
    · by_cases huY : u ∈ Y
      · by_cases hvY : v ∈ Y
        · have huYT : u ∈ ({c, d} : Finset (Fin G.n)) := by
            rw [← hYT]
            exact Finset.mem_inter.mpr ⟨huY, hu⟩
          have hvYT : v ∈ ({c, d} : Finset (Fin G.n)) := by
            rw [← hYT]
            exact Finset.mem_inter.mpr ⟨hvY, hv⟩
          rcases Finset.mem_insert.mp huYT with rfl | huYT
          · rcases Finset.mem_insert.mp hvYT with rfl | hvYT
            · exact (hne rfl).elim
            · rcases Finset.mem_singleton.mp hvYT with rfl
              exact (hncd hadj).elim
          · rcases Finset.mem_singleton.mp huYT with rfl
            rcases Finset.mem_insert.mp hvYT with rfl | hvYT
            · exact (hncd (G.graph.symm.symm _ _ hadj)).elim
            · rcases Finset.mem_singleton.mp hvYT with rfl
              exact (hne rfl).elim
        · rw [pathPairLabel_mem_right huX huY, pathPairLabel_mem_out hvX hvY]
          intro h
          injection h with h
          cases h
      · by_cases hvY : v ∈ Y
        · rw [pathPairLabel_mem_out huX huY, pathPairLabel_mem_right hvX hvY]
          intro h
          injection h with h
          cases h
        · rw [pathPairLabel_mem_out huX huY, pathPairLabel_mem_out hvX hvY]
          intro h
          injection h with h
          injection h with huv
          exact hne huv
theorem two_path_contraction : ∀ (G : Graph) (T A X Y : Finset (Fin G.n)) (a b c d : Fin G.n),
    G.Critical → X ⊆ A ∪ T → Y ⊆ A ∪ T → Disjoint A T → Disjoint X Y →
    X ∩ T = {a,b} → Y ∩ T = {c,d} → a ≠ b →
    ¬ G.graph.Adj a b → ¬ G.graph.Adj c d →
    (G.graph.induce (↑X : Set (Fin G.n))).Connected →
    (G.graph.induce (↑Y : Set (Fin G.n))).Connected →
    ∃ f : Fin G.n → Fin 6, (∀ x ∉ A, ∀ y ∉ A, G.graph.Adj x y → f x ≠ f y) ∧ f a = f b ∧ f c = f d := by
  intro G T A X Y a b c d hcrit hX hY hAT hXY hXT hYT hab hnab hncd hXc hYc
  have haXT : a ∈ X ∩ T := by
    rw [hXT]
    exact Finset.mem_insert_self a {b}
  have hbXT : b ∈ X ∩ T := by
    rw [hXT]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self b)
  have hcYT : c ∈ Y ∩ T := by
    rw [hYT]
    exact Finset.mem_insert_self c {d}
  have hdYT : d ∈ Y ∩ T := by
    rw [hYT]
    exact Finset.mem_insert_of_mem (Finset.mem_singleton_self d)
  have haX : a ∈ (↑X : Set (Fin G.n)) := Finset.mem_coe.mpr (Finset.mem_inter.mp haXT).1
  have hbX : b ∈ (↑X : Set (Fin G.n)) := Finset.mem_coe.mpr (Finset.mem_inter.mp hbXT).1
  have hcY : c ∈ (↑Y : Set (Fin G.n)) := Finset.mem_coe.mpr (Finset.mem_inter.mp hcYT).1
  have hdY : d ∈ (↑Y : Set (Fin G.n)) := Finset.mem_coe.mpr (Finset.mem_inter.mp hdYT).1
  have htwo : ∃ p ∈ (↑X : Set (Fin G.n)), ∃ q ∈ (↑X : Set (Fin G.n)), p ≠ q :=
    ⟨a, haX, b, hbX, hab⟩
  have hlabX : ∀ u ∈ (↑X : Set (Fin G.n)), ∀ v ∈ (↑X : Set (Fin G.n)),
      pathPairLabel X Y u = pathPairLabel X Y v := by
    intro u hu v hv
    rw [pathPairLabel_mem_left (Finset.mem_coe.mp hu), pathPairLabel_mem_left (Finset.mem_coe.mp hv)]
  have hlabY : ∀ u ∈ (↑Y : Set (Fin G.n)), ∀ v ∈ (↑Y : Set (Fin G.n)),
      pathPairLabel X Y u = pathPairLabel X Y v := by
    intro u hu v hv
    rw [pathPairLabel_on_right hXY (Finset.mem_coe.mp hu),
      pathPairLabel_on_right hXY (Finset.mem_coe.mp hv)]
  have hTsub : ∀ v ∈ T, v ∉ A := fun v hv => Finset.disjoint_right.mp hAT hv
  have hsep : ∀ u ∈ (↑(A ∪ T) : Set (Fin G.n)) ∩ {v | v ∉ A},
      ∀ v ∈ (↑(A ∪ T) : Set (Fin G.n)) ∩ {v | v ∉ A},
        G.graph.Adj u v → pathPairLabel X Y u ≠ pathPairLabel X Y v := by
    intro u hu v hv hadj
    have huT : u ∈ T := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hu.1) with hA | hT
      · exact (hu.2 hA).elim
      · exact hT
    have hvT : v ∈ T := by
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hv.1) with hA | hT
      · exact (hv.2 hA).elim
      · exact hT
    exact pathPairLabel_ne_of_adj_terminals G T X Y a b c d u v hXT hYT hnab hncd huT hvT hadj
  obtain ⟨f, hmono, _, hproper⟩ :=
    Labels.colour_labels G 6 hcrit (Option (Option (Fin G.n))) (pathPairLabel X Y)
      (↑(A ∪ T)) ({v | v ∉ A}) (↑X) (Finset.coe_subset.mpr hX) hXc htwo hlabX hsep
  refine ⟨f, ?_, ?_, ?_⟩
  · intro x hx y hy hadj
    exact hproper x hx y hy hadj
  · exact hmono (↑X) (Finset.coe_subset.mpr hX) hXc hlabX a haX b hbX
  · have _hout : a ∉ A := hTsub a (Finset.mem_inter.mp haXT).2
    exact hmono (↑Y) (Finset.coe_subset.mpr hY) hYc hlabY c hcY d hdY

end PaperFour.DiskLinkage

#print axioms PaperFour.DiskLinkage.two_path_contraction
