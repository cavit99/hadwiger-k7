import PaperFour.BagModel

namespace PaperFour.PairFinish
open C21 C21.Graph Finset
open scoped Classical
theorem pair_finish : ∀ (G : Graph) (t : Fin 7 → Fin G.n) (X : Fin 7 → Finset (Fin G.n)) (B : Finset (Fin G.n)), Function.Injective t → (∀ i, t i ∈ X i) → (∀ i j, i ≠ j → Disjoint (X i) (X j)) → (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) → (∀ i, Disjoint (X i) B) → (∀ x ∈ B, ∀ y ∈ B, Within G.graph (fun z => z ∈ B) x y) → (∀ i, ∃ x ∈ B, G.graph.Adj (t i) x) → ∀ (u v : Fin 7), u ≠ v → (∃ x ∈ X u, ∃ y ∈ X v, G.graph.Adj x y) → (∀ i j, i ≠ j → i ≠ u → i ≠ v → j ≠ u → j ≠ v → (∃ x ∈ X i, ∃ y ∈ X j, G.graph.Adj x y)) → (∀ i, i ≠ u → i ≠ v → (∃ x ∈ X i, ∃ y ∈ X u, G.graph.Adj x y) ∨ (∃ x ∈ X i, ∃ y ∈ X v, G.graph.Adj x y)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G t X B _htinj ht hdis hconn hdisB hconnB hcontact u v huv hedge hother hpair
  let Y (i : Fin 7) : Finset (Fin G.n) :=
    if i = u then X u ∪ X v else if i = v then B else X i
  have hYu : Y u = X u ∪ X v := by simp [Y]
  have hYv : Y v = B := by simp [Y, Ne.symm huv]
  have hYo (i : Fin 7) (hiu : i ≠ u) (hiv : i ≠ v) : Y i = X i := by
    simp [Y, hiu, hiv]
  have hne : ∀ i, (Y i).Nonempty := by
    intro i
    by_cases hiu : i = u
    · rw [hiu, hYu]
      exact ⟨t u, Finset.mem_union.mpr (Or.inl (ht u))⟩
    by_cases hiv : i = v
    · rw [hiv, hYv]
      obtain ⟨b, hb, _⟩ := hcontact v
      exact ⟨b, hb⟩
    rw [hYo i hiu hiv]
    exact ⟨t i, ht i⟩
  have hconnUV : ∀ x ∈ X u ∪ X v, ∀ y ∈ X u ∪ X v,
      Within G.graph (fun z => z ∈ X u ∪ X v) x y := by
    obtain ⟨a, ha, b, hb, hab⟩ := hedge
    have hpath : ∀ z ∈ X u ∪ X v,
        Within G.graph (fun w => w ∈ X u ∪ X v) z a := by
      intro z hz
      rcases Finset.mem_union.mp hz with hzu | hzv
      · exact (hconn u z hzu a ha).mono
          (fun _ hw => Finset.mem_union.mpr (Or.inl hw))
      · have p : Within G.graph (fun w => w ∈ X u ∪ X v) z b :=
          (hconn v z hzv b hb).mono (fun _ hw => Finset.mem_union.mpr (Or.inr hw))
        exact .step p hab.symm (Finset.mem_union.mpr (Or.inl ha))
    intro x hx y hy
    exact (hpath x hx).trans (hpath y hy).reverse
  have hYconn : ∀ i, ∀ x ∈ Y i, ∀ y ∈ Y i,
      Within G.graph (fun z => z ∈ Y i) x y := by
    intro i
    by_cases hiu : i = u
    · rw [hiu, hYu]
      exact hconnUV
    by_cases hiv : i = v
    · rw [hiv, hYv]
      exact hconnB
    rw [hYo i hiu hiv]
    exact hconn i
  have hdisU (i : Fin 7) (hiu : i ≠ u) : Disjoint (X u ∪ X v) (Y i) := by
    have haux (D : Finset (Fin G.n)) (hDu : Disjoint (X u) D)
        (hDv : Disjoint (X v) D) : Disjoint (X u ∪ X v) D := by
      apply Finset.disjoint_left.mpr
      intro z hz hzD
      rcases Finset.mem_union.mp hz with hzu | hzv
      · exact Finset.disjoint_left.mp hDu hzu hzD
      · exact Finset.disjoint_left.mp hDv hzv hzD
    by_cases hiv : i = v
    · rw [hiv, hYv]
      exact haux B (hdisB u) (hdisB v)
    rw [hYo i hiu hiv]
    exact haux (X i) (hdis u i (Ne.symm hiu)) (hdis v i (Ne.symm hiv))
  have hdisV (i : Fin 7) (hiu : i ≠ u) (hiv : i ≠ v) :
      Disjoint B (Y i) := by
    rw [hYo i hiu hiv]
    exact (hdisB i).symm
  have hYdis : ∀ i j, i ≠ j → Disjoint (Y i) (Y j) := by
    intro i j hij
    by_cases hiu : i = u
    · rw [hiu, hYu]
      exact hdisU j (fun hju => hij (hiu.trans hju.symm))
    by_cases hju : j = u
    · rw [hju, hYu]
      exact (hdisU i hiu).symm
    by_cases hiv : i = v
    · rw [hiv, hYv]
      exact hdisV j hju (fun hjv => hij (hiv.trans hjv.symm))
    by_cases hjv : j = v
    · rw [hjv, hYv]
      exact (hdisV i hiu hiv).symm
    rw [hYo i hiu hiv, hYo j hju hjv]
    exact hdis i j hij
  let E (A D : Finset (Fin G.n)) : Prop :=
    ∃ a ∈ A, ∃ b ∈ D, G.graph.Adj a b
  have hEsymm {A D : Finset (Fin G.n)} (h : E A D) : E D A := by
    obtain ⟨a, ha, b, hb, hab⟩ := h
    exact ⟨b, hb, a, ha, hab.symm⟩
  have hEU (i : Fin 7) (hiu : i ≠ u) : E (X u ∪ X v) (Y i) := by
    by_cases hiv : i = v
    · rw [hiv, hYv]
      obtain ⟨b, hb, hab⟩ := hcontact u
      exact ⟨t u, Finset.mem_union.mpr (Or.inl (ht u)), b, hb, hab⟩
    rw [hYo i hiu hiv]
    apply hEsymm
    rcases hpair i hiu hiv with ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
    · exact ⟨a, ha, b, Finset.mem_union.mpr (Or.inl hb), hab⟩
    · exact ⟨a, ha, b, Finset.mem_union.mpr (Or.inr hb), hab⟩
  have hEV (i : Fin 7) (hiu : i ≠ u) (hiv : i ≠ v) : E B (Y i) := by
    rw [hYo i hiu hiv]
    obtain ⟨b, hb, hab⟩ := hcontact i
    exact ⟨b, hb, t i, ht i, hab.symm⟩
  have hYedge : ∀ i j, i ≠ j → E (Y i) (Y j) := by
    intro i j hij
    by_cases hiu : i = u
    · rw [hiu, hYu]
      exact hEU j (fun hju => hij (hiu.trans hju.symm))
    by_cases hju : j = u
    · rw [hju, hYu]
      exact hEsymm (hEU i hiu)
    by_cases hiv : i = v
    · rw [hiv, hYv]
      exact hEV j hju (fun hjv => hij (hiv.trans hjv.symm))
    by_cases hjv : j = v
    · rw [hjv, hYv]
      exact hEsymm (hEV i hiu hiv)
    rw [hYo i hiu hiv, hYo j hju hjv]
    exact hother i j hij hiu hiv hju hjv
  exact PaperFour.BagModel.bag_model G Y hne hYconn hYdis hYedge

end PaperFour.PairFinish

#print axioms PaperFour.PairFinish.pair_finish
