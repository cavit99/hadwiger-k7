import PaperFour
import Paper2.ExtMader.ComponentColouring

namespace PaperFour.DoubleClass
open C21 C21.Graph Finset
open scoped Classical
lemma au_bp_disjoint {α : Type*} {A B T U P : Set α}
    (hAB : Disjoint A B) (hAT : Disjoint A T) (hBT : Disjoint B T)
    (hUT : U ⊆ T) (hPT : P ⊆ T) (hUP : Disjoint U P) :
    Disjoint (A ∪ U) (B ∪ P) := by
  rw [Set.disjoint_left]
  intro x hxAU hxBP
  rcases hxAU with hxA | hxU <;> rcases hxBP with hxB | hxP
  · exact Set.disjoint_left.mp hAB hxA hxB
  · exact Set.disjoint_left.mp hAT hxA (hPT hxP)
  · exact Set.disjoint_left.mp hBT hxB (hUT hxU)
  · exact Set.disjoint_left.mp hUP hxU hxP

noncomputable def splitLabel {α : Type*} (A B U P : Set α) (x : α) : Fin 3 :=
  if x ∈ A ∪ U then 0 else if x ∈ B ∪ P then 1 else 2

lemma splitLabel_mem_au {α : Type*} {A B U P : Set α} {x : α}
    (hx : x ∈ A ∪ U) : splitLabel A B U P x = 0 := by
  unfold splitLabel
  exact if_pos hx

lemma splitLabel_mem_bp {α : Type*} {A B U P : Set α}
    (hdis : Disjoint (A ∪ U) (B ∪ P)) {x : α} (hx : x ∈ B ∪ P) :
    splitLabel A B U P x = 1 := by
  have hxAU : x ∉ A ∪ U := fun h => (Set.disjoint_left.mp hdis h) hx
  unfold splitLabel
  rw [if_neg hxAU]
  exact if_pos hx

lemma splitLabel_mem_out {α : Type*} {A B U P : Set α} {x : α}
    (hxAU : x ∉ A ∪ U) (hxBP : x ∉ B ∪ P) : splitLabel A B U P x = 2 := by
  unfold splitLabel
  rw [if_neg hxAU]
  exact if_neg hxBP

lemma mem_T_out_classes {α : Type*} {A B T U P : Set α}
    (hAT : Disjoint A T) (hBT : Disjoint B T) {t : α}
    (ht : t ∈ T) (htU : t ∉ U) (htP : t ∉ P) : t ∉ A ∪ U ∧ t ∉ B ∪ P := by
  constructor
  · intro h
    rcases h with hA | hU
    · exact Set.disjoint_left.mp hAT hA ht
    · exact htU hU
  · intro h
    rcases h with hB | hP
    · exact Set.disjoint_left.mp hBT hB ht
    · exact htP hP

lemma fin3_zero_ne_one : (0 : Fin 3) ≠ 1 := by decide

lemma fin3_zero_ne_two : (0 : Fin 3) ≠ 2 := by decide

lemma fin3_one_ne_two : (1 : Fin 3) ≠ 2 := by decide

theorem two_exact_classes : ∀ (G : Graph) (A B T U P : Set (Fin G.n)), G.Critical →
    A.Nonempty → B.Nonempty → U.Nonempty → P.Nonempty →
    Disjoint A B → Disjoint A T → Disjoint B T → U ⊆ T → P ⊆ T → Disjoint U P →
    (G.graph.induce (A ∪ U)).Connected → (G.graph.induce (B ∪ P)).Connected →
    G.graph.IsIndepSet U → G.graph.IsIndepSet P →
    (∀ t ∈ T, ∃ a ∈ A, G.graph.Adj a t) →
    (∀ t ∈ T, ∃ b ∈ B, G.graph.Adj b t) →
    ∃ (f : Fin G.n → Fin 6) (i j : Fin 6), i ≠ j ∧
      (∀ u ∉ A ∪ B, ∀ v ∉ A ∪ B, G.graph.Adj u v → f u ≠ f v) ∧
      (∀ t ∈ T, (f t = i ↔ t ∈ U) ∧ (f t = j ↔ t ∈ P)) := by
  intro G A B T U P hCrit hAn hBn hUn hPn hAB hAT hBT hUT hPT hUP
    hConnAU hConnBP hIndU hIndP hEdgeA hEdgeB
  obtain ⟨a, ha⟩ := hAn
  obtain ⟨b, hb⟩ := hUn
  obtain ⟨b0, hb0⟩ := hBn
  obtain ⟨p0, hp0⟩ := hPn
  have hDisj : Disjoint (A ∪ U) (B ∪ P) :=
    au_bp_disjoint hAB hAT hBT hUT hPT hUP
  have hab : a ≠ b := fun h => (Set.disjoint_left.mp hAT ha) (hUT (h ▸ hb))
  have hlabel : ∀ u ∈ A ∪ U, splitLabel A B U P u = splitLabel A B U P a :=
    fun u hu => (splitLabel_mem_au hu).trans (splitLabel_mem_au (Or.inl ha)).symm
  have hYhyp :
      ∀ u ∈ ((A ∪ U) ∪ (B ∪ P)) ∩ (A ∪ B)ᶜ,
        ∀ v ∈ ((A ∪ U) ∪ (B ∪ P)) ∩ (A ∪ B)ᶜ,
          G.graph.Adj u v → splitLabel A B U P u ≠ splitLabel A B U P v := by
    unfold SimpleGraph.IsIndepSet Set.Pairwise at hIndU hIndP
    intro u hu v hv huv
    rcases hu with ⟨huX, huY⟩
    rcases hv with ⟨hvX, hvY⟩
    have huUP : u ∈ U ∪ P := by
      rcases huX with hAU | hBP
      · rcases hAU with hA | hU
        · exact absurd (Or.inl hA) huY
        · exact Or.inl hU
      · rcases hBP with hB | hP
        · exact absurd (Or.inr hB) huY
        · exact Or.inr hP
    have hvUP : v ∈ U ∪ P := by
      rcases hvX with hAU | hBP
      · rcases hAU with hA | hU
        · exact absurd (Or.inl hA) hvY
        · exact Or.inl hU
      · rcases hBP with hB | hP
        · exact absurd (Or.inr hB) hvY
        · exact Or.inr hP
    rcases huUP with hU | hP
    · rcases hvUP with hU' | hP'
      · exact absurd huv (hIndU hU hU' huv.ne)
      · rw [splitLabel_mem_au (Or.inr hU), splitLabel_mem_bp hDisj (Or.inr hP')]
        exact fin3_zero_ne_one
    · rcases hvUP with hU' | hP'
      · rw [splitLabel_mem_bp hDisj (Or.inr hP), splitLabel_mem_au (Or.inr hU')]
        exact fin3_zero_ne_one.symm
      · exact absurd huv (hIndP hP hP' huv.ne)
  rcases Paper2.ExtMader.sixColourable_after_label_contractions
      ((C21.Graph.critical_iff_paper2 G).mp hCrit)
      (X := (A ∪ U) ∪ (B ∪ P)) (Y := (A ∪ B)ᶜ) (label := splitLabel A B U P)
      (a := a) (b := b) (C := A ∪ U)
      (fun _ hx => Or.inl hx) hConnAU (Or.inl ha) (Or.inr hb) hab hlabel hYhyp
    with ⟨f, hmono, _, hdiff, hproper⟩
  have hAU : ∀ u v : Fin G.n, u ∈ A ∪ U → v ∈ A ∪ U → f u = f v := by
    intro u v hu hv
    exact hmono (A ∪ U) (fun _ hx => Or.inl hx) hConnAU
      (fun x hx y hy => (splitLabel_mem_au hx).trans (splitLabel_mem_au hy).symm) u hu v hv
  have hBP : ∀ u v : Fin G.n, u ∈ B ∪ P → v ∈ B ∪ P → f u = f v := by
    intro u v hu hv
    exact hmono (B ∪ P) (fun _ hx => Or.inr hx) hConnBP
      (fun x hx y hy =>
        (splitLabel_mem_bp hDisj hx).trans (splitLabel_mem_bp hDisj hy).symm) u hu v hv
  obtain ⟨nb, hnb, hnbAdj⟩ := hEdgeB b (hUT hb)
  have hfne : f b ≠ f nb := by
    have hlab : splitLabel A B U P b ≠ splitLabel A B U P nb := by
      rw [splitLabel_mem_au (Or.inr hb), splitLabel_mem_bp hDisj (Or.inl hnb)]
      exact fin3_zero_ne_one
    exact hdiff b nb hnbAdj.symm hlab
  have hij : f b ≠ f b0 := fun h =>
    hfne (h.trans (hBP nb b0 (Or.inl hnb) (Or.inl hb0)).symm)
  refine ⟨f, f b, f b0, hij, hproper, ?_⟩
  intro t ht
  constructor
  · constructor
    · intro hft
      by_contra htU
      by_cases htP : t ∈ P
      · have hftj : f t = f b0 :=
          (hBP t p0 (Or.inr htP) (Or.inr hp0)).trans
            (hBP p0 b0 (Or.inr hp0) (Or.inl hb0))
        exact hij (hft.symm.trans hftj)
      · obtain ⟨htAU, htBP⟩ := mem_T_out_classes hAT hBT ht htU htP
        obtain ⟨a', ha', ha'Adj⟩ := hEdgeA t ht
        have hlab : splitLabel A B U P a' ≠ splitLabel A B U P t := by
          rw [splitLabel_mem_au (Or.inl ha'), splitLabel_mem_out htAU htBP]
          exact fin3_zero_ne_two
        exact (hdiff a' t ha'Adj hlab) ((hAU a' b (Or.inl ha') (Or.inr hb)).trans hft.symm)
    · intro htU
      exact hAU t b (Or.inr htU) (Or.inr hb)
  · constructor
    · intro hft
      by_contra htP
      by_cases htU : t ∈ U
      · exact hij ((hAU t b (Or.inr htU) (Or.inr hb)).symm.trans hft)
      · obtain ⟨htAU, htBP⟩ := mem_T_out_classes hAT hBT ht htU htP
        obtain ⟨b', hb', hb'Adj⟩ := hEdgeB t ht
        have hlab : splitLabel A B U P b' ≠ splitLabel A B U P t := by
          rw [splitLabel_mem_bp hDisj (Or.inl hb'), splitLabel_mem_out htAU htBP]
          exact fin3_one_ne_two
        exact (hdiff b' t hb'Adj hlab)
          ((hBP b' b0 (Or.inl hb') (Or.inl hb0)).trans hft.symm)
    · intro htP
      exact (hBP t p0 (Or.inr htP) (Or.inr hp0)).trans
        (hBP p0 b0 (Or.inr hp0) (Or.inl hb0))

end PaperFour.DoubleClass

#print axioms PaperFour.DoubleClass.two_exact_classes
