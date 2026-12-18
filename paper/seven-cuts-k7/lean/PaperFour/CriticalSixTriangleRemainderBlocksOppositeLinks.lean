import PaperFour.TwoBlockRetainedColour
import PaperFour.Glue

namespace PaperFour.CriticalSixTriangleRemainderBlocksOppositeLinks
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_triangle_remainder_blocks_opposite_links : ∀ (G : Graph) (A B T P Q D : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → T = P ∪ Q ∪ D → Disjoint P Q → Disjoint P D → Disjoint Q D → P.card = 2 → Q.card = 2 → D.card = 3 → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → (∀ x ∈ D, ∀ y ∈ D, x ≠ y → G.graph.Adj x y) → let linked := fun U : Finset (Fin G.n) => ∃ X Y : Finset (Fin G.n), X ⊆ U ∪ T ∧ Y ⊆ U ∪ T ∧ Disjoint X Y ∧ X ∩ T = P ∧ Y ∩ T = Q ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y); ¬ (linked A ∧ linked B) := by
  classical
  intro G A B T P Q D hc hsep hT hind hsplit hPQ hPD hQD hPc hQc hDc hPi hQi hD
  dsimp only
  rintro ⟨hA, hB⟩
  have hPT : P ⊆ T := by
    intro x hx
    simp [hsplit, hx]
  have hQT : Q ⊆ T := by
    intro x hx
    simp [hsplit, hx]
  have dominate (R : Finset (Fin G.n)) (hRT : R ⊆ T) (hRc : R.card = 2)
      (hRi : G.graph.IsIndepSet (↑R : Set (Fin G.n)))
      (z : Fin G.n) (hzT : z ∈ T) (hzR : z ∉ R) :
      ∃ w ∈ R, G.graph.Adj w z := by
    by_contra hn
    have hsub : insert z R ⊆ T := by
      intro v hv
      rcases Finset.mem_insert.mp hv with hv | hv
      · simpa only [hv] using hzT
      · exact hRT hv
    have hno : ∀ a ∈ insert z R, ∀ b ∈ insert z R, ¬ G.graph.Adj a b := by
      intro a ha b hb e
      rcases Finset.mem_insert.mp ha with ha | ha <;>
        rcases Finset.mem_insert.mp hb with hb | hb
      · rw [ha, hb] at e
        exact e.ne rfl
      · rw [ha] at e
        exact hn ⟨b, hb, e.symm⟩
      · rw [hb] at e
        exact hn ⟨a, ha, e⟩
      · have ha' : a ∈ (↑R : Set (Fin G.n)) := ha
        have hb' : b ∈ (↑R : Set (Fin G.n)) := hb
        first
        | exact hRi ha' hb' e.ne e
        | exact hRi ha' hb' e
        | exact (hRi ha' hb' e.ne).2 e
    have hi : G.graph.IsIndepSet (↑(insert z R) : Set (Fin G.n)) := by
      first
      | intro a ha b hb hab
        exact hno a ha b hb
      | intro a ha b hb
        exact hno a ha b hb
      | intro a ha b hb hab
        exact ⟨hab, hno a ha b hb⟩
    have hle := hind (insert z R) hsub hi
    have hcard : (insert z R).card = R.card + 1 := by
      first
      | exact Finset.card_insert_of_notMem hzR
      | exact Finset.card_insert_of_not_mem hzR
    omega
  have retain (U V X Y : Finset (Fin G.n))
      (huv : Disjoint U (V ∪ T)) (hx : X ⊆ U ∪ T) (hy : Y ⊆ U ∪ T)
      (hxy : Disjoint X Y) (hxp : X ∩ T = P) (hyq : Y ∩ T = Q)
      (hxc : ∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y)
      (hyc : ∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y) :
      ∃ f : Fin G.n → Fin 6,
        (∀ x ∈ V ∪ T, ∀ y ∈ V ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
        (∀ x ∈ T, ∀ y ∈ T, f x = f y ↔
          x = y ∨ (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q)) := by
    have hpx : P ⊆ X := by
      intro x hx
      have hm : x ∈ X ∩ T := by rwa [hxp]
      exact (Finset.mem_inter.mp hm).1
    have hqy : Q ⊆ Y := by
      intro y hy
      have hm : y ∈ Y ∩ T := by rwa [hyq]
      exact (Finset.mem_inter.mp hm).1
    have hxcard : 2 ≤ X.card := by
      simpa only [hPc] using Finset.card_le_card hpx
    have hyne : Y.Nonempty := by
      have hle := Finset.card_le_card hqy
      apply Finset.card_pos.mp
      omega
    have hblocks : ∀ W ∈ [X, Y],
        (∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun z => z ∈ W) x y) ∧
        G.graph.IsIndepSet (↑(W ∩ T) : Set (Fin G.n)) := by
      intro W hw
      have hw' : W = X ∨ W = Y := by simpa using hw
      rcases hw' with hw' | hw'
      · subst W
        exact ⟨hxc, by simpa only [hxp] using hPi⟩
      · subst W
        exact ⟨hyc, by simpa only [hyq] using hQi⟩
    obtain ⟨f, hf, hforced⟩ :=
      PaperFour.TwoBlockRetainedColour.two_block_retained_colour
        G T U V X Y hc huv hx hy hxy hxcard hyne hblocks
    have hclass (W R : Finset (Fin G.n)) (hw : W ∈ [X, Y]) (hwr : W ∩ T = R)
        (hrt : R ⊆ T) (hrc : R.card = 2)
        (hri : G.graph.IsIndepSet (↑R : Set (Fin G.n))) :
        ∀ x ∈ R, ∀ y ∈ T, f x = f y ↔ y ∈ R := by
      intro x hx y hy
      have hxw : x ∈ W ∩ T := by rwa [hwr]
      obtain ⟨hsame, hdiff⟩ := hforced W hw x hxw
      constructor
      · intro he
        by_contra hyr
        have hyw : y ∉ W := by
          intro hm
          apply hyr
          rw [← hwr]
          exact Finset.mem_inter.mpr ⟨hm, hy⟩
        obtain ⟨w, hwr', hwadj⟩ := dominate R hrt hrc hri y hy hyr
        have hwi : w ∈ W ∩ T := by rwa [hwr]
        exact hdiff y (Finset.mem_union.mpr (Or.inr hy)) hyw
          ⟨w, (Finset.mem_inter.mp hwi).1, hwadj⟩ he
      · intro hyr
        apply hsame y
        rwa [hwr]
    have hp := hclass X P (by simp) hxp hPT hPc hPi
    have hq := hclass Y Q (by simp) hyq hQT hQc hQi
    refine ⟨f, hf, ?_⟩
    intro x hx y hy
    constructor
    · intro he
      by_cases hxp' : x ∈ P
      · exact Or.inr (Or.inl ⟨hxp', (hp x hxp' y hy).mp he⟩)
      by_cases hxq : x ∈ Q
      · exact Or.inr (Or.inr ⟨hxq, (hq x hxq y hy).mp he⟩)
      have hyp : y ∉ P := fun hm => hxp' ((hp y hm x hx).mp he.symm)
      have hyq' : y ∉ Q := fun hm => hxq ((hq y hm x hx).mp he.symm)
      have hxd : x ∈ D := by simpa [hsplit, hxp', hxq] using hx
      have hyd : y ∈ D := by simpa [hsplit, hyp, hyq'] using hy
      by_cases hne : x = y
      · exact Or.inl hne
      · exact False.elim (hf x (Finset.mem_union.mpr (Or.inr hx))
          y (Finset.mem_union.mpr (Or.inr hy)) (hD x hxd y hyd hne) he)
    · rintro (he | hp' | hq')
      · rw [he]
      · exact (hp x hp'.1 y hy).mpr hp'.2
      · exact (hq x hq'.1 y hy).mpr hq'.2
  have hAB : Disjoint A B := hsep.1
  have hABT : Disjoint A (B ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hmem
    rcases Finset.mem_union.mp hmem with hb | ht
    · exact Finset.disjoint_left.mp hAB hx hb
    · exact ((hT x).mp ht).1 hx
  have hBAT : Disjoint B (A ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hmem
    rcases Finset.mem_union.mp hmem with ha | ht
    · exact Finset.disjoint_left.mp hAB ha hx
    · exact ((hT x).mp ht).2 hx
  obtain ⟨XA, YA, hXA, hYA, hdA, hpA, hqA, hcxA, hcyA⟩ := hA
  obtain ⟨XB, YB, hXB, hYB, hdB, hpB, hqB, hcxB, hcyB⟩ := hB
  obtain ⟨f, hf, hfp⟩ := retain B A XB YB hBAT hXB hYB hdB hpB hqB hcxB hcyB
  obtain ⟨g, hg, hgp⟩ := retain A B XA YA hABT hXA hYA hdA hpA hqA hcxA hcyA
  have hAmem (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
    apply Finset.mem_union.mpr
    by_cases ha : x ∈ A
    · exact Or.inl ha
    · exact Or.inr ((hT x).mpr ⟨ha, hx⟩)
  have hBmem (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
    apply Finset.mem_union.mpr
    by_cases hb : x ∈ B
    · exact Or.inl hb
    · exact Or.inr ((hT x).mpr ⟨hx, hb⟩)
  have hcol : G.graph.Colorable 6 := by
    apply PaperFour.Glue.partition_glue G 6 A B f g hsep
    · intro x hx y hy e
      exact hf x (hAmem x hx) y (hAmem y hy) e
    · intro x hx y hy e
      exact hg x (hBmem x hx) y (hBmem y hy) e
    · intro x hxA hxB y hyA hyB
      have hx := (hT x).mpr ⟨hxA, hxB⟩
      have hy := (hT y).mpr ⟨hyA, hyB⟩
      exact (hfp x hx y hy).trans (hgp x hx y hy).symm
  have hc' := (C21.Graph.critical_iff_paper2 G).mp ((SevenColour.six_critical G).mp hc)
  first
  | exact hc'.1 hcol
  | exact hc'.2 hcol
  | exact hc.1 hcol
  | unfold Paper2.MinorMinimalNonSixColourable at hc'
    tauto

end PaperFour.CriticalSixTriangleRemainderBlocksOppositeLinks

#print axioms PaperFour.CriticalSixTriangleRemainderBlocksOppositeLinks.critical_six_triangle_remainder_blocks_opposite_links
