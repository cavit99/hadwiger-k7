import PaperFour.SpareArmPartitionTransfer
import PaperFour.LinkedColours
import PaperFour.Glue

namespace PaperFour.SpareArmPairBlock
open C21 C21.Graph Finset
open scoped Classical
private theorem pair_block_induce_connected {V : Type} (H : SimpleGraph V)
    (S : Finset V) (hn : S.Nonempty)
    (hc : ∀ u ∈ S, ∀ v ∈ S, Within H (fun z => z ∈ S) u v) :
    (SimpleGraph.induce (↑S : Set V) H).Connected := by
  have reach {u v : V} (p : Within H (fun z => z ∈ S) u v) :
      ∀ (hu : u ∈ S) (hv : v ∈ S),
        (SimpleGraph.induce (↑S : Set V) H).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    induction p with
    | refl h =>
        intro hu hv
        exact ⟨.nil⟩
    | step q adj hz ih =>
        intro hu hv
        obtain ⟨w⟩ := ih hu q.finish
        refine ⟨w.append (.cons ?_ .nil)⟩
        exact adj
  have hp : (SimpleGraph.induce (↑S : Set V) H).Preconnected := by
    intro u v
    exact reach (hc u.val u.property v.val v.property) u.property v.property
  have hn' : Nonempty (↑(↑S : Set V)) := by
    obtain ⟨u, hu⟩ := hn
    exact ⟨⟨u, hu⟩⟩
  first
  | exact ⟨hp, hn'⟩
  | letI : Nonempty (↑(↑S : Set V)) := hn'
    exact ⟨hp⟩
theorem spare_arm_pair_block : ∀ (G : Graph) (A B T P Q D C₁ C₂ C₃ : Finset (Fin G.n)), G.Critical → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → T.card = 7 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → T = P ∪ Q ∪ D → Disjoint P Q → Disjoint P D → Disjoint Q D → P.card = 2 → Q.card = 2 → D.card = 3 → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → Disjoint C₁ C₂ → Disjoint C₁ C₃ → Disjoint C₂ C₃ → (∀ C : Finset (Fin G.n), C = C₁ ∨ C = C₂ ∨ C = C₃ → C ⊆ A ∧ C.Nonempty ∧ ∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun z => z ∈ C) u v) → (∀ x ∈ P, ∃ v ∈ C₁, G.graph.Adj x v) → (∀ x ∈ Q, ∃ v ∈ C₂, G.graph.Adj x v) → (∀ x ∈ D, ∃ v ∈ C₃, G.graph.Adj x v) → ¬ (∃ X Y : Finset (Fin G.n), X ⊆ B ∪ T ∧ Y ⊆ B ∪ T ∧ Disjoint X Y ∧ X ∩ T = P ∧ Y ∩ T = Q ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)) := by
  classical
  intro G A B T P Q D C₁ C₂ C₃ hcrit hsep hT hTcard hInd hpart
    hPQ hPD hQD hPcard hQcard hDcard hPi hQi h12 h13 h23 hC hPC hQC hDC hlink
  obtain ⟨X, Y, hX, hY, hXY, hXP, hYQ, hXconn, hYconn⟩ := hlink
  obtain ⟨a, b, hab, hP⟩ := Finset.card_eq_two.mp hPcard
  obtain ⟨c, d, hcd, hQ⟩ := Finset.card_eq_two.mp hQcard
  have haP : a ∈ P := by rw [hP]; simp
  have hbP : b ∈ P := by rw [hP]; simp
  have hcQ : c ∈ Q := by rw [hQ]; simp
  have hdQ : d ∈ Q := by rw [hQ]; simp
  have hab' : ¬ G.graph.Adj a b := by
    first
    | exact hPi haP hbP hab
    | exact hPi haP hbP
  have hcd' : ¬ G.graph.Adj c d := by
    first
    | exact hQi hcQ hdQ hcd
    | exact hQi hcQ hdQ
  have haX : a ∈ X := by
    have h : a ∈ X ∩ T := by simpa only [hXP] using haP
    exact (mem_inter.mp h).1
  have hcY : c ∈ Y := by
    have h : c ∈ Y ∩ T := by simpa only [hYQ] using hcQ
    exact (mem_inter.mp h).1
  have hBT : Disjoint B T :=
    Finset.disjoint_left.mpr (fun _ hxB hxT => ((hT _).mp hxT).2 hxB)
  have hAB : Disjoint A B := hsep.1
  obtain ⟨f, hf, hfab, hfcd⟩ :=
    PaperFour.LinkedColours.linked_colours G T B A X Y a b c d
      hcrit hAB.symm hX hY hBT hXY (hXP.trans hP) (hYQ.trans hQ) hab hab' hcd'
      (pair_block_induce_connected G.graph X ⟨a, haX⟩ hXconn)
      (pair_block_induce_connected G.graph Y ⟨c, hcY⟩ hYconn)
  have pair_constant (R : Finset (Fin G.n)) (u v : Fin G.n)
      (hR : R = {u, v}) (huv : f u = f v) :
      ∀ x ∈ R, ∀ y ∈ R, f x = f y := by
    intro x hx y hy
    rw [hR] at hx hy
    simp only [mem_insert, mem_singleton] at hx hy
    rcases hx with hx | hx <;> rcases hy with hy | hy <;>
      rw [hx, hy] <;> first | exact huv | exact huv.symm | rfl
  obtain ⟨g, hg, hmatch⟩ :=
    PaperFour.SpareArmPartitionTransfer.spare_arm_partition_transfer
      G A B T P Q D C₁ C₂ C₃ hcrit hsep hT hTcard hInd hpart
      hPQ hPD hQD hPcard hQcard hDcard hPi hQi h12 h13 h23 hC hPC hQC hDC f
      (fun x hx y hy e =>
        hf x (mem_union.mpr (Or.inr hx)) y (mem_union.mpr (Or.inr hy)) e)
      (pair_constant P a b hP hfab) (pair_constant Q c d hQ hfcd)
  have mem_left (x : Fin G.n) (hx : x ∉ B) : x ∈ A ∪ T := by
    by_cases ha : x ∈ A
    · exact mem_union.mpr (Or.inl ha)
    · exact mem_union.mpr (Or.inr ((hT x).mpr ⟨ha, hx⟩))
  have mem_right (x : Fin G.n) (hx : x ∉ A) : x ∈ B ∪ T := by
    by_cases hb : x ∈ B
    · exact mem_union.mpr (Or.inl hb)
    · exact mem_union.mpr (Or.inr ((hT x).mpr ⟨hx, hb⟩))
  have hcol : G.graph.Colorable 6 :=
    PaperFour.Glue.partition_glue G 6 A B f g hsep
      (fun x hx y hy e => hf x (mem_left x hx) y (mem_left y hy) e)
      (fun x hx y hy e => hg x (mem_right x hx) y (mem_right y hy) e)
      (fun x hxA hxB y hyA hyB =>
        (hmatch x ((hT x).mpr ⟨hxA, hxB⟩) y ((hT y).mpr ⟨hyA, hyB⟩)).symm)
  first
  | exact hcrit.1 hcol
  | exact hcrit.2 hcol
  | exact hcrit.not_colorable hcol
  | exact hcrit.not_colourable hcol
  | obtain ⟨col⟩ := hcol
    exact hcrit.1 ⟨fun x => col x, fun _ _ e => col.valid e⟩
  | exact?

end PaperFour.SpareArmPairBlock

#print axioms PaperFour.SpareArmPairBlock.spare_arm_pair_block
