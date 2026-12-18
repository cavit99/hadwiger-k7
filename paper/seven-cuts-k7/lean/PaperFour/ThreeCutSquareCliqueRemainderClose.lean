import PaperFour.ThreeCutRetainedTwoBlocks
import PaperFour.AllGlue
import PaperFour.SideComponent

namespace PaperFour.ThreeCutSquareCliqueRemainderClose
open C21 C21.Graph Finset
open scoped Classical
theorem three_cut_square_clique_remainder_close : ∀ (G : Graph) (T P Q : Finset (Fin G.n)) (a b c : Fin G.n), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → a ∉ T → b ∉ T → c ∉ T → ¬ Within G.graph (fun z => z ∉ T) a b → ¬ Within G.graph (fun z => z ∉ T) a c → ¬ Within G.graph (fun z => z ∉ T) b c → P ⊆ T → Q ⊆ T → P.card = 2 → Q.card = 2 → Disjoint P Q → G.graph.IsIndepSet (↑P : Set (Fin G.n)) → G.graph.IsIndepSet (↑Q : Set (Fin G.n)) → (∀ x ∈ T \ (P ∪ Q), ∀ y ∈ T \ (P ∪ Q), x ≠ y → G.graph.Adj x y) → False := by
  classical
  intro G T P Q a b c hcrit hconn hT ha hb hc hab hac hbc
    hPT hQT hPcard hQcard hdisj hPind hQind hclique
  have hPne : P.Nonempty := Finset.card_pos.mp (by simp [hPcard])
  have hQne : Q.Nonempty := Finset.card_pos.mp (by simp [hQcard])
  have localColour :
      ∀ d ∉ T, ∃ f : Fin G.n → Fin 6,
        (∀ x : Fin G.n, x ∈ T ∨ Within G.graph (fun z => z ∉ T) d x →
          ∀ y : Fin G.n, y ∈ T ∨ Within G.graph (fun z => z ∉ T) d y →
            G.graph.Adj x y → f x ≠ f y) ∧
        (∀ p ∈ P, ∀ x ∈ T, f p = f x ↔ x ∈ P) ∧
        (∀ q ∈ Q, ∀ x ∈ T, f q = f x ↔ x ∈ Q) := by
    intro d hd
    obtain ⟨e, g, he, hg, hde, hdg, heg⟩ :
        ∃ e g : Fin G.n, e ∉ T ∧ g ∉ T ∧
          ¬ Within G.graph (fun z => z ∉ T) d e ∧
          ¬ Within G.graph (fun z => z ∉ T) d g ∧
          ¬ Within G.graph (fun z => z ∉ T) e g := by
      by_cases hda : Within G.graph (fun z => z ∉ T) d a
      · exact ⟨b, c, hb, hc, fun hdb => hab (hda.reverse.trans hdb),
          fun hdc => hac (hda.reverse.trans hdc), hbc⟩
      · by_cases hdb : Within G.graph (fun z => z ∉ T) d b
        · exact ⟨a, c, ha, hc, hda, fun hdc => hbc (hdb.reverse.trans hdc), hac⟩
        · exact ⟨a, b, ha, hb, hda, hdb, hab⟩
    obtain ⟨f, hf, hfP, hfQ⟩ :=
      ThreeCutRetainedTwoBlocks.three_cut_retained_two_blocks G T P Q d e g
        hcrit hconn hT hd he hg hde hdg heg hPT hQT hPne hQne hdisj hPind hQind
    refine ⟨f, ?_, hfP, hfQ⟩
    simpa [or_comm] using hf
  have partition (f : Fin G.n → Fin 6)
      (hf : ∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → f x ≠ f y)
      (hfP : ∀ p ∈ P, ∀ x ∈ T, f p = f x ↔ x ∈ P)
      (hfQ : ∀ q ∈ Q, ∀ x ∈ T, f q = f x ↔ x ∈ Q)
      (x : Fin G.n) (hx : x ∈ T) (y : Fin G.n) (hy : y ∈ T) :
      f x = f y ↔ (x ∈ P ∧ y ∈ P) ∨ (x ∈ Q ∧ y ∈ Q) ∨ x = y := by
    constructor
    · intro hxy
      by_cases hxP : x ∈ P
      · exact Or.inl ⟨hxP, (hfP x hxP y hy).mp hxy⟩
      by_cases hxQ : x ∈ Q
      · exact Or.inr (Or.inl ⟨hxQ, (hfQ x hxQ y hy).mp hxy⟩)
      have hyP : y ∉ P := fun hyP => hxP ((hfP y hyP x hx).mp hxy.symm)
      have hyQ : y ∉ Q := fun hyQ => hxQ ((hfQ y hyQ x hx).mp hxy.symm)
      have hxR : x ∈ T \ (P ∪ Q) :=
        Finset.mem_sdiff.mpr ⟨hx, by simp [hxP, hxQ]⟩
      have hyR : y ∈ T \ (P ∪ Q) :=
        Finset.mem_sdiff.mpr ⟨hy, by simp [hyP, hyQ]⟩
      refine Or.inr (Or.inr ?_)
      by_contra hne
      exact hf x hx y hy (hclique x hxR y hyR hne) hxy
    · rintro (⟨hxP, hyP⟩ | (⟨hxQ, hyQ⟩ | hxy))
      · exact (hfP x hxP y hy).mpr hyP
      · exact (hfQ x hxQ y hy).mpr hyQ
      · exact congrArg f hxy
  obtain ⟨base, hbase, hbaseP, hbaseQ⟩ := localColour a ha
  have hbaseT : ∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → base x ≠ base y :=
    fun x hx y hy e => hbase x (Or.inl hx) y (Or.inl hy) e
  have hcolor : G.graph.Colorable 6 := by
    refine AllGlue.component_glue G T base hbaseT ?_
    intro d hd
    obtain ⟨f, hf, hfP, hfQ⟩ := localColour d hd
    refine ⟨f, hf, ?_⟩
    intro x hx y hy
    have hfT : ∀ u ∈ T, ∀ v ∈ T, G.graph.Adj u v → f u ≠ f v :=
      fun u hu v hv e => hf u (Or.inl hu) v (Or.inl hv) e
    exact (partition f hfT hfP hfQ x hx y hy).trans
      (partition base hbaseT hbaseP hbaseQ x hx y hy).symm
  first
  | exact hcrit.1 hcolor
  | exact hcrit.2 hcolor
  | unfold SevenColour.CriticalAt at hcrit
    aesop

end PaperFour.ThreeCutSquareCliqueRemainderClose

#print axioms PaperFour.ThreeCutSquareCliqueRemainderClose.three_cut_square_clique_remainder_close
