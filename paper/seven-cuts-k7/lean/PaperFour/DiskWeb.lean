import PaperFour.Bundle

namespace PaperFour.DiskWeb
open C21 C21.Graph Finset
open scoped Classical
theorem no_web_pocket : ∀ (G : Graph) (T W A B Z S : Finset (Fin G.n)), KConnected 7 G → T.card = 7 → W ⊆ T → W.card = 4 →
    G.Separated A B → B.Nonempty → Z ⊆ A → S.card ≤ 3 → G.boundary Z ⊆ S ∪ (T \ W) → Z = ∅ := by
  intro G T W A B Z S hK hT hWsub hW hSep hB hZA hS hbd
  rcases eq_empty_or_nonempty Z with hZ | hZn
  · exact hZ
  · exfalso
    rcases hK with ⟨_, hconn⟩
    rcases hSep with ⟨hdis, hnon⟩
    have hSepZ : G.Separated Z B :=
      ⟨Disjoint.mono_left hZA hdis, fun a ha b hb => hnon a (hZA ha) b hb⟩
    have h7 : 7 ≤ (G.boundary Z).card := hconn Z B hZn hB hSepZ
    have hcap : W ∩ T = W := inter_eq_left.mpr hWsub
    have hdiff : (T \ W).card = 3 := by
      rw [card_sdiff, hcap, hT, hW]
    have h6 : (G.boundary Z).card ≤ 6 := by
      calc
        (G.boundary Z).card ≤ (S ∪ (T \ W)).card := card_le_card hbd
        _ ≤ S.card + (T \ W).card := card_union_le S (T \ W)
        _ = S.card + 3 := by rw [hdiff]
        _ ≤ 3 + 3 := Nat.add_le_add_right hS 3
        _ = 6 := rfl
    exact Nat.not_le_of_lt (Nat.lt_succ_self 6) (h7.trans h6)

end PaperFour.DiskWeb

#print axioms PaperFour.DiskWeb.no_web_pocket
