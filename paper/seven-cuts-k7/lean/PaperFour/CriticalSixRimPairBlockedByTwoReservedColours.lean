import PaperFour.TwoBlockRetainedColour
import PaperFour.FourPinRimQuotientFourPalette

namespace PaperFour.CriticalSixRimPairBlockedByTwoReservedColours
open C21 C21.Graph Finset
open scoped Classical
theorem critical_six_rim_pair_blocked_by_two_reserved_colours : ∀ (G : Graph) (C : Finset (Fin G.n)) (r : Fin 4 → Fin G.n) (H : SimpleGraph (Fin G.n)) (u v w : Fin G.n) (i : Fin 4), SevenColour.CriticalAt 6 G → Function.Injective r → let T := G.boundary C; let S := (univ : Finset (Fin 4)).image r; S ⊆ T → T \ S = {u,v,w} → [u,v,w].Nodup → ¬ G.graph.Adj u v → (G.graph.Adj w u ∨ G.graph.Adj w v) → ¬ G.graph.Adj (r i) (r (i + 1)) → (∀ j, H.Adj (r j) (r (j + 1))) → (∀ x ∈ C, ∀ y ∈ C, G.graph.Adj x y → H.Adj x y) → (∀ x ∈ C, ∀ j, G.graph.Adj x (r j) → H.Adj x (r j)) → (∀ (I : Finset (Fin 4)) (J : SimpleGraph (Sum (↥C) (↥I))), Nonempty (C21.Model J H) → ∃ k : Sum (↥C) (↥I) → Fin 4, ∀ x y, J.Adj x y → k x ≠ k y) → ¬ ∃ X Y : Finset (Fin G.n), X ⊆ C ∪ T ∧ Y ⊆ C ∪ T ∧ Disjoint X Y ∧ X ∩ T = {u,v} ∧ Y ∩ T = {r i,r (i + 1)} ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧ (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y) := by
  classical
  intro G C r H u v w i hcrit hr T S hST htriple hnodup huv hw hpin
    hcycle hCC hCr hmodels hbags
  obtain ⟨X, Y, hX, hY, hXY, hXT, hYT, hconnX, hconnY⟩ := hbags
  have hboundary (z : Fin G.n) :
      z ∈ T ↔ z ∉ C ∧ ∃ x ∈ C, G.graph.Adj x z := by
    change z ∈ G.boundary C ↔ _
    first
    | exact G.mem_boundary C z
    | exact?
    | rw [C21.Graph.mem_boundary] <;>
        aesop (add safe forward SimpleGraph.Adj.symm)
    | simp [C21.Graph.boundary, C21.Graph.mem_neighbours, and_comm,
        SimpleGraph.adj_comm]
    | simp only [C21.Graph.boundary, Finset.mem_sdiff, Finset.mem_biUnion,
        Finset.mem_filter, Finset.mem_univ, true_and, C21.Graph.mem_neighbours] <;>
        aesop (add safe forward SimpleGraph.Adj.symm)
  let B : Finset (Fin G.n) := univ \ C
  have hdis : Disjoint C (B ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro z hz hz'
    rcases Finset.mem_union.mp hz' with hb | ht
    · exact (Finset.mem_sdiff.mp hb).2 hz
    · exact ((hboundary z).mp ht).1 hz
  have hout (z : Fin G.n) (hz : z ∉ C) : z ∈ B ∪ T :=
    Finset.mem_union.mpr (Or.inl (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hz⟩))
  have htout : T ⊆ B ∪ T := by
    intro z hz
    exact Finset.mem_union.mpr (Or.inr hz)
  have huXT : u ∈ X ∩ T := by rw [hXT]; simp
  have hvXT : v ∈ X ∩ T := by rw [hXT]; simp
  have hiYT : r i ∈ Y ∩ T := by rw [hYT]; simp
  have hjYT : r (i + 1) ∈ Y ∩ T := by rw [hYT]; simp
  have hwT : w ∈ T := by
    have hw' : w ∈ T \ S := by rw [htriple]; simp
    exact (Finset.mem_sdiff.mp hw').1
  have hXcard : 2 ≤ X.card := by
    have hne : u ≠ v := by
      intro he
      subst v
      simp at hnodup
    have hsingle : u ∉ ({v} : Finset (Fin G.n)) := by simpa using hne
    have hsub : ({u, v} : Finset (Fin G.n)) ⊆ X := by
      intro z hz
      have hz' : z ∈ X ∩ T := by rwa [hXT]
      exact (Finset.mem_inter.mp hz').1
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hsingle, Finset.card_singleton] at hcard
    exact hcard
  have hind (a b : Fin G.n) (hab : ¬ G.graph.Adj a b) :
      G.graph.IsIndepSet (↑({a, b} : Finset (Fin G.n))) := by
    intro x hx y hy hne
    change x ∈ ({a, b} : Finset (Fin G.n)) at hx
    change y ∈ ({a, b} : Finset (Fin G.n)) at hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxa | hxb <;> rcases hy with hya | hyb
    · exact (hne (hxa.trans hya.symm)).elim
    · simpa only [hxa, hyb] using hab
    · intro e
      exact hab (by simpa only [hxb, hya] using e.symm)
    · exact (hne (hxb.trans hyb.symm)).elim
  have hblocks : ∀ W ∈ [X, Y],
      (∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun z => z ∈ W) x y) ∧
        G.graph.IsIndepSet ↑(W ∩ T) := by
    intro W hW
    have hcases : W = X ∨ W = Y := by simpa using hW
    rcases hcases with he | he
    · subst W
      exact ⟨hconnX, by rw [hXT]; exact hind u v huv⟩
    · subst W
      exact ⟨hconnY, by rw [hYT]; exact hind (r i) (r (i + 1)) hpin⟩
  obtain ⟨f, hf, hretain⟩ :=
    PaperFour.TwoBlockRetainedColour.two_block_retained_colour G T C B X Y
      hcrit hdis hX hY hXY hXcard ⟨r i, (Finset.mem_inter.mp hiYT).1⟩ hblocks
  have huvEq : f u = f v := (hretain X (by simp) u huXT).1 v hvXT
  have hpinEq : f (r i) = f (r (i + 1)) :=
    (hretain Y (by simp) (r i) hiYT).1 (r (i + 1)) hjYT
  have hdiff : f u ≠ f w := by
    rcases hw with hwu | hwv
    · exact hf u (htout (Finset.mem_inter.mp huXT).2) w (htout hwT) hwu.symm
    · rw [huvEq]
      exact hf v (htout (Finset.mem_inter.mp hvXT).2) w (htout hwT) hwv.symm
  let K : Finset (Fin 6) := univ \ {f u, f w}
  have hKcard : K.card = 4 := by
    have hsingle : f u ∉ ({f w} : Finset (Fin 6)) := by simpa using hdiff
    have hpair : ({f u, f w} : Finset (Fin 6)).card = 2 := by
      rw [Finset.card_insert_of_notMem hsingle, Finset.card_singleton]
    change (univ \ ({f u, f w} : Finset (Fin 6))).card = 4
    rw [Finset.card_sdiff, Finset.inter_univ, hpair] <;> simp
  have hpinS (j : Fin 4) : r j ∈ S :=
    Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩
  have hpinOut (j : Fin 4) : r j ∉ C :=
    ((hboundary (r j)).mp (hST (hpinS j))).1
  let R := S.filter (fun z => f z ∈ K)
  have hR (z : Fin G.n) : z ∈ R ↔ z ∈ S ∧ f z ∈ K := Finset.mem_filter
  have hRcases : R.card ≤ 3 ∨
      ∃ j, r j ∈ R ∧ r (j + 1) ∈ R ∧ f (r j) = f (r (j + 1)) := by
    by_cases hi : r i ∈ R
    · right
      refine ⟨i, hi, (hR _).mpr ⟨hpinS _, ?_⟩, hpinEq⟩
      rw [← hpinEq]
      exact ((hR _).mp hi).2
    · left
      have hsub : R ⊆ S.erase (r i) := by
        intro z hz
        refine Finset.mem_erase.mpr ⟨?_, ((hR z).mp hz).1⟩
        intro he
        exact hi (he ▸ hz)
      have hScard : S.card = 4 := by
        change ((univ : Finset (Fin 4)).image r).card = 4
        rw [Finset.card_image_of_injective _ hr]
        simp
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (hpinS i), hScard] at hle
      exact hle
  obtain ⟨h, hhK, hhC, hhR⟩ :=
    PaperFour.FourPinRimQuotientFourPalette.four_pin_rim_quotient_four_palette
      G C r H hr hpinOut hcycle hCC hCr hmodels R K f
      (fun z hz => ((hR z).mp hz).1) hKcard (fun z hz => ((hR z).mp hz).2) hRcases
  have hcross (x y : Fin G.n) (hx : x ∈ C) (hy : y ∉ C)
      (e : G.graph.Adj x y) : h x ≠ f y := by
    intro he
    have hyK : f y ∈ K := he ▸ hhK x hx
    have hyT : y ∈ T := (hboundary y).mpr ⟨hy, x, hx, e⟩
    have hyS : y ∈ S := by
      by_contra hn
      have hyTriple : y ∈ ({u, v, w} : Finset (Fin G.n)) := by
        rw [← htriple]
        exact Finset.mem_sdiff.mpr ⟨hyT, hn⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at hyTriple
      rcases hyTriple with he' | he' | he'
      · subst y
        simp [K] at hyK
      · subst y
        rw [← huvEq] at hyK
        simp [K] at hyK
      · subst y
        simp [K] at hyK
    exact hhR x hx y ((hR y).mpr ⟨hyS, hyK⟩) e he
  let F : Fin G.n → Fin 6 := fun z => if z ∈ C then h z else f z
  have hproper (x y : Fin G.n) (e : G.graph.Adj x y) : F x ≠ F y := by
    by_cases hx : x ∈ C <;> by_cases hy : y ∈ C
    · simpa [F, hx, hy] using hhC x hx y hy e
    · simpa [F, hx, hy] using hcross x y hx hy e
    · simpa [F, hx, hy] using (hcross y x hy hx e.symm).symm
    · simpa [F, hx, hy] using hf x (hout x hx) y (hout y hy) e
  have hnot : ¬ G.graph.Colorable 6 := by
    first
    | exact hcrit.1
    | exact hcrit.2
    | exact hcrit.not_colorable
    | exact hcrit.notColorable
    | exact?
    | unfold SevenColour.CriticalAt at hcrit
      aesop
  apply hnot
  refine ⟨⟨F, ?_⟩⟩
  intro x y e
  exact hproper x y e

end PaperFour.CriticalSixRimPairBlockedByTwoReservedColours

#print axioms PaperFour.CriticalSixRimPairBlockedByTwoReservedColours.critical_six_rim_pair_blocked_by_two_reserved_colours
