import PaperFour.SwitchOne
import PaperFour.IntervalSwap

namespace PaperFour.ReversibleResidualBinaryPaintCommutes
open C21 C21.Graph Finset
open scoped Classical
theorem reversible_residual_binary_paint_commutes : ∀ (G : Graph) (D U R L : Finset (Fin G.n)) (f g b : Fin G.n → Fin 6), let N := D \ (R ∪ L); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let proper := fun c : Fin G.n → Fin 6 => ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → c x ≠ c y; U ⊆ N → R ∪ L ⊆ D → proper f → proper g → (∀ w ∈ D, f w = g w ∨ f w = Equiv.swap (1 : Fin 6) 3 (g w)) → (∀ w ∈ R ∪ L, g w ≠ 0 ∧ g w ≠ 5) → (∀ u ∈ U, g u = 0 ∧ (b u = 0 ∨ b u = 5)) → (∀ u ∈ U, ∀ v ∈ U, C u = C v → b u = b v) → ∃ d e : Fin G.n → Fin 6, proper d ∧ proper e ∧ (∀ u ∈ U, d u = b u ∧ e u = b u) ∧ (∀ w ∈ D, g w ≠ 0 → g w ≠ 5 → d w = g w ∧ e w = f w) ∧ (∀ w ∈ D, e w = d w ∨ e w = Equiv.swap (1 : Fin 6) 3 (d w)) := by
  classical
  intro G D U R L f g b N C proper hU hRD hf hg hrel hQ hbinary hagree
  have hmem (u w : Fin G.n) :
      w ∈ C u ↔ w ∈ N ∧ Within G.graph (fun a => a ∈ N) u w := by
    simp only [C, Finset.mem_filter]
  have hcomp {u v : Fin G.n} (p : Within G.graph (fun a => a ∈ N) u v) :
      C u = C v := by
    apply Finset.ext
    intro w
    rw [hmem u w, hmem v w]
    constructor
    · rintro ⟨hw, q⟩
      exact ⟨hw, p.reverse.trans q⟩
    · rintro ⟨hw, q⟩
      exact ⟨hw, p.trans q⟩
  let P : Fin G.n → Prop := fun w =>
    ∃ u ∈ U, b u = 5 ∧ Within G.graph (fun a => a ∈ N) u w
  have hclosed {x y : Fin G.n} (hx : P x) (hy : y ∈ N) (hxy : G.graph.Adj x y) :
      P y := by
    obtain ⟨u, hu, hb, p⟩ := hx
    exact ⟨u, hu, hb, .step p hxy hy⟩
  let s : Equiv.Perm (Fin 6) := Equiv.swap 1 3
  let t : Equiv.Perm (Fin 6) := Equiv.swap 0 5
  have hs0 : s 0 = 0 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hs5 : s 5 = 5 :=
    Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have ht0 : t 0 = 5 := by simp [t]
  have ht5 : t 5 = 0 := by simp [t]
  have htfix (a : Fin 6) (h0 : a ≠ 0) (h5 : a ≠ 5) : t a = a :=
    Equiv.swap_apply_of_ne_of_ne h0 h5
  have hsavoid (a : Fin 6) (h0 : a ≠ 0) (h5 : a ≠ 5) :
      s a ≠ 0 ∧ s a ≠ 5 := by
    exact ⟨fun h => h0 (s.injective (h.trans hs0.symm)),
      fun h => h5 (s.injective (h.trans hs5.symm))⟩
  have hcomm (a : Fin 6) : t (s a) = s (t a) := by
    by_cases h0 : a = 0
    · rw [h0, hs0, ht0, hs5]
    · by_cases h5 : a = 5
      · rw [h5, hs5, ht5, hs0]
      · obtain ⟨hsn0, hsn5⟩ := hsavoid a h0 h5
        rw [htfix (s a) hsn0 hsn5, htfix a h0 h5]
  have hfavoid (w : Fin G.n) (hw : w ∈ D) (h0 : g w ≠ 0) (h5 : g w ≠ 5) :
      f w ≠ 0 ∧ f w ≠ 5 := by
    rcases hrel w hw with h | h
    · rw [h]
      exact ⟨h0, h5⟩
    · rw [h]
      exact hsavoid (g w) h0 h5
  let paint : (Fin G.n → Fin 6) → Fin G.n → Fin 6 :=
    fun c w => if P w then t (c w) else c w
  have hproper (c : Fin G.n → Fin 6) (hc : proper c)
      (hcQ : ∀ w ∈ R ∪ L, c w ≠ 0 ∧ c w ≠ 5) : proper (paint c) := by
    intro x hx y hy hxy
    have hcross {a z : Fin G.n} (ha : P a) (hz : ¬ P z)
        (hzD : z ∈ D) (haz : G.graph.Adj a z) : t (c z) = c z := by
      have hzQ : z ∈ R ∪ L := by
        by_contra hn
        have hzN : z ∈ N := Finset.mem_sdiff.mpr ⟨hzD, hn⟩
        exact hz (hclosed ha hzN haz)
      exact htfix (c z) (hcQ z hzQ).1 (hcQ z hzQ).2
    by_cases px : P x <;> by_cases py : P y
    · simp only [paint, if_pos px, if_pos py]
      exact fun h => hc x hx y hy hxy (t.injective h)
    · simp only [paint, if_pos px, if_neg py]
      exact fun h => hc x hx y hy hxy
        (t.injective (h.trans (hcross px py hy hxy).symm))
    · simp only [paint, if_neg px, if_pos py]
      exact fun h => hc x hx y hy hxy
        (t.injective ((hcross py px hx hxy.symm).trans h))
    · simpa only [paint, if_neg px, if_neg py] using hc x hx y hy hxy
  refine ⟨paint g, paint f, hproper g hg hQ, hproper f hf ?_, ?_, ?_, ?_⟩
  · intro w hw
    exact hfavoid w (hRD hw) (hQ w hw).1 (hQ w hw).2
  · intro u hu
    have huN : u ∈ N := hU hu
    have huD : u ∈ D := (Finset.mem_sdiff.mp huN).1
    obtain ⟨hgu, hb⟩ := hbinary u hu
    have hfu : f u = 0 := by
      rcases hrel u huD with h | h
      · exact h.trans hgu
      · change f u = s (g u) at h
        rw [h, hgu, hs0]
    rcases hb with hb0 | hb5
    · have hp : ¬ P u := by
        rintro ⟨v, hv, hv5, p⟩
        have heq : (5 : Fin 6) = 0 :=
          hv5.symm.trans ((hagree v hv u hu (hcomp p)).trans hb0)
        exact (show (5 : Fin 6) ≠ 0 by decide) heq
      constructor <;> simp only [paint, if_neg hp, hgu, hfu, hb0]
    · have hp : P u := ⟨u, hu, hb5, .refl huN⟩
      constructor <;> simp only [paint, if_pos hp, hgu, hfu, ht0, hb5]
  · intro w hw h0 h5
    obtain ⟨hf0, hf5⟩ := hfavoid w hw h0 h5
    by_cases hp : P w
    · constructor
      · simpa only [paint, if_pos hp] using htfix (g w) h0 h5
      · simpa only [paint, if_pos hp] using htfix (f w) hf0 hf5
    · constructor <;> simp only [paint, if_neg hp]
  · intro w hw
    change paint f w = paint g w ∨ paint f w = s (paint g w)
    rcases hrel w hw with h | h
    · left
      simp only [paint, h]
    · right
      change f w = s (g w) at h
      by_cases hp : P w
      · simpa only [paint, if_pos hp, h] using hcomm (g w)
      · simpa only [paint, if_neg hp] using h

end PaperFour.ReversibleResidualBinaryPaintCommutes

#print axioms PaperFour.ReversibleResidualBinaryPaintCommutes.reversible_residual_binary_paint_commutes
