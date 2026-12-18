import PaperFour.AttachmentRuleCriticalSix
import PaperFour.MonochromaticTripleNoSpanningSpare
import PaperFour.UniqueNeighbourFixedSpareNormalization
import PaperFour.SwitchOne

namespace PaperFour.UniqueNeighbourUnmarkedFrameFromForbiddenIsolateSplits
open C21 C21.Graph Finset
open scoped Classical
theorem unique_neighbour_unmarked_frame_from_forbidden_isolate_splits : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q x y : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let V : Finset (Fin G.n) := {p,q,x}; let W : Finset (Fin G.n) := {p,q,x,y}; let J : Finset (Fin 6) := {3,4,5}; let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let link := fun (g : Fin G.n → Fin 6) (i j : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (g w = i ∨ g w = j)) a b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → [p,q,x,y].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → (¬ ∃ r ∈ ({p,q} : Finset (Fin G.n)), ∃ d : Fin G.n → Fin 6, proper d ∧ (∀ u ∈ U, d u = 0) ∧ d y = 2 ∧ (∀ v ∈ V.erase r, d v = 1) ∧ d r ∈ J) → ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧ (∀ v ∈ V, g v = 1) ∧ g y = 2 ∧ (∀ i ∈ J, link g 1 i p q ∧ ¬ link g 1 i x p) ∧ (∀ j ∈ ({4,5} : Finset (Fin 6)), ¬ Within G.graph (fun w => w ∈ D ∧ (g w = 1 ∨ g w = 3 ∨ g w = j)) x p) := by
  intro G T A B U p q x y f D V W J proper link
  intro hcrit hsep hpart hA hnd hT hUW hUcard hind hf hfU hfV hfy hforbid
  have hn : p ≠ q ∧ p ≠ x ∧ p ≠ y ∧ q ≠ x ∧ q ≠ y ∧ x ≠ y := by
    simpa [List.nodup_cons, not_or, and_assoc] using hnd
  rcases hn with ⟨hpq, hpx, hpy, hqx, hqy, hxy⟩
  have hWs : W = V ∪ {y} := by
    ext w
    simp only [W, V, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
    tauto
  have hT' : T = U ∪ V ∪ {y} := by
    rw [hT, hWs, Finset.union_assoc]
  have hVW : V ⊆ W := by
    intro v hv
    rw [hWs]
    exact Finset.mem_union.mpr (Or.inl hv)
  have hWT : W ⊆ T := by
    intro v hv
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr hv)
  have hVD : V ⊆ D := by
    intro v hv
    exact Finset.mem_union.mpr (Or.inr (hWT (hVW hv)))
  have hUD : U ⊆ D := by
    intro v hv
    apply Finset.mem_union.mpr
    right
    rw [hT]
    exact Finset.mem_union.mpr (Or.inl hv)
  have hyW : y ∈ W := by simp [W]
  have hyD : y ∈ D := Finset.mem_union.mpr (Or.inr (hWT hyW))
  have hUV : Disjoint U V := hUW.mono_right hVW
  have hyUV : y ∉ U ∪ V := by
    intro hy
    rcases Finset.mem_union.mp hy with hy | hy
    · exact (Finset.disjoint_left.mp hUW) hy hyW
    · simp [V, Ne.symm hpy, Ne.symm hqy, Ne.symm hxy] at hy
  have hVcard : V.card = 3 := by
    simp [V, Finset.card_insert_of_notMem, hpq, hpx, hqx]
  have hpV : p ∈ V := by simp [V]
  have hqV : q ∈ V := by simp [V]
  have hnospan (i : Fin 6) (hi : i ∈ J) :
      ¬ ∀ a ∈ V, ∀ b ∈ V, link f 1 i a b :=
    PaperFour.MonochromaticTripleNoSpanningSpare.monochromatic_triple_no_spanning_spare
      G T A B U V y i f hcrit hsep hpart hA hT' hUV hyUV hUcard hVcard hind
      hi hf hfU hfV hfy
  have hspare (i : Fin 6) (hi : i ∈ J) : i = 3 ∨ i = 4 ∨ i = 5 := by
    simpa only [J, Finset.mem_insert, Finset.mem_singleton] using hi
  have hsplit (i : Fin 6) (hi : i ∈ J) (r : Fin G.n)
      (hr : r ∈ ({p,q} : Finset (Fin G.n))) (hrV : r ∈ V)
      (hiso : ∀ v ∈ V.erase r, ¬ link f 1 i r v) : False := by
    have hsp : (0 : Fin 6) ≠ i ∧ (1 : Fin 6) ≠ i ∧ (2 : Fin 6) ≠ i := by
      rcases hspare i hi with e | e | e <;> rw [e] <;> decide
    have hrD := hVD hrV
    have hfr := hfV r hrV
    have hrr : link f 1 i r r := Within.refl ⟨hrD, Or.inl hfr⟩
    obtain ⟨g, hg, hgr, hfix⟩ :
        ∃ g : Fin G.n → Fin 6, proper g ∧ g r = i ∧
          ∀ z ∈ D, ¬ link f 1 i r z → g z = f z := by
      by_cases hex : ∃ z ∈ D, f z = i
      · obtain ⟨z, hz, hzi⟩ := hex
        have hne : f r ≠ f z := by simpa only [hfr, hzi] using hsp.2.1
        obtain ⟨g, hg, hswap, hkeep⟩ :=
          PaperFour.SwitchOne.switch_one G D f r z hrD hz hne hf
        rw [hfr, hzi] at hswap hkeep
        refine ⟨g, hg, (hswap r hrD hrr).trans ?_, hkeep⟩
        rw [hfr, Equiv.swap_apply_left]
      · have havoid (z : Fin G.n) (hz : z ∈ D) : f z ≠ i :=
          fun e => hex ⟨z, hz, e⟩
        refine ⟨fun z => if z = r then i else f z, ?_, by simp, ?_⟩
        · intro a ha b hb hab
          by_cases har : a = r
          · subst a
            have hbr : b ≠ r := by
              intro e
              exact hf r hrD b hb hab (congrArg f e.symm)
            simpa [hbr] using (havoid b hb).symm
          · by_cases hbr : b = r
            · simpa [har, hbr] using havoid a ha
            · simpa [har, hbr] using hf a ha b hb hab
        · intro z hz hzlink
          have hzr : z ≠ r := by
            intro e
            subst z
            exact hzlink hrr
          simp [hzr]
    have hno (z : Fin G.n) (hz1 : f z ≠ 1) (hzi : f z ≠ i) :
        ¬ link f 1 i r z := by
      intro hz
      change Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = i)) r z at hz
      have hfin := Within.finish hz
      exact hfin.2.elim hz1 hzi
    apply hforbid
    refine ⟨r, hr, g, hg, ?_, ?_, ?_, by simpa only [hgr] using hi⟩
    · intro u hu
      have hfu := hfU u hu
      exact (hfix u (hUD hu) (hno u (by rw [hfu]; decide)
        (by simpa only [hfu] using hsp.1))).trans hfu
    · exact (hfix y hyD (hno y (by rw [hfy]; decide)
        (by simpa only [hfy] using hsp.2.2))).trans hfy
    · intro v hv
      have hvV := (Finset.mem_erase.mp hv).2
      exact (hfix v (hVD hvV) (hiso v hv)).trans (hfV v hvV)
  have hstar (P : Fin G.n → Prop) (hp : P p)
      (hpq' : Within G.graph P p q) (hxp : Within G.graph P x p) :
      ∀ a ∈ V, ∀ b ∈ V, Within G.graph P a b := by
    have hall (a : Fin G.n) (ha : a ∈ V) : Within G.graph P p a := by
      simp only [V, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with e | e | e
      · rw [e]
        exact Within.refl hp
      · rw [e]
        exact hpq'
      · rw [e]
        exact Within.reverse hxp
    intro a ha b hb
    exact Within.trans (Within.reverse (hall a ha)) (hall b hb)
  have hlinks (i : Fin 6) (hi : i ∈ J) :
      link f 1 i p q ∧ ¬ link f 1 i x p := by
    have hpqi : link f 1 i p q := by
      by_contra hnq
      by_cases hpxi : link f 1 i p x
      · apply hsplit i hi q (by simp) hqV
        intro v hv hqv
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with e | e | e
        · rw [e] at hqv
          exact hnq (Within.reverse hqv)
        · exact hne e
        · rw [e] at hqv
          exact hnq (Within.trans hpxi (Within.reverse hqv))
      · apply hsplit i hi p (by simp) hpV
        intro v hv hpv
        obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hv
        simp only [V, Finset.mem_insert, Finset.mem_singleton] at hm
        rcases hm with e | e | e
        · exact hne e
        · rw [e] at hpv
          exact hnq hpv
        · rw [e] at hpv
          exact hpxi hpv
    refine ⟨hpqi, ?_⟩
    intro hxp
    exact hnospan i hi (hstar (fun w => w ∈ D ∧ (f w = 1 ∨ f w = i))
      ⟨hVD hpV, Or.inl (hfV p hpV)⟩ hpqi hxp)
  have hattach :=
    PaperFour.AttachmentRuleCriticalSix.attachment_rule_critical_six
      G T A B U V y f hcrit hsep hpart hA hT' hUcard hVcard hUV hyUV hind
      hf hfU hfV hfy
  obtain ⟨i, hi, hunmark⟩ := hattach.2 p hpV q hqV hpq (fun k hk => (hlinks k hk).1)
  let σ : Equiv.Perm (Fin 6) := Equiv.swap i 3
  let g : Fin G.n → Fin 6 := fun w => σ (f w)
  have hσfixed (k : Fin 6) (hk : k = 0 ∨ k = 1 ∨ k = 2) : σ k = k := by
    change Equiv.swap i 3 k = k
    rcases hspare i hi with e | e | e <;>
      rcases hk with d | d | d <;> rw [e, d] <;> decide
  have hσ0 : σ 0 = 0 := hσfixed 0 (Or.inl rfl)
  have hσ1 : σ 1 = 1 := hσfixed 1 (Or.inr (Or.inl rfl))
  have hσ2 : σ 2 = 2 := hσfixed 2 (Or.inr (Or.inr rfl))
  have hσi : σ i = 3 := Equiv.swap_apply_left _ _
  have hpre (k : Fin 6) (hk : k ∈ J) : ∃ l ∈ J, σ l = k := by
    refine ⟨σ k, ?_, ?_⟩
    · change Equiv.swap i 3 k ∈ ({3,4,5} : Finset (Fin 6))
      rcases hspare i hi with e | e | e <;>
        rcases hspare k hk with d | d | d <;> rw [e, d] <;> decide
    · change Equiv.swap i 3 (Equiv.swap i 3 k) = k
      rcases hspare i hi with e | e | e <;>
        rcases hspare k hk with d | d | d <;> rw [e, d] <;> decide
  have hlink (k l : Fin 6) (he : σ k = l) (a b : Fin G.n) :
      link g 1 l a b ↔ link f 1 k a b := by
    constructor
    · intro h
      refine Within.mono ?_ h
      intro w hw
      rcases hw with ⟨hwD, hw | hw⟩
      · exact ⟨hwD, Or.inl (σ.injective (hw.trans hσ1.symm))⟩
      · exact ⟨hwD, Or.inr (σ.injective (hw.trans he.symm))⟩
    · intro h
      refine Within.mono ?_ h
      intro w hw
      rcases hw with ⟨hwD, hw | hw⟩
      · exact ⟨hwD, Or.inl ((congrArg σ hw).trans hσ1)⟩
      · exact ⟨hwD, Or.inr ((congrArg σ hw).trans he)⟩
  refine ⟨g, ?_, ?_, ?_, (congrArg σ hfy).trans hσ2, ?_, ?_⟩
  · intro a ha b hb hab e
    exact hf a ha b hb hab (σ.injective e)
  · intro u hu
    exact (congrArg σ (hfU u hu)).trans hσ0
  · intro v hv
    exact (congrArg σ (hfV v hv)).trans hσ1
  · intro l hl
    obtain ⟨k, hk, he⟩ := hpre l hl
    exact ⟨(hlink k l he p q).2 (hlinks k hk).1,
      fun h => (hlinks k hk).2 ((hlink k l he x p).1 h)⟩
  · intro j hj hxp
    have hj' : j = 4 ∨ j = 5 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
    have hjJ : j ∈ J := by
      simp only [J, Finset.mem_insert, Finset.mem_singleton]
      exact Or.inr hj'
    have hj3 : j ≠ 3 := by
      rcases hj' with e | e <;> rw [e] <;> decide
    obtain ⟨k, hk, he⟩ := hpre j hjJ
    have hik : i ≠ k := by
      intro e
      apply hj3
      rw [← he, ← e, hσi]
    have hxp' :
        Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = i ∨ f w = k)) x p := by
      refine Within.mono ?_ hxp
      intro w hw
      rcases hw with ⟨hwD, hw | hw | hw⟩
      · exact ⟨hwD, Or.inl (σ.injective (hw.trans hσ1.symm))⟩
      · exact ⟨hwD, Or.inr (Or.inl (σ.injective (hw.trans hσi.symm)))⟩
      · exact ⟨hwD, Or.inr (Or.inr (σ.injective (hw.trans he.symm)))⟩
    apply hunmark k hk hik
    refine hstar (fun w => w ∈ D ∧ (f w = 1 ∨ f w = i ∨ f w = k))
      ⟨hVD hpV, Or.inl (hfV p hpV)⟩ ?_ hxp'
    refine Within.mono ?_ (hlinks i hi).1
    intro w hw
    exact ⟨hw.1, hw.2.elim Or.inl (fun e => Or.inr (Or.inl e))⟩

end PaperFour.UniqueNeighbourUnmarkedFrameFromForbiddenIsolateSplits

#print axioms PaperFour.UniqueNeighbourUnmarkedFrameFromForbiddenIsolateSplits.unique_neighbour_unmarked_frame_from_forbidden_isolate_splits
