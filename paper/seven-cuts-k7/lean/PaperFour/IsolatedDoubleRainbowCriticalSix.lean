import PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix
import PaperFour.PairRuleMarkedMatchingPathFrame
import PaperFour.SwitchOne

namespace PaperFour.IsolatedDoubleRainbowCriticalSix
open C21 C21.Graph Finset
open scoped Classical
theorem isolated_double_rainbow_critical_six : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W : Finset (Fin G.n) := {p,q,z,t}; let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → B.Nonempty → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ I ⊆ W, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n))) → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 2 → ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧ Disjoint (U.image g) (W.image g) ∧ Set.InjOn g (↑W : Set (Fin G.n)) := by
  classical
  intro G T A B U p q z t f
  dsimp only
  intro hcrit hconn hsep hT hA hB hnd hTW hUW hcard hbound htri hf hU hp hq hz ht
  let D := A ∪ T
  let W : Finset (Fin G.n) := {p, q, z, t}
  let proper (g : Fin G.n → Fin 6) :=
    ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b
  change T = U ∪ W at hTW
  change proper f at hf
  change ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, g u = 0) ∧
    Disjoint (U.image g) (W.image g) ∧ Set.InjOn g (↑W : Set (Fin G.n))
  have hWD : W ⊆ D := by
    intro x hx
    apply Finset.mem_union.mpr
    right
    rw [hTW]
    exact Finset.mem_union.mpr (Or.inr hx)
  have hUD : U ⊆ D := by
    intro x hx
    apply Finset.mem_union.mpr
    right
    rw [hTW]
    exact Finset.mem_union.mpr (Or.inl hx)
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hzW : z ∈ W := by simp [W]
  have htW : t ∈ W := by simp [W]
  have hpNot : p ∉ [q, z, t] := (List.nodup_cons.mp hnd).1
  have hqzt : [q, z, t].Nodup := (List.nodup_cons.mp hnd).2
  have hqNot : q ∉ [z, t] := (List.nodup_cons.mp hqzt).1
  have hztNodup : [z, t].Nodup := (List.nodup_cons.mp hqzt).2
  have hzt : z ≠ t := by
    intro he
    exact (List.nodup_cons.mp hztNodup).1 (by simp [he])
  have hpq : p ≠ q := by
    intro he
    exact hpNot (by simp [he])
  have hcontact (x : Fin G.n) (hx : x ∈ W) (hpx : p ≠ x) (hqx : q ≠ x) :
      G.graph.Adj p x ∨ G.graph.Adj q x := by
    by_contra hn
    have hpqx : ¬ G.graph.Adj p q :=
      fun ha => hf p (hWD hpW) q (hWD hqW) ha (hp.trans hq.symm)
    have hqpx : ¬ G.graph.Adj q p := fun ha => hpqx ha.symm
    have hpx' : ¬ G.graph.Adj p x := fun ha => hn (Or.inl ha)
    have hxp' : ¬ G.graph.Adj x p := fun ha => hpx' ha.symm
    have hqx' : ¬ G.graph.Adj q x := fun ha => hn (Or.inr ha)
    have hxq' : ¬ G.graph.Adj x q := fun ha => hqx' ha.symm
    let I : Finset (Fin G.n) := {p, q, x}
    have hIW : I ⊆ W := by
      intro y hy
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hy
      rcases hy with he | he | he
      · simpa only [he] using hpW
      · simpa only [he] using hqW
      · simpa only [he] using hx
    have hIc : I.card = 3 := by
      have hpout : p ∉ ({q, x} : Finset (Fin G.n)) := by simp [hpq, hpx]
      have hqout : q ∉ ({x} : Finset (Fin G.n)) := by simp [hqx]
      change (insert p (insert q ({x} : Finset (Fin G.n)))).card = 3
      rw [Finset.card_insert_of_notMem hpout, Finset.card_insert_of_notMem hqout] <;> simp
    apply htri I hIW hIc
    intro a ha b hb hab
    change a ∈ I at ha
    change b ∈ I at hb
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with ea | ea | ea <;> rcases hb with eb | eb | eb <;>
      subst a <;> subst b <;> first | exact (hab rfl).elim | assumption
  have hcz := hcontact z hzW
    (fun he => hpNot (by simp [he])) (fun he => hqNot (by simp [he]))
  have hct := hcontact t htW
    (fun he => hpNot (by simp [he])) (fun he => hqNot (by simp [he]))
  obtain ⟨i, hi, hn⟩ :=
    IsolatedTwoPairDesignatedSpareCriticalSix.isolated_two_pair_designated_spare_critical_six
      G T A B U p q z t f hcrit hconn hsep hT hA hB hnd hTW hUW hcard hbound
      htri hf hU hp hq hz ht
  change ¬ Within G.graph (fun x => x ∈ D ∧ (f x = 2 ∨ f x = i)) z t at hn
  have hnt : ¬ Within G.graph (fun x => x ∈ D ∧ (f x = 2 ∨ f x = i)) t z :=
    fun h => hn h.reverse
  have his : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with he | he | he <;> rw [he] <;> decide
  obtain ⟨hi0, hi1, hi2⟩ := his
  have hs :
      ∃ g : Fin G.n → Fin 6, proper g ∧ g z = 2 ∧ g t = i ∧
        ∀ x ∈ D, g x = f x ∨ g x = (Equiv.swap (2 : Fin 6) i) (f x) := by
    by_cases hseen : ∃ v ∈ D, f v = i
    · obtain ⟨v, hvD, hv⟩ := hseen
      have htv : f t ≠ f v := by rw [ht, hv]; exact Ne.symm hi2
      obtain ⟨g, hg, hon, hoff⟩ :=
        SwitchOne.switch_one G D f t v (hWD htW) hvD htv hf
      rw [ht, hv] at hon hoff
      refine ⟨g, hg, (hoff z (hWD hzW) hnt).trans hz, ?_, ?_⟩
      · simpa only [ht, Equiv.swap_apply_left] using
          hon t (hWD htW) (Within.refl ⟨hWD htW, Or.inl ht⟩)
      · intro x hx
        by_cases h : Within G.graph (fun w => w ∈ D ∧ (f w = 2 ∨ f w = i)) t x
        · exact Or.inr (hon x hx h)
        · exact Or.inl (hoff x hx h)
    · have hmissing : ∀ x ∈ D, f x ≠ i := fun x hx he => hseen ⟨x, hx, he⟩
      let g : Fin G.n → Fin 6 := fun x => if x = t then i else f x
      refine ⟨g, ?_, by simp [g, hzt, hz], by simp [g], ?_⟩
      · intro a ha b hb hab
        by_cases hat : a = t
        · have hbt : b ≠ t := by
            intro hbt
            exact hf a ha b hb hab (hat.trans hbt.symm ▸ rfl)
          simpa [g, hat, hbt] using (Ne.symm (hmissing b hb))
        · by_cases hbt : b = t
          · simpa [g, hat, hbt] using hmissing a ha
          · simpa [g, hat, hbt] using hf a ha b hb hab
      · intro x hx
        by_cases he : x = t
        · right
          simp [g, he, ht]
        · left
          simp [g, he]
  obtain ⟨g, hg, hgz, hgt, hgval⟩ := hs
  have hfix (x : Fin G.n) (hx : x ∈ D) (hx2 : f x ≠ 2) (hxi : f x ≠ i) :
      g x = f x := by
    rcases hgval x hx with he | he
    · exact he
    · refine he.trans ?_
      first
      | exact Equiv.swap_apply_of_ne_of_ne hx2 hxi
      | simp [Equiv.swap_apply_def, hx2, hxi, Ne.symm hx2, Ne.symm hxi]
  let e : Fin 6 ≃ Fin 6 := Equiv.swap i 3
  let F : Fin G.n → Fin 6 := fun x => e (g x)
  have hefix (j : Fin 6) (hji : j ≠ i) (hj3 : j ≠ 3) : e j = j := by
    change Equiv.swap i (3 : Fin 6) j = j
    first
    | exact Equiv.swap_apply_of_ne_of_ne hji hj3
    | simp [Equiv.swap_apply_def, hji, hj3, Ne.symm hji, Ne.symm hj3]
  have he2 : e 2 = 2 := hefix 2 (Ne.symm hi2) (by decide)
  have hei : e i = 3 := by simp [e]
  have hkeep (x : Fin G.n) (hx : x ∈ D) (j : Fin 6)
      (hj : f x = j) (hj2 : j ≠ 2) (hji : j ≠ i) (hj3 : j ≠ 3) : F x = j := by
    change e (g x) = j
    rw [hfix x hx (fun he => hj2 (hj.symm.trans he)) (fun he => hji (hj.symm.trans he)), hj]
    exact hefix j hji hj3
  have hFproper : proper F := by
    intro a ha b hb hab he
    exact hg a ha b hb hab (e.injective he)
  have hFU : ∀ u ∈ U, F u = 0 :=
    fun u hu => hkeep u (hUD hu) 0 (hU u hu) (by decide) (Ne.symm hi0) (by decide)
  have hFp : F p = 1 :=
    hkeep p (hWD hpW) 1 hp (by decide) (Ne.symm hi1) (by decide)
  have hFq : F q = 1 :=
    hkeep q (hWD hqW) 1 hq (by decide) (Ne.symm hi1) (by decide)
  have hFz : F z = 2 := by simpa only [F, hgz] using he2
  have hFt : F t = 3 := by simpa only [F, hgt] using hei
  have hpre (x : Fin G.n) (hx : x ∈ D) (hc : F x = 2 ∨ F x = 3) :
      f x = 2 ∨ f x = i := by
    have hgc : g x = 2 ∨ g x = i := by
      rcases hc with hc | hc
      · left
        apply e.injective
        change F x = e 2
        exact hc.trans he2.symm
      · right
        apply e.injective
        change F x = e i
        exact hc.trans hei.symm
    by_contra h
    have hx2 : f x ≠ 2 := fun he => h (Or.inl he)
    have hxi : f x ≠ i := fun he => h (Or.inr he)
    rw [hfix x hx hx2 hxi] at hgc
    exact hgc.elim hx2 hxi
  by_contra hNo
  obtain ⟨_, _, _, hlink⟩ :=
    PairRuleMarkedMatchingPathFrame.pair_rule_marked_matching_path_frame
      G T A B U p q z t F hcrit hconn hsep hT hA hB hnd hTW hUW hcard hbound
      hFproper hFU hFp hFq hFz hFt hcz hct hNo
  exact hn (Within.mono (fun x hx => ⟨hx.1, hpre x hx.1 hx.2⟩) hlink)

end PaperFour.IsolatedDoubleRainbowCriticalSix

#print axioms PaperFour.IsolatedDoubleRainbowCriticalSix.isolated_double_rainbow_critical_six
