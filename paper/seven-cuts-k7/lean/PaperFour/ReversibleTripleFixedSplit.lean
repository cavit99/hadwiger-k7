import PaperFour.SideReverse
import PaperFour.ReversibleAvoid
import PaperFour.AttachmentMarks

namespace PaperFour.ReversibleTripleFixedSplit
open C21 C21.Graph Finset
open scoped Classical
private theorem fixed_split_switch_proper
    (G : Graph) (D : Finset (Fin G.n)) (c : Fin G.n → Fin 6)
    (i j : Fin 6) (t : Fin G.n)
    (hc : ∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → c u ≠ c v) :
    let L := fun w => Within G.graph (fun z => z ∈ D ∧ (c z = i ∨ c z = j)) t w
    let d := fun w => if L w then Equiv.swap i j (c w) else c w
    ∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → d u ≠ d v := by
  classical
  intro L d u hu v hv e
  have hne := hc u hu v hv e
  by_cases huL : L u
  · by_cases hvL : L v
    · simp only [d, if_pos huL, if_pos hvL]
      exact fun h => hne ((Equiv.swap i j).injective h)
    · have hmiss : ¬ (c v = i ∨ c v = j) :=
        fun h => hvL (Within.step huL e ⟨hv, h⟩)
      have hfix : Equiv.swap i j (c v) = c v :=
        Equiv.swap_apply_of_ne_of_ne
          (fun h => hmiss (Or.inl h)) (fun h => hmiss (Or.inr h))
      simp only [d, if_pos huL, if_neg hvL]
      rw [← hfix]
      exact fun h => hne ((Equiv.swap i j).injective h)
  · by_cases hvL : L v
    · have hmiss : ¬ (c u = i ∨ c u = j) :=
        fun h => huL (Within.step hvL e.symm ⟨hu, h⟩)
      have hfix : Equiv.swap i j (c u) = c u :=
        Equiv.swap_apply_of_ne_of_ne
          (fun h => hmiss (Or.inl h)) (fun h => hmiss (Or.inr h))
      simp only [d, if_neg huL, if_pos hvL]
      rw [← hfix]
      exact fun h => hne ((Equiv.swap i j).injective h)
    · simpa only [d, if_neg huL, if_neg hvL] using hne

theorem reversible_triple_fixed_split : ∀ (G : Graph) (D U V : Finset (Fin G.n)) (y a : Fin G.n) (f : Fin G.n → Fin 6), let S := ({3,4,5} : Finset (Fin 6)); let proper := fun (c : Fin G.n → Fin 6) => ∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → c u ≠ c v; let link := fun (c : Fin G.n → Fin 6) (i j : Fin 6) (u v : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (c w = i ∨ c w = j)) u v; let mark := fun (i j : Fin 6) => ∀ u ∈ V, ∀ v ∈ V, Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = i ∨ f w = j)) u v; Disjoint U V → y ∉ U ∪ V → U ∪ V ∪ {y} ⊆ D → V.card = 3 → a ∈ V → proper f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → (∀ i ∈ S, ¬ ∀ u ∈ V, ∀ v ∈ V, link f 1 i u v) → (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → (∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ link f 1 i u v) → mark i j → ¬ mark i k) → (∀ c : Fin G.n → Fin 6, proper c → (∀ u ∈ U, c u = 0) → (∀ v ∈ V.erase a, c v = 1) → c y = 2 → c a ∉ S) → ∃ (t : Fin G.n) (σ : Equiv (Fin 6) (Fin 6)), t ∈ V ∧ t ≠ a ∧ σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ let c := fun w => σ (f w); let d := fun w => if link c 1 3 t w then Equiv.swap (1 : Fin 6) 3 (c w) else c w; proper d ∧ d t = 3 ∧ (∀ v ∈ V.erase t, d v = 1) ∧ (∀ i ∈ S, ∀ u ∈ V.erase t, ∀ v ∈ V.erase t, link c 1 i u v) ∧ (∀ i ∈ ({4,5} : Finset (Fin 6)), ∀ u ∈ V.erase t, ∀ v ∈ V.erase t, link d 1 i u v) := by
  classical
  intro G D U V y a f S proper link mark _ _ hD hcard ha hf hfU hfV hfy hsplit hmark hforce
  have hVD : ∀ x ∈ V, x ∈ D := fun x hx =>
    hD (Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hx))))
  have hspare : ∀ i ∈ S, i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 2 := by
    intro i hi
    change i ∈ ({3,4,5} : Finset (Fin 6)) at hi
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with hi | hi | hi <;> subst i <;> decide
  have hpartner : ∀ i ∈ S, ∃ b ∈ V.erase a, link f 1 i a b := by
    intro i hi
    obtain ⟨hi0, hi1, hi2⟩ := hspare i hi
    by_contra hnone
    let e := fun w => if link f 1 i a w then Equiv.swap (1 : Fin 6) i (f w) else f w
    have he : proper e := fixed_split_switch_proper G D f 1 i a hf
    have hea : e a = i := by
      have hla : link f 1 i a a := Within.refl ⟨hVD a ha, Or.inl (hfV a ha)⟩
      simp only [e, if_pos hla, hfV a ha, Equiv.swap_apply_left]
    have hoff : ∀ w, f w ≠ 1 → f w ≠ i → e w = f w := by
      intro w hw1 hwi
      have hn : ¬ link f 1 i a w := fun h => (Within.finish h).2.elim hw1 hwi
      exact if_neg hn
    have heU : ∀ u ∈ U, e u = 0 := by
      intro u hu
      exact (hoff u (by rw [hfU u hu]; decide)
        (fun h => hi0 (h.symm.trans (hfU u hu)))).trans (hfU u hu)
    have heV : ∀ v ∈ V.erase a, e v = 1 := by
      intro v hv
      have hn : ¬ link f 1 i a v := fun h => hnone ⟨v, hv, h⟩
      exact (show e v = f v from if_neg hn).trans (hfV v (Finset.mem_erase.mp hv).2)
    have hey : e y = 2 :=
      (hoff y (by rw [hfy]; decide) (fun h => hi2 (h.symm.trans hfy))).trans hfy
    exact hforce e he heU heV hey (hea.symm ▸ hi)
  have hsym : ∀ i ∈ S, ∀ j ∈ S, mark i j → mark j i := by
    intro i hi j hj h u hu v hv
    refine Within.mono ?_ (h u hu v hv)
    intro w hw
    exact ⟨hw.1, by tauto⟩
  have hdegree : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      mark i j → ¬ mark i k := by
    intro i hi j hj k hk hij hik hjk
    obtain ⟨b, hb, hab⟩ := hpartner i hi
    obtain ⟨hba, hbV⟩ := Finset.mem_erase.mp hb
    exact hmark i hi j hj k hk hij hik hjk ⟨a, ha, b, hbV, hba.symm, hab⟩
  have hS : S.card = 3 := by
    change ({3,4,5} : Finset (Fin 6)).card = 3
    decide
  obtain ⟨s, hs, hunmarked⟩ := AttachmentMarks.unmarked_spare S mark hS hsym hdegree
  obtain ⟨b, hb, hab⟩ := hpartner s hs
  have htcard : ((V.erase a).erase b).card = 1 := by
    rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha, hcard]
  obtain ⟨t, ht⟩ := Finset.card_eq_one.mp htcard
  have htmem : t ∈ (V.erase a).erase b := by rw [ht]; simp
  have htV : t ∈ V := (Finset.mem_erase.mp (Finset.mem_erase.mp htmem).2).2
  have hta : t ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp htmem).2).1
  have hcover : ∀ x ∈ V, x = a ∨ x = b ∨ x = t := by
    intro x hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    by_cases hxb : x = b
    · exact Or.inr (Or.inl hxb)
    have hm : x ∈ (V.erase a).erase b :=
      Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
    rw [ht] at hm
    exact Or.inr (Or.inr (Finset.mem_singleton.mp hm))
  have hall (P : Fin G.n → Prop) (p : Within G.graph P a b) (q : Within G.graph P a t) :
      ∀ u ∈ V, ∀ v ∈ V, Within G.graph P u v := by
    have hroot : ∀ x ∈ V, Within G.graph P a x := by
      intro x hx
      rcases hcover x hx with h | h | h
      · simpa only [h] using Within.refl (Within.start p)
      · simpa only [h] using p
      · simpa only [h] using q
    exact fun u hu v hv => Within.trans (Within.reverse (hroot u hu)) (hroot v hv)
  have hnoat : ¬ link f 1 s a t := fun h => hsplit s hs (hall _ hab h)
  have hcommon : ∀ j ∈ S, link f 1 j a b := by
    intro j hj
    by_cases hsj : s = j
    · simpa only [hsj] using hab
    obtain ⟨x, hx, hax⟩ := hpartner j hj
    rcases hcover x (Finset.mem_erase.mp hx).2 with hxa | hxb | hxt
    · exact False.elim ((Finset.mem_erase.mp hx).1 hxa)
    · simpa only [hxb] using hax
    · have hat : link f 1 j a t := by simpa only [hxt] using hax
      exfalso
      apply hunmarked j hj hsj
      refine hall (fun w => w ∈ D ∧ (f w = 1 ∨ f w = s ∨ f w = j)) ?_ ?_
      · refine Within.mono ?_ hab
        intro w hw
        exact ⟨hw.1, by tauto⟩
      · refine Within.mono ?_ hat
        intro w hw
        exact ⟨hw.1, by tauto⟩
  have havoid : ∀ j ∈ S, s ≠ j →
      ¬ Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = j ∨ f w = s)) a t := by
    intro j hj hsj hat
    apply hunmarked j hj hsj
    refine hall (fun w => w ∈ D ∧ (f w = 1 ∨ f w = s ∨ f w = j)) ?_ ?_
    · refine Within.mono ?_ (hcommon j hj)
      intro w hw
      exact ⟨hw.1, by tauto⟩
    · refine Within.mono ?_ hat
      intro w hw
      exact ⟨hw.1, by tauto⟩
  have hrem (P : Fin G.n → Prop) (p : Within G.graph P a b) :
      ∀ u ∈ V.erase t, ∀ v ∈ V.erase t, Within G.graph P u v := by
    have hroot : ∀ x ∈ V.erase t, Within G.graph P a x := by
      intro x hx
      obtain ⟨hxt, hxV⟩ := Finset.mem_erase.mp hx
      rcases hcover x hxV with h | h | h
      · simpa only [h] using Within.refl (Within.start p)
      · simpa only [h] using p
      · exact False.elim (hxt h)
    exact fun u hu v hv => Within.trans (Within.reverse (hroot u hu)) (hroot v hv)
  let σ := Equiv.swap s (3 : Fin 6)
  obtain ⟨hs0, hs1, hs2⟩ := hspare s hs
  have hσ0 : σ 0 = 0 := Equiv.swap_apply_of_ne_of_ne hs0.symm (by decide)
  have hσ1 : σ 1 = 1 := Equiv.swap_apply_of_ne_of_ne hs1.symm (by decide)
  have hσ2 : σ 2 = 2 := Equiv.swap_apply_of_ne_of_ne hs2.symm (by decide)
  have hσs : σ s = 3 := by simp [σ]
  have hpre : ∀ i ∈ S, ∃ j ∈ S, σ j = i := by
    intro i hi
    by_cases hi3 : i = 3
    · exact ⟨s, hs, hσs.trans hi3.symm⟩
    by_cases his : i = s
    · have h3 : (3 : Fin 6) ∈ S := by
        change (3 : Fin 6) ∈ ({3,4,5} : Finset (Fin 6))
        simp
      exact ⟨3, h3, by simpa only [σ, Equiv.swap_apply_right] using his.symm⟩
    · exact ⟨i, hi, Equiv.swap_apply_of_ne_of_ne his hi3⟩
  let c := fun w => σ (f w)
  let d := fun w => if link c 1 3 t w then Equiv.swap (1 : Fin 6) 3 (c w) else c w
  have hlink : ∀ j x w, link f 1 j x w ↔ link c 1 (σ j) x w := by
    intro j x w
    constructor
    · intro h
      refine Within.mono ?_ h
      intro z hz
      change z ∈ D ∧ (σ (f z) = 1 ∨ σ (f z) = σ j)
      exact ⟨hz.1, hz.2.imp (fun he => (congrArg σ he).trans hσ1)
        (fun he => congrArg σ he)⟩
    · intro h
      refine Within.mono ?_ h
      intro z hz
      change z ∈ D ∧ (σ (f z) = 1 ∨ σ (f z) = σ j) at hz
      exact ⟨hz.1, hz.2.imp (fun he => σ.injective (he.trans hσ1.symm))
        (fun he => σ.injective he)⟩
  have hlink3 : ∀ w, link c 1 3 t w ↔ link f 1 s t w := by
    intro w
    simpa only [hσs] using (hlink s t w).symm
  have hcV : ∀ x ∈ V, c x = 1 := by
    intro x hx
    change σ (f x) = 1
    rw [hfV x hx, hσ1]
  have hc : proper c := fun u hu v hv e h => hf u hu v hv e (σ.injective h)
  have hd : proper d := fixed_split_switch_proper G D c 1 3 t hc
  have hdt : d t = 3 := by
    have h : link c 1 3 t t := Within.refl ⟨hVD t htV, Or.inl (hcV t htV)⟩
    simp only [d, if_pos h, hcV t htV, Equiv.swap_apply_left]
  have hdV : ∀ x ∈ V.erase t, d x = 1 := by
    intro x hx
    obtain ⟨hxt, hxV⟩ := Finset.mem_erase.mp hx
    have hn : ¬ link c 1 3 t x := by
      intro h
      have q := Within.reverse ((hlink3 x).mp h)
      rcases hcover x hxV with hxa | hxb | he
      · exact hnoat (by simpa only [hxa] using q)
      · exact hnoat (Within.trans hab (by simpa only [hxb] using q))
      · exact hxt he
    exact (show d x = c x from if_neg hn).trans (hcV x hxV)
  refine ⟨t, σ, htV, hta, hσ0, hσ1, hσ2, hd, hdt, hdV, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hji⟩ := hpre i hi
    have p : link c 1 i a b := by
      simpa only [hji] using (hlink j a b).mp (hcommon j hj)
    exact hrem _ p
  · intro i hi
    have hiS : i ∈ S := by
      change i ∈ ({3,4,5} : Finset (Fin 6))
      exact Finset.mem_insert.mpr (Or.inr hi)
    obtain ⟨j, hj, hji⟩ := hpre i hiS
    have hsj : s ≠ j := by
      intro he
      have hi3 : i = 3 := hji.symm.trans ((congrArg σ he).symm.trans hσs)
      have hn : (3 : Fin 6) ∉ ({4,5} : Finset (Fin 6)) := by decide
      exact hn (hi3 ▸ hi)
    have hlabel : ∀ x, link f 1 j a x → x ∈ D ∧ (d x = 1 ∨ d x = i) := by
      intro x hx
      have hn := ReversibleAvoid.avoid_other_path G D f 1 j s a t (havoid j hj hsj) x hx
      have he : d x = c x := if_neg (fun h => hn ((hlink3 x).mp h))
      have hl := Within.finish ((hlink j a x).mp hx)
      simpa only [he, hji] using hl
    have hp : ∀ x, link f 1 j a x → link d 1 i a x := by
      intro x h
      change Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = j)) a x at h
      change Within G.graph (fun w => w ∈ D ∧ (d w = 1 ∨ d w = i)) a x
      induction h with
      | refl hz => exact Within.refl (hlabel _ (Within.refl hz))
      | step q e hz ih => exact Within.step ih e (hlabel _ (Within.step q e hz))
    exact hrem _ (hp b (hcommon j hj))

end PaperFour.ReversibleTripleFixedSplit

#print axioms PaperFour.ReversibleTripleFixedSplit.reversible_triple_fixed_split
