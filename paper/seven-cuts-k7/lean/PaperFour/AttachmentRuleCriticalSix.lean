import PaperFour.AttachmentFirstContactFreshQuotient
import PaperFour.AttachmentVaryingLinkSeparation
import PaperFour.AttachmentRepresentativeIntervalFinish
import PaperFour.MonochromaticTripleNoSpanningSpare
import PaperFour.AttachmentMarks

namespace PaperFour.AttachmentRuleCriticalSix
open C21 C21.Graph Finset
open scoped Classical
theorem attachment_rule_critical_six : ∀ (G : Graph) (T A B U V : Finset (Fin G.n)) (y : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let S := ({3,4,5} : Finset (Fin 6)); let link := fun (i : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = i)) a b; let mark := fun (i j : Fin 6) => ∀ a ∈ V, ∀ b ∈ V, Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = i ∨ f w = j)) a b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → T = U ∪ V ∪ {y} → U.card = 3 → V.card = 3 → Disjoint U V → y ∉ U ∪ V → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → (∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k → (∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ link i a b) → mark i j → ¬ mark i k) ∧ (∀ p ∈ V, ∀ q ∈ V, p ≠ q → (∀ i ∈ S, link i p q) → ∃ i ∈ S, ∀ j ∈ S, i ≠ j → ¬ mark i j) := by
  classical
  intro G T A B U V y f D S link mark
  intro hcrit hsep hpart hA hT hU hV hUV hy hind hf hfU hfV hfy
  have hVT : V ⊆ T := by
    intro v hv
    rw [hT]
    exact Finset.mem_union.mpr (Or.inl (Finset.mem_union.mpr (Or.inr hv)))
  have normalized (d : Fin G.n → Fin 6)
      (hd : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b)
      (hdU : ∀ u ∈ U, d u = 0) (hdV : ∀ v ∈ V, d v = 1) (hdy : d y = 2)
      (joined : ∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧
        Within G.graph (fun w => w ∈ D ∧ (d w = 1 ∨ d w = 3)) a b)
      (m4 : ∀ a ∈ V, ∀ b ∈ V,
        Within G.graph (fun w => w ∈ D ∧ (d w = 1 ∨ d w = 3 ∨ d w = 4)) a b)
      (m5 : ∀ a ∈ V, ∀ b ∈ V,
        Within G.graph (fun w => w ∈ D ∧ (d w = 1 ∨ d w = 3 ∨ d w = 5)) a b) :
      False := by
    let L := Within G.graph (fun w => w ∈ D ∧ (d w = 1 ∨ d w = 3))
    obtain ⟨a, ha, b, hb, hab, habL⟩ := joined
    have haa : L a a :=
      Within.refl ⟨Finset.mem_union.mpr (Or.inr (hVT ha)), Or.inl (hdV a ha)⟩
    obtain ⟨x, hx, hxaL⟩ : ∃ x ∈ V, ¬ L a x := by
      by_contra hn
      have reach : ∀ v ∈ V, L a v := by
        intro v hv
        by_contra hvL
        exact hn ⟨v, hv, hvL⟩
      apply PaperFour.MonochromaticTripleNoSpanningSpare.monochromatic_triple_no_spanning_spare
        G T A B U V y 3 d hcrit hsep hpart hA hT hUV hy hU hV hind (by simp)
        hd hdU hdV hdy
      intro v hv w hw
      exact (reach v hv).reverse.trans (reach w hw)
    have hxa : x ≠ a := fun e => hxaL (e.symm ▸ haa)
    have hxb : x ≠ b := fun e => hxaL (e.symm ▸ habL)
    have hVeq : insert x ({a, b} : Finset (Fin G.n)) = V := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with e | e | e
        · rwa [e]
        · rwa [e]
        · rwa [e]
      · have hxab : x ∉ ({a, b} : Finset (Fin G.n)) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hxa, hxb⟩
        have hab' : a ∉ ({b} : Finset (Fin G.n)) := by
          simpa only [Finset.mem_singleton] using hab
        rw [Finset.card_insert_of_notMem hxab, Finset.card_insert_of_notMem hab',
          Finset.card_singleton, hV] <;> decide
    let P := D.filter (fun w => L a w)
    have memP (w : Fin G.n) : w ∈ P ↔ w ∈ D ∧ L a w :=
      Finset.mem_filter
    have haP : a ∈ P := (memP a).mpr ⟨haa.finish.1, haa⟩
    have hbP : b ∈ P := (memP b).mpr ⟨habL.finish.1, habL⟩
    have hPD : P ⊆ D := fun w hw => ((memP w).mp hw).1
    have hPc : ∀ w ∈ P, d w = 1 ∨ d w = 3 :=
      fun w hw => ((memP w).mp hw).2.finish.2
    have htrace : P ∩ T = V.erase x := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwP, hwT⟩ := Finset.mem_inter.mp hw
        apply Finset.mem_erase.mpr
        refine ⟨fun e => hxaL (e ▸ ((memP w).mp hwP).2), ?_⟩
        have hwc := hPc w hwP
        rw [hT] at hwT
        rcases Finset.mem_union.mp hwT with hwUV | hwy
        · rcases Finset.mem_union.mp hwUV with hwU | hwV
          · rw [hdU w hwU] at hwc
            exact ((by decide : ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 3)) hwc).elim
          · exact hwV
        · rw [Finset.mem_singleton.mp hwy, hdy] at hwc
          exact ((by decide : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 3)) hwc).elim
      · intro hw
        obtain ⟨hwx, hwV⟩ := Finset.mem_erase.mp hw
        apply Finset.mem_inter.mpr
        refine ⟨?_, hVT hwV⟩
        rw [← hVeq] at hwV
        simp only [Finset.mem_insert, Finset.mem_singleton] at hwV
        rcases hwV with e | e | e
        · exact (hwx e).elim
        · rwa [e]
        · rwa [e]
    have fromA : ∀ w, L a w → Within G.graph (fun z => z ∈ P) a w := by
      intro w hw
      change Within G.graph (fun z => z ∈ D ∧ (d z = 1 ∨ d z = 3)) a w at hw
      induction hw with
      | refl h =>
          exact Within.refl ((memP _).mpr ⟨h.1, Within.refl h⟩)
      | step q adj hz ih =>
          exact ih.step adj ((memP _).mpr ⟨hz.1, q.step adj hz⟩)
    have hconn : ∀ v ∈ P, ∀ w ∈ P, Within G.graph (fun z => z ∈ P) v w := by
      intro v hv w hw
      exact (fromA v ((memP v).mp hv).2).reverse.trans (fromA w ((memP w).mp hw).2)
    have h4 : ∃ p ∈ P,
        Within G.graph (fun w => w ∈ D ∧ (d w = 1 ∨ d w = 3 ∨ d w = 4)) x p :=
      ⟨a, haP, m4 x hx a ha⟩
    have h5 : ∃ p ∈ P,
        Within G.graph (fun w => w ∈ D ∧ (d w = 1 ∨ d w = 3 ∨ d w = 5)) x p :=
      ⟨a, haP, m5 x hx a ha⟩
    obtain ⟨M, hPM, hMD, hMT, hconnM, hMc, hC, g, hg, hgV, hgxy, hgU, hdis⟩ :=
      PaperFour.AttachmentFirstContactFreshQuotient.attachment_first_contact_fresh_quotient
        G T A B U V P x y d hcrit hsep hpart hT hU hV hUV hy hx hind
        hd hdU hdV hdy hPD htrace hconn hPc h4
    have hseparation :=
      PaperFour.AttachmentVaryingLinkSeparation.attachment_varying_link_separation
        G A B T U V P M x y d hcrit hsep hpart hT hU hV hUV hy hx hind
        hd hdU hdV hdy hPM hMD htrace hMT hconn hPc hMc hC
    exact PaperFour.AttachmentRepresentativeIntervalFinish.attachment_representative_interval_finish
      G A B T U V P M x y d g hcrit hsep hpart hT hU hV hUV hy hx
      hd hdU hdV hdy hPM hMD htrace hMT hPc hMc hC h4 h5 hseparation hg hgV hgxy hgU hdis
  have rule : ∀ i ∈ S, ∀ j ∈ S, ∀ k ∈ S, i ≠ j → i ≠ k → j ≠ k →
      (∃ a ∈ V, ∃ b ∈ V, a ≠ b ∧ link i a b) → mark i j → ¬ mark i k := by
    intro i hi j hj k hk hij hik hjk joined mij mik
    have fixed_ne (r : Fin 6) (hr : r ∈ S) (c : Fin 6)
        (hc : c ∈ ({0, 1, 2} : Finset (Fin 6))) : r ≠ c := by
      change r ∈ ({3, 4, 5} : Finset (Fin 6)) at hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hc
      rcases hr with er | er | er <;> rcases hc with ec | ec | ec <;>
        rw [er, ec] <;> decide
    have swap_fix (u v c : Fin 6) (hu : c ≠ u) (hv : c ≠ v) :
        Equiv.swap u v c = c :=
      Equiv.swap_apply_of_ne_of_ne hu hv
    let e₁ := Equiv.swap i (3 : Fin 6)
    have e₁i : e₁ i = 3 := Equiv.swap_apply_left _ _
    have e₁fix (c : Fin 6) (hc : c ∈ ({0, 1, 2} : Finset (Fin 6))) : e₁ c = c :=
      swap_fix i 3 c (fixed_ne i hi c hc).symm
        (fixed_ne 3 (by simp [S]) c hc).symm
    let e₂ := e₁.trans (Equiv.swap (e₁ j) (4 : Fin 6))
    have e₂i : e₂ i = 3 := by
      change Equiv.swap (e₁ j) 4 (e₁ i) = 3
      rw [e₁i]
      exact swap_fix _ _ _ (fun h => hij (e₁.injective (e₁i.trans h))) (by decide)
    have e₂j : e₂ j = 4 := Equiv.swap_apply_left _ _
    have e₂fix (c : Fin 6) (hc : c ∈ ({0, 1, 2} : Finset (Fin 6))) : e₂ c = c := by
      change Equiv.swap (e₁ j) 4 (e₁ c) = c
      rw [e₁fix c hc]
      exact swap_fix _ _ _
        (fun h => (fixed_ne j hj c hc).symm (e₁.injective ((e₁fix c hc).trans h)))
        (fixed_ne 4 (by simp [S]) c hc).symm
    let e := e₂.trans (Equiv.swap (e₂ k) (5 : Fin 6))
    have ei : e i = 3 := by
      change Equiv.swap (e₂ k) 5 (e₂ i) = 3
      rw [e₂i]
      exact swap_fix _ _ _ (fun h => hik (e₂.injective (e₂i.trans h))) (by decide)
    have ej : e j = 4 := by
      change Equiv.swap (e₂ k) 5 (e₂ j) = 4
      rw [e₂j]
      exact swap_fix _ _ _ (fun h => hjk (e₂.injective (e₂j.trans h))) (by decide)
    have ek : e k = 5 := Equiv.swap_apply_left _ _
    have efix (c : Fin 6) (hc : c ∈ ({0, 1, 2} : Finset (Fin 6))) : e c = c := by
      change Equiv.swap (e₂ k) 5 (e₂ c) = c
      rw [e₂fix c hc]
      exact swap_fix _ _ _
        (fun h => (fixed_ne k hk c hc).symm (e₂.injective ((e₂fix c hc).trans h)))
        (fixed_ne 5 (by simp [S]) c hc).symm
    have e0 : e 0 = 0 := efix 0 (by simp)
    have e1 : e 1 = 1 := efix 1 (by simp)
    have e2 : e 2 = 2 := efix 2 (by simp)
    let d := fun w => e (f w)
    have hd : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b := by
      intro a ha b hb adj h
      exact hf a ha b hb adj (e.injective h)
    have hdU : ∀ u ∈ U, d u = 0 := fun u hu => (congrArg e (hfU u hu)).trans e0
    have hdV : ∀ v ∈ V, d v = 1 := fun v hv => (congrArg e (hfV v hv)).trans e1
    have hdy : d y = 2 := (congrArg e hfy).trans e2
    have transfer (r s : Fin 6) (a b : Fin G.n)
        (h : Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = r ∨ f w = s)) a b) :
        Within G.graph (fun w => w ∈ D ∧ (d w = 1 ∨ d w = e r ∨ d w = e s)) a b := by
      refine h.mono ?_
      intro w hw
      refine ⟨hw.1, ?_⟩
      rcases hw.2 with he | he | he
      · exact Or.inl ((congrArg e he).trans e1)
      · exact Or.inr (Or.inl (congrArg e he))
      · exact Or.inr (Or.inr (congrArg e he))
    obtain ⟨a, ha, b, hb, hab, hlink⟩ := joined
    refine normalized d hd hdU hdV hdy ⟨a, ha, b, hb, hab, ?_⟩ ?_ ?_
    · refine hlink.mono ?_
      intro w hw
      refine ⟨hw.1, ?_⟩
      rcases hw.2 with he | he
      · exact Or.inl ((congrArg e he).trans e1)
      · exact Or.inr ((congrArg e he).trans ei)
    · intro v hv w hw
      simpa only [ei, ej] using transfer i j v w (mij v hv w hw)
    · intro v hv w hw
      simpa only [ei, ek] using transfer i k v w (mik v hv w hw)
  refine ⟨rule, ?_⟩
  intro p hp q hq hpq hall
  apply PaperFour.AttachmentMarks.unmarked_spare S mark
  · change ({3, 4, 5} : Finset (Fin 6)).card = 3
    decide
  · intro i hi j hj hm a ha b hb
    refine (hm a ha b hb).mono ?_
    intro w hw
    refine ⟨hw.1, ?_⟩
    rcases hw.2 with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
  · intro i hi j hj k hk hij hik hjk
    exact rule i hi j hj k hk hij hik hjk ⟨p, hp, q, hq, hpq, hall i hi⟩

end PaperFour.AttachmentRuleCriticalSix

#print axioms PaperFour.AttachmentRuleCriticalSix.attachment_rule_critical_six
