import PaperFour.SwitchOne
import PaperFour.WalkNodup

namespace PaperFour.ArrowPresplitPairSupport
open C21 C21.Graph Finset
open scoped Classical
theorem arrow_presplit_pair_support : ∀ (G : Graph) (A T U : Finset (Fin G.n)) (p q y t : Fin G.n) (f g : Fin G.n → Fin 6), let D := A ∪ T; let proper := fun d : Fin G.n → Fin 6 => ∀ x ∈ D, ∀ w ∈ D, G.graph.Adj x w → d x ≠ d w; [p,q,y,t].Nodup → T = U ∪ {p,q,y,t} → Disjoint U {p,q,y,t} → U.card = 3 → proper f → proper g → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f t = 1 → f y = 2 → g p = 1 → g q = 1 → g t = 3 → (∀ w ∈ D, g w = f w ∨ g w = Equiv.swap (1 : Fin 6) 3 (f w)) → (¬ ∃ d : Fin G.n → Fin 6, proper d ∧ ∀ a ∈ T, ∀ b ∈ T, d a = d b ↔ a = b ∨ (a ∈ U ∧ b ∈ U) ∨ (a ∈ ({q,t} : Finset (Fin G.n)) ∧ b ∈ ({q,t} : Finset (Fin G.n)))) → ∃ l : G.graph.Walk p q, l.IsPath ∧ l.support.toFinset ⊆ D ∧ l.support.toFinset ∩ T = {p,q} ∧ ∀ w ∈ l.support.toFinset, f w = 1 ∨ f w = 3 := by
  classical
  intro G A T U p q y t f g D proper
  intro _ hT _ _ hf hg hfU hfp hfq hft hfy hgp _ hgt hflip hforbid
  let B : Fin G.n → Prop := fun w => w ∈ D ∧ (f w = 1 ∨ f w = 3)
  let R : Fin G.n → Prop := fun w => C21.Within G.graph B p w
  have finish {a b : Fin G.n} (h : C21.Within G.graph B a b) : B b := by
    cases h <;> assumption
  have inD : T ⊆ D := by
    intro w hw
    exact Finset.mem_union_right A hw
  have hpT : p ∈ T := by simp [hT]
  have hqT : q ∈ T := by simp [hT]
  have classifyT (w : Fin G.n) (hw : w ∈ T) :
      w ∈ U ∨ w = p ∨ w = q ∨ w = y ∨ w = t := by
    simpa only [hT, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hw
  have hpR : R p := C21.Within.refl ⟨inD hpT, Or.inl hfp⟩
  have keepStep {a b : Fin G.n} (ha : B a) (hb : B b)
      (e : G.graph.Adj a b) (hga : g a = f a) : g b = f b := by
    rcases hflip b hb.1 with hgb | hgb
    · exact hgb
    exfalso
    rcases ha.2 with hca | hca <;> rcases hb.2 with hcb | hcb
    · exact hf a ha.1 b hb.1 e (hca.trans hcb.symm)
    · apply hg a ha.1 b hb.1 e
      rw [hga, hgb, hca, hcb, Equiv.swap_apply_right]
    · apply hg a ha.1 b hb.1 e
      rw [hga, hgb, hca, hcb, Equiv.swap_apply_left]
    · exact hf a ha.1 b hb.1 e (hca.trans hcb.symm)
  have keepAlong : ∀ {a b : Fin G.n}, C21.Within G.graph B a b →
      g a = f a → g b = f b := by
    intro a b h
    induction h with
    | refl _ => exact fun he => he
    | step r e hb ih =>
        intro he
        exact keepStep (finish r) hb e (ih he)
  have htR : ¬ R t := by
    intro ht
    have he := keepAlong ht (hgp.trans hfp.symm)
    exact (by decide : (3 : Fin 6) ≠ 1) (hgt.symm.trans (he.trans hft))
  have hyR : ¬ R y := by
    intro hy
    have hc : f y = 1 ∨ f y = 3 := (finish hy).2
    rw [hfy] at hc
    exact (by decide : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 3)) hc
  have huR (u : Fin G.n) (hu : u ∈ U) : ¬ R u := by
    intro hr
    have hc : f u = 1 ∨ f u = 3 := (finish hr).2
    rw [hfU u hu] at hc
    exact (by decide : ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 3)) hc
  have hqR : R q := by
    by_contra hnq
    let s : Equiv.Perm (Fin 6) := Equiv.swap 1 3
    let d : Fin G.n → Fin 6 := fun w => if R w then s (f w) else f w
    have dins {w : Fin G.n} (hw : R w) : d w = s (f w) := by
      simp [d, hw]
    have dout {w : Fin G.n} (hw : ¬ R w) : d w = f w := by
      simp [d, hw]
    have dedge {a b : Fin G.n} (hb : b ∈ D) (e : G.graph.Adj a b)
        (ha : R a) : d b = s (f b) := by
      by_cases hr : R b
      · exact dins hr
      · rw [dout hr]
        have h1 : f b ≠ 1 := fun he =>
          hr (C21.Within.step ha e ⟨hb, Or.inl he⟩)
        have h3 : f b ≠ 3 := fun he =>
          hr (C21.Within.step ha e ⟨hb, Or.inr he⟩)
        change f b = Equiv.swap (1 : Fin 6) 3 (f b)
        symm
        first
        | exact Equiv.swap_apply_of_ne_of_ne h1 h3
        | simp [Equiv.swap_apply_def, h1, h3]
    have hd : proper d := by
      intro a ha b hb e
      by_cases hra : R a
      · rw [dins hra, dedge hb e hra]
        exact fun he => hf a ha b hb e (s.injective he)
      · by_cases hrb : R b
        · rw [dedge ha e.symm hrb, dins hrb]
          exact fun he => hf a ha b hb e (s.injective he)
        · rw [dout hra, dout hrb]
          exact hf a ha b hb e
    have dp : d p = 3 := by
      simp only [dins hpR, hfp, s, Equiv.swap_apply_left]
    have dy : d y = 2 := (dout hyR).trans hfy
    have du (w : Fin G.n) (hw : w ∈ U) : d w = 0 :=
      (dout (huR w hw)).trans (hfU w hw)
    have dqt (w : Fin G.n) (hw : w ∈ ({q,t} : Finset (Fin G.n))) : d w = 1 := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h
      · exact (congrArg d h).trans ((dout hnq).trans hfq)
      · exact (congrArg d h).trans ((dout htR).trans hft)
    have hclass (w : Fin G.n) (hw : w ∈ T) :
        (w ∈ U ∧ d w = 0) ∨
        (w ∈ ({q,t} : Finset (Fin G.n)) ∧ d w = 1) ∨
        (w = y ∧ d w = 2) ∨ (w = p ∧ d w = 3) := by
      rcases classifyT w hw with hu | hp | hq | hy | ht
      · exact Or.inl ⟨hu, du w hu⟩
      · exact Or.inr (Or.inr (Or.inr ⟨hp, (congrArg d hp).trans dp⟩))
      · have h : w ∈ ({q,t} : Finset (Fin G.n)) := by simp [hq]
        exact Or.inr (Or.inl ⟨h, dqt w h⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hy, (congrArg d hy).trans dy⟩))
      · have h : w ∈ ({q,t} : Finset (Fin G.n)) := by simp [ht]
        exact Or.inr (Or.inl ⟨h, dqt w h⟩)
    apply hforbid
    refine ⟨d, hd, ?_⟩
    intro a ha b hb
    constructor
    · intro he
      rcases hclass a ha with ⟨hA, hda⟩ | ⟨hA, hda⟩ | ⟨hA, hda⟩ | ⟨hA, hda⟩ <;>
        rcases hclass b hb with ⟨hB, hdb⟩ | ⟨hB, hdb⟩ | ⟨hB, hdb⟩ | ⟨hB, hdb⟩ <;>
        first
        | exact Or.inr (Or.inl ⟨hA, hB⟩)
        | exact Or.inr (Or.inr ⟨hA, hB⟩)
        | exact Or.inl (hA.trans hB.symm)
        | exfalso
          revert he
          rw [hda, hdb] <;> decide
    · rintro (he | ⟨haU, hbU⟩ | ⟨haqt, hbqt⟩)
      · exact congrArg d he
      · exact (du a haU).trans (du b hbU).symm
      · exact (dqt a haqt).trans (dqt b hbqt).symm
  have lift : ∀ {a b : Fin G.n}, C21.Within G.graph B a b →
      C21.Within G.graph (fun w => C21.Within G.graph B a w) a b := by
    intro a b h
    induction h with
    | refl ha => exact .refl (C21.Within.refl ha)
    | step r e hb ih => exact .step ih e (C21.Within.step r e hb)
  have hreach : C21.Within G.graph R p q := lift hqR
  obtain ⟨k, hk⟩ := C21.Within.asWalk (S := {w : Fin G.n | R w}) hreach.reverse
  let l := k.bypass
  have hl : l.IsPath := by
    change k.bypass.IsPath
    first
    | exact k.bypass_isPath
    | exact k.isPath_bypass
    | exact?
  have hs : l.support ⊆ k.support := by
    change k.bypass.support ⊆ k.support
    first
    | exact k.support_bypass_subset
    | exact k.bypass_support_subset
    | exact k.support_bypass_subset_support
    | exact k.support_bypass_sublist.subset
    | exact k.bypass_support_sublist.subset
    | exact?
  have hr (w : Fin G.n) (hw : w ∈ l.support.toFinset) : R w :=
    hk w (hs (List.mem_toFinset.mp hw))
  refine ⟨l, hl, ?_, ?_, ?_⟩
  · intro w hw
    exact (finish (hr w hw)).1
  · ext w
    constructor
    · intro hw
      obtain ⟨hwl, hwT⟩ := Finset.mem_inter.mp hw
      rcases classifyT w hwT with hu | hp | hq | hy | ht
      · exact (huR w hu (hr w hwl)).elim
      · simp [hp]
      · simp [hq]
      · exact (hyR (hy ▸ hr w hwl)).elim
      · exact (htR (ht ▸ hr w hwl)).elim
    · intro hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with hp | hq
      · rw [hp]
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (by simp), hpT⟩
      · rw [hq]
        exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (by simp), hqT⟩
  · intro w hw
    exact (finish (hr w hw)).2

end PaperFour.ArrowPresplitPairSupport

#print axioms PaperFour.ArrowPresplitPairSupport.arrow_presplit_pair_support
