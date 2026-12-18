import PaperFour.SwitchOne
import PaperFour.ReachBlock
import PaperFour.IntervalSide

namespace PaperFour.PairRuleProtectedResidualRepaint
open C21 C21.Graph Finset
open scoped Classical
private theorem repaint_colour_facts (p q x y c : Fin 6)
    (h :
      (p = 2 ∧ q = 3 ∧ y = x) ∨
      (p = 1 ∧ q = 3 ∧ (y = x ∨ y = Equiv.swap (1 : Fin 6) 2 x)) ∨
      (p = 2 ∧ q = 1 ∧ (y = x ∨ y = Equiv.swap (1 : Fin 6) 3 x)) ∨
      (p = 2 ∧ q = 2 ∧ (y = x ∨ y = Equiv.swap (2 : Fin 6) 3 x))) :
    c ≠ 1 → (c = 0 ∨ c = 5 ∨ c = p ∨ c = q) →
      (x = 0 → y = 0) ∧ (p ≠ 0 ∧ q ≠ 0) ∧ (p ≠ 5 ∧ q ≠ 5) ∧
      ((y = 0 ∨ y = c) →
        (x ≠ 1 ∧ x ≠ 4) ∧ (c ≠ 5 → x = 0 ∨ x = 2 ∨ x = 3)) := by
  rcases h with h | h | h | h
  all_goals
    obtain ⟨hp, hq, hxy⟩ := h
    subst p
    subst q
    revert x y c
    decide

theorem pair_rule_protected_residual_repaint : ∀ (G : Graph) (D U R : Finset (Fin G.n)) (z t : Fin G.n) (f e b : Fin G.n → Fin 6), let N := D \ (R ∪ {z,t}); let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w); let S := fun u => (D \ ({z,t} : Finset (Fin G.n))).filter (fun w => Within G.graph (fun a => a ∈ D \ ({z,t} : Finset (Fin G.n)) ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)) u w); let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; z ≠ t → R ∪ {z,t} ⊆ D → U ⊆ N → proper f → proper e → f z = 2 → f t = 3 → (∀ u ∈ U, f u = 0) → (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ u ∈ U, ∀ v ∈ U, u ≠ v → C u ≠ C v) → ((∀ w ∈ D, e w = f w) ∨ (e z = 1 ∧ e t = 3 ∧ ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 2 (f w)) ∨ (e z = 2 ∧ e t = 1 ∧ ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)) ∨ (e z = 2 ∧ e t = 2 ∧ ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (2 : Fin 6) 3 (f w))) → (∀ u ∈ U, b u ≠ 1 ∧ (b u = 0 ∨ b u = 5 ∨ b u = e z ∨ b u = e t)) → (∀ u ∈ U, ∀ s ∈ ({z,t} : Finset (Fin G.n)), b u = e s → ∀ a ∈ S u, ¬ G.graph.Adj a s) → ∃ d : Fin G.n → Fin 6, proper d ∧ (∀ u ∈ U, d u = b u) ∧ (∀ w ∈ D \ U.biUnion C, d w = e w) := by
  classical
  intro G D U R z t f e b N C S proper _ hsub hU _ he hfz hft hfU hfR hdist hm hb hs
  have hzD : z ∈ D := hsub (Finset.mem_union.mpr (Or.inr (by simp)))
  have htD : t ∈ D := hsub (Finset.mem_union.mpr (Or.inr (by simp)))
  have hmode (a : Fin G.n) (ha : a ∈ D) :
      (e z = 2 ∧ e t = 3 ∧ e a = f a) ∨
      (e z = 1 ∧ e t = 3 ∧
        (e a = f a ∨ e a = Equiv.swap (1 : Fin 6) 2 (f a))) ∨
      (e z = 2 ∧ e t = 1 ∧
        (e a = f a ∨ e a = Equiv.swap (1 : Fin 6) 3 (f a))) ∨
      (e z = 2 ∧ e t = 2 ∧
        (e a = f a ∨ e a = Equiv.swap (2 : Fin 6) 3 (f a))) := by
    rcases hm with h | ⟨hp, hq, h⟩ | ⟨hp, hq, h⟩ | ⟨hp, hq, h⟩
    · exact Or.inl ⟨(h z hzD).trans hfz, (h t htD).trans hft, h a ha⟩
    · exact Or.inr (Or.inl ⟨hp, hq, h a ha⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hp, hq, h a ha⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨hp, hq, h a ha⟩))
  have hpatch (u : Fin G.n) (hu : u ∈ U) :
      ∃ g : Fin G.n → Fin 6, proper g ∧ g u = b u ∧
        ∀ w ∈ D, w ∉ C u → g w = e w := by
    have huN : u ∈ N := hU hu
    obtain ⟨huD, huout⟩ := Finset.mem_sdiff.mp huN
    have facts (x : Fin G.n) (hx : x ∈ D) :=
      repaint_colour_facts (e z) (e t) (f x) (e x) (b u)
        (hmode x hx) (hb u hu).1 (hb u hu).2
    have heu : e u = 0 := (facts u huD).1 (hfU u hu)
    let P : Fin G.n → Prop := fun x => x ∈ D ∧ (e x = e u ∨ e x = b u)
    let Q : Fin G.n → Prop := fun x =>
      x ∈ D \ ({z,t} : Finset (Fin G.n)) ∧ (f x = 0 ∨ f x = 2 ∨ f x = 3)
    have huQ : Q u :=
      ⟨Finset.mem_sdiff.mpr ⟨huD, fun h => huout (Finset.mem_union.mpr (Or.inr h))⟩,
        Or.inl (hfU u hu)⟩
    have hnext {a x : Fin G.n} (hq : b u ≠ 5 → Within G.graph Q u a)
        (hax : G.graph.Adj a x) (hx : P x) :
        x ∈ N ∧ (b u ≠ 5 → Q x) := by
      have hxcol : e x = 0 ∨ e x = b u := by
        simpa only [heu] using hx.2
      obtain ⟨_, hzero, hfive, hclass⟩ := facts x hx.1
      obtain ⟨hxr, hprotected⟩ := hclass hxcol
      have hxR : x ∉ R := fun hr => (hfR x hr).elim hxr.1 hxr.2
      have hxZ : x ∉ ({z,t} : Finset (Fin G.n)) := by
        intro hxs
        have hends : e x ≠ 0 ∧ e x ≠ 5 := by
          rcases Finset.mem_insert.mp hxs with hxz | hxt
          · rw [hxz]
            exact ⟨hzero.1, hfive.1⟩
          · have hxt' : x = t := Finset.mem_singleton.mp hxt
            rw [hxt']
            exact ⟨hzero.2, hfive.2⟩
        have hbx : b u = e x := by
          rcases hxcol with hc | hc
          · exact (hends.1 hc).elim
          · exact hc.symm
        have hne : b u ≠ 5 := fun hc => hends.2 (hbx.symm.trans hc)
        have haS : a ∈ S u :=
          Finset.mem_filter.mpr ⟨(hq hne).finish.1, hq hne⟩
        exact hs u hu x hxs hbx a haS hax
      exact ⟨Finset.mem_sdiff.mpr ⟨hx.1, fun h => (Finset.mem_union.mp h).elim hxR hxZ⟩,
        fun hc => ⟨Finset.mem_sdiff.mpr ⟨hx.1, hxZ⟩, hprotected hc⟩⟩
    have hconfined {a x : Fin G.n} (p : Within G.graph P a x) :
        a = u → Within G.graph (fun v => v ∈ N) u x ∧
          (b u ≠ 5 → Within G.graph Q u x) := by
      induction p with
      | refl hp =>
        intro ha
        rw [ha]
        exact ⟨Within.refl huN, fun _ => Within.refl huQ⟩
      | step q adj hx ih =>
        intro ha
        obtain ⟨hn, hq⟩ := ih ha
        obtain ⟨hxN, hxQ⟩ := hnext hq adj hx
        exact ⟨hn.step adj hxN, fun hc => (hq hc).step adj (hxQ hc)⟩
    let g : Fin G.n → Fin 6 := fun x =>
      if Within G.graph P u x then Equiv.swap (e u) (b u) (e x) else e x
    have hcross {a x : Fin G.n} (hx : x ∈ D) (hax : G.graph.Adj a x)
        (ha : Within G.graph P u a) (hn : ¬ Within G.graph P u x) : g a ≠ g x := by
      intro h
      have hsx : Equiv.swap (e u) (b u) (e a) = e x := by
        simpa only [g, if_pos ha, if_neg hn] using h
      have haP : P a := ha.finish
      have hxP : P x := by
        refine ⟨hx, ?_⟩
        rcases haP.2 with hca | hca
        · rw [hca, Equiv.swap_apply_left] at hsx
          exact Or.inr hsx.symm
        · rw [hca, Equiv.swap_apply_right] at hsx
          exact Or.inl hsx.symm
      exact hn (ha.step hax hxP)
    refine ⟨g, ?_, ?_, ?_⟩
    · intro a ha x hx hax
      by_cases hpa : Within G.graph P u a
      · by_cases hpx : Within G.graph P u x
        · intro h
          exact he a ha x hx hax ((Equiv.swap (e u) (b u)).injective (by
            simpa only [g, if_pos hpa, if_pos hpx] using h))
        · exact hcross hx hax hpa hpx
      · by_cases hpx : Within G.graph P u x
        · exact (hcross ha hax.symm hpx hpa).symm
        · simpa only [g, if_neg hpa, if_neg hpx] using he a ha x hx hax
    · have hpu : Within G.graph P u u := Within.refl ⟨huD, Or.inl rfl⟩
      simp only [g, if_pos hpu, Equiv.swap_apply_left]
    · intro w _ hw
      have hn : ¬ Within G.graph P u w := by
        intro p
        have q := (hconfined p rfl).1
        exact hw (Finset.mem_filter.mpr ⟨q.finish, q⟩)
      exact if_neg hn
  have hunique {u v w : Fin G.n} (hu : u ∈ U) (hv : v ∈ U)
      (hw : w ∈ C u) (hw' : w ∈ C v) : u = v := by
    by_contra hne
    apply hdist u hu v hv hne
    have p := (Finset.mem_filter.mp hw).2
    have q := (Finset.mem_filter.mp hw').2
    have r := p.trans q.reverse
    ext x
    constructor
    · intro hx
      obtain ⟨hxN, hxP⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxN, r.reverse.trans hxP⟩
    · intro hx
      obtain ⟨hxN, hxP⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr ⟨hxN, r.trans hxP⟩
  let g (u : Fin G.n) (hu : u ∈ U) := (hpatch u hu).choose
  have hg (u : Fin G.n) (hu : u ∈ U) :
      proper (g u hu) ∧ g u hu u = b u ∧
        ∀ w ∈ D, w ∉ C u → g u hu w = e w :=
    (hpatch u hu).choose_spec
  have hgcongr {u v : Fin G.n} (hu : u ∈ U) (hv : v ∈ U) (h : u = v) :
      g u hu = g v hv := by
    subst v
    rfl
  let d : Fin G.n → Fin 6 := fun w =>
    if h : ∃ u ∈ U, w ∈ C u then g h.choose h.choose_spec.1 w else e w
  have hon {u w : Fin G.n} (hu : u ∈ U) (hw : w ∈ C u) : d w = g u hu w := by
    have h : ∃ v ∈ U, w ∈ C v := ⟨u, hu, hw⟩
    simp only [d, dif_pos h]
    exact congrFun (hgcongr h.choose_spec.1 hu
      (hunique h.choose_spec.1 hu h.choose_spec.2 hw)) w
  have hoff {w : Fin G.n} (h : ¬ ∃ u ∈ U, w ∈ C u) : d w = e w := by
    simp only [d, dif_neg h]
  have hedge {u a x : Fin G.n} (hu : u ∈ U) (ha : a ∈ C u)
      (hx : x ∈ D) (hax : G.graph.Adj a x) : d x = g u hu x := by
    by_cases hxc : x ∈ C u
    · exact hon hu hxc
    · have hn : ¬ ∃ v ∈ U, x ∈ C v := by
        rintro ⟨v, _, hxv⟩
        have hxN : x ∈ N := (Finset.mem_filter.mp hxv).1
        exact hxc (Finset.mem_filter.mpr
          ⟨hxN, (Finset.mem_filter.mp ha).2.step hax hxN⟩)
      exact (hoff hn).trans ((hg u hu).2.2 x hx hxc).symm
  refine ⟨d, ?_, ?_, ?_⟩
  · intro a ha x hx hax
    by_cases hA : ∃ u ∈ U, a ∈ C u
    · obtain ⟨u, hu, hau⟩ := hA
      rw [hon hu hau, hedge hu hau hx hax]
      exact (hg u hu).1 a ha x hx hax
    · by_cases hX : ∃ u ∈ U, x ∈ C u
      · obtain ⟨u, hu, hxu⟩ := hX
        rw [hedge hu hxu ha hax.symm, hon hu hxu]
        exact (hg u hu).1 a ha x hx hax
      · rw [hoff hA, hoff hX]
        exact he a ha x hx hax
  · intro u hu
    have huu : u ∈ C u :=
      Finset.mem_filter.mpr ⟨hU hu, Within.refl (hU hu)⟩
    exact (hon hu huu).trans (hg u hu).2.1
  · intro w hw
    apply hoff
    rintro ⟨u, hu, hwu⟩
    exact (Finset.mem_sdiff.mp hw).2 (Finset.mem_biUnion.mpr ⟨u, hu, hwu⟩)

end PaperFour.PairRuleProtectedResidualRepaint

#print axioms PaperFour.PairRuleProtectedResidualRepaint.pair_rule_protected_residual_repaint
