import PaperFour.PairForce

namespace PaperFour.MarkedPairTwoSparePaths
open C21 C21.Graph Finset
open scoped Classical
private theorem markedWalkStart {V : Type} {H : SimpleGraph V} {a b : V}
    (w : H.Walk a b) : a ∈ w.support := by
  cases w <;> simp [SimpleGraph.Walk.support]

private theorem markedWalkEnd {V : Type} {H : SimpleGraph V} {a b : V}
    (w : H.Walk a b) : b ∈ w.support := by
  induction w with
  | nil => simp [SimpleGraph.Walk.support]
  | cons e w ih => exact List.mem_cons.mpr (Or.inr ih)

private theorem markedWalkOfWithin {V : Type} {H : SimpleGraph V}
    {P : V → Prop} {a b : V} (r : Within H P a b) :
    ∃ w : H.Walk b a, ∀ v ∈ w.support, P v := by
  induction r with
  | refl ha =>
      refine ⟨.nil, ?_⟩
      intro v hv
      simp only [SimpleGraph.Walk.support, List.mem_singleton] at hv
      rw [hv]
      exact ha
  | step r e hc ih =>
      obtain ⟨w, hw⟩ := ih
      refine ⟨.cons e.symm w, ?_⟩
      intro v hv
      change v ∈ _ :: w.support at hv
      rcases List.mem_cons.mp hv with he | hm
      · rw [he]
        exact hc
      · exact hw v hm

private theorem markedPathFromSupport {V : Type} {H : SimpleGraph V}
    {a b : V} (w : H.Walk a b) :
    ∀ v ∈ w.support, ∃ l : H.Walk v b, l.IsPath ∧
      ∀ x ∈ l.support, x ∈ w.support := by
  induction w with
  | @nil a =>
      intro v hv
      have he : v = a := by simpa [SimpleGraph.Walk.support] using hv
      subst v
      have hn : (SimpleGraph.Walk.nil : H.Walk a a).support.Nodup := by
        simp [SimpleGraph.Walk.support]
      refine ⟨.nil, ?_, fun _ hx => hx⟩
      first
      | exact hn
      | exact ⟨hn⟩
      | simpa only [SimpleGraph.Walk.isPath_def] using hn
  | @cons a b c e w ih =>
      intro v hv
      change v ∈ a :: w.support at hv
      by_cases hvw : v ∈ w.support
      · obtain ⟨l, hl, hs⟩ := ih v hvw
        exact ⟨l, hl, fun x hx => List.mem_cons.mpr (Or.inr (hs x hx))⟩
      · have he : v = a := (List.mem_cons.mp hv).resolve_right hvw
        subst v
        obtain ⟨l, hl, hs⟩ := ih b (markedWalkStart w)
        have ha : a ∉ l.support := fun hx => hvw (hs a hx)
        have hn : l.support.Nodup := by
          first
          | exact hl
          | exact hl.support_nodup
          | simpa only [SimpleGraph.Walk.isPath_def] using hl
        have hc : (SimpleGraph.Walk.cons e l).support.Nodup :=
          List.nodup_cons.mpr ⟨ha, hn⟩
        refine ⟨.cons e l, ?_, ?_⟩
        · first
          | exact hc
          | exact ⟨hc⟩
          | simpa only [SimpleGraph.Walk.isPath_def] using hc
        · intro x hx
          change x ∈ a :: l.support at hx
          change x ∈ a :: w.support
          rcases List.mem_cons.mp hx with he | hm
          · exact List.mem_cons.mpr (Or.inl he)
          · exact List.mem_cons.mpr (Or.inr (hs x hm))

theorem marked_pair_two_spare_paths : ∀ (G : Graph) (A T U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W : Finset (Fin G.n) := {p,q,z,t}; let proper := fun g : Fin G.n → Fin 6 => ∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → g x ≠ g y; [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → (¬ ∃ g : Fin G.n → Fin 6, proper g ∧ (∀ u ∈ U, ∀ x ∈ T, g x = g u ↔ x ∈ U) ∧ Set.InjOn g (↑W : Set (Fin G.n))) → ∀ h ∈ ({4,5} : Finset (Fin 6)), ∃ l : G.graph.Walk p q, l.IsPath ∧ l.support.toFinset ⊆ D ∧ l.support.toFinset ∩ T = {p,q} ∧ ∀ x ∈ l.support.toFinset, f x = 1 ∨ f x = h := by
  classical
  intro G A T U p q z t f D W proper _hnd hT _hdis _hcard
    hf hU hp hq hz ht hforbid h hh
  have hh' : h = 4 ∨ h = 5 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hh
  have h0 : ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = h) := by
    rcases hh' with e | e <;> rw [e] <;> decide
  have h2 : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = h) := by
    rcases hh' with e | e <;> rw [e] <;> decide
  have h3 : ¬ ((3 : Fin 6) = 1 ∨ (3 : Fin 6) = h) := by
    rcases hh' with e | e <;> rw [e] <;> decide
  have hW : ∀ {v}, v ∈ W → v = p ∨ v = q ∨ v = z ∨ v = t := by
    intro v hv
    simpa only [W, Finset.mem_insert, Finset.mem_singleton] using hv
  have hWT : W ⊆ T := by
    intro v hv
    rw [hT]
    exact Finset.mem_union.mpr (Or.inr hv)
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hpD : p ∈ D := Finset.mem_union.mpr (Or.inr (hWT hpW))
  let R : Fin G.n → Prop := fun v =>
    Within G.graph (fun x => x ∈ D ∧ (f x = 1 ∨ f x = h)) p v
  have hpR : R p := Within.refl ⟨hpD, Or.inl hp⟩
  have hRcol : ∀ {v}, R v → f v = 1 ∨ f v = h := by
    intro v hv
    exact (Within.finish
      (B := fun x : Fin G.n => x ∈ D ∧ (f x = 1 ∨ f x = h)) hv).2
  have hqR : R q := by
    by_contra hnq
    let g : Fin G.n → Fin 6 := fun v =>
      if R v then Equiv.swap (1 : Fin 6) h (f v) else f v
    have hcross : ∀ {x y}, R x → ¬ R y → y ∈ D → G.graph.Adj x y →
        Equiv.swap (1 : Fin 6) h (f x) ≠ f y := by
      intro x y hx hy hyD e he
      have hyc : ¬ (f y = 1 ∨ f y = h) := fun hc =>
        hy (Within.step hx e ⟨hyD, hc⟩)
      rcases hRcol hx with hc | hc
      · rw [hc, Equiv.swap_apply_left] at he
        exact hyc (Or.inr he.symm)
      · rw [hc, Equiv.swap_apply_right] at he
        exact hyc (Or.inl he.symm)
    have hg : proper g := by
      intro x hx y hy e
      by_cases hxR : R x <;> by_cases hyR : R y
      · simp only [g, ite_eq_left hxR, ite_eq_left hyR]
        exact fun he => hf x hx y hy e ((Equiv.swap (1 : Fin 6) h).injective he)
      · simpa only [g, ite_eq_left hxR, ite_eq_right hyR] using hcross hxR hyR hy e
      · simpa only [g, ite_eq_right hxR, ite_eq_left hyR] using
          (hcross hyR hxR hx e.symm).symm
      · simpa only [g, ite_eq_right hxR, ite_eq_right hyR] using hf x hx y hy e
    have gu : ∀ u ∈ U, g u = 0 := by
      intro u hu
      have hnu : ¬ R u := by
        intro hur
        exact h0 (by simpa only [hU u hu] using hRcol hur)
      simpa only [g, ite_eq_right hnu] using hU u hu
    have gp : g p = h := by
      simp only [g, ite_eq_left hpR, hp, Equiv.swap_apply_left]
    have gq : g q = 1 := by simpa only [g, ite_eq_right hnq] using hq
    have gz : g z = 2 := by
      have hnz : ¬ R z := fun hr => h2 (by simpa only [hz] using hRcol hr)
      simpa only [g, ite_eq_right hnz] using hz
    have gt : g t = 3 := by
      have hnt : ¬ R t := fun hr => h3 (by simpa only [ht] using hRcol hr)
      simpa only [g, ite_eq_right hnt] using ht
    apply hforbid
    refine ⟨g, hg, ?_, ?_⟩
    · intro u hu x hx
      rw [gu u hu]
      constructor
      · intro he
        rw [hT] at hx
        rcases Finset.mem_union.mp hx with hxu | hxw
        · exact hxu
        · exfalso
          rcases hW hxw with ex | ex | ex | ex <;> subst x <;>
            revert he <;> rcases hh' with eh | eh <;>
            simp only [gp, gq, gz, gt, eh] <;> decide
      · exact gu x
    · intro x hx y hy he
      change x ∈ W at hx
      change y ∈ W at hy
      rcases hW hx with ex | ex | ex | ex <;>
        rcases hW hy with ey | ey | ey | ey <;> subst x <;> subst y <;>
        first
        | rfl
        | exfalso
          revert he
          rcases hh' with eh | eh <;> simp only [gp, gq, gz, gt, eh] <;> decide
  have r : Within G.graph (fun x => x ∈ D ∧ (f x = 1 ∨ f x = h)) p q := hqR
  obtain ⟨w, hw⟩ := markedWalkOfWithin r.reverse
  obtain ⟨l, hl, hs⟩ := markedPathFromSupport w p (markedWalkStart w)
  have hgood : ∀ x ∈ l.support.toFinset, x ∈ D ∧ (f x = 1 ∨ f x = h) :=
    fun x hx => hw x (hs x (List.mem_toFinset.mp hx))
  refine ⟨l, hl, fun x hx => (hgood x hx).1, ?_, fun x hx => (hgood x hx).2⟩
  ext x
  constructor
  · intro hx
    obtain ⟨hxl, hxT⟩ := Finset.mem_inter.mp hx
    have hc := (hgood x hxl).2
    rw [hT] at hxT
    rcases Finset.mem_union.mp hxT with hxu | hxw
    · exact (h0 (by simpa only [hU x hxu] using hc)).elim
    · rcases hW hxw with e | e | e | e
      · simp [e]
      · simp [e]
      · exact (h2 (by simpa only [e, hz] using hc)).elim
      · exact (h3 (by simpa only [e, ht] using hc)).elim
  · intro hx
    have he : x = p ∨ x = q := by
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
    rcases he with e | e
    · subst x
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (markedWalkStart l), hWT hpW⟩
    · subst x
      exact Finset.mem_inter.mpr ⟨List.mem_toFinset.mpr (markedWalkEnd l), hWT hqW⟩

end PaperFour.MarkedPairTwoSparePaths

#print axioms PaperFour.MarkedPairTwoSparePaths.marked_pair_two_spare_paths
