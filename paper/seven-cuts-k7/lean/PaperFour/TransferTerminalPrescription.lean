import PaperFour.IntervalSide
import PaperFour.ReachBlock
import PaperFour.Palette

namespace PaperFour.TransferTerminalPrescription
open C21 C21.Graph Finset
open scoped Classical
theorem transfer_terminal_prescription : ∀ (G : Graph) (A T R L : Finset (Fin G.n)) (p q z t u v c : Fin G.n) (C : Fin G.n → Finset (Fin G.n)) (f g : Fin G.n → Fin 6), let U : Finset (Fin G.n) := {u,v,c}; let proper := fun (d : Fin G.n → Fin 6) => ∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → d x ≠ d y; let fixed := fun (d : Fin G.n → Fin 6) => d p = 1 ∧ d q = 1 ∧ d z = 2 ∧ d t = 3; let fresh := fun i : Fin 6 => i ≠ 1 ∧ i ≠ 2 ∧ i ≠ 3; [p,q,z,t,u,v,c].Nodup → ({p,q,z,t,u,v,c} : Finset (Fin G.n)) = T → R ⊆ A ∪ T → L ⊆ A ∪ T → R ∩ T = {p,q} → L ∩ T = {z,t} → (∀ a ∈ U, C a ∩ T = {a} ∧ C a ⊆ (A ∪ T) \ (R ∪ L) ∧ ∀ x ∈ C a, ∀ y ∈ A ∪ T, y ∉ C a → G.graph.Adj x y → y ∈ R ∪ L) → (∀ a ∈ U, ∀ b ∈ U, a ≠ b → G.Separated (C a) (C b)) → (∀ x ∈ C c, ∀ y ∈ L.erase z, ¬ G.graph.Adj x y) → proper f → fixed f → fixed g → (∀ x ∈ R, f x = 1 ∨ f x = 4) → (∀ x ∈ L, f x = 2 ∨ f x = 3) → f u ∈ ({0,5} : Finset (Fin 6)) → f v ∈ ({0,5} : Finset (Fin 6)) → f c = 5 → fresh (g u) → (fresh (g v) ∨ g v = 1) → (fresh (g c) ∨ g c = 1 ∨ g c = 3) → (g v = 1 ∨ g c = 1 ∨ g c = 3) → ¬ (g v = 1 ∧ g c = 1) → (g c = 1 → ∀ x ∈ C c, ∀ y ∈ R, ¬ G.graph.Adj x y) → (g v = 1 → ∀ y ∈ R, ¬ Within G.graph (fun x => x ∈ A ∪ T ∧ (f x = 1 ∨ f x = f v)) v y) → ∃ d : Fin G.n → Fin 6, proper d ∧ ∀ x ∈ T, ∀ y ∈ T, (d x = d y ↔ g x = g y) := by
  classical
  intro G A T R L p q z t u v c C f g U proper fixed fresh
    hnd hT _ _ _ _ hC hsep hcL hf hff hfg hfR hfL hfu hfv hfc
    hgu hgv hgc hspecial _ hcR hvR
  obtain ⟨hfp, hfq, hfz, hft⟩ := hff
  obtain ⟨hgp, hgq, hgz, hgt⟩ := hfg
  let D := A ∪ T
  let N (i : Fin 6) := if fresh i then (if i = g u then 0 else 5) else i
  have hNold (i : Fin 6) (hi : ¬ fresh i) : N i = i := if_neg hi
  have hNzero (i : Fin 6) (hi : fresh i) (he : i = g u) : N i = 0 := by
    unfold N
    rw [if_pos hi, if_pos he]
  have hNfive (i : Fin 6) (hi : fresh i) (he : i ≠ g u) : N i = 5 := by
    unfold N
    rw [if_pos hi, if_neg he]
  have hNnew (i : Fin 6) (hi : fresh i) : N i = 0 ∨ N i = 5 := by
    by_cases he : i = g u
    · exact Or.inl (hNzero i hi he)
    · exact Or.inr (hNfive i hi he)
  have hNfresh (i : Fin 6) : fresh (N i) ↔ fresh i := by
    by_cases hi : fresh i
    · refine ⟨fun _ => hi, fun _ => ?_⟩
      rcases hNnew i hi with he | he
      · rw [he]
        decide
      · rw [he]
        decide
    · rw [hNold i hi]
  have hbaseV : f v = 0 ∨ f v = 5 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hfv
  have hRcol (i : Fin 6) (hi : i = 1 ∨ i = 4) : (i ≠ 0 ∧ i ≠ 5) ∧ i ≠ 3 := by
    rcases hi with he | he <;> rw [he] <;> decide
  have hLcol (i : Fin 6) (hi : i = 2 ∨ i = 3) : (i ≠ 0 ∧ i ≠ 5) ∧ i ≠ 1 := by
    rcases hi with he | he <;> rw [he] <;> decide
  have havoid (i j : Fin 6) (hi : i ≠ 0 ∧ i ≠ 5) (hj : j = 0 ∨ j = 5) :
      i ≠ j := by
    intro e
    exact hj.elim (fun h => hi.1 (e.trans h)) (fun h => hi.2 (e.trans h))
  have hUC (a : Fin G.n) (ha : a ∈ U) : a ∈ C a ∧ a ∈ T := by
    apply Finset.mem_inter.mp
    rw [(hC a ha).1]
    exact Finset.mem_singleton_self a
  have hCD (a : Fin G.n) (ha : a ∈ U) : C a ⊆ D := by
    intro x hx
    exact (Finset.mem_sdiff.mp ((hC a ha).2.1 hx)).1
  let P (x : Fin G.n) := x ∈ D ∧ (f x = 1 ∨ f x = f v)
  have hLocal : ∀ a ∈ U, ∃ k : Fin G.n → Fin 6, k a = N (g a) ∧
      ∀ x ∈ C a, ∀ y ∈ D, G.graph.Adj x y →
        k x ≠ if y ∈ C a then k y else f y := by
    intro a ha
    have ha' : a = u ∨ a = v ∨ a = c := by
      simpa only [U, Finset.mem_insert, Finset.mem_singleton] using ha
    have hbase : f a = 0 ∨ f a = 5 := by
      rcases ha' with he | he | he
      · rw [he]
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hfu
      · rw [he]
        exact hbaseV
      · rw [he]
        exact Or.inr hfc
    have hexit (x y : Fin G.n) (hx : x ∈ C a) (hy : y ∈ D)
        (hout : y ∉ C a) (e : G.graph.Adj x y) : y ∈ R ∨ y ∈ L :=
      Finset.mem_union.mp ((hC a ha).2.2 x hx y hy hout e)
    have hexitCol (y : Fin G.n) (hy : y ∈ R ∨ y ∈ L) : f y ≠ 0 ∧ f y ≠ 5 :=
      hy.elim (fun hr => (hRcol _ (hfR y hr)).1) (fun hl => (hLcol _ (hfL y hl)).1)
    have hswap (j : Fin 6)
        (hj : ∀ x ∈ C a, ∀ y ∈ D, y ∉ C a → G.graph.Adj x y →
          f y ≠ f a ∧ f y ≠ j) :
        ∃ k : Fin G.n → Fin 6, k a = j ∧
          ∀ x ∈ C a, ∀ y ∈ D, G.graph.Adj x y →
            k x ≠ if y ∈ C a then k y else f y := by
      let σ := Equiv.swap (f a) j
      refine ⟨fun x => σ (f x), Equiv.swap_apply_left _ _, ?_⟩
      intro x hx y hy e
      have hn : σ (f x) ≠ σ (f y) :=
        fun he => hf x (hCD a ha hx) y hy e (σ.injective he)
      by_cases hy' : y ∈ C a
      · simpa only [if_pos hy'] using hn
      · obtain ⟨h₁, h₂⟩ := hj x hx y hy hy' e
        have he : σ (f y) = f y := Equiv.swap_apply_of_ne_of_ne h₁ h₂
        simpa only [if_neg hy', he] using hn
    by_cases hga : fresh (g a)
    · apply hswap (N (g a))
      intro x hx y hy hout e
      have hy' := hexitCol y (hexit x y hx hy hout e)
      exact ⟨havoid _ _ hy' hbase, havoid _ _ hy' (hNnew _ hga)⟩
    · rw [hNold (g a) hga]
      rcases ha' with he | he | he
      · subst a
        exact (hga hgu).elim
      · subst a
        have hv₁ : g v = 1 := hgv.resolve_left hga
        rw [hv₁]
        have hvP : P v := ⟨hCD v ha (hUC v ha).1, Or.inr rfl⟩
        have hvW : Within G.graph P v v := .refl hvP
        have hconf {x : Fin G.n} (w : Within G.graph P v x) : x ∈ C v := by
          induction w with
          | refl => exact (hUC v ha).1
          | step w e hz ih =>
            by_contra hn
            rcases hexit _ _ ih hz.1 hn e with hr | hl
            · exact hvR hv₁ _ hr (.step w e hz)
            · have hcol := hLcol _ (hfL _ hl)
              exact hz.2.elim hcol.2 (havoid _ _ hcol.1 hbaseV)
        let σ := Equiv.swap (f v) 1
        let k (x : Fin G.n) := if Within G.graph P v x then σ (f x) else f x
        have hstay (x y : Fin G.n) (hy : y ∈ D) (e : G.graph.Adj x y)
            (wx : Within G.graph P v x) (wy : ¬ Within G.graph P v y) :
            σ (f y) = f y := by
          apply Equiv.swap_apply_of_ne_of_ne
          · intro he'
            exact wy (.step wx e ⟨hy, Or.inr he'⟩)
          · intro he'
            exact wy (.step wx e ⟨hy, Or.inl he'⟩)
        have hk : proper k := by
          intro x hx y hy e
          have hn := hf x hx y hy e
          have hσ : σ (f x) ≠ σ (f y) := fun he' => hn (σ.injective he')
          by_cases wx : Within G.graph P v x <;> by_cases wy : Within G.graph P v y
          · simpa only [k, if_pos wx, if_pos wy] using hσ
          · simpa only [k, if_pos wx, if_neg wy, hstay x y hy e wx wy] using hσ
          · simpa only [k, if_neg wx, if_pos wy, hstay y x hx e.symm wy wx] using hσ
          · simpa only [k, if_neg wx, if_neg wy] using hn
        refine ⟨k, ?_, ?_⟩
        · simp only [k, if_pos hvW, σ, Equiv.swap_apply_left]
        · intro x hx y hy e
          by_cases hy' : y ∈ C v
          · simpa only [if_pos hy'] using hk x (hCD v ha hx) y hy e
          · have wy : ¬ Within G.graph P v y := fun w => hy' (hconf w)
            have hey : k y = f y := if_neg wy
            simpa only [if_neg hy', hey] using hk x (hCD v ha hx) y hy e
      · subst a
        have hc' := hgc.resolve_left hga
        apply hswap (g c)
        intro x hx y hy hout e
        have hy' := hexit x y hx hy hout e
        refine ⟨havoid _ _ (hexitCol y hy') (Or.inr hfc), ?_⟩
        rcases hc' with hc₁ | hc₃
        · rw [hc₁]
          rcases hy' with hr | hl
          · exact (hcR hc₁ x hx y hr e).elim
          · exact (hLcol _ (hfL y hl)).2
        · rw [hc₃]
          rcases hy' with hr | hl
          · exact (hRcol _ (hfR y hr)).2
          · by_cases he' : y = z
            · rw [he', hfz]
              decide
            · exact (hcL x hx y (Finset.mem_erase.mpr ⟨he', hl⟩) e).elim
  have hGlue (K : ∀ a : Fin G.n, a ∈ U → Fin G.n → Fin 6)
      (hKa : ∀ a (ha : a ∈ U), K a ha a = N (g a))
      (hK : ∀ a (ha : a ∈ U), ∀ x ∈ C a, ∀ y ∈ D, G.graph.Adj x y →
        K a ha x ≠ if y ∈ C a then K a ha y else f y) :
      ∃ d : Fin G.n → Fin 6, proper d ∧ (∀ a ∈ U, d a = N (g a)) ∧
        ∀ x, (¬ ∃ a ∈ U, x ∈ C a) → d x = f x := by
    let d (x : Fin G.n) :=
      if h : ∃ a ∈ U, x ∈ C a then
        K (Classical.choose h) (Classical.choose_spec h).1 x
      else f x
    have hdIn (a : Fin G.n) (ha : a ∈ U) (x : Fin G.n) (hx : x ∈ C a) :
        d x = K a ha x := by
      have h : ∃ b ∈ U, x ∈ C b := ⟨a, ha, hx⟩
      unfold d
      rw [dif_pos h]
      have hs := Classical.choose_spec h
      have he : Classical.choose h = a := by
        by_contra hn
        exact (Finset.disjoint_left.mp (hsep _ hs.1 a ha hn).1) hs.2 hx
      subst a
      rfl
    have hdOut (x : Fin G.n) (hx : ¬ ∃ a ∈ U, x ∈ C a) : d x = f x :=
      dif_neg hx
    have hdEdge (x y : Fin G.n) (hy : y ∈ D) (e : G.graph.Adj x y)
        (a : Fin G.n) (ha : a ∈ U) (hx : x ∈ C a) : d x ≠ d y := by
      have hk := hK a ha x hx y hy e
      rw [hdIn a ha x hx]
      by_cases hya : y ∈ C a
      · rw [hdIn a ha y hya]
        simpa only [if_pos hya] using hk
      · have hyOut : ¬ ∃ b ∈ U, y ∈ C b := by
          rintro ⟨b, hb, hyb⟩
          by_cases hab : a = b
          · apply hya
            rwa [hab]
          · exact (hsep a ha b hb hab).2 x hx y hyb e
        rw [hdOut y hyOut]
        simpa only [if_neg hya] using hk
    refine ⟨d, ?_, ?_, hdOut⟩
    · intro x hx y hy e
      by_cases hxa : ∃ a ∈ U, x ∈ C a
      · obtain ⟨a, ha, hxa⟩ := hxa
        exact hdEdge x y hy e a ha hxa
      · by_cases hya : ∃ a ∈ U, y ∈ C a
        · obtain ⟨a, ha, hya⟩ := hya
          exact (hdEdge y x hx e.symm a ha hya).symm
        · rw [hdOut x hxa, hdOut y hya]
          exact hf x hx y hy e
    · intro a ha
      exact (hdIn a ha a (hUC a ha).1).trans (hKa a ha)
  obtain ⟨d, hdProper, hdU, hdOut⟩ :=
    hGlue (fun a ha => Classical.choose (hLocal a ha))
      (fun a ha => (Classical.choose_spec (hLocal a ha)).1)
      (fun a ha => (Classical.choose_spec (hLocal a ha)).2)
  have hdis (x : Fin G.n) (hx : x ∈ ({p,q,z,t} : Finset (Fin G.n)))
      (a : Fin G.n) (ha : a ∈ U) : x ≠ a := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    simp only [U, Finset.mem_insert, Finset.mem_singleton] at ha
    clear * - hnd hx ha
    simp [List.nodup_cons] at hnd
    rcases hx with he | he | he | he <;> subst x <;>
      rcases ha with he | he | he <;> subst a <;> tauto
  have hdFixed (x : Fin G.n) (hx : x ∈ ({p,q,z,t} : Finset (Fin G.n)))
      (hxT : x ∈ T) : d x = f x := by
    apply hdOut x
    rintro ⟨a, ha, hxa⟩
    apply hdis x hx a ha
    have hm := Finset.mem_inter.mpr ⟨hxa, hxT⟩
    rw [(hC a ha).1] at hm
    exact Finset.mem_singleton.mp hm
  have hlabels (x : Fin G.n) (hx : x ∈ T) :
      x = p ∨ x = q ∨ x = z ∨ x = t ∨ x = u ∨ x = v ∨ x = c := by
    rw [← hT] at hx
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hn1 : ¬ fresh 1 := fun h => h.1 rfl
  have hn2 : ¬ fresh 2 := fun h => h.2.1 rfl
  have hn3 : ¬ fresh 3 := fun h => h.2.2 rfl
  have hdN (x : Fin G.n) (hx : x ∈ T) : d x = N (g x) := by
    rcases hlabels x hx with he | he | he | he | he | he | he <;> subst x
    · rw [hdFixed p (by simp) hx, hfp, hgp, hNold 1 hn1]
    · rw [hdFixed q (by simp) hx, hfq, hgq, hNold 1 hn1]
    · rw [hdFixed z (by simp) hx, hfz, hgz, hNold 2 hn2]
    · rw [hdFixed t (by simp) hx, hft, hgt, hNold 3 hn3]
    · exact hdU u (by simp [U])
    · exact hdU v (by simp [U])
    · exact hdU c (by simp [U])
  have hnotFreshPair : ¬ (fresh (g v) ∧ fresh (g c)) := by
    rintro ⟨hv', hc'⟩
    rcases hspecial with he | he | he
    · exact hv'.1 he
    · exact hc'.1 he
    · exact hc'.2.2 he
  have hother (x : Fin G.n) (hx : x ∈ T) (hxf : fresh (g x)) (hxu : g x ≠ g u) :
      (x = v ∧ fresh (g v)) ∨ (x = c ∧ fresh (g c)) := by
    rcases hlabels x hx with he | he | he | he | he | he | he <;> subst x
    · exact (hxf.1 hgp).elim
    · exact (hxf.1 hgq).elim
    · exact (hxf.2.1 hgz).elim
    · exact (hxf.2.2 hgt).elim
    · exact (hxu rfl).elim
    · exact Or.inl ⟨rfl, hxf⟩
    · exact Or.inr ⟨rfl, hxf⟩
  refine ⟨d, hdProper, ?_⟩
  intro x hx y hy
  rw [hdN x hx, hdN y hy]
  refine ⟨?_, congrArg N⟩
  intro he
  by_cases hxf : fresh (g x)
  · have hyf : fresh (g y) := by
      apply (hNfresh (g y)).mp
      rw [← he]
      exact (hNfresh (g x)).mpr hxf
    by_cases hxu : g x = g u <;> by_cases hyu : g y = g u
    · exact hxu.trans hyu.symm
    · rw [hNzero _ hxf hxu, hNfive _ hyf hyu] at he
      exact ((by decide : (0 : Fin 6) ≠ 5) he).elim
    · rw [hNfive _ hxf hxu, hNzero _ hyf hyu] at he
      exact ((by decide : (5 : Fin 6) ≠ 0) he).elim
    · rcases hother x hx hxf hxu with ⟨ex, hv'⟩ | ⟨ex, hc'⟩ <;>
        rcases hother y hy hyf hyu with ⟨ey, hv''⟩ | ⟨ey, hc''⟩
      · exact congrArg g (ex.trans ey.symm)
      · exact (hnotFreshPair ⟨hv', hc''⟩).elim
      · exact (hnotFreshPair ⟨hv'', hc'⟩).elim
      · exact congrArg g (ex.trans ey.symm)
  · have hyf : ¬ fresh (g y) := by
      intro hyf
      apply hxf
      apply (hNfresh (g x)).mp
      rw [he]
      exact (hNfresh (g y)).mpr hyf
    simpa only [hNold _ hxf, hNold _ hyf] using he

end PaperFour.TransferTerminalPrescription

#print axioms PaperFour.TransferTerminalPrescription.transfer_terminal_prescription
