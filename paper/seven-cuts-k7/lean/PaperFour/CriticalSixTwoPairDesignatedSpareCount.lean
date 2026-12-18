import PaperFour.TwoPairFixedPathExclusionCriticalSix
import PaperFour.PairRuleColourableFromSameColourInterchanges
import PaperFour.TwoPairSeeingBothReversalObstruction
import PaperFour.Cuts
import PaperFour.SmallCutOrder
import PaperFour.SwitchOne

namespace PaperFour.CriticalSixTwoPairDesignatedSpareCount
open C21 C21.Graph Finset
open scoped Classical
private theorem designated_mem_boundary (G : Graph) (X : Finset (Fin G.n))
    (v : Fin G.n) :
    v ∈ G.boundary X ↔ v ∉ X ∧ ∃ x ∈ X, G.graph.Adj x v := by
  change v ∈ vertexBoundary G.graph X ↔ _
  exact mem_vertexBoundary G.graph X v
private theorem designated_cut_links (G : Graph) (T A B Z : Finset (Fin G.n))
    (hk : KConnected 7 G) (hsep : G.Separated A B)
    (hT : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hcard : T.card = 7) (hZT : Z ⊆ T) :
    ∀ x ∈ T \ Z, ∀ y ∈ T \ Z,
      Within G.graph (fun w => w ∈ (A ∪ T) \ Z) x y := by
  classical
  have hcut : Cut G T := by
    obtain ⟨b, hb⟩ := hB
    refine ⟨A, hA, Finset.disjoint_left.mpr ?_, ?_, b, ?_, ?_⟩
    · intro v hv ht
      exact ((hT v).mp ht).1 hv
    · intro v hv
      obtain ⟨hva, a, ha, e⟩ := (designated_mem_boundary G A v).mp hv
      exact (hT v).mpr ⟨hva, fun hvb => hsep.2 a ha v hvb e⟩
    · exact fun ha => (Finset.disjoint_left.mp hsep.1) ha hb
    · exact fun ht => ((hT b).mp ht).2 hb
  have hmin : ∀ X ⊂ T, ¬ Cut G X := by
    intro X hXT hc
    obtain ⟨Y, hY, _, hYX, b, hbY, hbX⟩ := hc
    have hYb : G.Separated Y ({b} : Finset (Fin G.n)) := by
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro w hw hwb
        have he : w = b := Finset.mem_singleton.mp hwb
        rw [he] at hw
        exact hbY hw
      · intro w hw v hv e
        have he : v = b := Finset.mem_singleton.mp hv
        rw [he] at e
        exact hbX (hYX ((designated_mem_boundary G Y b).mpr ⟨hbY, w, hw, e⟩))
    have hlarge := hk.2 Y {b} hY (Finset.singleton_nonempty b) hYb
    have hle := Finset.card_le_card hYX
    have hlt := Finset.card_lt_card hXT
    omega
  obtain ⟨a, ha⟩ := hA
  have haT : a ∉ T := fun ht => ((hT a).mp ht).1 ha
  obtain ⟨C, hC, hbd⟩ := Cuts.full_boundary G T hcut hmin a haT
  have hin {w : Fin G.n} (hw : w ∈ A) : w ∈ (A ∪ T) \ Z :=
    Finset.mem_sdiff.mpr
      ⟨Finset.mem_union.mpr (Or.inl hw), fun hz => ((hT w).mp (hZT hz)).1 hw⟩
  have hstep {x y : Fin G.n} (hx : x ∈ A) (e : G.graph.Adj x y)
      (hy : y ∉ T) : y ∈ A := by
    by_contra hyA
    have hyB : y ∈ B := by
      by_contra hyB
      exact hy ((hT y).mpr ⟨hyA, hyB⟩)
    exact hsep.2 x hx y hyB e
  have hlift (w : Fin G.n) (r : Within G.graph (fun v => v ∉ T) a w) :
      w ∈ A ∧ Within G.graph (fun v => v ∈ (A ∪ T) \ Z) a w := by
    induction r with
    | refl _ => exact ⟨ha, .refl (hin ha)⟩
    | step _ e hv ih =>
        have hvA := hstep ih.1 e hv
        exact ⟨hvA, .step ih.2 e (hin hvA)⟩
  have hattach (v : Fin G.n) (hv : v ∈ T \ Z) :
      Within G.graph (fun w => w ∈ (A ∪ T) \ Z) a v := by
    obtain ⟨hvT, hvZ⟩ := Finset.mem_sdiff.mp hv
    have hvc : v ∈ G.boundary C := by simpa only [hbd] using hvT
    obtain ⟨_, w, hw, e⟩ := (designated_mem_boundary G C v).mp hvc
    exact .step (hlift w ((hC w).mp hw)).2 e
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hvT), hvZ⟩)
  intro x hx y hy
  exact (hattach x hx).reverse.trans (hattach y hy)
private theorem designated_path_region (G : Graph) (H T : Finset (Fin G.n))
    (f : Fin G.n → Fin 6) (a b : Fin G.n) (i j : Fin 6)
    (ha : a ∈ T) (hb : b ∈ T)
    (r : Within G.graph (fun w => w ∈ H ∧ (f w = i ∨ f w = j)) a b)
    (honly : ∀ w ∈ T, f w = i ∨ f w = j → w = a ∨ w = b) :
    ∃ R : Finset (Fin G.n), R ⊆ H ∧ R ∩ T = {a, b} ∧
      (∀ x ∈ R, ∀ y ∈ R, Within G.graph (fun w => w ∈ R) x y) ∧
      Within G.graph (fun w => w ∈ R) a b ∧
      ∀ w ∈ R, f w = i ∨ f w = j := by
  classical
  let P := fun w => w ∈ H ∧ (f w = i ∨ f w = j)
  let R := Finset.univ.filter (fun w => Within G.graph P a w)
  have hm (w : Fin G.n) : w ∈ R ↔ Within G.graph P a w := by simp [R]
  have hlift (w : Fin G.n) (s : Within G.graph P a w) :
      Within G.graph (fun v => v ∈ R) a w := by
    induction s with
    | refl h => exact .refl ((hm _).mpr (.refl h))
    | step s e hv ih => exact .step ih e ((hm _).mpr (.step s e hv))
  refine ⟨R, fun w hw => ((hm w).mp hw).finish.1, ?_, ?_, hlift b r,
    fun w hw => ((hm w).mp hw).finish.2⟩
  · ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, ht⟩
      exact honly w ht ((hm w).mp hw).finish.2
    · rintro (e | e)
      · rw [e]
        exact ⟨(hm a).mpr (.refl r.start), ha⟩
      · rw [e]
        exact ⟨(hm b).mpr r, hb⟩
  · intro x hx y hy
    exact (hlift x ((hm x).mp hx)).reverse.trans (hlift y ((hm y).mp hy))
private theorem designated_spare_relabel (i j k : Fin 6)
    (hi : i ∈ ({3, 4, 5} : Finset (Fin 6)))
    (hj : j ∈ ({3, 4, 5} : Finset (Fin 6)))
    (hk : k ∈ ({3, 4, 5} : Finset (Fin 6)))
    (hn : [i, j, k].Nodup) :
    ∃ σ : Equiv.Perm (Fin 6),
      σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2 ∧ σ i = 4 ∧ σ j = 5 ∧ σ k = 3 := by
  have hsp (x : Fin 6) (hx : x ∈ ({3, 4, 5} : Finset (Fin 6))) :
      x ≠ 0 ∧ x ≠ 1 ∧ x ≠ 2 := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> decide
  obtain ⟨hi0, hi1, hi2⟩ := hsp i hi
  obtain ⟨hj0, hj1, hj2⟩ := hsp j hj
  obtain ⟨hk0, hk1, hk2⟩ := hsp k hk
  have hni := (List.nodup_cons.mp hn).1
  have hnj := (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1
  have hij : i ≠ j := fun e => hni (by simp [e])
  have hik : i ≠ k := fun e => hni (by simp [e])
  have hjk : j ≠ k := fun e => hnj (by simp [e])
  let α := Equiv.swap i 4
  let β := Equiv.swap (α j) 5
  let σ := α.trans β
  have hai : α i = 4 := by simp [α]
  have haj : α j ≠ 4 := fun e => hij (α.injective (hai.trans e.symm))
  have hσi : σ i = 4 := by
    change β (α i) = 4
    rw [hai]
    exact Equiv.swap_apply_of_ne_of_ne haj.symm (by decide)
  have hσj : σ j = 5 := by
    change Equiv.swap (α j) 5 (α j) = 5
    simp
  have hfix (x : Fin 6) (hxi : x ≠ i) (hxj : x ≠ j) (hx4 : x ≠ 4) (hx5 : x ≠ 5) :
      σ x = x := by
    have hax : α x = x := Equiv.swap_apply_of_ne_of_ne hxi hx4
    have hxaj : x ≠ α j := fun e => hxj (α.injective (hax.trans e))
    change β (α x) = x
    rw [hax]
    exact Equiv.swap_apply_of_ne_of_ne hxaj hx5
  have h0 := hfix 0 hi0.symm hj0.symm (by decide) (by decide)
  have h1 := hfix 1 hi1.symm hj1.symm (by decide) (by decide)
  have h2 := hfix 2 hi2.symm hj2.symm (by decide) (by decide)
  refine ⟨σ, h0, h1, h2, hσi, hσj, ?_⟩
  have hlast : ∀ x : Fin 6, x ≠ 0 → x ≠ 1 → x ≠ 2 → x ≠ 4 → x ≠ 5 → x = 3 := by
    decide
  exact hlast (σ k)
    (fun e => hk0 (σ.injective (e.trans h0.symm)))
    (fun e => hk1 (σ.injective (e.trans h1.symm)))
    (fun e => hk2 (σ.injective (e.trans h2.symm)))
    (fun e => hik (σ.injective (hσi.trans e.symm)))
    (fun e => hjk (σ.injective (hσj.trans e.symm)))
theorem critical_six_two_pair_designated_spare_count : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let H := A ∪ T; let S := ({3,4,5} : Finset (Fin 6)); let link := fun (i j : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ H ∧ (f w = i ∨ f w = j)) a b; SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → B.Nonempty → T.card = 7 → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ a ∈ H, ∀ b ∈ H, G.graph.Adj a b → f a ≠ f b) → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 2 → (G.graph.Adj p z ∨ G.graph.Adj q z) → (G.graph.Adj p t ∨ G.graph.Adj q t) → 2 ≤ (S.filter (fun i => ¬ link 1 i p q)).card := by
  classical
  intro G T A B U p q z t f
  dsimp only
  intro hc hk hsep hT hA hB hcard hnd hTU hUW hU hind hf hfu hfp hfq hfz hft hz ht
  let H := A ∪ T
  let J : Finset (Fin 6) := {3, 4, 5}
  let W : Finset (Fin G.n) := {p, q, z, t}
  let link := fun (g : Fin G.n → Fin 6) (i j : Fin 6) (a b : Fin G.n) =>
    Within G.graph (fun w => w ∈ H ∧ (g w = i ∨ g w = j)) a b
  change 2 ≤ (J.filter (fun i => ¬ link f 1 i p q)).card
  change T = U ∪ W at hTU
  change Disjoint U W at hUW
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hzW : z ∈ W := by simp [W]
  have htW : t ∈ W := by simp [W]
  have hUT : U ⊆ T := by
    intro w hw
    rw [hTU]
    exact Finset.mem_union.mpr (Or.inl hw)
  have hWT : W ⊆ T := by
    intro w hw
    rw [hTU]
    exact Finset.mem_union.mpr (Or.inr hw)
  have hparts (w : Fin G.n) (hw : w ∈ T) :
      w ∈ U ∨ w = p ∨ w = q ∨ w = z ∨ w = t := by
    rw [hTU] at hw
    simpa only [W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hw
  have bad {g : Fin G.n → Fin 6} {w : Fin G.n} {c i j : Fin 6}
      (e : g w = c) (hi : c ≠ i) (hj : c ≠ j) :
      ¬ (g w = i ∨ g w = j) := by
    rw [e]
    exact fun h => h.elim hi hj
  have ponly {g : Fin G.n → Fin 6} {i : Fin 6}
      (gu : ∀ u ∈ U, g u = 0) (hi : 0 ≠ i)
      (gz : ¬ (g z = 1 ∨ g z = i)) (gt : ¬ (g t = 1 ∨ g t = i)) :
      ∀ w ∈ T, g w = 1 ∨ g w = i → w = p ∨ w = q := by
    intro w hw hwc
    rcases hparts w hw with hu | ep | eq | ez | et
    · exact (bad (gu w hu) (by decide) hi hwc).elim
    · exact Or.inl ep
    · exact Or.inr eq
    · rw [ez] at hwc
      exact (gz hwc).elim
    · rw [et] at hwc
      exact (gt hwc).elim
  have hex : ∀ i ∈ J, ∀ j ∈ J, ∀ k ∈ J, [i, j, k].Nodup →
      link f 1 i p q → link f 1 j p q → ¬ link f 2 k z t := by
    intro i hi j hj k hk' hn ri rj rk
    obtain ⟨σ, s0, s1, s2, si, sj, sk⟩ := designated_spare_relabel i j k hi hj hk' hn
    let F : Fin G.n → Fin 6 := fun w => σ (f w)
    have hF (a : Fin G.n) (ha : a ∈ H) (b : Fin G.n) (hb : b ∈ H)
        (e : G.graph.Adj a b) : F a ≠ F b := fun he => hf a ha b hb e (σ.injective he)
    have Fu (u : Fin G.n) (hu : u ∈ U) : F u = 0 :=
      (congrArg (fun x => σ x) (hfu u hu)).trans s0
    have Fp : F p = 1 := (congrArg (fun x => σ x) hfp).trans s1
    have Fq : F q = 1 := (congrArg (fun x => σ x) hfq).trans s1
    have Fz : F z = 2 := (congrArg (fun x => σ x) hfz).trans s2
    have Ft : F t = 2 := (congrArg (fun x => σ x) hft).trans s2
    have lift {a b : Fin G.n} {c d c' d' : Fin 6}
        (ec : σ c = c') (ed : σ d = d') (r : link f c d a b) : link F c' d' a b :=
      r.mono (fun _ hw => ⟨hw.1, hw.2.imp
        (fun e => (congrArg (fun x => σ x) e).trans ec)
        (fun e => (congrArg (fun x => σ x) e).trans ed)⟩)
    have qonly (w : Fin G.n) (hw : w ∈ T) (hwc : F w = 2 ∨ F w = 3) :
        w = z ∨ w = t := by
      rcases hparts w hw with hu | ep | eq | ez | et
      · exact (bad (Fu w hu) (by decide) (by decide) hwc).elim
      · rw [ep] at hwc
        exact (bad Fp (by decide) (by decide) hwc).elim
      · rw [eq] at hwc
        exact (bad Fq (by decide) (by decide) hwc).elim
      · exact Or.inl ez
      · exact Or.inr et
    obtain ⟨R, hRH, hRT, hRc, _, hRf⟩ :=
      designated_path_region G H T F p q 1 4 (hWT hpW) (hWT hqW) (lift s1 si ri)
        (ponly Fu (by decide) (bad Fz (by decide) (by decide)) (bad Ft (by decide) (by decide)))
    obtain ⟨S, hSH, _, _, hSc, hSf⟩ :=
      designated_path_region G H T F p q 1 5 (hWT hpW) (hWT hqW) (lift s1 sj rj)
        (ponly Fu (by decide) (bad Fz (by decide) (by decide)) (bad Ft (by decide) (by decide)))
    obtain ⟨L, hLH, hLT, hLc, _, hLf⟩ :=
      designated_path_region G H T F z t 2 3 (hWT hzW) (hWT htW) (lift s2 sk rk) qonly
    exact TwoPairFixedPathExclusionCriticalSix.two_pair_fixed_path_exclusion_critical_six
      G T A B U R S L p q z t F hc hsep hT hA hnd hTU hUW hU hind hF Fu
      Fp Fq Fz Ft (Finset.union_subset (Finset.union_subset hRH hSH) hLH)
      hRT hLT hRc hLc hSc hRf hSf hLf
  rcases TwoPairSeeingBothReversalObstruction.two_pair_seeing_both_reversal_obstruction
      G A T U p q z t f hnd hTU hUW hf hfu hfp hfq hfz hft hz ht hex with
    hcount | ⟨g, h, hg, hh, hgu, hgp, hgq, hgz, hgt, r4, r5, hhz, hht, hswap⟩
  · exact hcount
  · exfalso
    obtain ⟨R, hRH, hRT, hRc, _, hRf⟩ :=
      designated_path_region G H T g p q 1 4 (hWT hpW) (hWT hqW) r4
        (ponly hgu (by decide) (bad hgz (by decide) (by decide)) (bad hgt (by decide) (by decide)))
    obtain ⟨S, hSH, _, _, hSc, hSf⟩ :=
      designated_path_region G H T g p q 1 5 (hWT hpW) (hWT hqW) r5
        (ponly hgu (by decide) (bad hgz (by decide) (by decide)) (bad hgt (by decide) (by decide)))
    let Z : Finset (Fin G.n) := {z, t}
    have hZW : Z ⊆ W := by
      intro w hw
      simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with e | e
      · rw [e]
        exact hzW
      · rw [e]
        exact htW
    have hpZ : p ∉ Z := by
      intro hp
      apply (List.nodup_cons.mp hnd).1
      simp only [Z, Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with e | e <;> simp [e]
    have huconn (u : Fin G.n) (hu : u ∈ U) :
        Within G.graph (fun w => w ∈ H \ Z) u p :=
      designated_cut_links G T A B Z hk hsep hT hA hB hcard
        (fun _ hw => hWT (hZW hw))
        u (Finset.mem_sdiff.mpr
          ⟨hUT hu, fun hw => Finset.disjoint_left.mp hUW hu (hZW hw)⟩)
        p (Finset.mem_sdiff.mpr ⟨hWT hpW, hpZ⟩)
    have hchoices : ∀ i j : Fin 6, i ∈ ({1, 2, 3} : Finset (Fin 6)) →
        j ∈ ({1, 2, 3} : Finset (Fin 6)) → i < j →
        (i = 1 ∧ j = 2) ∨ (i = 1 ∧ j = 3) ∨ (i = 2 ∧ j = 3) := by
      decide
    have hcolor : G.graph.Colorable 6 := by
      refine PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
        G T A B U R S p q z t g hc hsep hT hA hnd hTU hUW hU hind hg hgu
        hgp hgq hgz hgt (Finset.union_subset hRH hSH) hRT hRc hSc hRf hSf huconn ?_
      intro i hi j hj hij hn
      rcases hchoices i j hi hj hij with ⟨ei, ej⟩ | ⟨ei, ej⟩ | ⟨ei, ej⟩
      · subst i
        subst j
        rcases hz with e | e
        · exact (hn p hpW z hzW hgp hgz e).elim
        · exact (hn q hqW z hzW hgq hgz e).elim
      · subst i
        subst j
        rcases ht with e | e
        · exact (hn p hpW t htW hgp hgt e).elim
        · exact (hn q hqW t htW hgq hgt e).elim
      · subst i
        subst j
        refine ⟨h, hh, hswap, ?_⟩
        intro w hw hwc
        simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with ep | eq | ez | et
        · rw [ep] at hwc
          exact (bad hgp (by decide) (by decide) hwc).elim
        · rw [eq] at hwc
          exact (bad hgq (by decide) (by decide) hwc).elim
        · rw [ez]
          exact hhz
        · rw [et]
          exact hht
    have hc' := (C21.Graph.critical_iff_paper2 G).mp ((SevenColour.six_critical G).mp hc)
    first
    | exact hc'.1 hcolor
    | exact hc.1 hcolor
    | cases hc' <;> solve_by_elim
    | unfold Paper2.MinorMinimalNonSixColourable at hc'
      aesop

end PaperFour.CriticalSixTwoPairDesignatedSpareCount

#print axioms PaperFour.CriticalSixTwoPairDesignatedSpareCount.critical_six_two_pair_designated_spare_count
