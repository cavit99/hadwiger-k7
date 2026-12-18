import PaperFour.TwoPairFixedPathExclusionCriticalSix
import PaperFour.SwitchOne
import PaperFour.ReachBlock

namespace PaperFour.ArrowTradeForcedSplitWithContact
open C21 C21.Graph Finset
open scoped Classical
theorem arrow_trade_forced_split_with_contact : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let C := fun (g : Fin G.n → Fin 6) => D.filter (fun w => Within G.graph (fun a => a ∈ D ∧ (g a = 1 ∨ g a = 4)) p w); let R := fun (g : Fin G.n → Fin 6) => (D \ C g).filter (fun w => Within G.graph (fun a => a ∈ D \ C g ∧ (g a = 3 ∨ g a = 4)) t w); SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → [p,q,z,t].Nodup → T = U ∪ {p,q,z,t} → Disjoint U {p,q,z,t} → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 2 → (¬ ∃ g, proper g ∧ (∀ u ∈ U, g u = 0) ∧ g p = 1 ∧ g q ∈ ({3,4,5} : Finset (Fin 6)) ∧ g z = 2 ∧ g t = 2) → (¬ ∃ g, proper g ∧ (∀ u ∈ U, g u = 0) ∧ g p = 1 ∧ g q = 1 ∧ g t = 1 ∧ g z = 2) → ∃ g, proper g ∧ (∀ u ∈ U, g u = 0) ∧ g p = 1 ∧ g q = 1 ∧ g z = 2 ∧ g t = 3 ∧ (∀ w ∈ D, f w = g w ∨ f w = Equiv.swap (2 : Fin 6) 3 (g w)) ∧ q ∈ C g ∧ (∃ a ∈ C g, ∃ b ∈ R g, G.graph.Adj a b) := by
  intro G T A B U p q z t f D proper C R
  intro hcrit hsep hcomp hA hnd hT hdis hcard hind hf hu hp hq hz ht hsplit hmerge
  let P (E : Finset (Fin G.n)) (h : Fin G.n → Fin 6) (i j : Fin 6) (w : Fin G.n) :=
    w ∈ E ∧ (h w = i ∨ h w = j)
  let K (E : Finset (Fin G.n)) (h : Fin G.n → Fin 6) (i j : Fin 6) (a : Fin G.n) :=
    E.filter (fun w => Within G.graph (P E h i j) a w)
  have k_iff (E : Finset (Fin G.n)) (h : Fin G.n → Fin 6) (i j : Fin 6)
      (a : Fin G.n) {w : Fin G.n} :
      w ∈ K E h i j a ↔ Within G.graph (P E h i j) a w := by
    change w ∈ E.filter _ ↔ _
    exact ⟨fun hw => (mem_filter.mp hw).2,
      fun hw => mem_filter.mpr ⟨hw.finish.1, hw⟩⟩
  have k_prop E h i j a {w} (hw : w ∈ K E h i j a) : P E h i j w :=
    ((k_iff E h i j a).mp hw).finish
  have k_avoid E h i j a {w} (hi : h w ≠ i) (hj : h w ≠ j) :
      w ∉ K E h i j a :=
    fun hw => (k_prop E h i j a hw).2.elim hi hj
  have k_closed E h i j a {x y} (hx : x ∈ K E h i j a)
      (e : G.graph.Adj x y) (hy : P E h i j y) : y ∈ K E h i j a :=
    (k_iff E h i j a).mpr (.step ((k_iff E h i j a).mp hx) e hy)
  have k_path E h i j a {w} (hw : Within G.graph (P E h i j) a w) :
      Within G.graph (fun v => v ∈ K E h i j a) a w := by
    induction hw with
    | refl ha => exact .refl ((k_iff E h i j a).mpr (.refl ha))
    | step path e hv ih =>
      exact .step ih e ((k_iff E h i j a).mpr (.step path e hv))
  have k_conn E h i j a :
      ∀ x ∈ K E h i j a, ∀ y ∈ K E h i j a,
        Within G.graph (fun v => v ∈ K E h i j a) x y := by
    intro x hx y hy
    exact (k_path E h i j a ((k_iff E h i j a).mp hx)).reverse.trans
      (k_path E h i j a ((k_iff E h i j a).mp hy))
  have trade (h : Fin G.n → Fin 6) (i j : Fin 6) (X : Finset (Fin G.n))
      (hh : proper h)
      (hc : ∀ x ∈ X, ∀ y ∈ D, G.graph.Adj x y → h y = i ∨ h y = j → y ∈ X) :
      ∃ h', proper h' ∧
        (∀ w ∈ X, h' w = Equiv.swap i j (h w)) ∧
        (∀ w ∉ X, h' w = h w) := by
    let h' := fun w => if w ∈ X then Equiv.swap i j (h w) else h w
    have hon (w) (hw : w ∈ X) : h' w = Equiv.swap i j (h w) := if_pos hw
    have hoff (w) (hw : w ∉ X) : h' w = h w := if_neg hw
    have hfix {x y} (hx : x ∈ X) (hyD : y ∈ D) (hy : y ∉ X)
        (e : G.graph.Adj x y) : Equiv.swap i j (h y) = h y :=
      Equiv.swap_apply_of_ne_of_ne
        (fun he => hy (hc x hx y hyD e (Or.inl he)))
        (fun he => hy (hc x hx y hyD e (Or.inr he)))
    refine ⟨h', ?_, hon, hoff⟩
    intro x hx y hy e
    have hne := hh x hx y hy e
    by_cases hxX : x ∈ X <;> by_cases hyX : y ∈ X
    · rw [hon x hxX, hon y hyX]
      exact fun he => hne ((Equiv.swap i j).injective he)
    · rw [hon x hxX, hoff y hyX, ← hfix hxX hy hyX e]
      exact fun he => hne ((Equiv.swap i j).injective he)
    · rw [hoff x hxX, hon y hyX, ← hfix hyX hx hxX e.symm]
      exact fun he => hne ((Equiv.swap i j).injective he)
    · rwa [hoff x hxX, hoff y hyX]
  have tcases (w : Fin G.n) (hw : w ∈ T) :
      w ∈ U ∨ w = p ∨ w = q ∨ w = z ∨ w = t := by
    rw [hT] at hw
    simpa only [mem_union, mem_insert, mem_singleton] using hw
  have hpT : p ∈ T := by rw [hT]; simp
  have hqT : q ∈ T := by rw [hT]; simp
  have hzT : z ∈ T := by rw [hT]; simp
  have htT : t ∈ T := by rw [hT]; simp
  have hpD : p ∈ D := mem_union_right A hpT
  have hqD : q ∈ D := mem_union_right A hqT
  have htD : t ∈ D := mem_union_right A htT
  have spare (j : Fin 6) (hj : j = 4 ∨ j = 5) :
      Within G.graph (P D f 1 j) p q := by
    have hj0 : (0 : Fin 6) ≠ j := by rcases hj with h | h <;> rw [h] <;> decide
    have hj2 : (2 : Fin 6) ≠ j := by rcases hj with h | h <;> rw [h] <;> decide
    by_contra hn
    let X := K D f 1 j q
    have hqX : q ∈ X := (k_iff D f 1 j q).mpr (.refl ⟨hqD, Or.inl hq⟩)
    have hpX : p ∉ X := fun hx => hn ((k_iff D f 1 j q).mp hx).reverse
    obtain ⟨g, hg, gon, goff⟩ := trade f 1 j X hf
      (fun x hx y hy e hyc => k_closed D f 1 j q hx e ⟨hy, hyc⟩)
    have hzero {w : Fin G.n} (hw : f w = 0) : w ∉ X :=
      k_avoid D f 1 j q (by rw [hw]; decide) (by rwa [hw])
    have htwo {w : Fin G.n} (hw : f w = 2) : w ∉ X :=
      k_avoid D f 1 j q (by rw [hw]; decide) (by rwa [hw])
    have gq : g q = j := by rw [gon q hqX, hq, Equiv.swap_apply_left]
    apply hsplit
    refine ⟨g, hg, fun u hmem => (goff u (hzero (hu u hmem))).trans (hu u hmem),
      (goff p hpX).trans hp, ?_, (goff z (htwo hz)).trans hz, (goff t (htwo ht)).trans ht⟩
    rw [gq]
    rcases hj with h | h <;> rw [h] <;> simp
  have path4 := spare 4 (Or.inl rfl)
  have path5 := spare 5 (Or.inr rfl)
  let X := K D f 1 4 p
  let Y := K D f 1 5 p
  let Z := K D f 2 3 t
  have hpX : p ∈ X := (k_iff D f 1 4 p).mpr (.refl ⟨hpD, Or.inl hp⟩)
  have hqX : q ∈ X := (k_iff D f 1 4 p).mpr path4
  have htZ : t ∈ Z := (k_iff D f 2 3 t).mpr (.refl ⟨htD, Or.inl ht⟩)
  have hXT : X ∩ T = {p, q} := by
    ext w
    constructor
    · intro hw
      have ⟨hx, hwt⟩ := mem_inter.mp hw
      have hc := (k_prop D f 1 4 p hx).2
      rcases tcases w hwt with h | h | h | h | h
      · exfalso
        rw [hu w h] at hc
        revert hc
        decide
      · simp [h]
      · simp [h]
      · exfalso
        rw [h, hz] at hc
        revert hc
        decide
      · exfalso
        rw [h, ht] at hc
        revert hc
        decide
    · intro hw
      simp only [mem_insert, mem_singleton] at hw
      rcases hw with h | h
      · rw [h]
        exact mem_inter.mpr ⟨hpX, hpT⟩
      · rw [h]
        exact mem_inter.mpr ⟨hqX, hqT⟩
  have hzZ : z ∉ Z := by
    intro hzin
    have hZT : Z ∩ T = {z, t} := by
      ext w
      constructor
      · intro hw
        have ⟨hwZ, hwt⟩ := mem_inter.mp hw
        have hc := (k_prop D f 2 3 t hwZ).2
        rcases tcases w hwt with h | h | h | h | h
        · exfalso
          rw [hu w h] at hc
          revert hc
          decide
        · exfalso
          rw [h, hp] at hc
          revert hc
          decide
        · exfalso
          rw [h, hq] at hc
          revert hc
          decide
        · simp [h]
        · simp [h]
      · intro hw
        simp only [mem_insert, mem_singleton] at hw
        rcases hw with h | h
        · rw [h]
          exact mem_inter.mpr ⟨hzin, hzT⟩
        · rw [h]
          exact mem_inter.mpr ⟨htZ, htT⟩
    have hsub : X ∪ Y ∪ Z ⊆ D :=
      union_subset
        (union_subset (fun _ hw => (k_prop D f 1 4 p hw).1)
          (fun _ hw => (k_prop D f 1 5 p hw).1))
        (fun _ hw => (k_prop D f 2 3 t hw).1)
    exact TwoPairFixedPathExclusionCriticalSix.two_pair_fixed_path_exclusion_critical_six
      G T A B U X Y Z p q z t f hcrit hsep hcomp hA hnd hT hdis hcard hind
      hf hu hp hq hz ht hsub hXT hZT (k_conn D f 1 4 p) (k_conn D f 2 3 t)
      (k_path D f 1 5 p path5) (fun _ hw => (k_prop D f 1 4 p hw).2)
      (fun _ hw => (k_prop D f 1 5 p hw).2) (fun _ hw => (k_prop D f 2 3 t hw).2)
  obtain ⟨g, hg, gon, goff⟩ := trade f 2 3 Z hf
    (fun x hx y hy e hc => k_closed D f 2 3 t hx e ⟨hy, hc⟩)
  have gkeep {w : Fin G.n} (hw : f w = 0 ∨ f w = 1 ∨ f w = 4) : g w = f w := by
    apply goff
    apply k_avoid D f 2 3 t <;>
      rcases hw with h | h | h <;> rw [h] <;> decide
  have gu (u) (hw : u ∈ U) : g u = 0 := (gkeep (Or.inl (hu u hw))).trans (hu u hw)
  have gp : g p = 1 := (gkeep (Or.inr (Or.inl hp))).trans hp
  have gq : g q = 1 := (gkeep (Or.inr (Or.inl hq))).trans hq
  have gz : g z = 2 := (goff z hzZ).trans hz
  have gt : g t = 3 := by rw [gon t htZ, ht, Equiv.swap_apply_left]
  have qC : q ∈ C g := by
    change q ∈ K D g 1 4 p
    apply (k_iff D g 1 4 p).mpr
    refine Within.mono (fun w hw => ?_) path4
    have he := gkeep (Or.inr hw.2)
    exact ⟨hw.1, he ▸ hw.2⟩
  refine ⟨g, hg, gu, gp, gq, gz, gt, ?_, qC, ?_⟩
  · intro w _
    by_cases hw : w ∈ Z
    · right
      rw [gon w hw]
      have hinv (i : Fin 6) : Equiv.swap (2 : Fin 6) 3 (Equiv.swap 2 3 i) = i := by
        fin_cases i <;> decide
      exact (hinv (f w)).symm
    · exact Or.inl (goff w hw).symm
  · by_contra hnone
    have cavoid {w : Fin G.n} (h1 : g w ≠ 1) (h4 : g w ≠ 4) : w ∉ C g :=
      k_avoid D g 1 4 p h1 h4
    have ravoid {w : Fin G.n} (h3 : g w ≠ 3) (h4 : g w ≠ 4) : w ∉ R g :=
      k_avoid (D \ C g) g 3 4 t h3 h4
    have pC : p ∈ C g := (k_iff D g 1 4 p).mpr (.refl ⟨hpD, Or.inl gp⟩)
    have uC (u) (hw : u ∈ U) : u ∉ C g :=
      cavoid (by rw [gu u hw]; decide) (by rw [gu u hw]; decide)
    have zC : z ∉ C g := cavoid (by rw [gz]; decide) (by rw [gz]; decide)
    have tC : t ∉ C g := cavoid (by rw [gt]; decide) (by rw [gt]; decide)
    have tR : t ∈ R g := (k_iff (D \ C g) g 3 4 t).mpr
      (.refl ⟨mem_sdiff.mpr ⟨htD, tC⟩, Or.inl gt⟩)
    have rdis {w : Fin G.n} (hw : w ∈ R g) : w ∉ C g :=
      (mem_sdiff.mp (k_prop (D \ C g) g 3 4 t hw).1).2
    obtain ⟨h, hh, hon, hoff⟩ := trade g 1 4 (C g) hg
      (fun x hx y hy e hc => k_closed D g 1 4 p hx e ⟨hy, hc⟩)
    obtain ⟨j, hj, jon, joff⟩ := trade h 3 4 (R g) hh (by
      intro x hx y hy e hc
      have hyC : y ∉ C g := fun hyC => hnone ⟨y, hyC, x, hx, e.symm⟩
      apply k_closed (D \ C g) g 3 4 t hx e
      exact ⟨mem_sdiff.mpr ⟨hy, hyC⟩, (hoff y hyC) ▸ hc⟩)
    have jp : j p = 4 := by rw [joff p (fun hw => rdis hw pC), hon p pC, gp,
      Equiv.swap_apply_left]
    have jq : j q = 4 := by rw [joff q (fun hw => rdis hw qC), hon q qC, gq,
      Equiv.swap_apply_left]
    have jt : j t = 4 := by rw [jon t tR, hoff t tC, gt, Equiv.swap_apply_left]
    have jz : j z = 2 := by
      have zR : z ∉ R g := ravoid (by rw [gz]; decide) (by rw [gz]; decide)
      rw [joff z zR, hoff z zC, gz]
    have ju (u) (hw : u ∈ U) : j u = 0 := by
      have uR : u ∉ R g := ravoid (by rw [gu u hw]; decide) (by rw [gu u hw]; decide)
      rw [joff u uR, hoff u (uC u hw), gu u hw]
    let k := fun w => Equiv.swap (1 : Fin 6) 4 (j w)
    apply hmerge
    refine ⟨k, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro a ha b hb e he
      exact hj a ha b hb e ((Equiv.swap (1 : Fin 6) 4).injective he)
    · intro u hw
      change Equiv.swap (1 : Fin 6) 4 (j u) = 0
      rw [ju u hw]
      decide
    · change Equiv.swap (1 : Fin 6) 4 (j p) = 1
      rw [jp, Equiv.swap_apply_right]
    · change Equiv.swap (1 : Fin 6) 4 (j q) = 1
      rw [jq, Equiv.swap_apply_right]
    · change Equiv.swap (1 : Fin 6) 4 (j t) = 1
      rw [jt, Equiv.swap_apply_right]
    · change Equiv.swap (1 : Fin 6) 4 (j z) = 2
      rw [jz]
      decide

end PaperFour.ArrowTradeForcedSplitWithContact

#print axioms PaperFour.ArrowTradeForcedSplitWithContact.arrow_trade_forced_split_with_contact
