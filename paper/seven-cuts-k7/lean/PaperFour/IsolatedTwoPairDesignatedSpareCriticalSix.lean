import PaperFour.PairRuleColourableFromSameColourInterchanges
import PaperFour.TwoPairFixedPathExclusionCriticalSix
import PaperFour.SwitchOne
import PaperFour.SideBoundary

namespace PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix
open C21 C21.Graph Finset
open scoped Classical
private theorem designated_spare_of_two_pq_links
    (G : Graph) (T A B U : Finset (Fin G.n))
    (p q z t : Fin G.n) (f : Fin G.n → Fin 6) :
    let D := A ∪ T
    let W : Finset (Fin G.n) := {p, q, z, t}
    let link := fun (i j : Fin 6) (a b : Fin G.n) =>
      Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b
    SevenColour.CriticalAt 6 G →
    G.Separated A B →
    (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    A.Nonempty →
    [p, q, z, t].Nodup →
    T = U ∪ W →
    Disjoint U W →
    U.card = 3 →
    (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) →
    (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) →
    (∀ u ∈ U, f u = 0) →
    f p = 1 → f q = 1 → f z = 2 → f t = 2 →
    link 1 4 p q → link 1 5 p q →
    ∃ i ∈ ({3, 4, 5} : Finset (Fin 6)), ¬ link 2 i z t := by
  classical
  intro D W link hcrit hsep hpart hA hnodup hT hdisj hcard hind
    hproper hU hp hq hz ht h14 h15
  refine ⟨3, by simp, ?_⟩
  intro h23
  let C (i j : Fin 6) (a : Fin G.n) : Finset (Fin G.n) :=
    D.filter (fun w => link i j a w)
  have memC (i j : Fin 6) (a w : Fin G.n) :
      w ∈ C i j a ↔ link i j a w := by
    change w ∈ D.filter (fun v => link i j a v) ↔ link i j a w
    rw [Finset.mem_filter]
    exact ⟨fun h => h.2, fun h => ⟨(Within.finish h).1, h⟩⟩
  have hpath (i j : Fin 6) (a b : Fin G.n) (h : link i j a b) :
      Within G.graph (fun w => w ∈ C i j a) a b := by
    change Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b at h
    induction h with
    | refl ha =>
        exact Within.refl ((memC i j a a).2 (Within.refl ha))
    | step path adj hw ih =>
        exact Within.step ih adj ((memC i j a _).2 (Within.step path adj hw))
  have hconn (i j : Fin 6) (a : Fin G.n) :
      ∀ x ∈ C i j a, ∀ y ∈ C i j a,
        Within G.graph (fun w => w ∈ C i j a) x y := by
    intro x hx y hy
    exact (hpath i j a x ((memC i j a x).1 hx)).reverse.trans
      (hpath i j a y ((memC i j a y).1 hy))
  have hsubset (i j : Fin 6) (a : Fin G.n) : C i j a ⊆ D := by
    intro w hw
    exact (Within.finish ((memC i j a w).1 hw)).1
  have hcolour (i j : Fin 6) (a : Fin G.n) :
      ∀ w ∈ C i j a, f w = i ∨ f w = j := by
    intro w hw
    exact (Within.finish ((memC i j a w).1 hw)).2
  have hterminal (i j : Fin 6) (a b : Fin G.n)
      (ha : a ∈ T) (hb : b ∈ T) (hab : link i j a b)
      (honly : ∀ w ∈ T, (f w = i ∨ f w = j) → w = a ∨ w = b) :
      C i j a ∩ T = {a, b} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hw, hwT⟩
      exact honly w hwT (hcolour i j a w hw)
    · rintro (hwa | hwb)
      · rw [hwa]
        have hstart := Within.start
          (show Within G.graph (fun v => v ∈ D ∧ (f v = i ∨ f v = j)) a b from hab)
        have haa : link i j a a := by
          change Within G.graph (fun v => v ∈ D ∧ (f v = i ∨ f v = j)) a a
          constructor
          exact hstart
        exact ⟨(memC i j a a).2 haa, ha⟩
      · rw [hwb]
        exact ⟨(memC i j a b).2 hab, hb⟩
  have hpT : p ∈ T := by simp [hT, W]
  have hqT : q ∈ T := by simp [hT, W]
  have hzT : z ∈ T := by simp [hT, W]
  have htT : t ∈ T := by simp [hT, W]
  have hcases (w : Fin G.n) (hw : w ∈ T) :
      w ∈ U ∨ w = p ∨ w = q ∨ w = z ∨ w = t := by
    simpa only [hT, W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] using hw
  have hR : C 1 4 p ∩ T = {p, q} := by
    refine hterminal 1 4 p q hpT hqT h14 ?_
    intro w hw hc
    rcases hcases w hw with hu | hwp | hwq | hwz | hwt
    · rw [hU w hu] at hc
      exact False.elim ((show ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 4) by decide) hc)
    · exact Or.inl hwp
    · exact Or.inr hwq
    · rw [hwz, hz] at hc
      exact False.elim ((show ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 4) by decide) hc)
    · rw [hwt, ht] at hc
      exact False.elim ((show ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 4) by decide) hc)
  have hL : C 2 3 z ∩ T = {z, t} := by
    refine hterminal 2 3 z t hzT htT h23 ?_
    intro w hw hc
    rcases hcases w hw with hu | hwp | hwq | hwz | hwt
    · rw [hU w hu] at hc
      exact False.elim ((show ¬ ((0 : Fin 6) = 2 ∨ (0 : Fin 6) = 3) by decide) hc)
    · rw [hwp, hp] at hc
      exact False.elim ((show ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3) by decide) hc)
    · rw [hwq, hq] at hc
      exact False.elim ((show ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3) by decide) hc)
    · exact Or.inl hwz
    · exact Or.inr hwt
  have hsub : C 1 4 p ∪ C 1 5 p ∪ C 2 3 z ⊆ D :=
    Finset.union_subset (Finset.union_subset (hsubset 1 4 p) (hsubset 1 5 p))
      (hsubset 2 3 z)
  exact TwoPairFixedPathExclusionCriticalSix.two_pair_fixed_path_exclusion_critical_six
    G T A B U (C 1 4 p) (C 1 5 p) (C 2 3 z) p q z t f
    hcrit hsep hpart hA hnodup hT hdisj hcard hind hproper hU hp hq hz ht
    hsub hR hL (hconn 1 4 p) (hconn 2 3 z) (hpath 1 5 p q h15)
    (hcolour 1 4 p) (hcolour 1 5 p) (hcolour 2 3 z)
private theorem split_pq_preserving_other_spare_links
    (G : Graph) (D U : Finset (Fin G.n))
    (p q z t : Fin G.n) (f : Fin G.n → Fin 6) (i : Fin 6) :
    let link := fun (c : Fin G.n → Fin 6) (a b : Fin 6) (x y : Fin G.n) =>
      Within G.graph (fun w => w ∈ D ∧ (c w = a ∨ c w = b)) x y
    i ∈ ({3, 4, 5} : Finset (Fin 6)) →
    p ∈ D → q ∈ D → z ∈ D → t ∈ D → U ⊆ D → z ≠ t →
    (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) →
    (∀ u ∈ U, f u = 0) →
    f p = 1 → f q = 1 → f z = 2 → f t = 2 →
    ¬ link f 1 i p q → link f 2 i z t →
    ∃ g : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b) ∧
      (∀ u ∈ U, g u = 0) ∧
      g p = i ∧ g q = 1 ∧ g z = 2 ∧ g t = 2 ∧
      ¬ link g i 1 p q ∧
      (∀ j ∈ ({3, 4, 5} : Finset (Fin 6)), j ≠ i →
        link f 2 j z t → link g 2 j z t) := by
  classical
  intro link hi hpD hqD hzD htD hUD hzt hf hfU hp hq hz ht hsplit hjoin
  have spare_cases (j : Fin 6) (hj : j ∈ ({3, 4, 5} : Finset (Fin 6))) :
      j = 3 ∨ j = 4 ∨ j = 5 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
  have spare_ne_one (j : Fin 6) (hj : j ∈ ({3, 4, 5} : Finset (Fin 6))) :
      j ≠ 1 := by
    rcases spare_cases j hj with h | h | h <;> rw [h] <;> decide
  have hi0 : i ≠ 0 := by
    rcases spare_cases i hi with h | h | h <;> rw [h] <;> decide
  have hi1 : i ≠ 1 := spare_ne_one i hi
  have hi2 : i ≠ 2 := by
    rcases spare_cases i hi with h | h | h <;> rw [h] <;> decide
  have hvertex : ∃ v ∈ D, f v = i := by
    by_cases h : ∃ v ∈ D, f v = i
    · exact h
    · exfalso
      have hstay (b : Fin G.n) (hb : link f 2 i z b) : z = b := by
        change Within G.graph (fun w => w ∈ D ∧ (f w = 2 ∨ f w = i)) z b at hb
        induction hb with
        | refl => rfl
        | step path adj hw ih =>
            have hw2 := hw.2.resolve_right (fun he => h ⟨_, hw.1, he⟩)
            rw [← ih] at adj
            exact False.elim (hf z hzD _ hw.1 adj (hz.trans hw2.symm))
      exact hzt (hstay t hjoin)
  obtain ⟨v, hvD, hv⟩ := hvertex
  have hpv : f p ≠ f v := by
    rw [hp, hv]
    exact hi1.symm
  obtain ⟨g, hg, hon, hoff⟩ := SwitchOne.switch_one G D f p v hpD hvD hpv hf
  rw [hp, hv] at hon hoff
  have hfix (w : Fin G.n) (hw : w ∈ D) (hn : ¬ (f w = 1 ∨ f w = i)) :
      g w = f w := by
    apply hoff w hw
    intro hpath
    exact hn (Within.finish hpath).2
  have hpPath : link f 1 i p p := by
    change Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = i)) p p
    exact Within.refl ⟨hpD, Or.inl hp⟩
  have hgp : g p = i := by
    rw [hon p hpD hpPath, hp]
    simp
  have hgq : g q = 1 := (hoff q hqD hsplit).trans hq
  have hfixTwo (w : Fin G.n) (hw : w ∈ D) (hw2 : f w = 2) : g w = 2 := by
    refine (hfix w hw ?_).trans hw2
    rw [hw2]
    exact fun h => h.elim (by decide : (2 : Fin 6) ≠ 1) hi2.symm
  have hgU (u : Fin G.n) (hu : u ∈ U) : g u = 0 := by
    refine (hfix u (hUD hu) ?_).trans (hfU u hu)
    rw [hfU u hu]
    exact fun h => h.elim (by decide : (0 : Fin 6) ≠ 1) hi0.symm
  have hback (w : Fin G.n) (hw : w ∈ D) (hc : g w = i ∨ g w = 1) :
      f w = 1 ∨ f w = i := by
    by_cases hpath : link f 1 i p w
    · have hfinish := Within.finish
        (show Within G.graph (fun x => x ∈ D ∧ (f x = 1 ∨ f x = i)) p w from hpath)
      exact hfinish.2
    · rw [hoff w hw hpath] at hc
      exact hc.elim Or.inr Or.inl
  refine ⟨g, hg, hgU, hgp, hgq, hfixTwo z hzD hz, hfixTwo t htD ht, ?_, ?_⟩
  · intro hpath
    apply hsplit
    refine Within.mono (fun w hw => ⟨hw.1, hback w hw.1 hw.2⟩) hpath
  · intro j hj hji hpath
    have hj1 := spare_ne_one j hj
    refine Within.mono (fun w hw => ?_) hpath
    have hsame : g w = f w := by
      refine hfix w hw.1 ?_
      rcases hw.2 with hw2 | hwj
      · rw [hw2]
        exact fun h => h.elim (by decide : (2 : Fin 6) ≠ 1) hi2.symm
      · rw [hwj]
        exact fun h => h.elim hj1 hji
    exact ⟨hw.1, by simpa only [hsame] using hw.2⟩
private theorem split_configuration_of_all_zt_links
    (G : Graph) (T A B U : Finset (Fin G.n))
    (p q z t : Fin G.n) (f : Fin G.n → Fin 6) :
    let D := A ∪ T
    let W : Finset (Fin G.n) := {p, q, z, t}
    let spare : Finset (Fin 6) := {3, 4, 5}
    let link := fun (c : Fin G.n → Fin 6) (a b : Fin 6) (x y : Fin G.n) =>
      Within G.graph (fun w => w ∈ D ∧ (c w = a ∨ c w = b)) x y
    SevenColour.CriticalAt 6 G →
    G.Separated A B →
    (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    A.Nonempty →
    [p, q, z, t].Nodup →
    T = U ∪ W →
    Disjoint U W →
    U.card = 3 →
    (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) →
    (∀ I ⊆ W, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n))) →
    (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) →
    (∀ u ∈ U, f u = 0) →
    f p = 1 → f q = 1 → f z = 2 → f t = 2 →
    (∀ i ∈ spare, link f 2 i z t) →
    (G.graph.Adj p z ∨ G.graph.Adj p t) ∧
    (G.graph.Adj q z ∨ G.graph.Adj q t) ∧
    ∃ i ∈ spare, ∃ g : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b) ∧
      (∀ u ∈ U, g u = 0) ∧
      g p = i ∧ g q = 1 ∧ g z = 2 ∧ g t = 2 ∧
      ¬ link g i 1 p q ∧
      (∀ j ∈ spare, j ≠ i → link g 2 j z t) := by
  classical
  intro D W spare link hcrit hsep hpart hA hnodup hT hdisj hcard hind
    hno hf hfU hp hq hz ht hall
  have hne : p ≠ q ∧ p ≠ z ∧ p ≠ t ∧ q ≠ z ∧ q ≠ t ∧ z ≠ t := by
    simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnodup
  obtain ⟨_, hpz, hpt, hqz, hqt, hzt⟩ := hne
  have hWD : W ⊆ D := by
    intro w hw
    simp only [D, hT, Finset.mem_union]
    exact Or.inr (Or.inr hw)
  have hUD : U ⊆ D := by
    intro w hw
    simp only [D, hT, Finset.mem_union]
    exact Or.inr (Or.inl hw)
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hzW : z ∈ W := by simp [W]
  have htW : t ∈ W := by simp [W]
  have hztNon : ¬ G.graph.Adj z t :=
    fun e => hf z (hWD hzW) t (hWD htW) e (hz.trans ht.symm)
  have hsees (a : Fin G.n) (haW : a ∈ W) (haz : a ≠ z) (hat : a ≠ t) :
      G.graph.Adj a z ∨ G.graph.Adj a t := by
    by_contra hn
    have hazNon : ¬ G.graph.Adj a z := fun e => hn (Or.inl e)
    have hatNon : ¬ G.graph.Adj a t := fun e => hn (Or.inr e)
    let I : Finset (Fin G.n) := {a, z, t}
    have hI : I ⊆ W := by
      intro x hx
      simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with he | he | he
      · rwa [he]
      · rwa [he]
      · rwa [he]
    have hcardI : I.card = 3 := by
      have haOut : a ∉ ({z, t} : Finset (Fin G.n)) := by simp [haz, hat]
      have hzOut : z ∉ ({t} : Finset (Fin G.n)) := by simp [hzt]
      change (insert a (insert z ({t} : Finset (Fin G.n)))).card = 3
      rw [Finset.card_insert_of_notMem haOut, Finset.card_insert_of_notMem hzOut]
      simp
    apply hno I hI hcardI
    intro x hx y hy hxy
    change x ∈ I at hx
    change y ∈ I at hy
    simp only [I, Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with he | he | he <;> rcases hy with he' | he' | he' <;>
      subst x <;> subst y
    · exact (hxy rfl).elim
    · exact hazNon
    · exact hatNon
    · exact fun e => hazNon e.symm
    · exact (hxy rfl).elim
    · exact hztNon
    · exact fun e => hatNon e.symm
    · exact fun e => hztNon e.symm
    · exact (hxy rfl).elim
  have hmissing : ∃ i ∈ spare, ¬ link f 1 i p q := by
    by_contra hn
    have hpq (i : Fin 6) (hi : i ∈ spare) : link f 1 i p q := by
      by_contra h
      exact hn ⟨i, hi, h⟩
    obtain ⟨i, hi, hni⟩ := designated_spare_of_two_pq_links G T A B U p q z t f
      hcrit hsep hpart hA hnodup hT hdisj hcard hind hf hfU hp hq hz ht
      (hpq 4 (by simp [spare])) (hpq 5 (by simp [spare]))
    exact hni (hall i hi)
  obtain ⟨i, hi, hsplit⟩ := hmissing
  obtain ⟨g, hg, hgU, hgp, hgq, hgz, hgt, hreverse, hkeep⟩ :=
    split_pq_preserving_other_spare_links G D U p q z t f i hi
      (hWD hpW) (hWD hqW) (hWD hzW) (hWD htW) hUD hzt
      hf hfU hp hq hz ht hsplit (hall i hi)
  exact ⟨hsees p hpW hpz hpt, hsees q hqW hqz hqt, i, hi, g,
    hg, hgU, hgp, hgq, hgz, hgt, hreverse, fun j hj hji => hkeep j hj hji (hall j hj)⟩
private theorem designation_paths_through_side
    (G : Graph) (T A B : Finset (Fin G.n))
    (hk : KConnected 7 G) (hsep : G.Separated A B)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hT : T.card = 7)
    (F : Finset (Fin G.n)) (hF : F ⊆ T) :
    ∀ x ∈ T \ F, ∀ y ∈ T \ F,
      Within G.graph (fun w => w ∈ (A ∪ T) \ F) x y := by
  classical
  have hboundary (X : Finset (Fin G.n)) (v : Fin G.n) :
      v ∈ G.boundary X ↔ v ∉ X ∧ ∃ w ∈ X, G.graph.Adj w v := by
    first
    | simpa [C21.Graph.boundary, C21.Graph.neighbours, Finset.mem_biUnion,
        and_comm, SimpleGraph.adj_comm]
    | exact?
  obtain ⟨a, ha⟩ := hA
  let C := A.filter (fun w => Within G.graph (fun v => v ∈ A) a w)
  have hmem (w : Fin G.n) :
      w ∈ C ↔ w ∈ A ∧ Within G.graph (fun v => v ∈ A) a w := by
    exact Finset.mem_filter
  have hCA : C ⊆ A := fun w hw => ((hmem w).1 hw).1
  have hC : C.Nonempty := ⟨a, (hmem a).2 ⟨ha, Within.refl ha⟩⟩
  have hCB : G.Separated C B := by
    refine ⟨hsep.1.mono_left hCA, ?_⟩
    intro w hw v hv
    exact hsep.2 w (hCA hw) v hv
  have hsub : G.boundary C ⊆ T := by
    intro v hv
    obtain ⟨hvC, w, hwC, e⟩ := (hboundary C v).1 hv
    refine (hpart v).2 ⟨?_, ?_⟩
    · intro hvA
      exact hvC ((hmem v).2 ⟨hvA, Within.step ((hmem w).1 hwC).2 e hvA⟩)
    · intro hvB
      exact hsep.2 w (hCA hwC) v hvB e
  have hsize : T.card ≤ (G.boundary C).card := by
    rw [hT]
    exact hk.2 C B hC hB hCB
  have heq : G.boundary C = T := Finset.eq_of_subset_of_card_le hsub hsize
  have hmono (w : Fin G.n) (hw : w ∈ A) : w ∈ (A ∪ T) \ F := by
    exact Finset.mem_sdiff.mpr
      ⟨Finset.mem_union.mpr (Or.inl hw), fun hwF => ((hpart w).1 (hF hwF)).1 hw⟩
  have hreach (v : Fin G.n) (hv : v ∈ T \ F) :
      Within G.graph (fun w => w ∈ (A ∪ T) \ F) a v := by
    obtain ⟨hvT, hvF⟩ := Finset.mem_sdiff.mp hv
    have hvC : v ∈ G.boundary C := by rwa [heq]
    obtain ⟨_, w, hwC, e⟩ := (hboundary C v).1 hvC
    exact Within.step (Within.mono hmono ((hmem w).1 hwC).2) e
      (Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inr hvT), hvF⟩)
  intro x hx y hy
  exact (hreach x hx).reverse.trans (hreach y hy)

theorem isolated_two_pair_designated_spare_critical_six : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let W : Finset (Fin G.n) := {p,q,z,t}; let link := fun (i j : Fin 6) (a b : Fin G.n) => Within G.graph (fun w => w ∈ D ∧ (f w = i ∨ f w = j)) a b; SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → B.Nonempty → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ I ⊆ W, I.card = 3 → ¬ G.graph.IsIndepSet (↑I : Set (Fin G.n))) → (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b) → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 2 → ∃ i ∈ ({3,4,5} : Finset (Fin 6)), ¬ link 2 i z t := by
  classical
  intro G T A B U p q z t f D W link hcrit hk hsep hpart hA hB
    hnodup hT hdisj hUcard hind hno hf hfU hp hq hz ht
  by_contra hn
  let spare : Finset (Fin 6) := {3, 4, 5}
  have hall (i : Fin 6) (hi : i ∈ spare) : link 2 i z t := by
    by_contra h
    exact hn ⟨i, hi, h⟩
  obtain ⟨hpsee, hqsee, i, hi, g, hg, hgU, hgp, hgq, hgz, hgt, hrev, hkeep⟩ :=
    split_configuration_of_all_zt_links G T A B U p q z t f
      hcrit hsep hpart hA hnodup hT hdisj hUcard hind hno hf hfU hp hq hz ht hall
  let σ : Fin 6 ≃ Fin 6 := (Equiv.swap 1 2).trans (Equiv.swap i 3)
  have hic : i = 3 ∨ i = 4 ∨ i = 5 := by
    simpa only [spare, Finset.mem_insert, Finset.mem_singleton] using hi
  have hσ :
      σ 0 = 0 ∧ σ 1 = 2 ∧ σ 2 = 1 ∧ σ i = 3 ∧
      σ.symm 4 ∈ spare ∧ σ.symm 4 ≠ i ∧
      σ.symm 5 ∈ spare ∧ σ.symm 5 ≠ i := by
    dsimp only [σ, spare]
    rcases hic with he | he | he <;> rw [he] <;> decide
  obtain ⟨hσ0, hσ1, hσ2, hσi, hσ4m, hσ4n, hσ5m, hσ5n⟩ := hσ
  let c : Fin G.n → Fin 6 := fun w => σ (g w)
  have hc : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → c a ≠ c b := by
    intro a ha b hb e he
    exact hg a ha b hb e (σ.injective he)
  have hcU (u : Fin G.n) (hu : u ∈ U) : c u = 0 := by
    simpa only [c, hgU u hu] using hσ0
  have hcz : c z = 1 := by simpa only [c, hgz] using hσ2
  have hct : c t = 1 := by simpa only [c, hgt] using hσ2
  have hcq : c q = 2 := by simpa only [c, hgq] using hσ1
  have hcp : c p = 3 := by simpa only [c, hgp] using hσi
  have hpath (k : Fin 6) (hm : σ.symm k ∈ spare) (hne : σ.symm k ≠ i) :
      Within G.graph (fun w => w ∈ D ∧ (c w = 1 ∨ c w = k)) z t := by
    refine Within.mono (fun w hw => ⟨hw.1, ?_⟩) (hkeep (σ.symm k) hm hne)
    rcases hw.2 with he | he
    · exact Or.inl (by simpa only [c, he] using hσ2)
    · exact Or.inr (by simp only [c, he, Equiv.apply_symm_apply])
  have h14 := hpath 4 hσ4m hσ4n
  have h15 := hpath 5 hσ5m hσ5n
  let W' : Finset (Fin G.n) := {z, t, q, p}
  have hW' : W' = W := by
    apply Finset.ext
    intro w
    simp only [W', W, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inl h)
      · exact Or.inl h
    · rintro (h | h | h | h)
      · exact Or.inr (Or.inr (Or.inr h))
      · exact Or.inr (Or.inr (Or.inl h))
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
  have hT' : T = U ∪ W' := by rwa [hW']
  have hdisj' : Disjoint U W' := by rwa [hW']
  have hne : p ≠ q ∧ p ≠ z ∧ p ≠ t ∧ q ≠ z ∧ q ≠ t ∧ z ≠ t := by
    simpa [List.nodup_cons, List.mem_cons, not_or, and_assoc] using hnodup
  obtain ⟨hpq, hpz, hpt, hqz, hqt, hzt⟩ := hne
  have hnodup' : [z, t, q, p].Nodup := by
    simp [List.nodup_cons, List.mem_cons, hzt, hqz.symm, hpz.symm, hqt.symm,
      hpt.symm, hpq.symm]
  have hTcard : T.card = 7 := by
    have hWcard : W.card = 4 := by
      simp [W, Finset.card_insert_of_notMem, hpq, hpz, hpt, hqz, hqt, hzt]
    rw [hT, Finset.card_union_of_disjoint hdisj, hUcard, hWcard]
  have hWT : W' ⊆ T := by
    intro w hw
    rw [hT']
    exact Finset.mem_union.mpr (Or.inr hw)
  have hzW : z ∈ W' := by simp [W']
  have htW : t ∈ W' := by simp [W']
  have hqW : q ∈ W' := by simp [W']
  have hpW : p ∈ W' := by simp [W']
  have hpD : p ∈ D := Finset.mem_union.mpr (Or.inr (hWT hpW))
  have hqD : q ∈ D := Finset.mem_union.mpr (Or.inr (hWT hqW))
  have hUlink (u : Fin G.n) (hu : u ∈ U) :
      Within G.graph (fun w => w ∈ D \ {q, p}) u z := by
    have hF : ({q, p} : Finset (Fin G.n)) ⊆ W' := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with he | he
      · simpa only [he] using hqW
      · simpa only [he] using hpW
    have huT : u ∈ T := by
      rw [hT]
      exact Finset.mem_union.mpr (Or.inl hu)
    have huF : u ∉ ({q, p} : Finset (Fin G.n)) := by
      intro h
      exact Finset.disjoint_left.mp hdisj' hu (hF h)
    have hzF : z ∉ ({q, p} : Finset (Fin G.n)) := by
      simp [hqz.symm, hpz.symm]
    exact designation_paths_through_side G T A B hk hsep hpart hA hB hTcard
      {q, p} (fun w hw => hWT (hF hw)) u (Finset.mem_sdiff.mpr ⟨huT, huF⟩)
      z (Finset.mem_sdiff.mpr ⟨hWT hzW, hzF⟩)
  let R := D.filter (fun w =>
    Within G.graph (fun v => v ∈ D ∧ (c v = 1 ∨ c v = 4)) z w)
  let S := D.filter (fun w => c w = 1 ∨ c w = 5)
  have hRm (w : Fin G.n) :
      w ∈ R ↔ Within G.graph (fun v => v ∈ D ∧ (c v = 1 ∨ c v = 4)) z w := by
    change w ∈ D.filter _ ↔ _
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨(Within.finish h).1, h⟩⟩
  have hRcol (w : Fin G.n) (hw : w ∈ R) : c w = 1 ∨ c w = 4 :=
    (Within.finish ((hRm w).1 hw)).2
  have hRpath (w : Fin G.n)
      (hw : Within G.graph (fun v => v ∈ D ∧ (c v = 1 ∨ c v = 4)) z w) :
      Within G.graph (fun v => v ∈ R) z w := by
    induction hw with
    | refl h => exact Within.refl ((hRm z).2 (Within.refl h))
    | step path adj hv ih =>
        exact Within.step ih adj ((hRm _).2 (Within.step path adj hv))
  have hRc : ∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun w => w ∈ R) a b := by
    intro a ha b hb
    exact (hRpath a ((hRm a).1 ha)).reverse.trans (hRpath b ((hRm b).1 hb))
  have hSp : Within G.graph (fun w => w ∈ S) z t :=
    Within.mono (fun w hw => Finset.mem_filter.mpr hw) h15
  have hRS : R ∪ S ⊆ D := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact (Within.finish ((hRm w).1 hw)).1
    · exact (Finset.mem_filter.mp hw).1
  have hWcases (w : Fin G.n) (hw : w ∈ W') : w = z ∨ w = t ∨ w = q ∨ w = p := by
    simpa only [W', Finset.mem_insert, Finset.mem_singleton] using hw
  have hRT : R ∩ T = {z, t} := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwR, hwT⟩
      have hwc := hRcol w hwR
      rw [hT', Finset.mem_union] at hwT
      rcases hwT with hwU | hwW
      · rw [hcU w hwU] at hwc
        exact ((by decide : ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 4)) hwc).elim
      · rcases hWcases w hwW with he | he | he | he
        · exact Or.inl he
        · exact Or.inr he
        · rw [he, hcq] at hwc
          exact ((by decide : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 4)) hwc).elim
        · rw [he, hcp] at hwc
          exact ((by decide : ¬ ((3 : Fin 6) = 1 ∨ (3 : Fin 6) = 4)) hwc).elim
    · rintro (he | he)
      · rw [he]
        have hstart := Within.start h14
        exact ⟨(hRm z).2 (Within.refl hstart), hWT hzW⟩
      · rw [he]
        exact ⟨(hRm t).2 h14, hWT htW⟩
  have hrev' : ¬ Within G.graph (fun w => w ∈ D ∧ (c w = 3 ∨ c w = 2)) p q := by
    intro h
    apply hrev
    refine Within.mono (fun w hw => ⟨hw.1, ?_⟩) h
    rcases hw.2 with he | he
    · exact Or.inl (σ.injective (he.trans hσi.symm))
    · exact Or.inr (σ.injective (he.trans hσ1.symm))
  have hcpq : c p ≠ c q := by
    rw [hcp, hcq]
    decide
  obtain ⟨e, he, heon, heoff⟩ := SwitchOne.switch_one G D c p q hpD hqD hcpq hc
  rw [hcp, hcq] at heon heoff
  have hswap : Equiv.swap (3 : Fin 6) 2 = Equiv.swap 2 3 := by
    apply Equiv.ext
    intro v
    fin_cases v <;> decide
  have hep : e p = 2 := by
    have hself : Within G.graph (fun w => w ∈ D ∧ (c w = 3 ∨ c w = 2)) p p :=
      Within.refl ⟨hpD, Or.inl hcp⟩
    rw [heon p hpD hself, hcp]
    simp
  have heq : e q = 2 := (heoff q hqD hrev').trans hcq
  let K : Finset (Fin 6) := {1, 2, 3}
  have hinterchange :
      ∀ a ∈ K, ∀ b ∈ K, a < b →
        (∀ x ∈ W', ∀ y ∈ W', c x = a → c y = b → ¬ G.graph.Adj x y) →
        ∃ d : Fin G.n → Fin 6,
          (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → d x ≠ d y) ∧
          (∀ w ∈ D, d w = c w ∨ d w = (Equiv.swap a b) (c w)) ∧
          ∀ w ∈ W', c w = a ∨ c w = b → d w = a := by
    intro a ha b hb hab hanti
    have habc : (a = 1 ∧ b = 2) ∨ (a = 1 ∧ b = 3) ∨ (a = 2 ∧ b = 3) := by
      simp only [K, Finset.mem_insert, Finset.mem_singleton] at ha hb
      rcases ha with h | h | h <;> rcases hb with h' | h' | h' <;>
        subst a <;> subst b <;> revert hab <;> decide
    rcases habc with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩
    · exfalso
      rcases hqsee with h | h
      · exact hanti z hzW q hqW (hcz.trans ha.symm) (hcq.trans hb.symm) h.symm
      · exact hanti t htW q hqW (hct.trans ha.symm) (hcq.trans hb.symm) h.symm
    · exfalso
      rcases hpsee with h | h
      · exact hanti z hzW p hpW (hcz.trans ha.symm) (hcp.trans hb.symm) h.symm
      · exact hanti t htW p hpW (hct.trans ha.symm) (hcp.trans hb.symm) h.symm
    · rw [ha, hb]
      refine ⟨e, he, ?_, ?_⟩
      · intro w hw
        by_cases h : Within G.graph (fun v => v ∈ D ∧ (c v = 3 ∨ c v = 2)) p w
        · exact Or.inr (by simpa only [hswap] using heon w hw h)
        · exact Or.inl (heoff w hw h)
      · intro w hw hwc
        rcases hWcases w hw with hwz | hwt | hwq | hwp
        · rw [hwz, hcz] at hwc
          exact ((by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hwc).elim
        · rw [hwt, hct] at hwc
          exact ((by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hwc).elim
        · simpa only [hwq] using heq
        · simpa only [hwp] using hep
  have hcolor : G.graph.Colorable 6 :=
    PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
      G T A B U R S z t q p c hcrit hsep hpart hA hnodup' hT' hdisj'
      hUcard hind hc hcU hcz hct hcq hcp
      hRS hRT hRc hSp hRcol (fun w hw => (Finset.mem_filter.mp hw).2)
      hUlink hinterchange
  have hcritical := (G.critical_iff_paper2).mp ((SevenColour.six_critical G).mp hcrit)
  exact hcritical.1 hcolor

end PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix

#print axioms PaperFour.IsolatedTwoPairDesignatedSpareCriticalSix.isolated_two_pair_designated_spare_critical_six
