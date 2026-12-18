import PaperFour.PairRuleColourableFromSameColourInterchanges
import PaperFour.SwitchOne
import PaperFour.ReachBlock
import PaperFour.SideBoundary

namespace PaperFour.UniqueNeighbourContactByTemporarySpareSwitch
open C21 C21.Graph Finset
open scoped Classical
private theorem protected_spare_paths
    (G : Graph) (D U : Finset (Fin G.n)) (p q x y : Fin G.n)
    (g : Fin G.n → Fin 6)
    (hpD : p ∈ D) (hqD : q ∈ D) (hxD : x ∈ D) (hyD : y ∈ D)
    (hUD : U ⊆ D)
    (hg : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b)
    (hU : ∀ u ∈ U, g u = 0)
    (hp : g p = 3) (hq : g q = 3) (hx : g x = 1) (hy : g y = 2)
    (hpq : Within G.graph (fun z => z ∈ D ∧ (g z = 1 ∨ g z = 3)) p q)
    (hno : ∀ j ∈ ({4, 5} : Finset (Fin 6)),
      ¬ Within G.graph (fun z => z ∈ D ∧ (g z = 1 ∨ g z = 3 ∨ g z = j)) x p)
    (hforbid : ¬ ∃ r ∈ ({p, q} : Finset (Fin G.n)), ∃ d : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b) ∧
      (∀ u ∈ U, d u = 0) ∧ d y = 2 ∧
      (∀ v ∈ ({p, q, x} : Finset (Fin G.n)).erase r, d v = 1) ∧
      d r ∈ ({3, 4, 5} : Finset (Fin 6))) :
    ∀ j ∈ ({4, 5} : Finset (Fin 6)),
      Within G.graph (fun z => z ∈ D ∧ (g z = 3 ∨ g z = j)) p q := by
  intro j hj
  let E := fun a => Within G.graph (fun z => z ∈ D ∧ (g z = 1 ∨ g z = 3)) x a
  let Q := fun z => z ∈ D ∧ (g z = 1 ∨ g z = 3 ∨ g z = j)
  have hbase (a : Fin G.n) (ha : E a) : Within G.graph Q x a :=
    Within.mono (fun _ hz => ⟨hz.1, hz.2.elim Or.inl (fun h => Or.inr (Or.inl h))⟩) ha
  have hep : ¬ E p := fun he => hno j hj (hbase p he)
  have heq : ¬ E q := fun he => hep (Within.trans he hpq.reverse)
  have hxp : g x ≠ g p := by rw [hx, hp] <;> decide
  obtain ⟨t, ht, htin, htout⟩ :=
    PaperFour.SwitchOne.switch_one G D g x p hxD hpD hxp hg
  rw [hx, hp] at htin htout
  let s : Equiv.Perm (Fin 6) := Equiv.swap 1 3
  let d : Fin G.n → Fin 6 := fun a => s (t a)
  have hd (a : Fin G.n) (ha : a ∈ D) (b : Fin G.n) (hb : b ∈ D)
      (e : G.graph.Adj a b) : d a ≠ d b :=
    fun h => ht a ha b hb e (s.injective h)
  have hdin (a : Fin G.n) (ha : a ∈ D) (he : E a) : d a = g a := by
    change s (t a) = g a
    rw [htin a ha he] <;> simp [s]
  have hdout (a : Fin G.n) (ha : a ∈ D) (he : ¬ E a) : d a = s (g a) := by
    change s (t a) = s (g a)
    rw [htout a ha he]
  have hs3 : s 3 = 1 := by simp [s]
  have hdp : d p = 1 := by rw [hdout p hpD hep, hp] <;> exact hs3
  have hdq : d q = 1 := by rw [hdout q hqD heq, hq] <;> exact hs3
  have hdx : d x = 1 := (hdin x hxD (.refl ⟨hxD, Or.inl hx⟩)).trans hx
  have hdy : d y = 2 := by
    have he : ¬ E y := by
      intro h
      have hc := (Within.finish h).2
      rw [hy] at hc
      exact (by decide : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 3)) hc
    rw [hdout y hyD he, hy] <;>
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hdU (u : Fin G.n) (hu : u ∈ U) : d u = 0 := by
    have he : ¬ E u := by
      intro h
      have hc := (Within.finish h).2
      rw [hU u hu] at hc
      exact (by decide : ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 3)) hc
    rw [hdout u (hUD hu) he, hU u hu] <;>
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  have hjcases : j = 4 ∨ j = 5 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
  have hsj : s j = j := by
    rcases hjcases with h | h <;> rw [h] <;>
      exact Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)
  let P := fun a => a ∈ D ∧ (d a = 1 ∨ d a = j)
  have hback (a : Fin G.n) (ha : P a) (he : ¬ E a) : g a = 3 ∨ g a = j := by
    have hs := hdout a ha.1 he
    rcases ha.2 with h | h
    · exact Or.inl (s.injective (hs.symm.trans (h.trans hs3.symm)))
    · exact Or.inr (s.injective (hs.symm.trans (h.trans hsj.symm)))
  have hPQ (a : Fin G.n) (ha : P a) : Q a := by
    refine ⟨ha.1, ?_⟩
    by_cases he : E a
    · exact (Within.finish he).2.elim Or.inl (fun h => Or.inr (Or.inl h))
    · exact Or.inr (hback a ha he)
  have havoid (a : Fin G.n) (ha : Within G.graph P p a) : ¬ E a :=
    fun he => hno j hj ((hbase a he).trans (Within.mono hPQ ha).reverse)
  have hpp : Within G.graph P p p := .refl ⟨hpD, Or.inl hdp⟩
  have hlink : Within G.graph P p q := by
    by_contra hmiss
    obtain ⟨d', hd', hdp', hfix⟩ :
        ∃ d' : Fin G.n → Fin 6,
          (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d' a ≠ d' b) ∧
          d' p = j ∧ (∀ a ∈ D, ¬ Within G.graph P p a → d' a = d a) := by
      by_cases hjused : ∃ a ∈ D, d a = j
      · obtain ⟨a, ha, haj⟩ := hjused
        have hne : d p ≠ d a := by
          rw [hdp, haj]
          rcases hjcases with h | h <;> rw [h] <;> decide
        obtain ⟨d', hd', hin, hout⟩ :=
          PaperFour.SwitchOne.switch_one G D d p a hpD ha hne hd
        rw [hdp, haj] at hin hout
        refine ⟨d', hd', (hin p hpD hpp).trans ?_, hout⟩
        simp [hdp]
      · refine ⟨fun a => if a = p then j else d a, ?_, by simp, ?_⟩
        · intro a ha b hb e
          by_cases hap : a = p
          · have hbp : b ≠ p := fun h => e.ne (hap.trans h.symm)
            have hb' : d b ≠ j := fun h => hjused ⟨b, hb, h⟩
            simpa only [if_pos hap, if_neg hbp] using hb'.symm
          · by_cases hbp : b = p
            · have ha' : d a ≠ j := fun h => hjused ⟨a, ha, h⟩
              simpa only [if_neg hap, if_pos hbp] using ha'
            · simpa only [if_neg hap, if_neg hbp] using hd a ha b hb e
        · intro a _ ha
          have hap : a ≠ p := by
            intro h
            apply ha
            rw [h]
            exact hpp
          simp [hap]
    have hnotx : ¬ Within G.graph P p x :=
      fun h => hno j hj (Within.mono hPQ h).reverse
    have hnoty : ¬ Within G.graph P p y := by
      intro h
      have hc := h.finish.2
      rw [hdy] at hc
      have hn : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = j) := by
        rcases hjcases with h | h <;> rw [h] <;> decide
      exact hn hc
    apply hforbid
    refine ⟨p, by simp, d', hd', ?_, (hfix y hyD hnoty).trans hdy, ?_, ?_⟩
    · intro u hu
      refine (hfix u (hUD hu) ?_).trans (hdU u hu)
      intro h
      have hc := h.finish.2
      rw [hdU u hu] at hc
      have hn : ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = j) := by
        rcases hjcases with h | h <;> rw [h] <;> decide
      exact hn hc
    · intro v hv
      have hv' := Finset.mem_erase.mp hv
      have hcases : v = p ∨ v = q ∨ v = x := by
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hv'.2
      rcases hcases with h | h | h
      · exact (hv'.1 h).elim
      · rw [h]
        exact (hfix q hqD hmiss).trans hdq
      · rw [h]
        exact (hfix x hxD hnotx).trans hdx
    · rw [hdp']
      simpa only [Finset.mem_insert, Finset.mem_singleton] using Or.inr hjcases
  have hkeep (a : Fin G.n) (ha : Within G.graph P p a) :
      a ∈ D ∧ (g a = 3 ∨ g a = j) :=
    ⟨ha.finish.1, hback a ha.finish (havoid a ha)⟩
  have hlift : ∀ a, Within G.graph P p a →
      Within G.graph (fun z => z ∈ D ∧ (g z = 3 ∨ g z = j)) p a := by
    intro a ha
    induction ha with
    | refl hz => exact .refl (hkeep _ (.refl hz))
    | step w adj hz ih => exact .step ih adj (hkeep _ (.step w adj hz))
  exact hlift q hlink
private theorem switch_first_under_anticompleteness
    (G : Graph) (D U : Finset (Fin G.n)) (p q x y : Fin G.n)
    (f : Fin G.n → Fin 6)
    (hpD : p ∈ D) (hqD : q ∈ D) (hxD : x ∈ D) (hyD : y ∈ D)
    (hUD : U ⊆ D) (hpq : p ≠ q)
    (hf : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → f a ≠ f b)
    (hU : ∀ u ∈ U, f u = 0)
    (hp : f p = 1) (hq : f q = 1) (hx : f x = 1) (hy : f y = 2)
    (hno : ∀ j ∈ ({4, 5} : Finset (Fin 6)),
      ¬ Within G.graph (fun z => z ∈ D ∧ (f z = 1 ∨ f z = 3 ∨ f z = j)) x p)
    (hforbid : ¬ ∃ r ∈ ({p, q} : Finset (Fin G.n)), ∃ d : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b) ∧
      (∀ u ∈ U, d u = 0) ∧ d y = 2 ∧
      (∀ v ∈ ({p, q, x} : Finset (Fin G.n)).erase r, d v = 1) ∧
      d r ∈ ({3, 4, 5} : Finset (Fin 6))) :
    let C := D.filter (fun a =>
      Within G.graph (fun z => z ∈ D ∧ (f z = 1 ∨ f z = 3)) p a)
    let R := (D \ C).filter (fun a =>
      Within G.graph (fun z => z ∈ D \ C ∧ (f z = 2 ∨ f z = 3)) y a)
    q ∈ C →
    (∀ a ∈ C, ∀ b ∈ R, ¬ G.graph.Adj a b) →
    ∃ g : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b) ∧
      (∀ u ∈ U, g u = 0) ∧ g p = 3 ∧ g q = 3 ∧ g x = 1 ∧ g y = 2 ∧
      (∀ a, a ∈ C ↔ Within G.graph (fun z => z ∈ D ∧ (g z = 1 ∨ g z = 3)) p a) ∧
      (∀ a, a ∈ R ↔ Within G.graph (fun z => z ∈ D ∧ (g z = 2 ∨ g z = 3)) y a) ∧
      ∀ j ∈ ({4, 5} : Finset (Fin 6)),
        Within G.graph (fun z => z ∈ D ∧ (g z = 3 ∨ g z = j)) p q := by
  intro C R hqC hanti
  let P := fun z => z ∈ D ∧ (f z = 1 ∨ f z = 3)
  let S := fun z => z ∈ D \ C ∧ (f z = 2 ∨ f z = 3)
  have hC (a : Fin G.n) : a ∈ C ↔ Within G.graph P p a := by
    change a ∈ D.filter (fun v => Within G.graph P p v) ↔ _
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨h.finish.1, h⟩⟩
  have hR (a : Fin G.n) : a ∈ R ↔ Within G.graph S y a := by
    change a ∈ (D \ C).filter (fun v => Within G.graph S y v) ↔ _
    rw [Finset.mem_filter]
    exact ⟨And.right, fun h => ⟨h.finish.1, h⟩⟩
  have hqpath := (hC q).mp hqC
  obtain ⟨v, hvD, hv3⟩ : ∃ v ∈ D, f v = 3 := by
    by_contra h
    have hone (a) (ha : P a) : f a = 1 :=
      ha.2.resolve_right (fun ha3 => h ⟨a, ha.1, ha3⟩)
    have hsingle (a) (ha : Within G.graph P p a) : p = a := by
      induction ha with
      | refl _ => rfl
      | step w e hz _ =>
        exact (hf _ w.finish.1 _ hz.1 e
          ((hone _ w.finish).trans (hone _ hz).symm)).elim
    exact hpq (hsingle q hqpath)
  obtain ⟨g, hg, hgin, hgout⟩ :=
    PaperFour.SwitchOne.switch_one G D f p v hpD hvD
      (by rw [hp, hv3] <;> decide) hf
  rw [hp, hv3] at hgin hgout
  have hpc : Within G.graph P p p := .refl ⟨hpD, Or.inl hp⟩
  have hgp : g p = 3 := by rw [hgin p hpD hpc, hp] <;> simp
  have hgq : g q = 3 := by rw [hgin q hqD hqpath, hq] <;> simp
  have hxc : x ∉ C := by
    intro h
    exact hno 4 (by simp)
      (Within.mono (fun _ hz => ⟨hz.1, hz.2.elim Or.inl (fun h => Or.inr (Or.inl h))⟩)
        ((hC x).mp h).reverse)
  have hyc : y ∉ C := by
    intro h
    have hc := ((hC y).mp h).finish.2
    rw [hy] at hc
    exact (by decide : ¬ ((2 : Fin 6) = 1 ∨ (2 : Fin 6) = 3)) hc
  have hgx : g x = 1 := (hgout x hxD (fun h => hxc ((hC x).mpr h))).trans hx
  have hgy : g y = 2 := (hgout y hyD (fun h => hyc ((hC y).mpr h))).trans hy
  have hgU (u) (hu : u ∈ U) : g u = 0 := by
    refine (hgout u (hUD hu) ?_).trans (hU u hu)
    intro h
    have hc := (Within.finish h).2
    rw [hU u hu] at hc
    exact (by decide : ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 3)) hc
  have hpalette (j : Fin 6) (a) (ha : a ∈ D) :
      (g a = 1 ∨ g a = 3 ∨ g a = j) ↔ (f a = 1 ∨ f a = 3 ∨ f a = j) := by
    by_cases hc : Within G.graph P p a
    · have hfl := hc.finish.2
      have hgl : g a = 1 ∨ g a = 3 := by
        rw [hgin a ha hc]
        rcases hfl with h | h
        · right
          rw [h] <;> simp
        · left
          rw [h] <;> simp
      exact ⟨fun _ => hfl.elim Or.inl (fun h => Or.inr (Or.inl h)),
        fun _ => hgl.elim Or.inl (fun h => Or.inr (Or.inl h))⟩
    · rw [hgout a ha hc]
  have hpair (a) (ha : a ∈ D) : (g a = 1 ∨ g a = 3) ↔ (f a = 1 ∨ f a = 3) := by
    simpa only [or_self] using hpalette 3 a ha
  have hgC (a) : a ∈ C ↔
      Within G.graph (fun z => z ∈ D ∧ (g z = 1 ∨ g z = 3)) p a := by
    constructor
    · intro ha
      exact Within.mono (fun z hz => ⟨hz.1, (hpair z hz.1).mpr hz.2⟩) ((hC a).mp ha)
    · intro ha
      exact (hC a).mpr (Within.mono (fun z hz => ⟨hz.1, (hpair z hz.1).mp hz.2⟩) ha)
  have hgno (j) (hj : j ∈ ({4, 5} : Finset (Fin 6))) :
      ¬ Within G.graph (fun z => z ∈ D ∧ (g z = 1 ∨ g z = 3 ∨ g z = j)) x p :=
    fun h => hno j hj (Within.mono (fun z hz => ⟨hz.1, (hpalette j z hz.1).mp hz.2⟩) h)
  have hgR (a) : a ∈ R ↔
      Within G.graph (fun z => z ∈ D ∧ (g z = 2 ∨ g z = 3)) y a := by
    constructor
    · intro ha
      apply Within.mono _ ((hR a).mp ha)
      intro z hz
      have hz' := Finset.mem_sdiff.mp hz.1
      refine ⟨hz'.1, ?_⟩
      rw [hgout z hz'.1 (fun h => hz'.2 ((hC z).mpr h))]
      exact hz.2
    · intro ha
      have hclose (b z) (hb : b ∈ R) (e : G.graph.Adj b z)
          (hz : z ∈ D ∧ (g z = 2 ∨ g z = 3)) : z ∈ R := by
        have hzc : z ∉ C := fun hc => hanti z hc b hb e.symm
        have hzf : f z = 2 ∨ f z = 3 := by
          simpa only [hgout z hz.1 (fun h => hzc ((hC z).mpr h))] using hz.2
        exact (hR z).mpr (.step ((hR b).mp hb) e
          ⟨Finset.mem_sdiff.mpr ⟨hz.1, hzc⟩, hzf⟩)
      induction ha with
      | refl _ => exact (hR y).mpr (.refl ⟨Finset.mem_sdiff.mpr ⟨hyD, hyc⟩, Or.inl hy⟩)
      | step w e hz ih => exact hclose _ _ ih e hz
  exact ⟨g, hg, hgU, hgp, hgq, hgx, hgy, hgC, hgR,
    protected_spare_paths G D U p q x y g hpD hqD hxD hyD hUD hg hgU
      hgp hgq hgx hgy ((hgC q).mp hqC) hgno hforbid⟩
private theorem cut_side_reaches_boundary
    (G : Graph) (T A B : Finset (Fin G.n))
    (hk : KConnected 7 G) (hsep : G.Separated A B) (hBn : B.Nonempty)
    (hT : ∀ z, z ∈ T ↔ z ∉ A ∧ z ∉ B) (hTcard : T.card ≤ 7)
    (a : Fin G.n) (ha : a ∈ A) :
    ∀ t ∈ T, ∃ b ∈ A, Within G.graph (fun z => z ∈ A) a b ∧ G.graph.Adj b t := by
  obtain ⟨L, haL, hreach, hLA, _, hclosed⟩ :=
    PaperFour.ReachBlock.reach_block G (fun z => z ∈ A) a ha
  rcases hsep with ⟨hdis, hanti⟩
  have hmem (z : Fin G.n) :
      z ∈ G.boundary L ↔ z ∉ L ∧ ∃ b ∈ L, G.graph.Adj b z := by
    first
    | exact mem_vertexBoundary G.graph L z
    | solve
        | simp [C21.Graph.boundary, C21.Graph.neighbours, mem_vertexBoundary,
            and_comm, SimpleGraph.adj_comm]
        | simp [C21.Graph.boundary, C21.Graph.neighbours, mem_vertexBoundary] <;>
            aesop (add safe apply SimpleGraph.Adj.symm)
    | exact?
  have hLB : G.Separated L B := by
    refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
    · intro z hz hzB
      exact Finset.disjoint_left.mp hdis (hLA z hz) hzB
    · intro b hb z hz
      exact hanti b (hLA b hb) z hz
  have hsub : G.boundary L ⊆ T := by
    intro z hz
    obtain ⟨hzL, b, hb, e⟩ := (hmem z).mp hz
    exact (hT z).mpr
      ⟨fun hzA => hzL (hclosed b hb z e hzA), fun hzB => hanti b (hLA b hb) z hzB e⟩
  have hcard := hk.2 L B ⟨a, haL⟩ hBn hLB
  have heq := Finset.eq_of_subset_of_card_le hsub (hTcard.trans hcard)
  intro t ht
  have htL : t ∈ G.boundary L := heq.symm ▸ ht
  obtain ⟨_, b, hb, e⟩ := (hmem t).mp htL
  exact ⟨b, hLA b hb, (hreach b).mp hb, e⟩

private theorem cut_side_ambient_paths
    (G : Graph) (T A B : Finset (Fin G.n))
    (hk : KConnected 7 G) (hsep : G.Separated A B)
    (hAn : A.Nonempty) (hBn : B.Nonempty) (hTn : T.Nonempty)
    (hT : ∀ z, z ∈ T ↔ z ∉ A ∧ z ∉ B) (hTcard : T.card ≤ 7) :
    ∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T,
      Within G.graph (fun z => z ∈ A ∪ T) u v := by
  obtain ⟨t, ht⟩ := hTn
  obtain ⟨a, ha⟩ := hAn
  have hto (b : Fin G.n) (hb : b ∈ A) (s : Fin G.n) (hs : s ∈ T) :
      Within G.graph (fun z => z ∈ A ∪ T) b s := by
    obtain ⟨c, _, hbc, e⟩ :=
      cut_side_reaches_boundary G T A B hk hsep hBn hT hTcard b hb s hs
    exact (hbc.mono (fun z hz => Finset.mem_union.mpr (Or.inl hz))).step e
      (Finset.mem_union.mpr (Or.inr hs))
  have hroot (z : Fin G.n) (hz : z ∈ A ∪ T) :
      Within G.graph (fun w => w ∈ A ∪ T) z t := by
    rcases Finset.mem_union.mp hz with hzA | hzT
    · exact hto z hzA t ht
    · exact (hto a ha z hzT).reverse.trans (hto a ha t ht)
  intro u hu v hv
  exact (hroot u hu).trans (hroot v hv).reverse
private theorem switch_second_request
    (G : Graph) (D U R : Finset (Fin G.n)) (p q x y : Fin G.n)
    (g : Fin G.n → Fin 6)
    (hpD : p ∈ D) (hqD : q ∈ D) (hxD : x ∈ D) (hyD : y ∈ D)
    (hUD : U ⊆ D)
    (hg : ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b)
    (hU : ∀ u ∈ U, g u = 0)
    (hp : g p = 3) (hq : g q = 3) (hx : g x = 1) (hy : g y = 2)
    (hpR : p ∉ R) (hqR : q ∉ R)
    (hR : ∀ a, a ∈ R ↔ Within G.graph (fun z => z ∈ D ∧ (g z = 2 ∨ g z = 3)) y a) :
    ∃ d : Fin G.n → Fin 6,
      (∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → d a ≠ d b) ∧
      (∀ u ∈ U, d u = 0) ∧ d p = 3 ∧ d q = 3 ∧ d x = 1 ∧ d y = 3 := by
  have hne : g y ≠ g p := by rw [hy, hp] <;> decide
  obtain ⟨d, hd, hin, hout⟩ :=
    PaperFour.SwitchOne.switch_one G D g y p hyD hpD hne hg
  rw [hy, hp] at hin hout
  have hfix (a : Fin G.n) (ha : a ∈ D) (haR : a ∉ R) : d a = g a :=
    hout a ha (fun h => haR ((hR a).mpr h))
  have hdy : d y = 3 := by
    rw [hin y hyD (.refl ⟨hyD, Or.inl hy⟩), hy] <;> simp
  have hxR : x ∉ R := by
    intro h
    have hc := ((hR x).mp h).finish.2
    rw [hx] at hc
    exact (by decide : ¬ ((1 : Fin 6) = 2 ∨ (1 : Fin 6) = 3)) hc
  refine ⟨d, hd, ?_, (hfix p hpD hpR).trans hp, (hfix q hqD hqR).trans hq,
    (hfix x hxD hxR).trans hx, hdy⟩
  intro u hu
  refine (hfix u (hUD hu) ?_).trans (hU u hu)
  intro h
  have hc := ((hR u).mp h).finish.2
  rw [hU u hu] at hc
  exact (by decide : ¬ ((0 : Fin 6) = 2 ∨ (0 : Fin 6) = 3)) hc
theorem unique_neighbour_contact_by_temporary_spare_switch : ∀ (G : Graph) (T A B U : Finset (Fin G.n)) (p q x y : Fin G.n) (f : Fin G.n → Fin 6), let D := A ∪ T; let V : Finset (Fin G.n) := {p,q,x}; let W : Finset (Fin G.n) := {p,q,x,y}; let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ D, ∀ b ∈ D, G.graph.Adj a b → g a ≠ g b; let C := D.filter (fun a => Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = 3)) p a); let R := (D \ C).filter (fun a => Within G.graph (fun w => w ∈ D \ C ∧ (f w = 2 ∨ f w = 3)) y a); SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → B.Nonempty → [p,q,x,y].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper f → (∀ u ∈ U, f u = 0) → (∀ v ∈ V, f v = 1) → f y = 2 → G.graph.Adj x y → q ∈ C → (∀ j ∈ ({4,5} : Finset (Fin 6)), ¬ Within G.graph (fun w => w ∈ D ∧ (f w = 1 ∨ f w = 3 ∨ f w = j)) x p) → (¬ ∃ r ∈ ({p,q} : Finset (Fin G.n)), ∃ d : Fin G.n → Fin 6, proper d ∧ (∀ u ∈ U, d u = 0) ∧ d y = 2 ∧ (∀ v ∈ V.erase r, d v = 1) ∧ d r ∈ ({3,4,5} : Finset (Fin 6))) → ∃ a ∈ C, ∃ b ∈ R, G.graph.Adj a b := by
  intro G T A B U p q x y f D V W proper C R
  intro hcrit hk hsep hT hAn hBn hnd hTU hUW hUcard hind hf hU hV hy hxy hqC hno hforbid
  by_contra hcontact
  have hanti (a) (ha : a ∈ C) (b) (hb : b ∈ R) : ¬ G.graph.Adj a b :=
    fun e => hcontact ⟨a, ha, b, hb, e⟩
  have hpnot := (List.nodup_cons.mp hnd).1
  have hnd' := (List.nodup_cons.mp hnd).2
  have hqnot := (List.nodup_cons.mp hnd').1
  have hxnot := (List.nodup_cons.mp (List.nodup_cons.mp hnd').2).1
  have hpq : p ≠ q := fun e => hpnot (by simp [e])
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hxW : x ∈ W := by simp [W]
  have hyW : y ∈ W := by simp [W]
  have hWT : W ⊆ T := fun _ hw => hTU.symm ▸ Finset.mem_union.mpr (Or.inr hw)
  have hUT : U ⊆ T := fun _ hu => hTU.symm ▸ Finset.mem_union.mpr (Or.inl hu)
  have hTD : T ⊆ D := fun _ ht => Finset.mem_union.mpr (Or.inr ht)
  have hWD : W ⊆ D := fun _ hw => hTD (hWT hw)
  have hUD : U ⊆ D := fun _ hu => hTD (hUT hu)
  have hpD := hWD hpW
  have hqD := hWD hqW
  have hxD := hWD hxW
  have hyD := hWD hyW
  have hWcases (w) (hw : w ∈ W) : w = p ∨ w = q ∨ w = x ∨ w = y := by
    simpa only [W, Finset.mem_insert, Finset.mem_singleton] using hw
  obtain ⟨g, hg, hgU, hgp, hgq, hgx, hgy, hgC, hgR, hspare⟩ :=
    switch_first_under_anticompleteness G D U p q x y f hpD hqD hxD hyD hUD hpq
      hf hU (hV p (by simp [V])) (hV q (by simp [V])) (hV x (by simp [V]))
      hy hno hforbid hqC hanti
  let s : Equiv.Perm (Fin 6) := (Equiv.swap 1 3).trans (Equiv.swap 2 3)
  let c : Fin G.n → Fin 6 := fun w => s (g w)
  have hs0 : s 0 = 0 := by decide
  have hs1 : s 1 = 2 := by decide
  have hs2 : s 2 = 3 := by decide
  have hs3 : s 3 = 1 := by decide
  have hs4 : s 4 = 4 := by decide
  have hs5 : s 5 = 5 := by decide
  have hcp : c p = 1 := (congrArg (fun i => s i) hgp).trans hs3
  have hcq : c q = 1 := (congrArg (fun i => s i) hgq).trans hs3
  have hcx : c x = 2 := (congrArg (fun i => s i) hgx).trans hs1
  have hcy : c y = 3 := (congrArg (fun i => s i) hgy).trans hs2
  have hcU (u) (hu : u ∈ U) : c u = 0 :=
    (congrArg (fun i => s i) (hgU u hu)).trans hs0
  have hc : proper c :=
    fun a ha b hb e h => hg a ha b hb e (s.injective h)
  have hcolour_iff (w) (i : Fin 6) : c w = s i ↔ g w = i := by
    change s (g w) = s i ↔ g w = i
    exact ⟨fun h => s.injective h, fun h => congrArg (fun k => s k) h⟩
  have hc1 (w) : c w = 1 ↔ g w = 3 := by
    simpa only [hs3] using hcolour_iff w 3
  have hc2 (w) : c w = 2 ↔ g w = 1 := by
    simpa only [hs1] using hcolour_iff w 1
  have hc3 (w) : c w = 3 ↔ g w = 2 := by
    simpa only [hs2] using hcolour_iff w 2
  let P12 := fun w => w ∈ D ∧ (c w = 2 ∨ c w = 1)
  let P13 := fun w => w ∈ D ∧ (c w = 3 ∨ c w = 1)
  have hcC (a) : a ∈ C ↔ Within G.graph P12 p a := by
    refine (hgC a).trans ⟨Within.mono ?_, Within.mono ?_⟩
    · intro w hw
      exact ⟨hw.1, hw.2.imp (hc2 w).mpr (hc1 w).mpr⟩
    · intro w hw
      exact ⟨hw.1, hw.2.imp (hc2 w).mp (hc1 w).mp⟩
  have hcR (a) : a ∈ R ↔ Within G.graph P13 y a := by
    refine (hgR a).trans ⟨Within.mono ?_, Within.mono ?_⟩
    · intro w hw
      exact ⟨hw.1, hw.2.imp (hc3 w).mpr (hc1 w).mpr⟩
    · intro w hw
      exact ⟨hw.1, hw.2.imp (hc3 w).mp (hc1 w).mp⟩
  have hpC : p ∈ C := (hcC p).mpr (.refl ⟨hpD, Or.inr hcp⟩)
  have hyR : y ∈ R := (hcR y).mpr (.refl ⟨hyD, Or.inl hcy⟩)
  have hxC : x ∉ C := fun h => hanti x h y hyR hxy
  have hRC (w) (hw : w ∈ R) : w ∉ C := by
    change w ∈ (D \ C).filter _ at hw
    exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hw).1).2
  have hWone (w) (hw : w ∈ W) (h : c w = 1) : w = p ∨ w = q := by
    rcases hWcases w hw with e | e | e | e
    · exact Or.inl e
    · exact Or.inr e
    · rw [e, hcx] at h
      exact ((by decide : (2 : Fin 6) ≠ 1) h).elim
    · rw [e, hcy] at h
      exact ((by decide : (3 : Fin 6) ≠ 1) h).elim
  have hWtwo (w) (hw : w ∈ W) (h : c w = 2) : w = x := by
    rcases hWcases w hw with e | e | e | e
    · rw [e, hcp] at h
      exact ((by decide : (1 : Fin 6) ≠ 2) h).elim
    · rw [e, hcq] at h
      exact ((by decide : (1 : Fin 6) ≠ 2) h).elim
    · exact e
    · rw [e, hcy] at h
      exact ((by decide : (3 : Fin 6) ≠ 2) h).elim
  have hWthree (w) (hw : w ∈ W) (h : c w = 3) : w = y := by
    rcases hWcases w hw with e | e | e | e
    · rw [e, hcp] at h
      exact ((by decide : (1 : Fin 6) ≠ 3) h).elim
    · rw [e, hcq] at h
      exact ((by decide : (1 : Fin 6) ≠ 3) h).elim
    · rw [e, hcx] at h
      exact ((by decide : (2 : Fin 6) ≠ 3) h).elim
    · exact e
  have hrequest (j : Fin 6) (a) (haD : a ∈ D) (ha : c a = j) (hne : j ≠ 1)
      (hunique : ∀ w ∈ W, c w = j → w = a)
      (havoid : ∀ w ∈ W, c w = 1 →
        ¬ Within G.graph (fun z => z ∈ D ∧ (c z = j ∨ c z = 1)) a w) :
      ∃ e : Fin G.n → Fin 6, proper e ∧
        (∀ w ∈ D, e w = c w ∨ e w = (Equiv.swap 1 j) (c w)) ∧
        (∀ w ∈ W, c w = 1 ∨ c w = j → e w = 1) := by
    obtain ⟨e, he, hin, hout⟩ :=
      PaperFour.SwitchOne.switch_one G D c a p haD hpD
        (by simpa only [ha, hcp] using hne) hc
    rw [ha, hcp] at hin hout
    refine ⟨e, he, ?_, ?_⟩
    · intro w hw
      by_cases h : Within G.graph (fun z => z ∈ D ∧ (c z = j ∨ c z = 1)) a w
      · exact Or.inr (by simpa only [Equiv.swap_comm j 1] using hin w hw h)
      · exact Or.inl (hout w hw h)
    · intro w hw h
      rcases h with h | h
      · exact (hout w (hWD hw) (havoid w hw h)).trans h
      · rw [hunique w hw h, hin a haD (.refl ⟨haD, Or.inl ha⟩), ha] <;> simp
  have hrequests : ∀ i ∈ ({1, 2, 3} : Finset (Fin 6)),
      ∀ j ∈ ({1, 2, 3} : Finset (Fin 6)), i < j →
      (∀ a ∈ W, ∀ b ∈ W, c a = i → c b = j → ¬ G.graph.Adj a b) →
      ∃ e : Fin G.n → Fin 6, proper e ∧
        (∀ w ∈ D, e w = c w ∨ e w = (Equiv.swap i j) (c w)) ∧
        (∀ w ∈ W, c w = i ∨ c w = j → e w = i) := by
    intro i hi j hj hij hnonedge
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi hj
    rcases hi with hi | hi | hi <;> rcases hj with hj | hj | hj <;>
      subst i <;> subst j <;> try (exfalso; revert hij; decide)
    · apply hrequest 2 x hxD hcx (by decide) hWtwo
      have hxp : ¬ Within G.graph P12 x p :=
        fun h => hxC ((hcC x).mpr h.reverse)
      intro w hw h
      rcases hWone w hw h with e | e
      · rw [e]
        exact hxp
      · rw [e]
        intro hxq
        exact hxp (hxq.trans ((hcC q).mp hqC).reverse)
    · apply hrequest 3 y hyD hcy (by decide) hWthree
      intro w hw h hpath
      have hwR := (hcR w).mpr hpath
      rcases hWone w hw h with e | e
      · exact hRC w hwR (e.symm ▸ hpC)
      · exact hRC w hwR (e.symm ▸ hqC)
    · exact (hnonedge x hxW y hyW hcx hcy hxy).elim
  let P4 := fun w => w ∈ D ∧ (c w = 1 ∨ c w = 4)
  let P5 := fun w => w ∈ D ∧ (c w = 1 ∨ c w = 5)
  have hpath4 : Within G.graph P4 p q :=
    Within.mono (fun w hw => ⟨hw.1, hw.2.imp (hc1 w).mpr
      (fun h => (congrArg (fun i => s i) h).trans hs4)⟩) (hspare 4 (by simp))
  have hpath5 : Within G.graph P5 p q :=
    Within.mono (fun w hw => ⟨hw.1, hw.2.imp (hc1 w).mpr
      (fun h => (congrArg (fun i => s i) h).trans hs5)⟩) (hspare 5 (by simp))
  obtain ⟨L, hpL, hL, hLcol, _, _⟩ :=
    PaperFour.ReachBlock.reach_block G P4 p ⟨hpD, Or.inl hcp⟩
  obtain ⟨M, _, hM, hMcol, _, _⟩ :=
    PaperFour.ReachBlock.reach_block G P5 p ⟨hpD, Or.inl hcp⟩
  have hLM : L ∪ M ⊆ D := by
    intro w hw
    exact (Finset.mem_union.mp hw).elim (fun h => (hLcol w h).1) (fun h => (hMcol w h).1)
  have hLT : L ∩ T = ({p, q} : Finset (Fin G.n)) := by
    ext w
    simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hwL, hwT⟩
      have hcol := (hLcol w hwL).2
      rw [hTU] at hwT
      rcases Finset.mem_union.mp hwT with hwU | hwW
      · rw [hcU w hwU] at hcol
        exact ((by decide : ¬ ((0 : Fin 6) = 1 ∨ (0 : Fin 6) = 4)) hcol).elim
      · rcases hcol with h | h
        · exact hWone w hwW h
        · rcases hWcases w hwW with e | e | e | e
          · exact Or.inl e
          · exact Or.inr e
          · rw [e, hcx] at h
            exact ((by decide : (2 : Fin 6) ≠ 4) h).elim
          · rw [e, hcy] at h
            exact ((by decide : (3 : Fin 6) ≠ 4) h).elim
    · rintro (e | e)
      · rw [e]
        exact ⟨hpL, hWT hpW⟩
      · rw [e]
        exact ⟨(hL q).mpr hpath4, hWT hqW⟩
  have hLconn : ∀ a ∈ L, ∀ b ∈ L, Within G.graph (fun w => w ∈ L) a b := by
    have hstay (w) (h : Within G.graph P4 p w) : Within G.graph (fun z => z ∈ L) p w := by
      induction h with
      | refl _ => exact .refl hpL
      | step r e hz ih => exact .step ih e ((hL _).mpr (.step r e hz))
    intro a ha b hb
    exact (hstay a ((hL a).mp ha)).reverse.trans (hstay b ((hL b).mp hb))
  have hMpath : Within G.graph (fun w => w ∈ M) p q := by
    have hstay (w) (h : Within G.graph P5 p w) : Within G.graph (fun z => z ∈ M) p w := by
      induction h with
      | refl hz => exact .refl ((hM p).mpr (.refl hz))
      | step r e hz ih => exact .step ih e ((hM _).mpr (.step r e hz))
    exact hstay q hpath5
  have hWcard : W.card = 4 := by
    have hp' : p ∉ ({q, x, y} : Finset (Fin G.n)) := by simpa using hpnot
    have hq' : q ∉ ({x, y} : Finset (Fin G.n)) := by simpa using hqnot
    have hx' : x ∉ ({y} : Finset (Fin G.n)) := by simpa using hxnot
    change ({p, q, x, y} : Finset (Fin G.n)).card = 4
    rw [Finset.card_insert_of_notMem hp', Finset.card_insert_of_notMem hq',
      Finset.card_insert_of_notMem hx'] <;> simp
  have hTcard : T.card ≤ 7 := by
    rw [hTU]
    calc
      (U ∪ W).card ≤ U.card + W.card := Finset.card_union_le _ _
      _ = 7 := by rw [hUcard, hWcard]
  obtain ⟨a, ha⟩ := hAn
  let E : Finset (Fin G.n) := {x, y}
  have hEW : E ⊆ W := by
    intro w hw
    have h : w = x ∨ w = y := by
      simpa only [E, Finset.mem_insert, Finset.mem_singleton] using hw
    rcases h with h | h
    · exact h.symm ▸ hxW
    · exact h.symm ▸ hyW
  have hAkeep (b) (hb : b ∈ A) : b ∈ D \ E :=
    Finset.mem_sdiff.mpr ⟨Finset.mem_union.mpr (Or.inl hb),
      fun h => ((hT b).mp (hWT (hEW h))).1 hb⟩
  have hto (w) (hwT : w ∈ T) (hwE : w ∉ E) :
      Within G.graph (fun z => z ∈ D \ E) a w := by
    obtain ⟨b, _, hab, e⟩ :=
      cut_side_reaches_boundary G T A B hk hsep hBn hT hTcard a ha w hwT
    exact (hab.mono hAkeep).step e (Finset.mem_sdiff.mpr ⟨hTD hwT, hwE⟩)
  have hpE : p ∉ E := by
    intro h
    have h' : p = x ∨ p = y := by
      simpa only [E, Finset.mem_insert, Finset.mem_singleton] using h
    rcases h' with e | e <;> exact hpnot (by simp [e])
  have hUreach : ∀ u ∈ U, Within G.graph (fun z => z ∈ D \ E) u p := by
    intro u hu
    have huE : u ∉ E := fun h => Finset.disjoint_left.mp hUW hu (hEW h)
    exact (hto u (hUT hu) huE).reverse.trans (hto p (hWT hpW) hpE)
  have hcolour : G.graph.Colorable 6 :=
    PaperFour.PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
      G T A B U L M p q x y c hcrit hsep hT ⟨a, ha⟩ hnd hTU hUW hUcard hind hc hcU
      hcp hcq hcx hcy hLM hLT hLconn hMpath (fun w hw => (hLcol w hw).2)
      (fun w hw => (hMcol w hw).2) hUreach hrequests
  first
  | exact hcrit.1 hcolour
  | exact hcrit.2.1 hcolour
  | exact hcrit.not_colorable hcolour
  | exact hcrit.not_colourable hcolour
  | have hn : ¬ G.graph.Colorable 6 := by exact?
    exact hn hcolour
  | obtain ⟨k⟩ := hcolour
    have hk' : ∃ d : Fin G.n → Fin 6, ∀ a b, G.graph.Adj a b → d a ≠ d b :=
      ⟨k, fun _ _ h => by first | exact k.valid h | exact k.map_rel h⟩
    first
    | exact hcrit.1 hk'
    | exact hcrit.2.1 hk'
    | exact hcrit.not_colorable hk'
    | exact hcrit.not_colourable hk'
    | exact?

end PaperFour.UniqueNeighbourContactByTemporarySpareSwitch

#print axioms PaperFour.UniqueNeighbourContactByTemporarySpareSwitch.unique_neighbour_contact_by_temporary_spare_switch
