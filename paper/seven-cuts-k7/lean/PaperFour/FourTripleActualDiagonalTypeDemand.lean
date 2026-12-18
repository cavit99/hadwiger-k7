import PaperFour.FourTriplePathOffDiagonalDemand
import PaperFour.PairRuleColourableFromSameColourInterchanges
import PaperFour.TwoPairFixedPathExclusionCriticalSix
import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.Cuts
import PaperFour.SmallCutOrder

namespace PaperFour.FourTripleActualDiagonalTypeDemand
open C21 C21.Graph Finset
open scoped Classical
private theorem actualDiagonalPathSet (G : Graph) (P : Fin G.n → Prop)
    (x y : Fin G.n) (h : Within G.graph P x y) :
    ∃ D : Finset (Fin G.n),
      x ∈ D ∧ y ∈ D ∧ (∀ w ∈ D, P w) ∧
        ∀ a ∈ D, ∀ b ∈ D, Within G.graph (fun w => w ∈ D) a b := by
  classical
  let D := Finset.univ.filter (fun w => Within G.graph P x w)
  have hD (w : Fin G.n) : w ∈ D ↔ Within G.graph P x w := by
    simp [D]
  have lift (w : Fin G.n) (p : Within G.graph P x w) :
      Within G.graph (fun v => v ∈ D) x w := by
    induction p with
    | refl hx => exact .refl ((hD _).2 (.refl hx))
    | step q e hz ih => exact .step ih e ((hD _).2 (.step q e hz))
  refine ⟨D, (hD x).2 (.refl h.start), (hD y).2 h, ?_, ?_⟩
  · exact fun w hw => ((hD w).1 hw).finish
  · intro a ha b hb
    exact (lift a ((hD a).1 ha)).reverse.trans (lift b ((hD b).1 hb))

private theorem actualDiagonalPathTrace (G : Graph)
    (T U D : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f : Fin G.n → Fin 6) (i j : Fin 6)
    (hT : T = U ∪ {p, q, z, t}) (hp : p ∈ D) (hq : q ∈ D)
    (hD : ∀ w ∈ D, f w = i ∨ f w = j)
    (hU : ∀ u ∈ U, ¬ (f u = i ∨ f u = j))
    (hz : ¬ (f z = i ∨ f z = j)) (ht : ¬ (f t = i ∨ f t = j)) :
    D ∩ T = {p, q} := by
  ext w
  simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨hwD, hwT⟩
    rw [hT] at hwT
    rcases Finset.mem_union.mp hwT with hwU | hw
    · exact (hU w hwU (hD w hwD)).elim
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with e | e | e | e
      · exact Or.inl e
      · exact Or.inr e
      · exact (hz (e ▸ hD w hwD)).elim
      · exact (ht (e ▸ hD w hwD)).elim
  · rintro (e | e)
    · rw [e]
      exact ⟨hp, by rw [hT]; simp⟩
    · rw [e]
      exact ⟨hq, by rw [hT]; simp⟩

private theorem actualDiagonalObstructionFalse
    (G : Graph) (T A B U W : Finset (Fin G.n))
    (hc : SevenColour.CriticalAt 6 G)
    (hsep : G.Separated A B)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty)
    (hT : T = U ∪ W) (hUW : Disjoint U W) (hU : U.card = 3)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hjoin : ∀ p z t : Fin G.n, p ∈ W → p ≠ z → p ≠ t →
      z ∈ W → t ∈ W → ∀ u ∈ U,
        Within G.graph (fun w => w ∈ (A ∪ T) \ {z, t}) u p)
    (ho :
      ∃ p q z t, ∃ f : Fin G.n → Fin 6,
        [p, q, z, t].Nodup ∧ W = {p, q, z, t} ∧
        (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
        (∀ u ∈ U, f u = 0) ∧ f p = 1 ∧ f q = 1 ∧ f z = 2 ∧
        Within G.graph (fun w => w ∈ A ∪ T ∧ (f w = 1 ∨ f w = 4)) p q ∧
        Within G.graph (fun w => w ∈ A ∪ T ∧ (f w = 1 ∨ f w = 5)) p q ∧
        ((f t = 2 ∧
          Within G.graph (fun w => w ∈ A ∪ T ∧ (f w = 2 ∨ f w = 3)) z t) ∨
          (f t = 3 ∧
            ∀ i ∈ ({1, 2, 3} : Finset (Fin 6)),
              ∀ j ∈ ({1, 2, 3} : Finset (Fin 6)), i < j →
                (∀ x ∈ W, ∀ y ∈ W, f x = i → f y = j → ¬ G.graph.Adj x y) →
                ∃ e : Fin G.n → Fin 6,
                  (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → e x ≠ e y) ∧
                  (∀ w ∈ A ∪ T, e w = f w ∨ e w = (Equiv.swap i j) (f w)) ∧
                  ∀ w ∈ W, f w = i ∨ f w = j → e w = i))) :
    False := by
  classical
  obtain ⟨p, q, z, t, f, hnd, hW, hf, hzero, hp, hq, hz, h14, h15, hlast⟩ := ho
  subst W
  have hpne : p ≠ z ∧ p ≠ t := by
    have hmem := (List.nodup_cons.mp hnd).1
    constructor
    · intro e
      apply hmem
      simp [e]
    · intro e
      apply hmem
      simp [e]
  obtain ⟨R, hpR, hqR, hR, hcR⟩ := actualDiagonalPathSet G _ p q h14
  obtain ⟨S, hpS, hqS, hS, hcS⟩ := actualDiagonalPathSet G _ p q h15
  have hRS : R ∪ S ⊆ A ∪ T := by
    intro w hw
    rcases Finset.mem_union.mp hw with hw | hw
    · exact (hR w hw).1
    · exact (hS w hw).1
  have ht23 : f t = 2 ∨ f t = 3 := hlast.imp And.left And.left
  have hRt : R ∩ T = {p, q} := by
    apply actualDiagonalPathTrace G T U R p q z t f 1 4 hT hpR hqR
    · exact fun w hw => (hR w hw).2
    · intro u hu
      rw [hzero u hu]
      decide
    · rw [hz]
      decide
    · rcases ht23 with ht | ht <;> rw [ht] <;> decide
  rcases hlast with ⟨ht, h23⟩ | ⟨ht, hmerge⟩
  · obtain ⟨L, hzL, htL, hL, hcL⟩ := actualDiagonalPathSet G _ z t h23
    have hTLS : T = U ∪ {z, t, p, q} := by
      rw [hT]
      ext w
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hLt : L ∩ T = {z, t} := by
      apply actualDiagonalPathTrace G T U L z t p q f 2 3 hTLS hzL htL
      · exact fun w hw => (hL w hw).2
      · intro u hu
        rw [hzero u hu]
        decide
      · rw [hp]
        decide
      · rw [hq]
        decide
    have hRSL : R ∪ S ∪ L ⊆ A ∪ T := by
      intro w hw
      rcases Finset.mem_union.mp hw with hw | hw
      · exact hRS hw
      · exact (hL w hw).1
    exact PaperFour.TwoPairFixedPathExclusionCriticalSix.two_pair_fixed_path_exclusion_critical_six
      G T A B U R S L p q z t f hc hsep hpart hA hnd hT hUW hU hind hf
      hzero hp hq hz ht hRSL hRt hLt hcR hcL (hcS p hpS q hqS)
      (fun w hw => (hR w hw).2) (fun w hw => (hS w hw).2) (fun w hw => (hL w hw).2)
  · have hUP : ∀ u ∈ U, Within G.graph (fun w => w ∈ (A ∪ T) \ {z, t}) u p :=
      hjoin p z t (by simp) hpne.1 hpne.2 (by simp) (by simp)
    have hcol :=
      PaperFour.PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
        G T A B U R S p q z t f hc hsep hpart hA hnd hT hUW hU hind hf
        hzero hp hq hz ht hRS hRt hcR (hcS p hpS q hqS)
        (fun w hw => (hR w hw).2) (fun w hw => (hS w hw).2) hUP hmerge
    first
    | exact hc.1 hcol
    | exact hc.2 hcol
    | exact hc.not_colorable hcol
    | exact hc.notColorable hcol
    | unfold SevenColour.CriticalAt at hc
      aesop
    | exact?
private theorem actualDiagonalMemBoundary (G : Graph)
    (D : Finset (Fin G.n)) (w : Fin G.n) :
    w ∈ G.boundary D ↔ w ∉ D ∧ ∃ x ∈ D, G.graph.Adj x w := by
  classical
  first
  | exact C21.Graph.mem_boundary G D w
  | simpa only [and_comm, SimpleGraph.adj_comm] using (C21.Graph.mem_boundary G D w)
  | exact mem_vertexBoundary G.graph D w
  | exact?
  | simp [C21.Graph.boundary, C21.Graph.mem_neighbours, SimpleGraph.adj_comm,
      and_comm, and_left_comm]

private theorem actualDiagonalFullComponent (G : Graph)
    (T A B : Finset (Fin G.n)) (hk : KConnected 7 G) (hcard : T.card = 7)
    (hsep : G.Separated A B) (hA : A.Nonempty) (hB : B.Nonempty)
    (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) :
    ∃ C : Finset (Fin G.n),
      C ⊆ A ∧ G.boundary C = T ∧
        ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun w => w ∈ C) x y := by
  classical
  have hAT : Disjoint A T := Finset.disjoint_left.mpr
    (fun _ hx ht => ((hpart _).1 ht).1 hx)
  have hcut : Cut G T := by
    obtain ⟨b, hb⟩ := hB
    refine ⟨A, hA, hAT, ?_, b, ?_, ?_⟩
    · intro w hw
      obtain ⟨hwA, x, hxA, hxw⟩ := (actualDiagonalMemBoundary G A w).1 hw
      exact (hpart w).2 ⟨hwA, fun hwB => hsep.2 x hxA w hwB hxw⟩
    · exact fun hbA => (Finset.disjoint_left.mp hsep.1) hbA hb
    · exact fun hbT => ((hpart b).1 hbT).2 hb
  have hsmall : ∀ S ⊂ T, ¬ Cut G S := by
    intro S hST hcutS
    obtain ⟨D, hD, _, hbd, b, hbD, hbS⟩ := hcutS
    have hsepD : G.Separated D {b} := by
      refine ⟨Finset.disjoint_left.mpr ?_, ?_⟩
      · intro x hxD hx
        have e : x = b := Finset.mem_singleton.mp hx
        exact hbD (e ▸ hxD)
      · intro x hxD y hy hxy
        have e : y = b := Finset.mem_singleton.mp hy
        rw [e] at hxy
        exact hbS (hbd ((actualDiagonalMemBoundary G D b).2 ⟨hbD, x, hxD, hxy⟩))
    have h₁ : 7 ≤ (G.boundary D).card := hk.2 D {b} hD ⟨b, by simp⟩ hsepD
    have h₂ : (G.boundary D).card ≤ S.card := Finset.card_le_card hbd
    have h₃ : S.card < T.card := Finset.card_lt_card hST
    omega
  obtain ⟨a, ha⟩ := hA
  have haT : a ∉ T := fun ht => (Finset.disjoint_left.mp hAT) ha ht
  obtain ⟨C, hC, hbd⟩ := PaperFour.Cuts.full_boundary G T hcut hsmall a haT
  have stay (x : Fin G.n) (p : Within G.graph (fun w => w ∉ T) a x) : x ∈ A := by
    induction p with
    | refl _ => exact ha
    | step q adj hz ih =>
      by_contra hn
      exact hsep.2 _ ih _ (by
        by_contra hb
        exact hz ((hpart _).2 ⟨hn, hb⟩)) adj
  have lift (x : Fin G.n) (p : Within G.graph (fun w => w ∉ T) a x) :
      Within G.graph (fun w => w ∈ C) a x := by
    induction p with
    | refl ha' => exact .refl ((hC _).2 (.refl ha'))
    | step q adj hz ih => exact .step ih adj ((hC _).2 (.step q adj hz))
  refine ⟨C, fun x hx => stay x ((hC x).1 hx), hbd, ?_⟩
  intro x hx y hy
  exact (lift x ((hC x).1 hx)).reverse.trans (lift y ((hC y).1 hy))
private theorem actualDiagonalAttach (G : Graph) (C D : Finset (Fin G.n))
    (hD : D ⊆ G.boundary C)
    (hC : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun w => w ∈ C) x y) :
    ∀ x ∈ C ∪ D, ∀ y ∈ C ∪ D, Within G.graph (fun w => w ∈ C ∪ D) x y := by
  classical
  have anchor (x : Fin G.n) (hx : x ∈ C ∪ D) :
      ∃ a ∈ C, Within G.graph (fun w => w ∈ C ∪ D) a x := by
    rcases Finset.mem_union.mp hx with hxC | hxD
    · exact ⟨x, hxC, .refl hx⟩
    · obtain ⟨_, a, ha, hax⟩ := (actualDiagonalMemBoundary G C x).1 (hD hxD)
      exact ⟨a, ha, .step (.refl (Finset.mem_union_left D ha)) hax hx⟩
  intro x hx y hy
  obtain ⟨a, ha, hax⟩ := anchor x hx
  obtain ⟨b, hb, hby⟩ := anchor y hy
  have hab : Within G.graph (fun w => w ∈ C ∪ D) a b :=
    Within.mono (fun _ hw => Finset.mem_union_left D hw) (hC a ha b hb)
  exact hax.reverse.trans (hab.trans hby)

private theorem actualDiagonalExactColour (G : Graph)
    (T A B U C : Finset (Fin G.n))
    (hc : SevenColour.CriticalAt 6 G)
    (hABT : Disjoint A (B ∪ T)) (hBT : Disjoint B T) (hA : A.Nonempty)
    (hUT : U ⊆ T) (hU : U.Nonempty) (hind : G.graph.IsIndepSet (↑U : Set (Fin G.n)))
    (hCA : C ⊆ A) (hbd : G.boundary C = T)
    (hC : ∀ x ∈ C, ∀ y ∈ C, Within G.graph (fun w => w ∈ C) x y) :
    ∃ f : Fin G.n → Fin 6,
      (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      ∀ u ∈ U, ∀ w ∈ T, f w = f u ↔ w ∈ U := by
  classical
  obtain ⟨c, hcU⟩ := hU
  let R := insert c (T \ U)
  let k : Fin G.n → Fin G.n := fun w => if w ∈ U then c else w
  let M : Fin G.n → Finset (Fin G.n) := fun i => if i = c then C ∪ U else {i}
  have hR (i : Fin G.n) : i ∈ R ↔ i = c ∨ i ∈ T ∧ i ∉ U := by
    simp [R]
  have hRT : R ⊆ T := by
    intro i hi
    rcases (hR i).1 hi with e | hi
    · rw [e]
      exact hUT hcU
    · exact hi.1
  have hk (w : Fin G.n) (hw : w ∈ T) : k w ∈ R := by
    by_cases hwU : w ∈ U
    · exact (hR _).2 (Or.inl (if_pos hwU))
    · rw [show k w = w from if_neg hwU]
      exact (hR w).2 (Or.inr ⟨hw, hwU⟩)
  have hkfix (i : Fin G.n) (hi : i ∈ R) : k i = i := by
    rcases (hR i).1 hi with e | hi
    · rw [e]
      simp [k]
    · exact if_neg hi.2
  have hCn (w : Fin G.n) (hw : w ∈ T) : w ∉ C :=
    fun hwC => (Finset.disjoint_left.mp hABT) (hCA hwC) (Finset.mem_union_right B hw)
  have htrace (i : Fin G.n) (hi : i ∈ R) (w : Fin G.n) (hw : w ∈ T) :
      w ∈ M i ↔ k w = i := by
    by_cases hic : i = c
    · subst i
      by_cases hwU : w ∈ U
      · simp [M, k, hwU]
      · have hwc : w ≠ c := fun e => hwU (e.symm ▸ hcU)
        simp [M, k, hwU, hwc, hCn w hw]
    · have hiU := ((hR i).1 hi).resolve_left hic
      by_cases hwU : w ∈ U
      · have hwi : w ≠ i := fun e => hiU.2 (e ▸ hwU)
        have hci : c ≠ i := fun e => hic e.symm
        simp [M, k, hic, hci, hwU, hwi]
      · simp [M, k, hic, hwU]
  have hM : ∀ i ∈ R, M i ⊆ A ∪ T ∧
      (∀ w ∈ T, w ∈ M i ↔ k w = i) ∧
      (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun w => w ∈ M i) x y) ∧
      G.graph.IsIndepSet (↑(M i ∩ T) : Set (Fin G.n)) := by
    intro i hi
    by_cases hic : i = c
    · subst i
      have hMc : M c = C ∪ U := by simp [M]
      refine ⟨?_, htrace c hi, ?_, ?_⟩
      · rw [hMc]
        intro w hw
        rcases Finset.mem_union.mp hw with hwC | hwU
        · exact Finset.mem_union_left T (hCA hwC)
        · exact Finset.mem_union_right A (hUT hwU)
      · rw [hMc]
        exact actualDiagonalAttach G C U (by rw [hbd]; exact hUT) hC
      · rw [hMc]
        have htoU (w : Fin G.n) (hw : w ∈ (C ∪ U) ∩ T) : w ∈ U := by
          obtain ⟨hwCU, hwT⟩ := Finset.mem_inter.mp hw
          rcases Finset.mem_union.mp hwCU with hwC | hwU
          · exact (hCn w hwT hwC).elim
          · exact hwU
        intro x hx y hy
        exact hind (htoU x hx) (htoU y hy)
    · have hMi : M i = {i} := by simp [M, hic]
      refine ⟨?_, htrace i hi, ?_, ?_⟩
      · rw [hMi]
        intro w hw
        rw [Finset.mem_singleton.mp hw]
        exact Finset.mem_union_right A (hRT hi)
      · rw [hMi]
        intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact .refl (by simp)
      · rw [hMi]
        intro x hx y hy hxy
        change x ∈ ({i} : Finset (Fin G.n)) ∩ T at hx
        change y ∈ ({i} : Finset (Fin G.n)) ∩ T at hy
        have ex := Finset.mem_singleton.mp (Finset.mem_inter.mp hx).1
        have ey := Finset.mem_singleton.mp (Finset.mem_inter.mp hy).1
        exact (hxy (ex.trans ey.symm)).elim
  have hdis : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → Disjoint (M i) (M j) := by
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro w hwi hwj
    have hw : w ∈ T := by
      by_cases hic : i = c
      · have hjc : j ≠ c := fun e => hij (hic.trans e.symm)
        have e : w = j := by simpa [M, hjc] using hwj
        rw [e]
        exact hRT hj
      · have e : w = i := by simpa [M, hic] using hwi
        rw [e]
        exact hRT hi
    exact hij (((htrace i hi w hw).1 hwi).symm.trans ((htrace j hj w hw).1 hwj))
  obtain ⟨f, hf, he, hd⟩ :=
    PaperFour.RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
      G A B T R k M hc hABT hBT hA hRT hk hkfix hM hdis
  refine ⟨f, hf, ?_⟩
  intro u hu w hw
  have hku : k u = c := if_pos hu
  constructor
  · intro heq
    by_contra hwU
    have hkw : k w = w := if_neg hwU
    have hne : k w ≠ k u := by
      rw [hkw, hku]
      exact fun e => hwU (e.symm ▸ hcU)
    have hwbd : w ∈ G.boundary C := by rwa [hbd]
    obtain ⟨_, a, ha, haw⟩ := (actualDiagonalMemBoundary G C w).1 hwbd
    have hwM := (htrace (k w) (hk w hw) w hw).2 rfl
    have haM : a ∈ M (k u) := by simp [M, hku, ha]
    exact hd w hw u (hUT hu) hne ⟨w, hwM, a, haM, haw.symm⟩ heq
  · intro hwU
    exact he w hw u (hUT hu) (by simp [k, hwU, hu])
private def actualDiagonalOwn (G : Graph) (T A U P : Finset (Fin G.n)) : Prop :=
  ∃ f : Fin G.n → Fin 6,
    (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
    ∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ x = y ∨ (x ∈ U ∧ y ∈ U) ∨ (x ∈ P ∧ y ∈ P)

private theorem actualDiagonalPathDemand (G : Graph) (T A B U : Finset (Fin G.n))
    (l a b r : Fin G.n)
    (hc : SevenColour.CriticalAt 6 G) (hk : KConnected 7 G) (hcard : T.card = 7)
    (hsep : G.Separated A B) (hpart : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hA : A.Nonempty) (hB : B.Nonempty) (hnd : [l, a, b, r].Nodup)
    (hT : T = U ∪ {l, a, b, r}) (hUW : Disjoint U {l, a, b, r}) (hU : U.card = 3)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3)
    (hpath : ∀ x ∈ ({l, a, b, r} : Finset (Fin G.n)),
      ∀ y ∈ ({l, a, b, r} : Finset (Fin G.n)),
        G.graph.Adj x y ↔
          ({x, y} : Finset (Fin G.n)) = {l, a} ∨
          ({x, y} : Finset (Fin G.n)) = {a, b} ∨
          ({x, y} : Finset (Fin G.n)) = {b, r})
    (hsym : actualDiagonalOwn G T A U {l, r}) :
    actualDiagonalOwn G T B U {a, r} ∨ actualDiagonalOwn G T B U {b, l} := by
  classical
  let W : Finset (Fin G.n) := {l, a, b, r}
  have hTU : T = U ∪ W := hT
  have hUT : U ⊆ T := by rw [hTU]; exact Finset.subset_union_left
  have hWT : W ⊆ T := by rw [hTU]; exact Finset.subset_union_right
  have hAT : Disjoint A T :=
    Finset.disjoint_left.mpr (fun _ ha ht => ((hpart _).1 ht).1 ha)
  have hBT : Disjoint B T :=
    Finset.disjoint_left.mpr (fun _ hb ht => ((hpart _).1 ht).2 hb)
  have hABT : Disjoint A (B ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro w hwA hw
    rcases Finset.mem_union.mp hw with hwB | hwT
    · exact (Finset.disjoint_left.mp hsep.1) hwA hwB
    · exact (Finset.disjoint_left.mp hAT) hwA hwT
  have hBA : G.Separated B A :=
    ⟨hsep.1.symm, fun y hy x hx e => hsep.2 x hx y hy e.symm⟩
  have hpartBA (w : Fin G.n) : w ∈ T ↔ w ∉ B ∧ w ∉ A :=
    (hpart w).trans and_comm
  obtain ⟨C, hCA, hCbd, hC⟩ :=
    actualDiagonalFullComponent G T A B hk hcard hsep hA hB hpart
  obtain ⟨D, hDB, hDbd, hD⟩ :=
    actualDiagonalFullComponent G T B A hk hcard hBA hB hA hpartBA
  have joins (F L : Finset (Fin G.n)) (hFT : Disjoint F T) (hLF : L ⊆ F)
      (hLbd : G.boundary L = T)
      (hL : ∀ x ∈ L, ∀ y ∈ L, Within G.graph (fun w => w ∈ L) x y)
      (p z t : Fin G.n) (hp : p ∈ W) (hpz : p ≠ z) (hpt : p ≠ t)
      (hz : z ∈ W) (ht : t ∈ W) (u : Fin G.n) (hu : u ∈ U) :
      Within G.graph (fun w => w ∈ (F ∪ T) \ {z, t}) u p := by
    let Q := T \ {z, t}
    have hzt : ({z, t} : Finset (Fin G.n)) ⊆ W := by
      intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with e | e
      · rwa [e]
      · rwa [e]
    have huQ : u ∈ Q := Finset.mem_sdiff.mpr
      ⟨hUT hu, fun huzt => (Finset.disjoint_left.mp hUW) hu (hzt huzt)⟩
    have hpQ : p ∈ Q := Finset.mem_sdiff.mpr ⟨hWT hp, by simp [hpz, hpt]⟩
    have hQ : Q ⊆ G.boundary L := by
      rw [hLbd]
      exact fun _ hw => (Finset.mem_sdiff.mp hw).1
    refine Within.mono (fun w hw => ?_) (actualDiagonalAttach G L Q hQ hL
      u (Finset.mem_union_right L huQ) p (Finset.mem_union_right L hpQ))
    rcases Finset.mem_union.mp hw with hwL | hwQ
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_left T (hLF hwL),
        fun hwzt => (Finset.disjoint_left.mp hFT) (hLF hwL) (hWT (hzt hwzt))⟩
    · exact Finset.mem_sdiff.mpr ⟨Finset.mem_union_right F (Finset.mem_sdiff.mp hwQ).1,
        (Finset.mem_sdiff.mp hwQ).2⟩
  obtain ⟨f, hf, hclasses⟩ := hsym
  have hindU : G.graph.IsIndepSet (↑U : Set (Fin G.n)) := by
    intro x hx y hy _ e
    exact hf x (Finset.mem_union_right A (hUT hx)) y (Finset.mem_union_right A (hUT hy)) e
      ((hclasses x (hUT hx) y (hUT hy)).2 (Or.inr (Or.inl ⟨hx, hy⟩)))
  have hExactB := actualDiagonalExactColour G T A B U C hc hABT hBT hA hUT
    (Finset.card_pos.mp (by omega)) hindU hCA hCbd hC
  have hpair : ({l, r} : Finset (Fin G.n)) ⊆ W := by
    intro w hw
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
    tauto
  have hExactA (u : Fin G.n) (hu : u ∈ U) (w : Fin G.n) (hw : w ∈ T) :
      f w = f u ↔ w ∈ U := by
    rw [hclasses w hw u (hUT hu)]
    have huP : u ∉ ({l, r} : Finset (Fin G.n)) :=
      fun h => (Finset.disjoint_left.mp hUW) hu (hpair h)
    simp only [hu, and_true, huP, and_false, or_false]
    exact ⟨fun h => h.elim (fun e => e.symm ▸ hu) id, Or.inr⟩
  have hPairA (x : Fin G.n) (hx : x ∈ W) (y : Fin G.n) (hy : y ∈ W) :
      f x = f y ↔ x = y ∨ x ∈ ({l, r} : Finset (Fin G.n)) ∧ y ∈ ({l, r} : Finset (Fin G.n)) := by
    rw [hclasses x (hWT hx) y (hWT hy)]
    have hxU : x ∉ U := fun hu => (Finset.disjoint_left.mp hUW) hu hx
    simp [hxU]
  have promote (P : Finset (Fin G.n)) (hPW : P ⊆ W)
      (ho : ∃ g : Fin G.n → Fin 6,
        (∀ x ∈ B ∪ T, ∀ y ∈ B ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
        (∀ u ∈ U, ∀ w ∈ T, g w = g u ↔ w ∈ U) ∧
        ∀ x ∈ W, ∀ y ∈ W, g x = g y ↔ x = y ∨ x ∈ P ∧ y ∈ P) :
      actualDiagonalOwn G T B U P := by
    obtain ⟨g, hg, he, hp⟩ := ho
    refine ⟨g, hg, ?_⟩
    intro x hx y hy
    by_cases hxU : x ∈ U
    · have hxP : x ∉ P := fun h => (Finset.disjoint_left.mp hUW) hxU (hPW h)
      have hxy : x = y → y ∈ U := fun e => e ▸ hxU
      rw [show (g x = g y ↔ g y = g x) from eq_comm, he x hxU y hy]
      tauto
    · by_cases hyU : y ∈ U
      · have hyP : y ∉ P := fun h => (Finset.disjoint_left.mp hUW) hyU (hPW h)
        have hxy : x ≠ y := fun e => hxU (e.symm ▸ hyU)
        rw [he y hyU x hx]
        tauto
      · rw [hTU] at hx hy
        have hxW := (Finset.mem_union.mp hx).resolve_left hxU
        have hyW := (Finset.mem_union.mp hy).resolve_left hyU
        simpa [hxU] using hp x hxW y hyW
  rcases PaperFour.FourTriplePathOffDiagonalDemand.four_triple_path_off_diagonal_demand
      G T A B U l a b r hc hsep hpart hnd hT hUW hU hpath
      ⟨f, hf, hExactA, hPairA⟩ hExactB with h | h | h | h
  · exact Or.inl (promote {a, r} (by
      intro w hw
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      tauto) h)
  · exact Or.inr (promote {b, l} (by
      intro w hw
      simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw ⊢
      tauto) h)
  · exact (actualDiagonalObstructionFalse G T A B U W hc hsep hpart hA hTU hUW hU hind
      (joins A C hAT hCA hCbd hC) h).elim
  · exact (actualDiagonalObstructionFalse G T B A U W hc hBA hpartBA hB hTU hUW hU hind
      (joins B D hBT hDB hDbd hD) h).elim
private theorem actualDiagonalPairMembership {V : Type*} [DecidableEq V]
    (x y a b : V) (hxy : x ≠ y) :
    (x = a ∨ x = b) ∧ (y = a ∨ y = b) ↔ ({x, y} : Finset V) = {a, b} := by
  constructor
  · rintro ⟨hx, hy⟩
    rcases hx with hx | hx <;> rcases hy with hy | hy
    · exact (hxy (hx.trans hy.symm)).elim
    · rw [hx, hy]
    · ext w
      simp [hx, hy, or_comm]
    · exact (hxy (hx.trans hy.symm)).elim
  · intro h
    have hx : x ∈ ({a, b} : Finset V) := by rw [← h]; simp
    have hy : y ∈ ({a, b} : Finset V) := by rw [← h]; simp
    simpa only [Finset.mem_insert, Finset.mem_singleton] using And.intro hx hy

theorem four_triple_actual_diagonal_type_demand : ∀ (G : Graph) (T : Finset (Fin G.n)) (E : Fin 2 → Finset (Fin G.n)) (r a b : Fin G.n) (u v : Fin 2 → Fin G.n), let U := fun i j : Fin 2 => ({r,u i,v j} : Finset (Fin G.n)); let own := fun (s : Fin 2) (X Y : Finset (Fin G.n)) => ∃ f : Fin G.n → Fin 6, (∀ x ∈ E s ∪ T, ∀ y ∈ E s ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ x ∈ T, ∀ y ∈ T, f x = f y ↔ x = y ∨ (x ∈ X ∧ y ∈ X) ∨ (x ∈ Y ∧ y ∈ Y)); SevenColour.CriticalAt 6 G → KConnected 7 G → G.Separated (E 0) (E 1) → (∀ x, x ∈ T ↔ x ∉ E 0 ∧ x ∉ E 1) → (∀ s, (E s).Nonempty) → [r,u 0,u 1,v 0,v 1,a,b].Nodup → T = {r,u 0,u 1,v 0,v 1,a,b} → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (G.graph.Adj x y ↔ (x ∈ ({r,a,b} : Finset (Fin G.n)) ∧ y ∈ ({r,a,b} : Finset (Fin G.n))) ∨ (x ∈ ({a,u 0,u 1} : Finset (Fin G.n)) ∧ y ∈ ({a,u 0,u 1} : Finset (Fin G.n))) ∨ (x ∈ ({b,v 0,v 1} : Finset (Fin G.n)) ∧ y ∈ ({b,v 0,v 1} : Finset (Fin G.n))))) → (∀ i j, (own 0 (U i j) {u (i+1),v (j+1)} ↔ i = j) ∧ (own 1 (U i j) {u (i+1),v (j+1)} ↔ i ≠ j)) → ∀ s i j, (i = j ↔ s = 1) → own s (U i j) {a,v (j+1)} ∨ own s (U i j) {b,u (i+1)} := by
  classical
  intro G T E r a b u v U own hc hk hsep hpart hE hnd hT hind hgraph hdiag s i j hpos
  have bit : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
  have h01 : (0 : Fin 2) + 1 = 1 := by decide
  have h11 : (1 : Fin 2) + 1 = 0 := by decide
  have hcard : T.card = 7 := by
    rw [hT]
    simpa using List.toFinset_card_of_nodup hnd
  let l := u (i + 1)
  let d := v (j + 1)
  let X := U i j
  let W : Finset (Fin G.n) := {l, a, b, d}
  have pull (x : Fin G.n) (L R : List (Fin G.n)) :
      (L ++ x :: R).Perm (x :: (L ++ R)) := by
    induction L with
    | nil => exact List.Perm.refl _
    | cons y L ih =>
      change (y :: (L ++ x :: R)).Perm (x :: y :: (L ++ R))
      exact (List.Perm.cons y ih).trans (by apply List.Perm.swap)
  have last (x : Fin G.n) : [x, a, b].Perm [a, b, x] :=
    (pull a [x] [b]).trans (List.Perm.cons a (pull b [x] []))
  have hperm : [r, u 0, u 1, v 0, v 1, a, b].Perm [r, u i, v j, l, a, b, d] := by
    change [r, u 0, u 1, v 0, v 1, a, b].Perm [r, u i, v j, u (i + 1), a, b, v (j + 1)]
    rcases bit i with hi | hi <;> rcases bit j with hj | hj <;>
      simp only [hi, hj, h01, h11] <;> apply List.Perm.cons
    · apply List.Perm.cons
      exact (pull (v 0) [u 1] [v 1, a, b]).trans
        (List.Perm.cons (v 0) (List.Perm.cons (u 1) (last (v 1))))
    · apply List.Perm.cons
      exact (pull (v 1) [u 1, v 0] [a, b]).trans
        (List.Perm.cons (v 1) (List.Perm.cons (u 1) (last (v 0))))
    · exact (pull (u 1) [u 0] [v 0, v 1, a, b]).trans
        (List.Perm.cons (u 1) ((pull (v 0) [u 0] [v 1, a, b]).trans
          (List.Perm.cons (v 0) (List.Perm.cons (u 0) (last (v 1))))))
    · exact (pull (u 1) [u 0] [v 0, v 1, a, b]).trans
        (List.Perm.cons (u 1) ((pull (v 1) [u 0, v 0] [a, b]).trans
          (List.Perm.cons (v 1) (List.Perm.cons (u 0) (last (v 0))))))
  have hn : [r, u i, v j, l, a, b, d].Nodup := hperm.nodup_iff.mp hnd
  have hTX : T = X ∪ W := by
    rw [hT]
    apply Finset.ext
    intro w
    have hm : w ∈ [r, u 0, u 1, v 0, v 1, a, b] ↔ w ∈ [r, u i, v j, l, a, b, d] :=
      hperm.mem_iff
    simp [List.mem_cons] at hm
    simpa only [X, U, W, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, or_assoc] using hm
  have huTri : ({a, u 0, u 1} : Finset (Fin G.n)) = {a, u i, l} := by
    change ({a, u 0, u 1} : Finset (Fin G.n)) = {a, u i, u (i + 1)}
    rcases bit i with hi | hi
    · simp only [hi, h01]
    · rw [hi, h11]
      apply Finset.ext
      intro w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_congr Iff.rfl or_comm
  have hvTri : ({b, v 0, v 1} : Finset (Fin G.n)) = {b, v j, d} := by
    change ({b, v 0, v 1} : Finset (Fin G.n)) = {b, v j, v (j + 1)}
    rcases bit j with hj | hj
    · simp only [hj, h01]
    · rw [hj, h11]
      apply Finset.ext
      intro w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      exact or_congr Iff.rfl or_comm
  obtain ⟨hr, hn₁⟩ := List.nodup_cons.mp hn
  obtain ⟨hu, hn₂⟩ := List.nodup_cons.mp hn₁
  obtain ⟨hv, hpathNd⟩ := List.nodup_cons.mp hn₂
  have hXcard : X.card = 3 := by
    have hXnd : [r, u i, v j].Nodup := by
      refine List.nodup_cons.mpr ⟨?_, List.nodup_cons.mpr ⟨?_, by simp⟩⟩
      · intro h
        apply hr
        rcases List.mem_cons.mp h with e | h
        · exact List.mem_cons.mpr (Or.inl e)
        · have e : r = v j := by simpa using h
          exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl e)))
      · intro h
        have e : u i = v j := by simpa using h
        exact hu (List.mem_cons.mpr (Or.inl e))
    change ({r, u i, v j} : Finset (Fin G.n)).card = 3
    simpa using List.toFinset_card_of_nodup hXnd
  have hXW : Disjoint X W := by
    apply Finset.disjoint_left.mpr
    intro w hwX hwW
    have hwL : w ∈ [l, a, b, d] := by simpa [W, List.mem_cons] using hwW
    simp only [X, U, Finset.mem_insert, Finset.mem_singleton] at hwX
    rcases hwX with e | e | e
    · rw [e] at hwL
      exact hr (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inr hwL))))
    · rw [e] at hwL
      exact hu (List.mem_cons.mpr (Or.inr hwL))
    · rw [e] at hwL
      exact hv hwL
  have hWT : W ⊆ T := by rw [hTX]; exact Finset.subset_union_right
  have noX (x : Fin G.n) (hx : x ∈ W) : x ≠ r ∧ x ≠ u i ∧ x ≠ v j := by
    have hnX : x ∉ X := fun h => (Finset.disjoint_left.mp hXW) h hx
    simpa only [X, U, Finset.mem_insert, Finset.mem_singleton, not_or] using hnX
  have hpath (x : Fin G.n) (hx : x ∈ W) (y : Fin G.n) (hy : y ∈ W) :
      G.graph.Adj x y ↔
        ({x, y} : Finset (Fin G.n)) = {l, a} ∨
        ({x, y} : Finset (Fin G.n)) = {a, b} ∨
        ({x, y} : Finset (Fin G.n)) = {b, d} := by
    by_cases hxy : x = y
    · rw [hxy]
      have notPair (c e : Fin G.n) (hne : c ≠ e) :
          ({y, y} : Finset (Fin G.n)) ≠ {c, e} := by
        intro h
        have hcy : c ∈ ({y, y} : Finset (Fin G.n)) := by rw [h]; simp
        have hey : e ∈ ({y, y} : Finset (Fin G.n)) := by rw [h]; simp
        have ec : c = y := by simpa using hcy
        have ee : e = y := by simpa using hey
        exact hne (ec.trans ee.symm)
      obtain ⟨hl, hn₃⟩ := List.nodup_cons.mp hpathNd
      obtain ⟨ha, hn₄⟩ := List.nodup_cons.mp hn₃
      have hb := (List.nodup_cons.mp hn₄).1
      constructor
      · intro h
        exact (h.ne rfl).elim
      · rintro (h | h | h)
        · exact (notPair l a (fun e => hl (List.mem_cons.mpr (Or.inl e))) h).elim
        · exact (notPair a b (fun e => ha (List.mem_cons.mpr (Or.inl e))) h).elim
        · exact (notPair b d (fun e => hb (List.mem_cons.mpr (Or.inl e))) h).elim
    · obtain ⟨hxr, hxu, hxv⟩ := noX x hx
      obtain ⟨hyr, hyu, hyv⟩ := noX y hy
      rw [hgraph x (hWT hx) y (hWT hy) hxy, huTri, hvTri]
      simp only [Finset.mem_insert, Finset.mem_singleton, hxr, hxu, hxv, hyr, hyu, hyv, false_or]
      have hal : ({a, l} : Finset (Fin G.n)) = {l, a} := by
        apply Finset.ext
        intro w
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact or_comm
      rw [actualDiagonalPairMembership x y a b hxy, actualDiagonalPairMembership x y a l hxy,
        actualDiagonalPairMembership x y b d hxy, hal]
      exact or_left_comm
  have applyPath (s t : Fin 2) (hst : G.Separated (E t) (E s))
      (hpt : ∀ w, w ∈ T ↔ w ∉ E t ∧ w ∉ E s) (ho : own t X {l, d}) :
      own s X {a, d} ∨ own s X {b, l} :=
    actualDiagonalPathDemand G T (E t) (E s) X l a b d hc hk hcard hst hpt
      (hE t) (hE s) hpathNd hTX hXW hXcard hind hpath ho
  rcases bit s with hs | hs
  · rw [hs] at hpos ⊢
    have hij : i ≠ j := fun e => (by decide : (0 : Fin 2) ≠ 1) (hpos.mp e)
    have hswap : G.Separated (E 1) (E 0) :=
      ⟨hsep.1.symm, fun y hy x hx e => hsep.2 x hx y hy e.symm⟩
    exact applyPath 0 1 hswap (fun w => (hpart w).trans and_comm) ((hdiag i j).2.mpr hij)
  · rw [hs] at hpos ⊢
    exact applyPath 1 0 hsep hpart ((hdiag i j).1.mpr (hpos.mpr rfl))

end PaperFour.FourTripleActualDiagonalTypeDemand

#print axioms PaperFour.FourTripleActualDiagonalTypeDemand.four_triple_actual_diagonal_type_demand
