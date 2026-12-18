import PaperFour.PairRuleFirstQuotient
import PaperFour.PairRuleReroutedResidualPrescription
import PaperFour.PairRuleProtectedResidualRepaint
import PaperFour.StableIntervalEveryFreshPartition
import PaperFour.Glue

namespace PaperFour.PairRuleColourableFromSameColourInterchanges
open C21 C21.Graph Finset
open scoped Classical
private theorem matching_sides_of_nonseparating_reroute
    (G : Graph) (T A B U R X : Finset (Fin G.n))
    (p q z t : Fin G.n) (f : Fin G.n → Fin 6) :
    let H := A ∪ T
    let W := ({p,q,z,t} : Finset (Fin G.n))
    let P := fun u => (H \ ({z,t} : Finset (Fin G.n))).filter
      (fun w => Within G.graph
        (fun a => a ∈ H \ ({z,t} : Finset (Fin G.n)) ∧
          (f a = 0 ∨ f a = 2 ∨ f a = 3)) u w)
    let C := fun u => (H \ (R ∪ {z,t})).filter
      (fun w => Within G.graph (fun a => a ∈ H \ (R ∪ {z,t})) u w)
    let proper := fun (E : Finset (Fin G.n)) (d : Fin G.n → Fin 6) =>
      ∀ a ∈ E ∪ T, ∀ b ∈ E ∪ T, G.graph.Adj a b → d a ≠ d b
    SevenColour.CriticalAt 6 G →
    G.Separated A B →
    (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) →
    A.Nonempty →
    [p,q,z,t].Nodup →
    T = U ∪ W →
    Disjoint U W →
    U.card = 3 →
    ¬ G.graph.Adj p q →
    (∀ a b, a ∈ U → b ∈ U → ¬ G.graph.Adj a b) →
    (∃ a ∈ W, ∃ b ∈ W, G.graph.Adj a b) →
    (∀ u ∈ U, Within G.graph (fun a => a ∈ H \ ({z,t} : Finset (Fin G.n))) u p) →
    R ∪ {z,t} ⊆ H →
    R ∩ T = {p,q} →
    U ⊆ H \ (R ∪ {z,t}) →
    (∀ u ∈ U, ∀ v ∈ U, u ≠ v → C u ≠ C v) →
    proper A f →
    f z = 2 →
    f t = 3 →
    (∀ u ∈ U, f u = 0) →
    (∀ w ∈ R, f w = 1 ∨ f w = 4) →
    (∀ b : Fin G.n → Fin 6, proper B b → b p = 1 → b q = 1 →
      (b z = 2 ∧ b t = 3 ∨ b z = 1 ∧ b t = 3 ∨
        b z = 2 ∧ b t = 1 ∨ b z = 2 ∧ b t = 2) →
      ∃ e, proper A e ∧ (∀ w ∈ W, e w = b w) ∧
        ((∀ w ∈ H, e w = f w) ∨
          (e z = 1 ∧ e t = 3 ∧
            ∀ w ∈ H, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 2 (f w)) ∨
          (e z = 2 ∧ e t = 1 ∧
            ∀ w ∈ H, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)) ∨
          (e z = 2 ∧ e t = 2 ∧
            ∀ w ∈ H, e w = f w ∨ e w = Equiv.swap (2 : Fin 6) 3 (f w)))) →
    X ⊆ H \ (({z,t} : Finset (Fin G.n)) ∪ U.biUnion P) →
    X ∩ T = {p,q} →
    (∀ a ∈ X, ∀ b ∈ X, Within G.graph (fun w => w ∈ X) a b) →
    ∀ u ∈ U, ∀ v ∈ U, u ≠ v →
      Within G.graph (fun w => w ∈ H \ (X ∪ {z,t})) u v →
      ∃ d b, proper A d ∧ proper B b ∧ ∀ w ∈ T, d w = b w := by
  classical
  intro H W P C proper hcrit hsep hcut hA hnodup hT hdisj hUcard hpq hUi hWe
    hUp hRH hRT hUN hdistinct hf hfz hft hfU hfR hmatch hX hXT hconn u hu v hv huv huvPath
  let N' := H \ (X ∪ {z,t})
  let C' := fun a => N'.filter (fun w => Within G.graph (fun x => x ∈ N') a w)
  have hEq : C' u = C' v := by
    ext w
    constructor
    · intro hw
      obtain ⟨hwN, hpath⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwN, huvPath.reverse.trans hpath⟩
    · intro hw
      obtain ⟨hwN, hpath⟩ := Finset.mem_filter.mp hw
      exact Finset.mem_filter.mpr ⟨hwN, huvPath.trans hpath⟩
  have hle : (U.image C').card ≤ U.card := Finset.card_image_le
  have hne : (U.image C').card ≠ U.card := by
    intro h
    exact huv ((Finset.card_image_iff.mp h) hu hv hEq)
  have hsmall : (U.image C').card ≤ 2 := by omega
  obtain ⟨b, hb, hbp, hbq, hmode, hbU, hbP⟩ :=
    PairRuleReroutedResidualPrescription.pair_rule_rerouted_residual_prescription
      G T A B U X p q z t f hcrit hsep hcut hA hnodup hT hdisj hUcard hpq hUi
      hWe hUp hX hXT hconn hfU hsmall
  obtain ⟨e, he, heW, heMode⟩ := hmatch b hb hbp hbq hmode
  have hzt : z ≠ t := by
    intro h
    subst t
    simp [List.nodup_cons] at hnodup
  have hbP' : ∀ u ∈ U, ∀ s ∈ ({z,t} : Finset (Fin G.n)),
      b u = e s → ∀ a ∈ P u, ¬ G.graph.Adj a s := by
    intro x hx s hs hxs
    have hsW : s ∈ W := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hs
      rcases hs with hz | ht
      · simp [W, hz]
      · simp [W, ht]
    exact hbP x hx s hs (hxs.trans (heW s hsW))
  obtain ⟨d, hd, hdU, hdout⟩ :=
    PairRuleProtectedResidualRepaint.pair_rule_protected_residual_repaint
      G H U R z t f e b hzt hRH hUN hf he hfz hft hfU hfR hdistinct heMode
      (by
        intro x hx
        obtain ⟨hn, hc⟩ := hbU x hx
        exact ⟨hn, hc.imp_right (fun h =>
          h.imp_right (fun h => h.imp
            (fun hz => hz.trans (heW z (by simp [W])).symm)
            (fun ht => ht.trans (heW t (by simp [W])).symm)))⟩)
      hbP'
  have hpR : p ∈ R :=
    (Finset.mem_inter.mp (show p ∈ R ∩ T by rw [hRT]; simp)).1
  have hqR : q ∈ R :=
    (Finset.mem_inter.mp (show q ∈ R ∩ T by rw [hRT]; simp)).1
  have hWout : W ⊆ R ∪ {z,t} := by
    intro w hw
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    · exact Finset.mem_union.mpr (Or.inl (hw.symm ▸ hpR))
    · exact Finset.mem_union.mpr (Or.inl (hw.symm ▸ hqR))
    · exact Finset.mem_union.mpr (Or.inr (by simp [hw]))
    · exact Finset.mem_union.mpr (Or.inr (by simp [hw]))
  refine ⟨d, b, hd, hb, ?_⟩
  intro w hw
  have hwH : w ∈ H := Finset.mem_union.mpr (Or.inr hw)
  rw [hT] at hw
  rcases Finset.mem_union.mp hw with hwU | hwW
  · exact hdU w hwU
  · have hout : w ∉ U.biUnion C := by
      intro hm
      obtain ⟨a, _, hwa⟩ := Finset.mem_biUnion.mp hm
      exact (Finset.mem_sdiff.mp (Finset.mem_filter.mp hwa).1).2 (hWout hwW)
    exact (hdout w (Finset.mem_sdiff.mpr ⟨hwH, hout⟩)).trans (heW w hwW)
private theorem realize_prescribed_pair_interchange
    (G : Graph) (D : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f b : Fin G.n → Fin 6) :
    let W := ({p,q,z,t} : Finset (Fin G.n))
    let K := ({1,2,3} : Finset (Fin 6))
    let proper := fun (g : Fin G.n → Fin 6) =>
      ∀ a ∈ D, ∀ w ∈ D, G.graph.Adj a w → g a ≠ g w
    W ⊆ D → proper f →
    f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    (∀ i ∈ K, ∀ j ∈ K, i < j →
      (∀ a ∈ W, ∀ w ∈ W, f a = i → f w = j → ¬ G.graph.Adj a w) →
      ∃ e : Fin G.n → Fin 6, proper e ∧
        (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap i j (f w)) ∧
        (∀ w ∈ W, f w = i ∨ f w = j → e w = i)) →
    (∀ a ∈ W, ∀ w ∈ W, G.graph.Adj a w → b a ≠ b w) →
    b p = 1 → b q = 1 →
    (b z = 2 ∧ b t = 3 ∨ b z = 1 ∧ b t = 3 ∨
      b z = 2 ∧ b t = 1 ∨ b z = 2 ∧ b t = 2) →
    ∃ e : Fin G.n → Fin 6, proper e ∧ (∀ w ∈ W, e w = b w) ∧
      ((∀ w ∈ D, e w = f w) ∨
        (e z = 1 ∧ e t = 3 ∧
          ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 2 (f w)) ∨
        (e z = 2 ∧ e t = 1 ∧
          ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (1 : Fin 6) 3 (f w)) ∨
        (e z = 2 ∧ e t = 2 ∧
          ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap (2 : Fin 6) 3 (f w))) := by
  classical
  intro W K proper hWD hf hfp hfq hfz hft hswap hb hbp hbq hmode
  have hpW : p ∈ W := by simp [W]
  have hqW : q ∈ W := by simp [W]
  have hzW : z ∈ W := by simp [W]
  have htW : t ∈ W := by simp [W]
  have h21 : (2 : Fin 6) ≠ 1 := by decide
  have h31 : (3 : Fin 6) ≠ 1 := by decide
  have h32 : (3 : Fin 6) ≠ 2 := by decide
  let label (i : Fin 6) := if i = 1 then 1 else if i = 2 then b z else b t
  have hlabel (w : Fin G.n) (hw : w ∈ W) : b w = label (f w) := by
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    · simpa only [hw, hfp, label, if_pos rfl] using hbp
    · simpa only [hw, hfq, label, if_pos rfl] using hbq
    · simp [hw, hfz, label, h21]
    · simp only [hw, hft, label, if_neg h31, if_neg h32]
  have hmerge (i : Fin 6) (hi : i ∈ K) (j : Fin 6) (hj : j ∈ K)
      (hij : i < j) (hl : label i = label j) :
      ∃ e : Fin G.n → Fin 6, proper e ∧
        (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap i j (f w)) ∧
        (∀ w ∈ W, f w = i ∨ f w = j → e w = i) := by
    apply hswap i hi j hj hij
    intro a ha w hw hai hwj hadj
    have ha' : b a = label i := (hlabel a ha).trans (congrArg label hai)
    have hw' : b w = label j := (hlabel w hw).trans (congrArg label hwj)
    exact hb a ha w hw hadj (ha'.trans (hl.trans hw'.symm))
  have hstay {e : Fin G.n → Fin 6} {i j : Fin 6}
      (he : ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap i j (f w))
      {w : Fin G.n} (hw : w ∈ W) (hi : f w ≠ i) (hj : f w ≠ j) :
      e w = f w := by
    rcases he w (hWD hw) with h | h
    · exact h
    · simpa only [Equiv.swap_apply_of_ne_of_ne hi hj] using h
  have hagree {e : Fin G.n → Fin 6}
      (hp : e p = b p) (hq : e q = b q) (hz : e z = b z) (ht : e t = b t) :
      ∀ w ∈ W, e w = b w := by
    intro w hw
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    · simpa only [hw] using hp
    · simpa only [hw] using hq
    · simpa only [hw] using hz
    · simpa only [hw] using ht
  rcases hmode with ⟨hz, ht⟩ | ⟨hz, ht⟩ | ⟨hz, ht⟩ | ⟨hz, ht⟩
  · exact ⟨f, hf, hagree (hfp.trans hbp.symm) (hfq.trans hbq.symm)
        (hfz.trans hz.symm) (hft.trans ht.symm), Or.inl (fun _ _ => rfl)⟩
  · obtain ⟨e, he, hs, hm⟩ :=
      hmerge 1 (by simp [K]) 2 (by simp [K]) (by decide) (by simp [label, h21, hz])
    have ez := hm z hzW (Or.inr hfz)
    have et : e t = 3 := (hstay hs htW
      (by simpa only [hft] using h31) (by simpa only [hft] using h32)).trans hft
    exact ⟨e, he, hagree ((hm p hpW (Or.inl hfp)).trans hbp.symm)
      ((hm q hqW (Or.inl hfq)).trans hbq.symm) (ez.trans hz.symm) (et.trans ht.symm),
      Or.inr (Or.inl ⟨ez, et, hs⟩)⟩
  · obtain ⟨e, he, hs, hm⟩ :=
      hmerge 1 (by simp [K]) 3 (by simp [K]) (by decide) (by simp [label, h31, h32, ht])
    have ez : e z = 2 := (hstay hs hzW
      (by simpa only [hfz] using h21) (by simpa only [hfz] using h32.symm)).trans hfz
    have et := hm t htW (Or.inr hft)
    exact ⟨e, he, hagree ((hm p hpW (Or.inl hfp)).trans hbp.symm)
      ((hm q hqW (Or.inl hfq)).trans hbq.symm) (ez.trans hz.symm) (et.trans ht.symm),
      Or.inr (Or.inr (Or.inl ⟨ez, et, hs⟩))⟩
  · obtain ⟨e, he, hs, hm⟩ :=
      hmerge 2 (by simp [K]) 3 (by simp [K]) (by decide)
        (by simp [label, h21, h31, h32, hz, ht])
    have ep : e p = f p := hstay hs hpW
      (by simpa only [hfp] using h21.symm) (by simpa only [hfp] using h31.symm)
    have eq : e q = f q := hstay hs hqW
      (by simpa only [hfq] using h21.symm) (by simpa only [hfq] using h31.symm)
    have ez := hm z hzW (Or.inl hfz)
    have et := hm t htW (Or.inr hft)
    exact ⟨e, he, hagree (ep.trans (hfp.trans hbp.symm)) (eq.trans (hfq.trans hbq.symm))
      (ez.trans hz.symm) (et.trans ht.symm), Or.inr (Or.inr (Or.inr ⟨ez, et, hs⟩))⟩
private theorem interval_repaint_matches_pair_partition
    (G : Graph) (D U : Finset (Fin G.n)) (p q z t : Fin G.n)
    (f g b : Fin G.n → Fin 6) :
    let W := ({p,q,z,t} : Finset (Fin G.n))
    let K := ({1,2,3} : Finset (Fin 6))
    let proper := fun (d : Fin G.n → Fin 6) =>
      ∀ a ∈ D, ∀ w ∈ D, G.graph.Adj a w → d a ≠ d w
    U ⊆ D → W ⊆ D →
    proper f → proper g →
    f p = 1 → f q = 1 → f z = 2 → f t = 3 →
    (∀ u ∈ U, f u = 0) →
    (∀ w ∈ D, ∀ i ∈ K, g w = i ↔ f w = i) →
    (∀ u ∈ U, ∀ v ∈ U, g u = g v ↔ b u = b v) →
    (∀ a ∈ W, ∀ w ∈ W, G.graph.Adj a w → b a ≠ b w) →
    b p = b q →
    Disjoint (U.image b) (W.image b) →
    (∃ a ∈ W, ∃ w ∈ W, G.graph.Adj a w) →
    (∀ i ∈ K, ∀ j ∈ K, i < j →
      (∀ a ∈ W, ∀ w ∈ W, f a = i → f w = j → ¬ G.graph.Adj a w) →
      ∃ e : Fin G.n → Fin 6, proper e ∧
        (∀ w ∈ D, e w = f w ∨ e w = Equiv.swap i j (f w)) ∧
        (∀ w ∈ W, f w = i ∨ f w = j → e w = i)) →
    ∃ d, proper d ∧ ∀ a ∈ U ∪ W, ∀ w ∈ U ∪ W, d a = d w ↔ b a = b w := by
  classical
  intro W K proper hUD hWD hf hg hfp hfq hfz hft hfU hfib hpart hb hpq hdisj hedge hswap
  have h21 : (2 : Fin 6) ≠ 1 := by decide
  have h31 : (3 : Fin 6) ≠ 1 := by decide
  have h32 : (3 : Fin 6) ≠ 2 := by decide
  have hvalues (w : Fin G.n) (hw : w ∈ W) : b w = b p ∨ b w = b z ∨ b w = b t := by
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    · exact Or.inl (congrArg b hw)
    · exact Or.inl ((congrArg b hw).trans hpq.symm)
    · exact Or.inr (Or.inl (congrArg b hw))
    · exact Or.inr (Or.inr (congrArg b hw))
  have hnot : ¬ (b z = b p ∧ b t = b p) := by
    rintro ⟨hz, ht⟩
    obtain ⟨a, ha, w, hw, hadj⟩ := hedge
    have hc (x : Fin G.n) (hx : x ∈ W) : b x = b p := by
      rcases hvalues x hx with h | h | h
      · exact h
      · exact h.trans hz
      · exact h.trans ht
    exact hb a ha w hw hadj ((hc a ha).trans (hc w hw).symm)
  let norm (c : Fin 6) : Fin 6 := if c = b p then 1 else if c = b z then 2 else 3
  let unnorm (i : Fin 6) : Fin 6 := if i = 1 then b p else if i = 2 then b z else b t
  let b' (w : Fin G.n) := norm (b w)
  have hrecover (w : Fin G.n) (hw : w ∈ W) : unnorm (b' w) = b w := by
    by_cases hp : b w = b p
    · simp [b', norm, unnorm, hp]
    · by_cases hz : b w = b z
      · have hzp : b z ≠ b p := fun h => hp (hz.trans h)
        simp [b', norm, unnorm, hz, hzp, h21]
      · have ht : b w = b t := (hvalues w hw).resolve_left hp |>.resolve_left hz
        simpa [b', norm, unnorm, hp, hz, h31, h32] using ht.symm
  have hnorm {a w : Fin G.n} (ha : a ∈ W) (hw : w ∈ W) : b' a = b' w ↔ b a = b w := by
    constructor
    · intro h
      exact (hrecover a ha).symm.trans ((congrArg unnorm h).trans (hrecover w hw))
    · exact congrArg norm
  have hbp' : b' p = 1 := by simp [b', norm]
  have hbq' : b' q = 1 := by simp [b', norm, ← hpq]
  have hmode : b' z = 2 ∧ b' t = 3 ∨ b' z = 1 ∧ b' t = 3 ∨
      b' z = 2 ∧ b' t = 1 ∨ b' z = 2 ∧ b' t = 2 := by
    by_cases hz : b z = b p
    · have ht : b t ≠ b p := fun h => hnot ⟨hz, h⟩
      have htz : b t ≠ b z := fun h => ht (h.trans hz)
      exact Or.inr (Or.inl ⟨by simp [b', norm, hz], by simp [b', norm, ht, htz]⟩)
    · have hz' : b' z = 2 := by simp [b', norm, hz]
      by_cases ht : b t = b p
      · exact Or.inr (Or.inr (Or.inl ⟨hz', by simp [b', norm, ht]⟩))
      · by_cases htz : b t = b z
        · have ht' : b' t = 2 := by simp [b', norm, htz, hz]
          exact Or.inr (Or.inr (Or.inr ⟨hz', ht'⟩))
        · exact Or.inl ⟨hz', by simp [b', norm, ht, htz]⟩
  obtain ⟨e, he, heW, hchange⟩ :=
    realize_prescribed_pair_interchange G D p q z t f b' hWD hf hfp hfq hfz hft hswap
      (fun a ha w hw hadj h => hb a ha w hw hadj ((hnorm ha hw).mp h)) hbp' hbq' hmode
  have hkeep {i j : Fin 6} (hi : i ∈ K) (hj : j ∈ K)
      (hs : ∀ w ∈ D, e w = f w ∨ e w = Equiv.swap i j (f w))
      {w : Fin G.n} (hw : w ∈ D) (hwK : f w ∈ K) : e w ∈ K := by
    rcases hs w hw with h | h
    · rw [h]
      exact hwK
    · rw [h]
      by_cases hwi : f w = i
      · simpa only [hwi, Equiv.swap_apply_left] using hj
      · by_cases hwj : f w = j
        · simpa only [hwj, Equiv.swap_apply_right] using hi
        · simpa only [Equiv.swap_apply_of_ne_of_ne hwi hwj] using hwK
  have heK {w : Fin G.n} (hw : w ∈ D) (hwK : f w ∈ K) : e w ∈ K := by
    rcases hchange with hs | ⟨_, _, hs⟩ | ⟨_, _, hs⟩ | ⟨_, _, hs⟩
    · rw [hs w hw]
      exact hwK
    · exact hkeep (by simp [K]) (by simp [K]) hs hw hwK
    · exact hkeep (by simp [K]) (by simp [K]) hs hw hwK
    · exact hkeep (by simp [K]) (by simp [K]) hs hw hwK
  have hgout {w : Fin G.n} (hw : w ∈ D) (hwK : f w ∉ K) : g w ∉ K := by
    intro h
    have hfg := (hfib w hw (g w) h).mp rfl
    exact hwK (hfg.symm ▸ h)
  let d (w : Fin G.n) := if f w ∈ K then e w else g w
  have hd : proper d := by
    intro a ha w hw hadj
    by_cases haK : f a ∈ K <;> by_cases hwK : f w ∈ K
    · simpa only [d, if_pos haK, if_pos hwK] using he a ha w hw hadj
    · intro h
      have h' : e a = g w := by simpa only [d, if_pos haK, if_neg hwK] using h
      exact hgout hw hwK (h' ▸ heK ha haK)
    · intro h
      have h' : g a = e w := by simpa only [d, if_neg haK, if_pos hwK] using h
      exact hgout ha haK (h'.symm ▸ heK hw hwK)
    · simpa only [d, if_neg haK, if_neg hwK] using hg a ha w hw hadj
  have hUout {u : Fin G.n} (hu : u ∈ U) : f u ∉ K := by
    rw [hfU u hu]
    change (0 : Fin 6) ∉ ({1,2,3} : Finset (Fin 6))
    decide
  have hWold {w : Fin G.n} (hw : w ∈ W) : f w ∈ K := by
    simp only [W, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with hw | hw | hw | hw
    · simp [K, hw, hfp]
    · simp [K, hw, hfq]
    · simp [K, hw, hfz]
    · simp [K, hw, hft]
  have hdU {u : Fin G.n} (hu : u ∈ U) : d u = g u := if_neg (hUout hu)
  have hdW {w : Fin G.n} (hw : w ∈ W) : d w = b' w :=
    (if_pos (hWold hw)).trans (heW w hw)
  have hdUW {u w : Fin G.n} (hu : u ∈ U) (hw : w ∈ W) : d u ≠ d w := by
    intro h
    have h' : g u = e w := by simpa only [d, if_neg (hUout hu), if_pos (hWold hw)] using h
    exact hgout (hUD hu) (hUout hu) (h'.symm ▸ heK (hWD hw) (hWold hw))
  have hbUW {u w : Fin G.n} (hu : u ∈ U) (hw : w ∈ W) : b u ≠ b w := by
    intro h
    exact (Finset.disjoint_left.mp hdisj) (Finset.mem_image.mpr ⟨u, hu, rfl⟩)
      (Finset.mem_image.mpr ⟨w, hw, h.symm⟩)
  refine ⟨d, hd, ?_⟩
  intro a ha w hw
  rcases Finset.mem_union.mp ha with ha | ha <;> rcases Finset.mem_union.mp hw with hw | hw
  · rw [hdU ha, hdU hw]
    exact hpart a ha w hw
  · exact ⟨fun h => (hdUW ha hw h).elim, fun h => (hbUW ha hw h).elim⟩
  · exact ⟨fun h => (hdUW hw ha h.symm).elim, fun h => (hbUW hw ha h.symm).elim⟩
  · rw [hdW ha, hdW hw]
    exact hnorm ha hw
private theorem colourable_of_matching_cut_partition
    (G : Graph) (A B T : Finset (Fin G.n)) (d b : Fin G.n → Fin 6)
    (hsep : G.Separated A B)
    (hcut : ∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B)
    (hd : ∀ a ∈ A ∪ T, ∀ w ∈ A ∪ T, G.graph.Adj a w → d a ≠ d w)
    (hb : ∀ a ∈ B ∪ T, ∀ w ∈ B ∪ T, G.graph.Adj a w → b a ≠ b w)
    (hpart : ∀ a ∈ T, ∀ w ∈ T, d a = d w ↔ b a = b w) :
    G.graph.Colorable 6 := by
  classical
  have align (E : Finset (Fin G.n)) :
      (∀ a ∈ E, ∀ w ∈ E, d a = d w ↔ b a = b w) →
        ∃ σ : Equiv.Perm (Fin 6), ∀ w ∈ E, σ (b w) = d w := by
    induction E using Finset.induction_on with
    | empty => exact fun _ => ⟨Equiv.refl _, by simp⟩
    | @insert a E _ ih =>
      intro h
      have ha : a ∈ insert a E := Finset.mem_insert_self a E
      have hE {w} (hw : w ∈ E) : w ∈ insert a E :=
        Finset.mem_insert.mpr (Or.inr hw)
      obtain ⟨σ, hσ⟩ := ih (fun x hx w hw => h x (hE hx) w (hE hw))
      by_cases he : σ (b a) = d a
      · refine ⟨σ, ?_⟩
        intro w hw
        rcases Finset.mem_insert.mp hw with hw | hw
        · simpa only [hw] using he
        · exact hσ w hw
      · refine ⟨σ.trans (Equiv.swap (σ (b a)) (d a)), ?_⟩
        intro w hw
        change Equiv.swap (σ (b a)) (d a) (σ (b w)) = d w
        rcases Finset.mem_insert.mp hw with hw | hw
        · rw [hw, Equiv.swap_apply_left]
        · have hba : b w ≠ b a := by
            intro hbw
            exact he ((congrArg σ hbw.symm).trans
              ((hσ w hw).trans ((h w (hE hw) a ha).mpr hbw)))
          have h₁ : σ (b w) ≠ σ (b a) := fun hh => hba (σ.injective hh)
          have h₂ : σ (b w) ≠ d a := fun hh =>
            hba ((h w (hE hw) a ha).mp ((hσ w hw).symm.trans hh))
          rw [Equiv.swap_apply_of_ne_of_ne h₁ h₂, hσ w hw]
  obtain ⟨σ, hσ⟩ := align T hpart
  let c (w : Fin G.n) := if w ∈ A then d w else σ (b w)
  have onA {w} (hw : w ∈ A ∪ T) : c w = d w := by
    by_cases h : w ∈ A
    · exact if_pos h
    · exact (if_neg h).trans (hσ w ((Finset.mem_union.mp hw).resolve_left h))
  have onB {w} (hw : w ∈ B ∪ T) : c w = σ (b w) := by
    apply if_neg
    intro ha
    rcases Finset.mem_union.mp hw with hB | hT
    · exact Finset.disjoint_left.mp hsep.1 ha hB
    · exact ((hcut w).mp hT).1 ha
  have leftMem {w} (hw : w ∈ A) : w ∈ A ∪ T := Finset.mem_union.mpr (Or.inl hw)
  have rightMem {w} (hw : w ∉ A) : w ∈ B ∪ T := by
    by_cases h : w ∈ B
    · exact Finset.mem_union.mpr (Or.inl h)
    · exact Finset.mem_union.mpr (Or.inr ((hcut w).mpr ⟨hw, h⟩))
  have cross {a w} (ha : a ∈ A) (hw : w ∉ A) (hadj : G.graph.Adj a w) :
      c a ≠ c w := by
    rcases Finset.mem_union.mp (rightMem hw) with hwB | hwT
    · exact (hsep.2 a ha w hwB hadj).elim
    · have hw' : w ∈ A ∪ T := Finset.mem_union.mpr (Or.inr hwT)
      rw [onA (leftMem ha), onA hw']
      exact hd a (leftMem ha) w hw' hadj
  refine ⟨⟨c, ?_⟩⟩
  intro a w hadj
  change c a ≠ c w
  by_cases ha : a ∈ A <;> by_cases hw : w ∈ A
  · rw [onA (leftMem ha), onA (leftMem hw)]
    exact hd a (leftMem ha) w (leftMem hw) hadj
  · exact cross ha hw hadj
  · exact (cross hw ha hadj.symm).symm
  · rw [onB (rightMem ha), onB (rightMem hw)]
    exact fun h => hb a (rightMem ha) w (rightMem hw) hadj (σ.injective h)

private theorem within_with_prefixes {V : Type*} {G : SimpleGraph V} {P : V → Prop}
    {u w : V} (h : Within G P u w) :
    Within G (fun a => P a ∧ Within G P u a) u w := by
  induction h with
  | refl hu => exact Within.refl ⟨hu, Within.refl hu⟩
  | step h hadj hw ih => exact ih.step hadj ⟨hw, h.step hadj hw⟩

theorem pair_rule_colourable_from_same_colour_interchanges : ∀ (G : Graph) (T A B U R S : Finset (Fin G.n)) (p q z t : Fin G.n) (f : Fin G.n → Fin 6), let H := A ∪ T; let W := ({p,q,z,t} : Finset (Fin G.n)); let K := ({1,2,3} : Finset (Fin 6)); let proper := fun (g : Fin G.n → Fin 6) => ∀ a ∈ H, ∀ b ∈ H, G.graph.Adj a b → g a ≠ g b; SevenColour.CriticalAt 6 G → G.Separated A B → (∀ w, w ∈ T ↔ w ∉ A ∧ w ∉ B) → A.Nonempty → [p,q,z,t].Nodup → T = U ∪ W → Disjoint U W → U.card = 3 → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 3) → proper f → (∀ u ∈ U, f u = 0) → f p = 1 → f q = 1 → f z = 2 → f t = 3 → R ∪ S ⊆ H → R ∩ T = {p,q} → (∀ a ∈ R, ∀ b ∈ R, Within G.graph (fun w => w ∈ R) a b) → Within G.graph (fun w => w ∈ S) p q → (∀ w ∈ R, f w = 1 ∨ f w = 4) → (∀ w ∈ S, f w = 1 ∨ f w = 5) → (∀ u ∈ U, Within G.graph (fun w => w ∈ H \ ({z,t} : Finset (Fin G.n))) u p) → (∀ i ∈ K, ∀ j ∈ K, i < j → (∀ a ∈ W, ∀ b ∈ W, f a = i → f b = j → ¬ G.graph.Adj a b) → ∃ e : Fin G.n → Fin 6, proper e ∧ (∀ w ∈ H, e w = f w ∨ e w = Equiv.swap i j (f w)) ∧ (∀ w ∈ W, f w = i ∨ f w = j → e w = i)) → G.graph.Colorable 6 := by
  classical
  intro G T A B U R S p q z t f H W K proper hcrit hsep hcut hA hn hT hUW hUcard
    hInd hf hfU hfp hfq hfz hft hRS hRT hRR hSpq hfR hfS hUp hswap
  let Q : Finset (Fin G.n) := {z,t}
  let N := H \ (R ∪ Q)
  let C := fun u => N.filter (fun w => Within G.graph (fun a => a ∈ N) u w)
  let F := fun a => a ∈ H \ Q ∧ (f a = 0 ∨ f a = 2 ∨ f a = 3)
  let P := fun u => (H \ Q).filter (fun w => Within G.graph F u w)
  have hpq : p ≠ q := by intro h; subst q; simp [List.nodup_cons] at hn
  have hpz : p ≠ z := by intro h; subst z; simp [List.nodup_cons] at hn
  have hpt : p ≠ t := by intro h; subst t; simp [List.nodup_cons] at hn
  have hqz : q ≠ z := by intro h; subst z; simp [List.nodup_cons] at hn
  have hqt : q ≠ t := by intro h; subst t; simp [List.nodup_cons] at hn
  have hzt : z ≠ t := by intro h; subst t; simp [List.nodup_cons] at hn
  have hWT : W ⊆ T := fun _ hw => hT.symm ▸ Finset.mem_union.mpr (Or.inr hw)
  have hUT : U ⊆ T := fun _ hw => hT.symm ▸ Finset.mem_union.mpr (Or.inl hw)
  have hTH : T ⊆ H := fun _ hw => Finset.mem_union.mpr (Or.inr hw)
  have hWH : W ⊆ H := fun _ hw => hTH (hWT hw)
  have hUH : U ⊆ H := fun _ hw => hTH (hUT hw)
  have hQW : Q ⊆ W := by
    intro w hw
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h <;> simp [W, h]
  have hRH : R ⊆ H := fun _ hw => hRS (Finset.mem_union.mpr (Or.inl hw))
  have hRQ : R ∪ Q ⊆ H := Finset.union_subset hRH (fun _ hw => hWH (hQW hw))
  have hQRS : Q ∪ R ∪ S ⊆ H :=
    Finset.union_subset (Finset.union_subset (fun _ hw => hWH (hQW hw)) hRH)
      (fun _ hw => hRS (Finset.mem_union.mpr (Or.inr hw)))
  have hUN : U ⊆ N := by
    intro u hu
    apply Finset.mem_sdiff.mpr
    refine ⟨hUH hu, ?_⟩
    intro hout
    rcases Finset.mem_union.mp hout with hr | hq
    · have hzero := hfU u hu
      rcases hfR u hr with h | h
      · exact (by decide : (0 : Fin 6) ≠ 1) (hzero.symm.trans h)
      · exact (by decide : (0 : Fin 6) ≠ 4) (hzero.symm.trans h)
    · exact Finset.disjoint_left.mp hUW hu (hQW hq)
  have hpR : p ∈ R :=
    (Finset.mem_inter.mp (show p ∈ R ∩ T by rw [hRT]; simp)).1
  have hqR : q ∈ R :=
    (Finset.mem_inter.mp (show q ∈ R ∩ T by rw [hRT]; simp)).1
  have hnoPQ : ¬ G.graph.Adj p q := by
    intro hadj
    exact hf p (hWH (by simp [W])) q (hWH (by simp [W])) hadj (hfp.trans hfq.symm)
  have hUi : ∀ a b, a ∈ U → b ∈ U → ¬ G.graph.Adj a b := by
    intro a b ha hb hadj
    exact hf a (hUH ha) b (hUH hb) hadj ((hfU a ha).trans (hfU b hb).symm)
  have hWe : ∃ a ∈ W, ∃ b ∈ W, G.graph.Adj a b := by
    by_contra h
    have hi : G.graph.IsIndepSet (↑W : Set (Fin G.n)) := by
      intro a ha b hb _ hadj
      exact h ⟨a, ha, b, hb, hadj⟩
    have hc := hInd W hWT hi
    have hwc : W.card = 4 := by
      simp [W, Finset.card_insert_of_notMem, hpq, hpz, hpt, hqz, hqt, hzt]
    omega
  obtain ⟨hC, b, hb, hbpq, _, hbdisj⟩ :=
    PairRuleFirstQuotient.pair_rule_first_quotient G A B T U R p q z t f
      hcrit hsep hcut hn hT hUW hUcard hInd hf hfU hfp hfq hfz hft hRH hRT hRR hfR hUp hswap
  have hCc : (U.image C).card = 3 := hC
  have hdist (u : Fin G.n) (hu : u ∈ U) (v : Fin G.n) (hv : v ∈ U) (hne : u ≠ v) :
      C u ≠ C v := by
    intro he
    exact hne ((Finset.card_image_iff.mp (hCc.trans hUcard.symm)) hu hv he)
  have hP (u : Fin G.n) (hu : u ∈ U) :
      u ∈ P u ∧ P u ⊆ H \ Q ∧
        ∀ w ∈ P u, (f w = 0 ∨ f w = 2 ∨ f w = 3) ∧
          Within G.graph (fun a => a ∈ P u) u w := by
    have huQ : u ∈ H \ Q :=
      Finset.mem_sdiff.mpr ⟨hUH hu, fun h => Finset.disjoint_left.mp hUW hu (hQW h)⟩
    refine ⟨Finset.mem_filter.mpr ⟨huQ, Within.refl ⟨huQ, Or.inl (hfU u hu)⟩⟩,
      fun _ hw => (Finset.mem_filter.mp hw).1, ?_⟩
    intro w hw
    have path := (Finset.mem_filter.mp hw).2
    exact ⟨path.finish.2, (within_with_prefixes path).mono
      (fun _ h => Finset.mem_filter.mpr ⟨h.1.1, h.2⟩)⟩
  by_contra hbad
  have hstable (X : Finset (Fin G.n)) (hX : X ⊆ H \ (Q ∪ U.biUnion P))
      (hpX : p ∈ X) (hqX : q ∈ X)
      (hXX : ∀ a ∈ X, ∀ w ∈ X, Within G.graph (fun x => x ∈ X) a w)
      (u : Fin G.n) (hu : u ∈ U) (v : Fin G.n) (hv : v ∈ U) (hne : u ≠ v) :
      ¬ Within G.graph (fun w => w ∈ H \ (Q ∪ X)) u v := by
    intro path
    have hXT : X ∩ T = {p,q} := by
      ext w
      constructor
      · intro hw
        obtain ⟨hwX, hwT⟩ := Finset.mem_inter.mp hw
        have hout := (Finset.mem_sdiff.mp (hX hwX)).2
        rw [hT] at hwT
        rcases Finset.mem_union.mp hwT with hwU | hwW
        · exact (hout (Finset.mem_union.mpr (Or.inr
            (Finset.mem_biUnion.mpr ⟨w, hwU, (hP w hwU).1⟩)))).elim
        · simp only [W, Finset.mem_insert, Finset.mem_singleton] at hwW ⊢
          rcases hwW with h | h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact (hout (Finset.mem_union.mpr (Or.inl (by simp [Q, h])))).elim
          · exact (hout (Finset.mem_union.mpr (Or.inl (by simp [Q, h])))).elim
      · intro hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with h | h
        · exact Finset.mem_inter.mpr ⟨h.symm ▸ hpX, hWT (by simp [W, h])⟩
        · exact Finset.mem_inter.mpr ⟨h.symm ▸ hqX, hWT (by simp [W, h])⟩
    have path' : Within G.graph (fun w => w ∈ H \ (X ∪ Q)) u v := by
      simpa only [Finset.union_comm Q X] using path
    obtain ⟨d, b', hd, hb', hagree⟩ :=
      matching_sides_of_nonseparating_reroute G T A B U R X p q z t f
        hcrit hsep hcut hA hn hT hUW hUcard hnoPQ hUi hWe hUp hRQ hRT hUN hdist
        hf hfz hft hfU hfR
        (fun c hc hcp hcq hm =>
          realize_prescribed_pair_interchange G H p q z t f c hWH hf hfp hfq hfz hft
            hswap (fun a ha w hw => hc a (Finset.mem_union.mpr (Or.inr (hWT ha)))
              w (Finset.mem_union.mpr (Or.inr (hWT hw)))) hcp hcq hm)
        hX hXT hXX u hu v hv hne path'
    exact hbad (colourable_of_matching_cut_partition G A B T d b' hsep hcut hd hb'
      (fun a ha w hw => by rw [hagree a ha, hagree w hw]))
  have hQcol (w : Fin G.n) (hw : w ∈ Q) : f w = 2 ∨ f w = 3 := by
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · exact Or.inl (h ▸ hfz)
    · exact Or.inr (h ▸ hft)
  obtain ⟨g, hg, hfib, hpart, _⟩ :=
    StableIntervalEveryFreshPartition.stable_interval_every_fresh_partition
      G H U Q R S P p q z t f hpq hUH hUcard hQRS (by simp [Q]) (by simp [Q])
      hf hfU hfp hfq hfz hQcol hfR hfS (hRR p hpR q hqR) hSpq hP
      (by simpa only [Finset.union_comm Q R] using hCc) hstable b
  obtain ⟨d, hd, hmatch⟩ :=
    interval_repaint_matches_pair_partition G H U p q z t f g b hUH hWH hf hg
      hfp hfq hfz hft hfU hfib hpart
      (fun a ha w hw => hb a (Finset.mem_union.mpr (Or.inr (hWT ha)))
        w (Finset.mem_union.mpr (Or.inr (hWT hw))))
      hbpq hbdisj hWe hswap
  exact hbad (colourable_of_matching_cut_partition G A B T d b hsep hcut hd hb
    (fun a ha w hw => hmatch a (hT ▸ ha) w (hT ▸ hw)))

end PaperFour.PairRuleColourableFromSameColourInterchanges

#print axioms PaperFour.PairRuleColourableFromSameColourInterchanges.pair_rule_colourable_from_same_colour_interchanges
