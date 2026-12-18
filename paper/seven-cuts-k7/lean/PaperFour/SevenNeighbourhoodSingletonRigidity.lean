import PaperFour.Order
import PaperFour.TwoBlockRetainedColour

namespace PaperFour.SevenNeighbourhoodSingletonRigidity
open C21 C21.Graph Finset
open scoped Classical
theorem seven_neighbourhood_singleton_rigidity : ∀ (G : Graph) (T : Finset (Fin G.n)) (v : Fin G.n), SevenColour.CriticalAt 6 G → T.card = 7 → G.neighbours v = T → (∀ w : Fin G.n, G.neighbours w = T → w = v) ∧ (∀ U : Finset (Fin G.n), U ⊆ T → U.card = 3 → G.graph.IsIndepSet (↑U : Set (Fin G.n)) → False) := by
  intro G T v crit hT hv
  classical
  have hvT : v ∉ T := by
    rw [← hv, G.mem_neighbours]
    simp
  have ne_v (z : Fin G.n) (hz : z ∈ T) : z ≠ v := by
    intro e
    subst z
    exact hvT hz
  let S : Finset (Fin G.n) := Finset.univ.erase v
  have memS (z : Fin G.n) : z ∈ S ↔ z ≠ v := by
    simp [S]
  have retain (U : Finset (Fin G.n)) (hUT : U ⊆ T) (hUn : U.Nonempty)
      (hsmall : U.card < T.card) (hI : G.graph.IsIndepSet (↑U : Set (Fin G.n))) :
      ∃ f : Fin G.n → Fin 6,
        (∀ a b, a ≠ v → b ≠ v → G.graph.Adj a b → f a ≠ f b) ∧
        (∀ a ∈ U, ∀ b ∈ U, f a = f b) := by
    have hUv : v ∉ U := fun h => hvT (hUT h)
    have hex : ∃ y ∈ T, y ∉ U := by
      by_contra hn
      have hs : T ⊆ U := by
        intro y hy
        by_contra hy'
        exact hn ⟨y, hy, hy'⟩
      exact (Nat.not_le_of_lt hsmall) (Finset.card_le_card hs)
    obtain ⟨y, hyT, hyU⟩ := hex
    have hyv := ne_v y hyT
    let X : Finset (Fin G.n) := insert v U
    let Y : Finset (Fin G.n) := {y}
    have hvX : v ∈ X := by simp [X]
    have hcover : ({v} : Finset (Fin G.n)) ∪ S = Finset.univ := by
      ext z
      by_cases hz : z = v <;> simp [memS, hz]
    have hdis : Disjoint ({v} : Finset (Fin G.n)) (∅ ∪ S) := by
      apply Finset.disjoint_left.mpr
      intro z hz hzs
      have e : z = v := Finset.mem_singleton.mp hz
      exact (memS z).mp (by simpa using hzs) e
    have hXY : Disjoint X Y := by
      apply Finset.disjoint_left.mpr
      intro z hz hzy
      have e : z = y := Finset.mem_singleton.mp hzy
      rw [e] at hz
      simpa [X, hyv, hyU] using hz
    have hXcard : 2 ≤ X.card := by
      have hpos := Finset.card_pos.mpr hUn
      have he : X.card = U.card + 1 := by
        first
        | exact Finset.card_insert_of_notMem hUv
        | simp [X, hUv]
      omega
    have hXS : X ∩ S = U := by
      ext z
      by_cases hz : z = v
      · subst z
        simp [memS, hUv]
      · simp [X, memS, hz]
    have hpath : ∀ z ∈ X, Within G.graph (fun q => q ∈ X) v z := by
      intro z hz
      rcases Finset.mem_insert.mp hz with e | hzU
      · rw [e]
        exact .refl hvX
      · have he : G.graph.Adj v z := (G.mem_neighbours v z).mp (hv.symm ▸ hUT hzU)
        exact .step (.refl hvX) he hz
    have hblocks : ∀ W ∈ [X, Y],
        (∀ a ∈ W, ∀ b ∈ W, Within G.graph (fun q => q ∈ W) a b) ∧
          G.graph.IsIndepSet (↑(W ∩ S) : Set (Fin G.n)) := by
      intro W hW
      have hW' : W = X ∨ W = Y := by
        simpa [List.mem_cons] using hW
      rcases hW' with e | e
      · rw [e, hXS]
        exact ⟨fun a ha b hb => (hpath a ha).reverse.trans (hpath b hb), hI⟩
      · rw [e]
        have hYS : Y ∩ S = Y := by
          apply Finset.inter_eq_left.mpr
          intro z hz
          have ez : z = y := Finset.mem_singleton.mp hz
          exact (memS z).mpr (ez.trans_ne hyv)
        refine ⟨?_, ?_⟩
        · intro a ha b hb
          have ea : a = y := Finset.mem_singleton.mp ha
          have eb : b = y := Finset.mem_singleton.mp hb
          rw [ea.trans eb.symm]
          exact .refl hb
        · rw [hYS]
          intro a ha b hb
          have ea : a = y := by simpa [Y] using ha
          have eb : b = y := by simpa [Y] using hb
          subst a
          subst b
          simp
    obtain ⟨f, hf, hagree⟩ :=
      TwoBlockRetainedColour.two_block_retained_colour G S {v} ∅ X Y crit hdis
        (by rw [hcover]; exact Finset.subset_univ _)
        (by rw [hcover]; exact Finset.subset_univ _)
        hXY hXcard (by simp [Y]) hblocks
    refine ⟨f, ?_, ?_⟩
    · intro a b ha hb e
      exact hf a (by simpa using (memS a).mpr ha)
        b (by simpa using (memS b).mpr hb) e
    · intro a ha b hb
      have ha' : a ∈ X ∩ S := by simpa only [hXS] using ha
      have hb' : b ∈ X ∩ S := by simpa only [hXS] using hb
      exact (hagree X (by simp) a ha').1 b hb'
  have impossible (f : Fin G.n → Fin 6)
      (hf : ∀ a b, a ≠ v → b ≠ v → G.graph.Adj a b → f a ≠ f b)
      (c : Fin 6) (hc : ∀ z ∈ T, c ≠ f z) : False := by
    let g : Fin G.n → Fin 6 := fun z => if z = v then c else f z
    have hg (a b : Fin G.n) (e : G.graph.Adj a b) : g a ≠ g b := by
      by_cases ha : a = v
      · subst a
        have hb : b ≠ v := (G.graph.ne_of_adj e).symm
        have hbT : b ∈ T := hv ▸ (G.mem_neighbours v b).mpr e
        simpa [g, hb] using hc b hbT
      · by_cases hb : b = v
        · subst b
          have haT : a ∈ T := hv ▸ (G.mem_neighbours v a).mpr e.symm
          simpa [g, ha] using (hc a haT).symm
        · simpa [g, ha, hb] using hf a b ha hb e
    have hcolor : G.graph.Colorable 6 := by
      refine ⟨⟨g, ?_⟩⟩
      intro a b e
      exact hg a b e
    have hfun : ∃ f : Fin G.n → Fin 6, ∀ a b, G.graph.Adj a b → f a ≠ f b :=
      ⟨g, hg⟩
    first
    | exact crit.1 hcolor
    | exact crit.1 hfun
    | exact crit.1 ⟨g, fun {a b} e => hg a b e⟩
    | exact crit.1 g hg
    | solve_by_elim
    | have hcrit : G.Critical := by first | exact crit | exact?
      have hp := (G.critical_iff_paper2).mp hcrit
      first
      | exact hp.1 hcolor
      | exact hp.1 hfun
      | exact hp.1 ⟨g, fun {a b} e => hg a b e⟩
      | solve_by_elim
      | exact?
    | unfold SevenColour.CriticalAt at crit
      rcases crit with ⟨h, hm⟩
      first | exact h hcolor | exact h hfun | solve_by_elim | exact?
    | exact?
  constructor
  · intro w hw
    by_contra hwv
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < T.card by omega)
    have hsub : ({u} : Finset (Fin G.n)) ⊆ T := by
      intro z hz
      rw [Finset.mem_singleton.mp hz]
      exact hu
    have hind : G.graph.IsIndepSet (↑({u} : Finset (Fin G.n)) : Set (Fin G.n)) := by
      intro a ha b hb
      have ea : a = u := by simpa using ha
      have eb : b = u := by simpa using hb
      subst a
      subst b
      simp
    obtain ⟨f, hf, _⟩ := retain {u} hsub (by simp) (by simp [hT]) hind
    apply impossible f hf (f w)
    intro z hz
    have e : G.graph.Adj w z := (G.mem_neighbours w z).mp (hw.symm ▸ hz)
    exact hf w z hwv (ne_v z hz) e
  · intro U hUT hU hI
    have hUn : U.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨f, hf, hagree⟩ := retain U hUT hUn (by omega) hI
    obtain ⟨u, hu⟩ := hUn
    let D : Finset (Fin G.n) := insert u (T \ U)
    have huD : u ∉ T \ U := by simp [hu]
    have hD : D.card = 5 := by
      have hs : (T \ U).card = T.card - U.card := Finset.card_sdiff_of_subset hUT
      have hi : D.card = (T \ U).card + 1 := by
        first
        | exact Finset.card_insert_of_notMem huD
        | simp [D, huD]
      omega
    have hlt : (D.image f).card < (Finset.univ : Finset (Fin 6)).card := by
      have hi : (D.image f).card ≤ D.card := Finset.card_image_le
      have h6 : (Finset.univ : Finset (Fin 6)).card = 6 := by simp
      omega
    have hmissing : ∃ c : Fin 6, c ∉ D.image f := by
      by_contra hn
      have hs : (Finset.univ : Finset (Fin 6)) ⊆ D.image f := by
        intro c _
        by_contra hc
        exact hn ⟨c, hc⟩
      exact (Nat.not_le_of_lt hlt) (Finset.card_le_card hs)
    obtain ⟨c, hc⟩ := hmissing
    apply impossible f hf c
    intro z hz e
    apply hc
    by_cases hzU : z ∈ U
    · exact Finset.mem_image.mpr ⟨u, by simp [D], (hagree u hu z hzU).trans e.symm⟩
    · have hzD : z ∈ D := Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hz, hzU⟩)
      exact Finset.mem_image.mpr ⟨z, hzD, e.symm⟩

end PaperFour.SevenNeighbourhoodSingletonRigidity

#print axioms PaperFour.SevenNeighbourhoodSingletonRigidity.seven_neighbourhood_singleton_rigidity
