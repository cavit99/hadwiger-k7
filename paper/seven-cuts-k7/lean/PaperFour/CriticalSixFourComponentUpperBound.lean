import PaperFour.CutEquiv
import PaperFour.CriticalSixNoSevenAtCut
import PaperFour.FourComponentTriangleMinor
import PaperFour.FourComponentThreeClassGlue

namespace PaperFour.CriticalSixFourComponentUpperBound
open C21 C21.Graph Finset
open scoped Classical
private theorem four_upper_triple_card {V : Type*} [DecidableEq V]
    {a b c : V} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  have ha : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  have hb : b ∉ ({c} : Finset V) := by simp [hbc]
  rw [Finset.card_insert_of_notMem ha, Finset.card_insert_of_notMem hb] <;> simp

private theorem four_upper_triple_subset {V : Type*} [DecidableEq V]
    {S : Finset V} {a b c : V} (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) :
    ({a, b, c} : Finset V) ⊆ S := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx
  rcases hx with hx | hx | hx <;> rw [hx] <;> assumption

private theorem four_upper_pick_triple {V : Type*} (S : Finset V) (hS : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  have h₁ := Finset.card_erase_of_mem ha
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (S.erase a).card by omega)
  have h₂ := Finset.card_erase_of_mem hb
  obtain ⟨c, hc⟩ :=
    Finset.card_pos.mp (show 0 < ((S.erase a).erase b).card by omega)
  obtain ⟨hba, hbS⟩ := Finset.mem_erase.mp hb
  obtain ⟨hcb, hca, hcS⟩ := Finset.mem_erase.mp hc |>.imp_right Finset.mem_erase.mp
  exact ⟨a, ha, b, hbS, c, hcS, Ne.symm hba, Ne.symm hca, Ne.symm hcb⟩

private theorem four_upper_filter_split {V : Type*} (S : Finset V)
    (p : V → Prop) [DecidablePred p] :
    Disjoint (S.filter p) (S.filter fun x => ¬ p x) ∧
      S.filter p ∪ (S.filter fun x => ¬ p x) = S := by
  constructor
  · apply Finset.disjoint_left.mpr
    intro x hx hy
    exact (Finset.mem_filter.mp hy).2 (Finset.mem_filter.mp hx).2
  · ext x
    by_cases h : p x <;> simp [h]

private theorem four_upper_indep {V : Type*} {H : SimpleGraph V} {S : Finset V}
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ H.Adj x y) : H.IsIndepSet ↑S := by
  intro x hx y hy
  first
  | exact h x hx y hy
  | intro _
    exact h x hx y hy

private theorem four_upper_indep_pair {V : Type*} [DecidableEq V]
    {H : SimpleGraph V} {a b : V} (hab : ¬ H.Adj a b) :
    H.IsIndepSet (↑({a, b} : Finset V) : Set V) := by
  apply four_upper_indep
  intro x hx y hy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with hx | hx <;> rcases hy with hy | hy <;> rw [hx, hy]
  · first | exact H.loopless.1 a | exact H.loopless.1
  · exact hab
  · exact fun e => hab e.symm
  · first | exact H.loopless.1 b | exact H.loopless.1
private theorem four_upper_stable_triple {V : Type*} (H : SimpleGraph V)
    (S : Finset V) (hS : S.card = 7)
    (ht : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      H.Adj a b → H.Adj a c → H.Adj b c → False) :
    ∃ K ⊆ S, K.card = 3 ∧ H.IsIndepSet ↑K := by
  classical
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
  let N := (S.erase a).filter (H.Adj a)
  let M := (S.erase a).filter (fun x => ¬ H.Adj a x)
  have hsplit : Disjoint N M ∧ N ∪ M = S.erase a :=
    four_upper_filter_split (S.erase a) (H.Adj a)
  have hsum := Finset.card_union_of_disjoint hsplit.1
  rw [hsplit.2, Finset.card_erase_of_mem ha, hS] at hsum
  have hN (x : V) (hx : x ∈ N) : x ∈ S ∧ H.Adj a x := by
    change x ∈ (S.erase a).filter (H.Adj a) at hx
    obtain ⟨hx, hax⟩ := Finset.mem_filter.mp hx
    exact ⟨(Finset.mem_erase.mp hx).2, hax⟩
  have hM (x : V) (hx : x ∈ M) : x ≠ a ∧ x ∈ S ∧ ¬ H.Adj a x := by
    change x ∈ (S.erase a).filter (fun v => ¬ H.Adj a v) at hx
    obtain ⟨hx, hax⟩ := Finset.mem_filter.mp hx
    obtain ⟨hne, hxS⟩ := Finset.mem_erase.mp hx
    exact ⟨hne, hxS, hax⟩
  by_cases hn : 3 ≤ N.card
  · obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := four_upper_pick_triple N hn
    refine ⟨{x, y, z}, four_upper_triple_subset (hN x hx).1 (hN y hy).1 (hN z hz).1,
      four_upper_triple_card hxy hxz hyz, four_upper_indep ?_⟩
    have hsub : ({x, y, z} : Finset V) ⊆ N := four_upper_triple_subset hx hy hz
    intro u hu v hv huv
    obtain ⟨huS, hau⟩ := hN u (hsub hu)
    obtain ⟨hvS, hav⟩ := hN v (hsub hv)
    exact ht a ha u huS v hvS hau hav huv
  · have hm : 3 ≤ M.card := by omega
    have hp : ∃ x ∈ M, ∃ y ∈ M, x ≠ y ∧ ¬ H.Adj x y := by
      by_contra hp
      have he (x : V) (hx : x ∈ M) (y : V) (hy : y ∈ M) (hne : x ≠ y) :
          H.Adj x y := by
        by_contra hxy
        exact hp ⟨x, hx, y, hy, hne, hxy⟩
      obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := four_upper_pick_triple M hm
      exact ht x (hM x hx).2.1 y (hM y hy).2.1 z (hM z hz).2.1
        (he x hx y hy hxy) (he x hx z hz hxz) (he y hy z hz hyz)
    obtain ⟨x, hx, y, hy, hxy, hne⟩ := hp
    obtain ⟨hxa, hxS, hax⟩ := hM x hx
    obtain ⟨hya, hyS, hay⟩ := hM y hy
    refine ⟨{a, x, y}, four_upper_triple_subset ha hxS hyS,
      four_upper_triple_card (Ne.symm hxa) (Ne.symm hya) hxy, four_upper_indep ?_⟩
    intro u hu v hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu | hu <;> rcases hv with hv | hv | hv <;> rw [hu, hv] <;>
      first
      | exact H.loopless.1 _
      | exact H.loopless.1
      | exact hax
      | exact hay
      | exact hne
      | exact fun e => hax e.symm
      | exact fun e => hay e.symm
      | exact fun e => hne e.symm
private theorem four_upper_split_four {V : Type*} (H : SimpleGraph V) (S : Finset V)
    (hS : S.card = 4)
    (ht : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      H.Adj a b → H.Adj a c → H.Adj b c → False) :
    ∃ P Q : Finset V, P.Nonempty ∧ Q.Nonempty ∧ H.IsIndepSet ↑P ∧
      H.IsIndepSet ↑Q ∧ Disjoint P Q ∧ P ∪ Q = S := by
  classical
  have hloop (x : V) : ¬ H.Adj x x := by
    first | exact H.loopless.1 x | exact H.loopless.1
  by_cases hd : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, b ≠ c ∧ H.Adj a b ∧ H.Adj a c
  · obtain ⟨a, ha, b, hb, c, hc, hbc, hab, hac⟩ := hd
    let N := S.filter (H.Adj a)
    let L := S.filter (fun x => ¬ H.Adj a x)
    have hsplit : Disjoint N L ∧ N ∪ L = S := four_upper_filter_split S (H.Adj a)
    have hsum := Finset.card_union_of_disjoint hsplit.1
    rw [hsplit.2, hS] at hsum
    have hbN : b ∈ N := Finset.mem_filter.mpr ⟨hb, hab⟩
    have hcN : c ∈ N := Finset.mem_filter.mpr ⟨hc, hac⟩
    have haL : a ∈ L := Finset.mem_filter.mpr ⟨ha, hloop a⟩
    have hpair : ({b, c} : Finset V) ⊆ N := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with hx | hx <;> rw [hx] <;> assumption
    have hpaircard : ({b, c} : Finset V).card = 2 :=
      Finset.card_eq_two.mpr ⟨b, c, hbc, rfl⟩
    have hN := Finset.card_le_card hpair
    rw [hpaircard] at hN
    refine ⟨N, L, ⟨b, hbN⟩, ⟨a, haL⟩, four_upper_indep ?_,
      four_upper_indep ?_, hsplit.1, hsplit.2⟩
    · intro x hx y hy hxy
      change x ∈ S.filter (H.Adj a) at hx
      change y ∈ S.filter (H.Adj a) at hy
      obtain ⟨hxS, hax⟩ := Finset.mem_filter.mp hx
      obtain ⟨hyS, hay⟩ := Finset.mem_filter.mp hy
      exact ht a ha x hxS y hyS hax hay hxy
    · intro x hx y hy hxy
      have hnot (z : V) (hz : z ∈ L) : ¬ H.Adj a z := by
        change z ∈ S.filter (fun w => ¬ H.Adj a w) at hz
        exact (Finset.mem_filter.mp hz).2
      have hax : a ≠ x := by
        intro e
        apply hnot y hy
        simpa only [e] using hxy
      have hay : a ≠ y := by
        intro e
        apply hnot x hx
        simpa only [e] using hxy.symm
      have hne : x ≠ y := by
        intro e
        apply hloop y
        simpa only [e] using hxy
      have hL := Finset.card_le_card (four_upper_triple_subset haL hx hy)
      rw [four_upper_triple_card hax hay hne] at hL
      omega
  · by_cases he : ∃ a ∈ S, ∃ b ∈ S, H.Adj a b
    · obtain ⟨a, ha, b, hb, hab⟩ := he
      have hab' : a ≠ b := by
        intro e
        apply hloop b
        simpa only [e] using hab
      have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨Ne.symm hab', hb⟩
      let R := (S.erase a).erase b
      have hRcard : R.card = 2 := by
        simp [R, Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha, hS]
      obtain ⟨c, d, hcd, hR⟩ := Finset.card_eq_two.mp hRcard
      have hcR : c ∈ R := by rw [hR]; simp
      have hdR : d ∈ R := by rw [hR]; simp
      change c ∈ (S.erase a).erase b at hcR
      change d ∈ (S.erase a).erase b at hdR
      obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hcR
      obtain ⟨_, hd'⟩ := Finset.mem_erase.mp hdR
      obtain ⟨_, hc⟩ := Finset.mem_erase.mp hc'
      obtain ⟨hda, hds⟩ := Finset.mem_erase.mp hd'
      have hac : ¬ H.Adj a c := fun e =>
        hd ⟨a, ha, b, hb, c, hc, Ne.symm hcb, hab, e⟩
      have hbd : ¬ H.Adj b d := fun e =>
        hd ⟨b, hb, a, ha, d, hds, Ne.symm hda, hab.symm, e⟩
      refine ⟨{a, c}, {b, d}, ⟨a, by simp⟩, ⟨b, by simp⟩,
        four_upper_indep_pair hac, four_upper_indep_pair hbd, ?_, ?_⟩
      · apply Finset.disjoint_left.mpr
        intro x hx hy
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
        rcases hx with hx | hx <;> rcases hy with hy | hy
        · exact hab' (hx.symm.trans hy)
        · exact hda (hy.symm.trans hx)
        · exact hcb (hx.symm.trans hy)
        · exact hcd (hx.symm.trans hy)
      · ext x
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ((hx | hx) | (hx | hx)) <;> rw [hx] <;> assumption
        · intro hx
          by_cases hxa : x = a
          · exact Or.inl (Or.inl hxa)
          by_cases hxb : x = b
          · exact Or.inr (Or.inl hxb)
          have hxR : x ∈ R := by simp [R, Finset.mem_erase, hxa, hxb, hx]
          rw [hR] at hxR
          simpa [hxa, hxb] using hxR
    · obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < S.card by omega)
      have hcard := Finset.card_erase_of_mem ha
      have hnone (x : V) (hx : x ∈ S) (y : V) (hy : y ∈ S) : ¬ H.Adj x y :=
        fun e => he ⟨x, hx, y, hy, e⟩
      refine ⟨{a}, S.erase a, ⟨a, by simp⟩,
        Finset.card_pos.mp (show 0 < (S.erase a).card by omega),
        four_upper_indep ?_, four_upper_indep ?_, ?_, ?_⟩
      · intro x hx y hy
        rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
        exact hloop a
      · intro x hx y hy
        exact hnone x (Finset.mem_erase.mp hx).2 y (Finset.mem_erase.mp hy).2
      · apply Finset.disjoint_left.mpr
        intro x hx hy
        exact (Finset.mem_erase.mp hy).1 (Finset.mem_singleton.mp hx)
      · ext x
        by_cases hxa : x = a
        · subst x
          simp [ha]
        · simp [Finset.mem_erase, hxa]
theorem critical_six_four_component_upper_bound : ∀ (G : Graph) (T : Finset (Fin G.n)), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → ∀ r : Fin 4 → Fin G.n, (∀ i, r i ∉ T) → ∃ i j : Fin 4, i ≠ j ∧ Within G.graph (fun z => z ∉ T) (r i) (r j) := by
  classical
  intro G T hcrit hconn hT r hr
  letI : DecidableEq (Fin G.n) := fun a b => Classical.propDecidable (a = b)
  by_contra hn
  have hs (i j : Fin 4) (hij : i ≠ j) :
      ¬ Within G.graph (fun z => z ∉ T) (r i) (r j) :=
    fun p => hn ⟨i, j, hij, p⟩
  have hcut : Cut G T :=
    (PaperFour.CutEquiv.cut_equiv G T).mpr
      ⟨r 0, hr 0, r 1, hr 1, hs 0 1 (by decide)⟩
  have ht : ∀ a ∈ T, ∀ b ∈ T, ∀ c ∈ T,
      G.graph.Adj a b → G.graph.Adj a c → G.graph.Adj b c → False := by
    intro a ha b hb c hc hab hac hbc
    have hne {x y : Fin G.n} (e : G.graph.Adj x y) : x ≠ y := by
      intro h
      have hloop : ¬ G.graph.Adj y y := by
        first | exact G.graph.loopless.1 y | exact G.graph.loopless.1
      apply hloop
      simpa only [h] using e
    refine PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut
      G T hcrit hT hcut ?_
    refine PaperFour.FourComponentTriangleMinor.four_component_triangle_minor
      G T {a, b, c} r hconn hT hr hs (four_upper_triple_subset ha hb hc)
      (four_upper_triple_card (hne hab) (hne hac) (hne hbc)) ?_
    intro x hx y hy hxy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hx | hx | hx <;> rcases hy with hy | hy | hy <;>
      rw [hx, hy] at hxy ⊢ <;>
      first
      | exact (hxy rfl).elim
      | exact hab
      | exact hac
      | exact hbc
      | exact hab.symm
      | exact hac.symm
      | exact hbc.symm
  obtain ⟨K, hKT, hK, hKi⟩ := four_upper_stable_triple G.graph T hT ht
  let S := T \ K
  have hdKS : Disjoint K S := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    change x ∈ T \ K at hy
    exact (Finset.mem_sdiff.mp hy).2 hx
  have huKS : K ∪ S = T := by
    ext x
    simp only [S, Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (hx | hx)
      · exact hKT hx
      · exact hx.1
    · intro hx
      by_cases hk : x ∈ K
      · exact Or.inl hk
      · exact Or.inr ⟨hx, hk⟩
  have hsum := Finset.card_union_of_disjoint hdKS
  rw [huKS, hT, hK] at hsum
  have hS : S.card = 4 := by omega
  have hST : S ⊆ T := by
    intro x hx
    change x ∈ T \ K at hx
    exact (Finset.mem_sdiff.mp hx).1
  have htS : ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S,
      G.graph.Adj a b → G.graph.Adj a c → G.graph.Adj b c → False := by
    intro a ha b hb c hc
    exact ht a (hST ha) b (hST hb) c (hST hc)
  obtain ⟨P, Q, hP, hQ, hPi, hQi, hdPQ, huPQ⟩ :=
    four_upper_split_four G.graph S hS htS
  have hdKP : Disjoint K P := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxy : x ∈ P ∪ Q := Finset.mem_union.mpr (Or.inl hy)
    exact Finset.disjoint_left.mp hdKS hx (huPQ ▸ hxy)
  have hdKQ : Disjoint K Q := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    have hxy : x ∈ P ∪ Q := Finset.mem_union.mpr (Or.inr hy)
    exact Finset.disjoint_left.mp hdKS hx (huPQ ▸ hxy)
  let D : Fin 3 → Finset (Fin G.n) := fun i =>
    if i = 0 then K else if i = 1 then P else Q
  have hD₀ : D 0 = K := by simp [D]
  have hD₁ : D 1 = P := by simp [D, show (1 : Fin 3) ≠ 0 by decide]
  have hD₂ : D 2 = Q := by
    simp [D, show (2 : Fin 3) ≠ 0 by decide, show (2 : Fin 3) ≠ 1 by decide]
  have hindex (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  apply PaperFour.FourComponentThreeClassGlue.four_component_three_class_glue
    G T D r hcrit hconn hT hr hs
  · intro i
    rcases hindex i with hi | hi | hi
    · rw [hi, hD₀]
      exact ⟨Finset.card_pos.mp (by omega), hKi⟩
    · rw [hi, hD₁]
      exact ⟨hP, hPi⟩
    · rw [hi, hD₂]
      exact ⟨hQ, hQi⟩
  · intro i j hij
    rcases hindex i with hi | hi | hi <;> rcases hindex j with hj | hj | hj <;>
      subst i <;> subst j <;> simp only [hD₀, hD₁, hD₂] <;>
      first
      | exact (hij rfl).elim
      | exact hdKP
      | exact hdKQ
      | exact hdPQ
      | exact hdKP.symm
      | exact hdKQ.symm
      | exact hdPQ.symm
  · intro x
    rw [← huKS, ← huPQ]
    simp only [Finset.mem_union]
    constructor
    · rintro (hx | hx | hx)
      · exact ⟨0, by simpa only [hD₀] using hx⟩
      · exact ⟨1, by simpa only [hD₁] using hx⟩
      · exact ⟨2, by simpa only [hD₂] using hx⟩
    · rintro ⟨i, hx⟩
      rcases hindex i with hi | hi | hi
      · exact Or.inl (by simpa only [hi, hD₀] using hx)
      · exact Or.inr (Or.inl (by simpa only [hi, hD₁] using hx))
      · exact Or.inr (Or.inr (by simpa only [hi, hD₂] using hx))

end PaperFour.CriticalSixFourComponentUpperBound

#print axioms PaperFour.CriticalSixFourComponentUpperBound.critical_six_four_component_upper_bound
