import PaperFour.FirstExit
import PaperFour.ArmAttach
import PaperFour.LinkedDoubleOwnedMatching
import PaperFour.TwoBlockRetainedColour
import PaperFour.Glue

namespace PaperFour.ExchangeTripleLinkCloseCriticalSix
open C21 C21.Graph Finset
open scoped Classical
private theorem exchange_prune_carrier
    (G : Graph) (A T L : Finset (Fin G.n)) (x y : Fin G.n)
    (hL : L ⊆ A ∪ T) (hLT : L ∩ T = {x, y})
    (hconn : ∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v)
    (hxy : x ≠ y) (hnadj : ¬ G.graph.Adj x y) :
    ∃ C : Finset (Fin G.n),
      C ⊆ L \ T ∧ C ⊆ A ∧ C.Nonempty ∧
      (∀ u ∈ C, ∀ v ∈ C, Within G.graph (fun z => z ∈ C) u v) ∧
      (∃ a ∈ C, G.graph.Adj x a) ∧ (∃ b ∈ C, G.graph.Adj y b) := by
  classical
  have hx : x ∈ L ∩ T := by rw [hLT]; simp
  have hy : y ∈ L ∩ T := by rw [hLT]; simp
  have hfinish {u v : Fin G.n}
      (w : Within G.graph (fun z => z ∈ L \ T) u v) : v ∈ L \ T := by
    cases w <;> assumption
  have hstart {u v : Fin G.n}
      (w : Within G.graph (fun z => z ∈ L \ T) u v) : u ∈ L \ T :=
    hfinish w.reverse
  have hwalk {v : Fin G.n} (w : Within G.graph (fun z => z ∈ L) x v) :
      (∃ a b, G.graph.Adj x a ∧ G.graph.Adj y b ∧
        Within G.graph (fun z => z ∈ L \ T) a b) ∨
      v = x ∨ (∃ a, G.graph.Adj x a ∧
        Within G.graph (fun z => z ∈ L \ T) a v) := by
    induction w with
    | refl => exact Or.inr (Or.inl rfl)
    | step w e hz ih =>
      rename_i v z
      rcases ih with hd | hr
      · exact Or.inl hd
      by_cases ht : z ∈ T
      · have he : z = x ∨ z = y := by
          have hm : z ∈ L ∩ T := Finset.mem_inter.mpr ⟨hz, ht⟩
          rw [hLT] at hm
          simpa only [Finset.mem_insert, Finset.mem_singleton] using hm
        rcases he with hzx | hzy
        · exact Or.inr (Or.inl hzx)
        · rcases hr with hvx | ⟨a, hxa, haw⟩
          · exact False.elim (hnadj (by simpa only [hvx, hzy] using e))
          · exact Or.inl ⟨a, v, hxa, by rw [← hzy]; exact e.symm, haw⟩
      · have hz' : z ∈ L \ T := Finset.mem_sdiff.mpr ⟨hz, ht⟩
        rcases hr with hvx | ⟨a, hxa, haw⟩
        · exact Or.inr (Or.inr ⟨z, by simpa only [hvx] using e, .refl hz'⟩)
        · exact Or.inr (Or.inr ⟨a, hxa, .step haw e hz'⟩)
  have hab : ∃ a b, G.graph.Adj x a ∧ G.graph.Adj y b ∧
      Within G.graph (fun z => z ∈ L \ T) a b := by
    rcases hwalk (hconn x (Finset.mem_inter.mp hx).1 y (Finset.mem_inter.mp hy).1)
      with h | hyx | ⟨a, _, h⟩
    · exact h
    · exact False.elim (hxy hyx.symm)
    · exact False.elim ((Finset.mem_sdiff.mp (hfinish h)).2 (Finset.mem_inter.mp hy).2)
  obtain ⟨a, b, hxa, hyb, wab⟩ := hab
  let C := (L \ T).filter (fun z => Within G.graph (fun v => v ∈ L \ T) a z)
  have hmem {v : Fin G.n} (w : Within G.graph (fun z => z ∈ L \ T) a v) :
      v ∈ C := Finset.mem_filter.mpr ⟨hfinish w, w⟩
  have ha : a ∈ C := hmem (.refl (hstart wab))
  have hsub : C ⊆ L \ T := fun _ hv => (Finset.mem_filter.mp hv).1
  have hlift {u v : Fin G.n} (w : Within G.graph (fun z => z ∈ L \ T) u v) :
      Within G.graph (fun z => z ∈ L \ T) a u →
        Within G.graph (fun z => z ∈ C) u v := by
    induction w with
    | refl => exact fun h => .refl (hmem h)
    | step w e hz ih =>
      intro h
      exact .step (ih h) e (hmem (h.trans (.step w e hz)))
  refine ⟨C, hsub, ?_, ⟨a, ha⟩, ?_, ⟨a, ha, hxa⟩, ⟨b, hmem wab, hyb⟩⟩
  · intro v hv
    obtain ⟨hvL, hvt⟩ := Finset.mem_sdiff.mp (hsub hv)
    exact (Finset.mem_union.mp (hL hvL)).resolve_right hvt
  · intro u hu v hv
    have wu := (Finset.mem_filter.mp hu).2
    have wv := (Finset.mem_filter.mp hv).2
    exact (hlift wu (.refl (hstart wab))).reverse.trans (hlift wv (.refl (hstart wab)))

private theorem exchange_attach_remaining_terminal
    (G : Graph) (A T : Finset (Fin G.n))
    (p q : Fin 3 → Fin G.n) (L : Fin 3 → Finset (Fin G.n)) (r : Fin G.n)
    (hA : ∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v)
    (hr : ∃ a ∈ A, G.graph.Adj r a)
    (hpq : ∀ i, p i ≠ q i ∧ ¬ G.graph.Adj (p i) (q i))
    (hL : ∀ i, L i ⊆ A ∪ T ∧ L i ∩ T = {p i, q i} ∧
      (∀ u ∈ L i, ∀ v ∈ L i, Within G.graph (fun z => z ∈ L i) u v))
    (hD : ∀ i j, i ≠ j → Disjoint (L i) (L j)) :
    ∃ (i : Fin 3) (Z : Finset (Fin G.n)) (C : Fin 3 → Finset (Fin G.n)),
      (∀ j, C j ⊆ L j \ T ∧ C j ⊆ A ∧ (C j).Nonempty ∧
        (∀ u ∈ C j, ∀ v ∈ C j, Within G.graph (fun z => z ∈ C j) u v) ∧
        (∃ a ∈ C j, G.graph.Adj (p j) a) ∧ (∃ b ∈ C j, G.graph.Adj (q j) b)) ∧
      (∀ j k, j ≠ k → Disjoint (C j) (C k)) ∧
      Z ⊆ A ∧ C i ⊆ Z ∧
      (∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) ∧
      (∀ j, j ≠ i → Disjoint Z (C j)) ∧
      (∃ a ∈ Z, G.graph.Adj (p i) a) ∧
      (∃ b ∈ Z, G.graph.Adj (q i) b) ∧
      (∃ a ∈ Z, G.graph.Adj r a) := by
  classical
  choose C hC using fun i =>
    exchange_prune_carrier G A T (L i) (p i) (q i)
      (hL i).1 (hL i).2.1 (hL i).2.2 (hpq i).1 (hpq i).2
  have hCD : ∀ j k, j ≠ k → Disjoint (C j) (C k) := by
    intro j k hjk
    refine Finset.disjoint_left.mpr ?_
    intro v hvj hvk
    exact (Finset.disjoint_left.mp (hD j k hjk))
      (Finset.mem_sdiff.mp ((hC j).1 hvj)).1
      (Finset.mem_sdiff.mp ((hC k).1 hvk)).1
  obtain ⟨a, ha, hra⟩ := hr
  obtain ⟨i, Z, hZA, hCZ, haZ, hZconn, hZD⟩ :=
    PaperFour.ArmAttach.arm_attach G A C hA
      ⟨fun j => ⟨(hC j).2.1, (hC j).2.2.1, (hC j).2.2.2.1⟩, hCD⟩ a ha
  obtain ⟨b, hb, hpb⟩ := (hC i).2.2.2.2.1
  obtain ⟨c, hc, hqc⟩ := (hC i).2.2.2.2.2
  exact ⟨i, Z, C, hC, hCD, hZA, hCZ, hZconn, hZD,
    ⟨b, hCZ hb, hpb⟩, ⟨c, hCZ hc, hqc⟩, ⟨a, haZ, hra⟩⟩
private theorem exchange_terminal_partition
    (G : Graph) (T : Finset (Fin G.n)) (p q : Fin 3 → Fin G.n)
    (hT : T.card = 7) (hn : (List.ofFn p ++ List.ofFn q).Nodup)
    (hm : ∀ i, p i ∈ T ∧ q i ∈ T) :
    ∃ r : Fin G.n,
      (∀ i, p i ≠ q i) ∧
      (∀ i j, i ≠ j → Disjoint ({p i, q i} : Finset (Fin G.n)) {p j, q j}) ∧
      (∀ i, r ∉ ({p i, q i} : Finset (Fin G.n))) ∧
      (∀ v, v ∈ T ↔ v = r ∨ ∃ i, v ∈ ({p i, q i} : Finset (Fin G.n))) := by
  classical
  let S := (List.ofFn p ++ List.ofFn q).toFinset
  have hS : ∀ v, v ∈ S ↔ ∃ i, v ∈ ({p i, q i} : Finset (Fin G.n)) := by
    intro v
    simp only [S, List.mem_toFinset, List.mem_append, List.mem_ofFn,
      Finset.mem_insert, Finset.mem_singleton, exists_or, eq_comm]
  have hST : S ⊆ T := by
    intro v hv
    obtain ⟨i, hi⟩ := (hS v).mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with h | h
    · rw [h]; exact (hm i).1
    · rw [h]; exact (hm i).2
  have hcS : S.card = 6 := by
    dsimp only [S]
    rw [List.toFinset_card_of_nodup hn]
    simp
  have hc : (T \ S).card = 1 := by
    rw [Finset.card_sdiff_of_subset hST, hT, hcS]
  obtain ⟨r, hr⟩ := Finset.card_eq_one.mp hc
  have hr' : r ∈ T \ S := by rw [hr]; simp
  have hd : [p 0, p 1, p 2, q 0, q 1, q 2].Nodup := by
    first
    | exact hn
    | simpa [List.ofFn_succ] using hn
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
    or_false, not_or, not_false_eq_true, true_and, and_true] at hd
  rcases hd with ⟨⟨hp01, hp02, hpq00, hpq01, hpq02⟩,
    ⟨hp12, hpq10, hpq11, hpq12⟩, ⟨hpq20, hpq21, hpq22⟩,
    ⟨hq01, hq02⟩, hq12⟩
  have hcases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
    fin_cases i <;> decide
  have hpne (i j : Fin 3) (hij : i ≠ j) : p i ≠ p j := by
    rcases hcases i with rfl | rfl | rfl <;>
      rcases hcases j with rfl | rfl | rfl
    all_goals
      first
      | exact (hij rfl).elim
      | assumption
      | exact Ne.symm hp01
      | exact Ne.symm hp02
      | exact Ne.symm hp12
  have hqne (i j : Fin 3) (hij : i ≠ j) : q i ≠ q j := by
    rcases hcases i with rfl | rfl | rfl <;>
      rcases hcases j with rfl | rfl | rfl
    all_goals
      first
      | exact (hij rfl).elim
      | assumption
      | exact Ne.symm hq01
      | exact Ne.symm hq02
      | exact Ne.symm hq12
  have hpqne (i j : Fin 3) : p i ≠ q j := by
    rcases hcases i with rfl | rfl | rfl <;>
      rcases hcases j with rfl | rfl | rfl <;> assumption
  refine ⟨r, fun i => hpqne i i, ?_, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro v hv hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hv hw
    rcases hv with hv | hv <;> rcases hw with hw | hw
    · exact hpne i j hij (hv.symm.trans hw)
    · exact hpqne i j (hv.symm.trans hw)
    · exact hpqne j i (hw.symm.trans hv)
    · exact hqne i j hij (hv.symm.trans hw)
  · intro i hi
    exact (Finset.mem_sdiff.mp hr').2 ((hS r).mpr ⟨i, hi⟩)
  · intro v
    constructor
    · intro hv
      by_cases hs : v ∈ S
      · exact Or.inr ((hS v).mp hs)
      · have hv' : v ∈ T \ S := Finset.mem_sdiff.mpr ⟨hv, hs⟩
        exact Or.inl (by simpa only [hr, Finset.mem_singleton] using hv')
    · rintro (hv | hv)
      · rw [hv]; exact (Finset.mem_sdiff.mp hr').1
      · exact hST ((hS v).mpr hv)
private theorem exchange_absorb_terminals
    (G : Graph) (Z D : Finset (Fin G.n))
    (hZ : ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v)
    (hD : ∀ d ∈ D, ∃ z ∈ Z, G.graph.Adj d z) :
    ∀ u ∈ Z ∪ D, ∀ v ∈ Z ∪ D, Within G.graph (fun z => z ∈ Z ∪ D) u v := by
  classical
  have attach : ∀ u ∈ Z ∪ D,
      ∃ z ∈ Z, Within G.graph (fun w => w ∈ Z ∪ D) u z := by
    intro u hu
    rcases Finset.mem_union.mp hu with huZ | huD
    · exact ⟨u, huZ, .refl hu⟩
    · obtain ⟨z, hz, e⟩ := hD u huD
      exact ⟨z, hz, .step (.refl hu) e (Finset.mem_union.mpr (Or.inl hz))⟩
  intro u hu v hv
  obtain ⟨a, ha, wa⟩ := attach u hu
  obtain ⟨b, hb, wb⟩ := attach v hv
  have wab : Within G.graph (fun z => z ∈ Z ∪ D) a b :=
    (hZ a ha b hb).mono (fun _ hz => Finset.mem_union.mpr (Or.inl hz))
  exact (wa.trans wab).trans wb.reverse

private theorem exchange_remaining_block
    (G : Graph) (T S : Finset (Fin G.n)) (f : Fin G.n → Fin 6)
    (hST : S ⊆ T) (hS : S.card = 3)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hf : ∀ u ∈ S, ∀ v ∈ S, G.graph.Adj u v → f u ≠ f v) :
    ∃ D : Finset (Fin G.n), D ⊆ S ∧ G.graph.IsIndepSet (↑D : Set (Fin G.n)) ∧
      (∀ u ∈ S, ∀ v ∈ S, f u = f v ↔ u = v ∨ u ∈ D ∧ v ∈ D) ∧
      (D.card = 2 ∨ D.card = 1 ∧
        ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.graph.Adj u v → u ∈ D ∨ v ∈ D) := by
  classical
  by_cases hrep : ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ f a = f b
  · obtain ⟨a, ha, b, hb, hab, he⟩ := hrep
    let D := S.filter (fun v => f v = f a)
    have hDS : D ⊆ S := fun _ hv => (Finset.mem_filter.mp hv).1
    have hDI : G.graph.IsIndepSet (↑D : Set (Fin G.n)) := by
      intro u hu v hv _
      exact fun e => hf u (hDS hu) v (hDS hv) e
        ((Finset.mem_filter.mp hu).2.trans (Finset.mem_filter.mp hv).2.symm)
    have hle : D.card ≤ 2 := hind D (fun _ hv => hST (hDS hv)) hDI
    have hpair : ({a, b} : Finset (Fin G.n)) ⊆ D := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · rw [hv]; exact Finset.mem_filter.mpr ⟨ha, rfl⟩
      · rw [hv]; exact Finset.mem_filter.mpr ⟨hb, he.symm⟩
    have hge : 2 ≤ D.card := by
      simpa [hab] using Finset.card_le_card hpair
    have hD : D.card = 2 := le_antisymm hle hge
    have hrest : (S \ D).card = 1 := by
      rw [Finset.card_sdiff_of_subset hDS, hS, hD]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hrest
    have outside {w : Fin G.n} (hw : w ∈ S) (hwD : w ∉ D) : w = c := by
      have hw' : w ∈ S \ D := Finset.mem_sdiff.mpr ⟨hw, hwD⟩
      simpa only [hc, Finset.mem_singleton] using hw'
    refine ⟨D, hDS, hDI, ?_, Or.inl hD⟩
    intro u hu v hv
    constructor
    · intro huv
      by_cases huD : u ∈ D
      · exact Or.inr ⟨huD, Finset.mem_filter.mpr
          ⟨hv, huv.symm.trans (Finset.mem_filter.mp huD).2⟩⟩
      · have hvD : v ∉ D := fun hvD =>
          huD (Finset.mem_filter.mpr ⟨hu, huv.trans (Finset.mem_filter.mp hvD).2⟩)
        exact Or.inl ((outside hu huD).trans (outside hv hvD).symm)
    · rintro (h | ⟨huD, hvD⟩)
      · rw [h]
      · exact (Finset.mem_filter.mp huD).2.trans (Finset.mem_filter.mp hvD).2.symm
  · have hedge : ∃ a ∈ S, ∃ b ∈ S, G.graph.Adj a b := by
      by_contra h
      have hI : G.graph.IsIndepSet (↑S : Set (Fin G.n)) := by
        intro a ha b hb _
        exact fun e => h ⟨a, ha, b, hb, e⟩
      have hle := hind S hST hI
      omega
    obtain ⟨a, ha, b, hb, e⟩ := hedge
    have hab : a ≠ b := e.ne
    have hpair : ({a, b} : Finset (Fin G.n)) ⊆ S := by
      intro v hv
      simp only [Finset.mem_insert, Finset.mem_singleton] at hv
      rcases hv with hv | hv
      · rwa [hv]
      · rwa [hv]
    have hrest : (S \ {a, b}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hpair, hS]
      simp [hab]
    obtain ⟨c, hc⟩ := Finset.card_eq_one.mp hrest
    have hc' : c ∈ S \ {a, b} := by rw [hc]; simp
    have hcS : c ∈ S := (Finset.mem_sdiff.mp hc').1
    refine ⟨{c}, Finset.singleton_subset_iff.mpr hcS, ?_, ?_, Or.inr ⟨by simp, ?_⟩⟩
    · intro u hu v hv hnuv
      have hu' : u = c := Finset.mem_singleton.mp hu
      have hv' : v = c := Finset.mem_singleton.mp hv
      exact False.elim (hnuv (hu'.trans hv'.symm))
    · intro u hu v hv
      constructor
      · intro huv
        exact Or.inl (Classical.byContradiction fun hnuv => hrep ⟨u, hu, v, hv, hnuv, huv⟩)
      · rintro (h | ⟨hu', hv'⟩)
        · rw [h]
        · rw [Finset.mem_singleton.mp hu', Finset.mem_singleton.mp hv']
    · intro u hu v hv hnuv hnv
      by_contra h
      have inPair {w : Fin G.n} (hw : w ∈ S) (hwc : w ∉ ({c} : Finset (Fin G.n))) :
          w = a ∨ w = b := by
        have hw' : w ∈ ({a, b} : Finset (Fin G.n)) := by
          by_contra hw'
          apply hwc
          rw [← hc]
          exact Finset.mem_sdiff.mpr ⟨hw, hw'⟩
        simpa only [Finset.mem_insert, Finset.mem_singleton] using hw'
      rcases inPair hu (fun hu' => h (Or.inl hu')) with hua | hub <;>
        rcases inPair hv (fun hv' => h (Or.inr hv')) with hva | hvb
      · exact hnuv (hua.trans hva.symm)
      · exact hnv (by simpa only [hua, hvb] using e)
      · exact hnv (by simpa only [hub, hva] using e.symm)
      · exact hnuv (hub.trans hvb.symm)
private theorem exchange_block_projection
    {V : Type} [Fintype V] (G : SimpleGraph V) (K : Fin 3 → Finset V)
    (hne : ∀ i, (K i).Nonempty)
    (hconn : ∀ i, ∀ u ∈ K i, ∀ v ∈ K i, Within G (fun z => z ∈ K i) u v)
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hlarge : ∃ i u v, u ∈ K i ∧ v ∈ K i ∧ u ≠ v) :
    ∃ (R : Finset V) (π : V → ↥R),
      R.card < Fintype.card V ∧ Function.Surjective π ∧
      (∀ t, (SimpleGraph.induce (π ⁻¹' {t}) G).Connected) ∧
      (∀ u v, π u = π v ↔ u = v ∨ ∃ i, u ∈ K i ∧ v ∈ K i) := by
  classical
  choose r hr using hne
  let m : V → V := fun u =>
    if h : ∃ i, u ∈ K i then r (Classical.choose h) else u
  have unique {i j : Fin 3} {u : V} (hi : u ∈ K i) (hj : u ∈ K j) : i = j := by
    by_contra hij
    exact (Finset.disjoint_left.mp (hdis i j hij)) hi hj
  have hm_in (i : Fin 3) {u : V} (hu : u ∈ K i) : m u = r i := by
    have h : ∃ j, u ∈ K j := ⟨i, hu⟩
    have hj : Classical.choose h = i := unique (Classical.choose_spec h) hu
    simp only [m, dif_pos h, hj]
  have hm_out {u : V} (hu : ¬ ∃ i, u ∈ K i) : m u = u := by
    simp only [m, dif_neg hu]
  have hpres (i : Fin 3) {u : V} (hu : m u ∈ K i) : u ∈ K i := by
    by_cases h : ∃ j, u ∈ K j
    · obtain ⟨j, hj⟩ := h
      have hri : r j ∈ K i := by simpa only [hm_in j hj] using hu
      have hji : j = i := unique (hr j) hri
      simpa only [hji] using hj
    · simpa only [hm_out h] using hu
  have hker (u v : V) : m u = m v ↔ u = v ∨ ∃ i, u ∈ K i ∧ v ∈ K i := by
    constructor
    · intro e
      by_cases hu : ∃ i, u ∈ K i
      · obtain ⟨i, hi⟩ := hu
        have hv : m v ∈ K i := by rw [← e, hm_in i hi]; exact hr i
        exact Or.inr ⟨i, hi, hpres i hv⟩
      · by_cases hv : ∃ j, v ∈ K j
        · obtain ⟨j, hj⟩ := hv
          have hu' : m u ∈ K j := by rw [e, hm_in j hj]; exact hr j
          exact False.elim (hu ⟨j, hpres j hu'⟩)
        · exact Or.inl (by simpa only [hm_out hu, hm_out hv] using e)
    · rintro (e | ⟨i, hu, hv⟩)
      · rw [e]
      · exact (hm_in i hu).trans (hm_in i hv).symm
  let R : Finset V := Finset.univ.image m
  let π : V → ↥R := fun u =>
    ⟨m u, Finset.mem_image.mpr ⟨u, Finset.mem_univ u, rfl⟩⟩
  have hsurj : Function.Surjective π := by
    intro t
    obtain ⟨u, _, e⟩ := Finset.mem_image.mp t.property
    exact ⟨u, Subtype.ext e⟩
  have hπker (u v : V) : π u = π v ↔ u = v ∨ ∃ i, u ∈ K i ∧ v ∈ K i := by
    constructor
    · exact fun e => (hker u v).mp (congrArg Subtype.val e)
    · exact fun e => Subtype.ext ((hker u v).mpr e)
  have hsmall : R.card < Fintype.card V := by
    have hidem (u : V) : m (m u) = m u := by
      by_cases h : ∃ i, u ∈ K i
      · obtain ⟨i, hi⟩ := h
        rw [hm_in i hi, hm_in i (hr i)]
      · exact congrArg m (hm_out h)
    have hbad : ∃ x, m x ≠ x := by
      obtain ⟨i, u, v, hu, hv, huv⟩ := hlarge
      by_cases e : m u = u
      · exact ⟨v, fun e' => huv (e.symm.trans
          ((hm_in i hu).trans ((hm_in i hv).symm.trans e')))⟩
      · exact ⟨u, e⟩
    obtain ⟨x, hx⟩ := hbad
    have hxR : x ∉ R := by
      intro hm
      obtain ⟨u, _, e⟩ := Finset.mem_image.mp hm
      exact hx (by rw [← e]; exact hidem u)
    have hsub : R ⊆ Finset.univ.erase x := by
      intro y hy
      exact Finset.mem_erase.mpr ⟨fun e => hxR (e ▸ hy), Finset.mem_univ y⟩
    have hcard := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ x), Finset.card_univ] at hcard
    have hpos : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨x⟩
    omega
  have lift {P : Set V} {u v : V} (w : Within G (fun z => z ∈ P) u v) :
      ∀ (hu : u ∈ P) (hv : v ∈ P),
        (SimpleGraph.induce P G).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
    induction w with
    | refl =>
      intro hu hv
      exact ⟨.nil⟩
    | step w e hz ih =>
      rename_i y z
      intro hu hv
      have hy : y ∈ P := w.finish
      have e' : (SimpleGraph.induce P G).Adj ⟨y, hy⟩ ⟨z, hv⟩ := by
        change G.Adj y z
        exact e
      exact (ih hu hy).trans ⟨.cons e' .nil⟩
  refine ⟨R, π, hsmall, hsurj, ?_, hπker⟩
  intro t
  have hpre : (SimpleGraph.induce (π ⁻¹' {t}) G).Preconnected := by
    rintro ⟨u, hu⟩ ⟨v, hv⟩
    have eu : π u = t := Set.mem_singleton_iff.mp hu
    have ev : π v = t := Set.mem_singleton_iff.mp hv
    have w : Within G (fun z => z ∈ π ⁻¹' {t}) u v := by
      rcases (hπker u v).mp (eu.trans ev.symm) with e | ⟨i, hui, hvi⟩
      · rw [e]; exact .refl hv
      · exact (hconn i u hui v hvi).mono (fun z hz =>
          Set.mem_singleton_iff.mpr
            (((hπker z u).mpr (Or.inr ⟨i, hz, hui⟩)).trans eu))
    exact lift w hu hv
  have hnonempty : Nonempty (π ⁻¹' {t} : Set V) := by
    obtain ⟨u, hu⟩ := hsurj t
    exact ⟨⟨u, Set.mem_singleton_iff.mpr hu⟩⟩
  letI : Nonempty (π ⁻¹' {t} : Set V) := hnonempty
  first
  | exact ⟨hpre⟩
  | exact ⟨hpre, hnonempty⟩
  | exact ⟨hnonempty, hpre⟩
private theorem exchange_projected_colouring
    {V W : Type} [Finite V] [Finite W] (G : SimpleGraph V)
    (critical : Paper2.MinorMinimalNonSixColourable G) (π : V → W)
    (hsurj : Function.Surjective π)
    (hconn : ∀ t, (SimpleGraph.induce (π ⁻¹' {t}) G).Connected)
    (hcard : Paper2.order W < Paper2.order V) :
    ∃ g : V → Fin 6,
      (∀ u v, π u = π v → g u = g v) ∧
      (∀ u v, G.Adj u v → π u ≠ π v → g u ≠ g v) := by
  classical
  letI := Fintype.ofFinite V
  letI := Fintype.ofFinite W
  let e : W ≃ Fin (Fintype.card W) := Fintype.equivFin W
  let ρ : V → Fin (Fintype.card W) := fun u => e (π u)
  have hsurjρ : Function.Surjective ρ := e.surjective.comp hsurj
  have hfiber (t : Fin (Fintype.card W)) :
      ρ ⁻¹' ({t} : Set (Fin (Fintype.card W))) = π ⁻¹' ({e.symm t} : Set W) := by
    ext u
    change e (π u) = t ↔ π u = e.symm t
    constructor
    · intro h
      rw [← h, e.symm_apply_apply]
    · intro h
      rw [h, e.apply_symm_apply]
  have hconnρ (t : Fin (Fintype.card W)) :
      (SimpleGraph.induce (ρ ⁻¹' {t}) G).Connected := by
    rw [hfiber t]
    exact hconn (e.symm t)
  let Q : SimpleGraph (Fin (Fintype.card W)) :=
    { Adj := fun a b => a ≠ b ∧ ∃ u v, ρ u = a ∧ ρ v = b ∧ G.Adj u v
      symm := by
        constructor
        rintro a b ⟨hab, u, v, hu, hv, huv⟩
        exact ⟨hab.symm, v, u, hv, hu, huv.symm⟩
      loopless := by
        constructor
        intro a h
        exact h.1 rfl }
  have hdis : Pairwise (fun a b : Fin (Fintype.card W) =>
      Disjoint (ρ ⁻¹' {a}) (ρ ⁻¹' {b})) := by
    intro a b hab
    refine Set.disjoint_left.mpr ?_
    intro u hu hv
    exact hab ((Set.mem_singleton_iff.mp hu).symm.trans (Set.mem_singleton_iff.mp hv))
  have hnonempty (a : Fin (Fintype.card W)) : (ρ ⁻¹' {a}).Nonempty := by
    obtain ⟨u, hu⟩ := hsurjρ a
    exact ⟨u, Set.mem_singleton_iff.mpr hu⟩
  have hedge : ∀ ⦃a b⦄, Q.Adj a b →
      ∃ u ∈ ρ ⁻¹' {a}, ∃ v ∈ ρ ⁻¹' {b}, G.Adj u v := by
    intro a b h
    change a ≠ b ∧ ∃ u v, ρ u = a ∧ ρ v = b ∧ G.Adj u v at h
    obtain ⟨_, u, v, hu, hv, huv⟩ := h
    exact ⟨u, Set.mem_singleton_iff.mpr hu, v, Set.mem_singleton_iff.mpr hv, huv⟩
  have hminor : Paper2.IsMinor Q G := by
    repeat' first
      | assumption
      | exact fun t : Fin (Fintype.card W) => ρ ⁻¹' ({t} : Set (Fin (Fintype.card W)))
      | exact ρ
      | exact hconnρ
      | exact hdis
      | exact hnonempty
      | exact hedge
      | constructor
    all_goals first | solve_by_elim | exact?
  have hlt : Fintype.card W < Fintype.card V := by
    simpa [Paper2.order, Nat.card_eq_fintype_card] using hcard
  have hproper : IsEmpty (Q ≃g G) := by
    constructor
    intro iso
    have hc := Fintype.card_congr iso.toEquiv
    rw [Fintype.card_fin] at hc
    exact (Nat.ne_of_lt hlt) hc
  obtain ⟨_, hmin⟩ := critical
  obtain ⟨c⟩ := hmin Q hminor hproper
  refine ⟨fun u => c (ρ u), ?_, ?_⟩
  · intro u v h
    exact congrArg (fun t => c (e t)) h
  · intro u v huv h
    have hρ : ρ u ≠ ρ v := fun eq => h (e.injective eq)
    have hQ : Q.Adj (ρ u) (ρ v) := ⟨hρ, u, v, rfl, rfl, huv⟩
    exact c.valid hQ
private theorem exchange_saturated_class
    (G : Graph) (T P : Finset (Fin G.n)) (g : Fin G.n → Fin 6)
    (hP : P ⊆ T) (hcP : P.card = 2)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hg : ∀ u ∈ T, ∀ v ∈ T, G.graph.Adj u v → g u ≠ g v)
    (hconst : ∀ u ∈ P, ∀ v ∈ P, g u = g v)
    {u v : Fin G.n} (hu : u ∈ P) (hv : v ∈ T) (he : g u = g v) :
    v ∈ P := by
  classical
  by_contra hvP
  have hsub : insert v P ⊆ T := by
    intro w hw
    rcases Finset.mem_insert.mp hw with h | h
    · rwa [h]
    · exact hP h
  have hcolour : ∀ w ∈ insert v P, g w = g u := by
    intro w hw
    rcases Finset.mem_insert.mp hw with h | h
    · rw [h]; exact he.symm
    · exact hconst w h u hu
  have hI : G.graph.IsIndepSet (↑(insert v P) : Set (Fin G.n)) := by
    intro a ha b hb _
    exact fun e => hg a (hsub ha) b (hsub hb) e ((hcolour a ha).trans (hcolour b hb).symm)
  have hle := hind (insert v P) hsub hI
  simp [hvP, hcP] at hle

private theorem exchange_colour_three_blocks
    (G : Graph) (B T S : Finset (Fin G.n)) (K E : Fin 3 → Finset (Fin G.n))
    (hc : SevenColour.CriticalAt 6 G)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hST : S ⊆ T) (hS : S.card = 3)
    (hne : ∀ i, (K i).Nonempty)
    (hconn : ∀ i, ∀ u ∈ K i, ∀ v ∈ K i, Within G.graph (fun z => z ∈ K i) u v)
    (hdis : ∀ i j, i ≠ j → Disjoint (K i) (K j))
    (hlarge : ∃ i u v, u ∈ K i ∧ v ∈ K i ∧ u ≠ v)
    (htrace : ∀ i u, u ∈ B ∪ T → (u ∈ K i ↔ u ∈ E i))
    (hEI : ∀ i, G.graph.IsIndepSet (↑(E i) : Set (Fin G.n)))
    (hES : E 2 ⊆ S)
    (hsee : ∀ u ∈ S, ∃ z ∈ K 2, G.graph.Adj u z)
    (hcase : (E 2).card = 2 ∨ (E 2).card = 1 ∧
      ∀ u ∈ S, ∀ v ∈ S, u ≠ v → ¬ G.graph.Adj u v → u ∈ E 2 ∨ v ∈ E 2) :
    ∃ g : Fin G.n → Fin 6,
      (∀ u ∈ B ∪ T, ∀ v ∈ B ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      (∀ i, ∀ u ∈ (B ∪ T) ∩ E i, ∀ v ∈ (B ∪ T) ∩ E i, g u = g v) ∧
      (∀ u ∈ S, ∀ v ∈ S, g u = g v ↔ u = v ∨ u ∈ E 2 ∧ v ∈ E 2) := by
  classical
  obtain ⟨R, π, hR, hsurj, hπconn, hker⟩ :=
    exchange_block_projection G.graph K hne hconn hdis hlarge
  have hcard : Paper2.order ↥R < Paper2.order (Fin G.n) := by
    simpa [Paper2.order, Nat.card_eq_fintype_card] using hR
  have hc' := (G.critical_iff_paper2).mp ((SevenColour.six_critical G).mp hc)
  obtain ⟨g, hsame, hdiff⟩ := exchange_projected_colouring G.graph hc' π hsurj hπconn hcard
  have hproper : ∀ u ∈ B ∪ T, ∀ v ∈ B ∪ T, G.graph.Adj u v → g u ≠ g v := by
    intro u hu v hv e
    apply hdiff u v e
    intro eq
    rcases (hker u v).mp eq with h | ⟨i, hiu, hiv⟩
    · exact e.ne h
    · exact hEI i ((htrace i u hu).mp hiu) ((htrace i v hv).mp hiv) e.ne e
  have hconst : ∀ i, ∀ u ∈ (B ∪ T) ∩ E i, ∀ v ∈ (B ∪ T) ∩ E i, g u = g v := by
    intro i u hu v hv
    obtain ⟨huB, huE⟩ := Finset.mem_inter.mp hu
    obtain ⟨hvB, hvE⟩ := Finset.mem_inter.mp hv
    exact hsame u v ((hker u v).mpr (Or.inr
      ⟨i, (htrace i u huB).mpr huE, (htrace i v hvB).mpr hvE⟩))
  have hcolT : ∀ u ∈ T, ∀ v ∈ T, G.graph.Adj u v → g u ≠ g v :=
    fun u hu v hv => hproper u (Finset.mem_union.mpr (Or.inr hu))
      v (Finset.mem_union.mpr (Or.inr hv))
  have hmem (u : Fin G.n) (hu : u ∈ S) : u ∈ B ∪ T :=
    Finset.mem_union.mpr (Or.inr (hST hu))
  have hDconst : ∀ u ∈ E 2, ∀ v ∈ E 2, g u = g v :=
    fun u hu v hv => hconst 2 u (Finset.mem_inter.mpr ⟨hmem u (hES hu), hu⟩)
      v (Finset.mem_inter.mpr ⟨hmem v (hES hv), hv⟩)
  refine ⟨g, hproper, hconst, ?_⟩
  intro u hu v hv
  refine ⟨?_, ?_⟩
  · intro he
    rcases hcase with htwo | ⟨hone, hcover⟩
    · have hsaturate {a b : Fin G.n} (ha : a ∈ E 2) (hb : b ∈ S)
          (hab : g a = g b) : b ∈ E 2 :=
        exchange_saturated_class G T (E 2) g (fun _ x => hST (hES x)) htwo
          hind hcolT hDconst ha (hST hb) hab
      by_cases huD : u ∈ E 2
      · exact Or.inr ⟨huD, hsaturate huD hv he⟩
      · have hvD : v ∉ E 2 := fun h => huD (hsaturate h hu he.symm)
        have hrest : (S \ E 2).card = 1 := by
          rw [Finset.card_sdiff_of_subset hES, hS, htwo]
        obtain ⟨w, hw⟩ := Finset.card_eq_one.mp hrest
        have hu' : u ∈ S \ E 2 := Finset.mem_sdiff.mpr ⟨hu, huD⟩
        have hv' : v ∈ S \ E 2 := Finset.mem_sdiff.mpr ⟨hv, hvD⟩
        rw [hw] at hu' hv'
        exact Or.inl ((Finset.mem_singleton.mp hu').trans (Finset.mem_singleton.mp hv').symm)
    · left
      by_contra hneuv
      have hno : ¬ G.graph.Adj u v := fun e => hcolT u (hST hu) v (hST hv) e he
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hone
      have force {a b : Fin G.n} (ha : a ∈ E 2) (hb : b ∈ S) (hab : a ≠ b) :
          g a ≠ g b := by
        have hbD : b ∉ E 2 := by
          intro hbD
          have ha' : a = d := by simpa only [hd, Finset.mem_singleton] using ha
          have hb' : b = d := by simpa only [hd, Finset.mem_singleton] using hbD
          exact hab (ha'.trans hb'.symm)
        have hbK : b ∉ K 2 := fun hbK => hbD ((htrace 2 b (hmem b hb)).mp hbK)
        obtain ⟨z, hz, ebz⟩ := hsee b hb
        have haz : π a = π z := (hker a z).mpr
          (Or.inr ⟨2, (htrace 2 a (hmem a (hES ha))).mpr ha, hz⟩)
        have hzb : π z ≠ π b := by
          intro eq
          rcases (hker z b).mp eq with h | ⟨i, hzi, hbi⟩
          · exact hbK (h ▸ hz)
          · by_cases hi : i = 2
            · exact hbK (hi ▸ hbi)
            · exact (Finset.disjoint_left.mp (hdis i 2 hi)) hzi hz
        exact fun eq => hdiff z b ebz.symm hzb ((hsame a z haz).symm.trans eq)
      rcases hcover u hu v hv hneuv hno with h | h
      · exact force h hv hneuv he
      · exact force h hu (fun eq : v = u => hneuv eq.symm) he.symm
  · rintro (h | ⟨huD, hvD⟩)
    · rw [h]
    · exact hDconst u huD v hvD
private theorem exchange_match_partition
    (G : Graph) (T P Q S : Finset (Fin G.n)) (f g : Fin G.n → Fin 6)
    (hP : P ⊆ T) (hQ : Q ⊆ T) (hcP : P.card = 2) (hcQ : Q.card = 2)
    (hcover : ∀ u ∈ T, u ∈ P ∨ u ∈ Q ∨ u ∈ S)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hf : ∀ u ∈ T, ∀ v ∈ T, G.graph.Adj u v → f u ≠ f v)
    (hg : ∀ u ∈ T, ∀ v ∈ T, G.graph.Adj u v → g u ≠ g v)
    (hfP : ∀ u ∈ P, ∀ v ∈ P, f u = f v) (hgP : ∀ u ∈ P, ∀ v ∈ P, g u = g v)
    (hfQ : ∀ u ∈ Q, ∀ v ∈ Q, f u = f v) (hgQ : ∀ u ∈ Q, ∀ v ∈ Q, g u = g v)
    (hS : ∀ u ∈ S, ∀ v ∈ S, f u = f v ↔ g u = g v) :
    ∀ u ∈ T, ∀ v ∈ T, f u = f v ↔ g u = g v := by
  have matchPair (D : Finset (Fin G.n)) (hD : D ⊆ T) (hcD : D.card = 2)
      (hfD : ∀ u ∈ D, ∀ v ∈ D, f u = f v)
      (hgD : ∀ u ∈ D, ∀ v ∈ D, g u = g v)
      {u v : Fin G.n} (hu : u ∈ D) (hv : v ∈ T) : f u = f v ↔ g u = g v := by
    exact ⟨fun e => hgD u hu v (exchange_saturated_class G T D f hD hcD hind hf hfD hu hv e),
      fun e => hfD u hu v (exchange_saturated_class G T D g hD hcD hind hg hgD hu hv e)⟩
  intro u hu v hv
  rcases hcover u hu with huP | huQ | huS
  · exact matchPair P hP hcP hfP hgP huP hv
  · exact matchPair Q hQ hcQ hfQ hgQ huQ hv
  · rcases hcover v hv with hvP | hvQ | hvS
    · have h := matchPair P hP hcP hfP hgP hvP hu
      exact ⟨fun e => (h.mp e.symm).symm, fun e => (h.mpr e.symm).symm⟩
    · have h := matchPair Q hQ hcQ hfQ hgQ hvQ hu
      exact ⟨fun e => (h.mp e.symm).symm, fun e => (h.mpr e.symm).symm⟩
    · exact hS u huS v hvS

theorem exchange_triple_link_close_critical_six : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (p q : Fin 3 → Fin G.n), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → T.card = 7 → (∀ u ∈ A, ∀ v ∈ A, Within G.graph (fun z => z ∈ A) u v) → (∀ x ∈ T, ∃ a ∈ A, G.graph.Adj x a) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (List.ofFn p ++ List.ofFn q).Nodup → (∀ i, p i ∈ T ∧ q i ∈ T ∧ ¬ G.graph.Adj (p i) (q i)) → let carrier := fun (U X : Finset (Fin G.n)) (i : Fin 3) => X ⊆ U ∪ T ∧ X ∩ T = {p i,q i} ∧ (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y); (∀ i j : Fin 3, i ≠ j → ∃ X Y : Finset (Fin G.n), carrier B X i ∧ carrier B Y j ∧ Disjoint X Y) → (∃ L : Fin 3 → Finset (Fin G.n), (∀ i, carrier A (L i) i) ∧ ∀ i j, i ≠ j → Disjoint (L i) (L j)) → False := by
  classical
  intro G A B T p q hc hsep hpart hT hA hsee hind hn hpq
  dsimp only
  intro hB hLall
  let P : Fin 3 → Finset (Fin G.n) := fun l => {p l, q l}
  obtain ⟨r, hneq, hPdis, _, hTcover⟩ :=
    exchange_terminal_partition G T p q hT hn (fun l => ⟨(hpq l).1, (hpq l).2.1⟩)
  have hPT (l : Fin 3) : P l ⊆ T := by
    intro x hx
    exact (hTcover x).mpr (Or.inr ⟨l, hx⟩)
  have hPc (l : Fin 3) : (P l).card = 2 := by simp [P, hneq l]
  have hPI (l : Fin 3) : G.graph.IsIndepSet (↑(P l) : Set (Fin G.n)) := by
    intro u hu v hv huv
    change u ∈ P l at hu
    change v ∈ P l at hv
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hu hv
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact False.elim (huv (hu.trans hv.symm))
    · simpa only [hu, hv] using (hpq l).2.2
    · intro e
      exact (hpq l).2.2 (by simpa only [hu, hv] using e.symm)
    · exact False.elim (huv (hu.trans hv.symm))
  obtain ⟨L, hL, hLD⟩ := hLall
  obtain ⟨i, Z, C, hC, hCD, hZA, _, hZconn, hZD, hZp, hZq, hZr⟩ :=
    exchange_attach_remaining_terminal G A T p q L r hA
      (hsee r ((hTcover r).mpr (Or.inl rfl)))
      (fun l => ⟨hneq l, (hpq l).2.2⟩) hL hLD
  have hindices : ∃ j k : Fin 3, j ≠ i ∧ k ≠ i ∧ j ≠ k ∧
      ∀ l : Fin 3, l = i ∨ l = j ∨ l = k := by
    fin_cases i <;> decide
  obtain ⟨j, k, hji, hki, hjk, hidx⟩ := hindices
  let S := T \ (P j ∪ P k)
  have hST : S ⊆ T := fun _ hx => (Finset.mem_sdiff.mp hx).1
  have hS : S.card = 3 := by
    have hsub : P j ∪ P k ⊆ T := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact hPT j hx
      · exact hPT k hx
    change (T \ (P j ∪ P k)).card = 3
    rw [Finset.card_sdiff_of_subset hsub, hT,
      Finset.card_union_of_disjoint (hPdis j k hjk), hPc j, hPc k]
  have hSsee : ∀ x ∈ S, ∃ z ∈ Z, G.graph.Adj x z := by
    intro x hx
    rcases (hTcover x).mp (hST hx) with h | ⟨l, hl⟩
    · rw [h]; exact hZr
    · change x ∈ P l at hl
      rcases hidx l with h | h | h
      · rw [h] at hl
        simp only [P, Finset.mem_insert, Finset.mem_singleton] at hl
        rcases hl with hl | hl
        · rw [hl]; exact hZp
        · rw [hl]; exact hZq
      · rw [h] at hl
        exact False.elim ((Finset.mem_sdiff.mp hx).2 (Finset.mem_union.mpr (Or.inl hl)))
      · rw [h] at hl
        exact False.elim ((Finset.mem_sdiff.mp hx).2 (Finset.mem_union.mpr (Or.inr hl)))
  have haway {u : Fin G.n} (hu : u ∈ B ∪ T) : u ∉ A := by
    intro ha
    rcases Finset.mem_union.mp hu with hb | ht
    · exact (Finset.disjoint_left.mp hsep.1) ha hb
    · exact ((hpart u).mp ht).1 ha
  have hswap : Disjoint B (A ∪ T) := by
    refine Finset.disjoint_left.mpr ?_
    intro u hb hu
    rcases Finset.mem_union.mp hu with ha | ht
    · exact (Finset.disjoint_left.mp hsep.1) ha hb
    · exact ((hpart u).mp ht).2 hb
  obtain ⟨X, Y, ⟨hXB, hXT, hXconn⟩, ⟨hYB, hYT, hYconn⟩, hXY⟩ := hB j k hjk
  have hXpair : P j ⊆ X := by
    change X ∩ T = P j at hXT
    rw [← hXT]
    exact Finset.inter_subset_left
  have hYpair : P k ⊆ Y := by
    change Y ∩ T = P k at hYT
    rw [← hYT]
    exact Finset.inter_subset_left
  have hXYret : ∀ W ∈ [X, Y],
      (∀ u ∈ W, ∀ v ∈ W, Within G.graph (fun z => z ∈ W) u v) ∧
      G.graph.IsIndepSet (↑(W ∩ T) : Set (Fin G.n)) := by
    intro W hW
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
    rcases hW with h | h
    · rw [h, hXT]; exact ⟨hXconn, hPI j⟩
    · rw [h, hYT]; exact ⟨hYconn, hPI k⟩
  obtain ⟨f, hf, hhold⟩ :=
    PaperFour.TwoBlockRetainedColour.two_block_retained_colour G T B A X Y hc
      hswap hXB hYB hXY (by rw [← hPc j]; exact Finset.card_le_card hXpair)
      ⟨p k, hYpair (by simp [P])⟩ hXYret
  have hfT : ∀ u ∈ T, ∀ v ∈ T, G.graph.Adj u v → f u ≠ f v :=
    fun u hu v hv => hf u (Finset.mem_union.mpr (Or.inr hu))
      v (Finset.mem_union.mpr (Or.inr hv))
  have hfJ : ∀ u ∈ P j, ∀ v ∈ P j, f u = f v := by
    intro u hu v hv
    exact (hhold X (by simp) u (by rw [hXT]; exact hu)).1 v (by rw [hXT]; exact hv)
  have hfK : ∀ u ∈ P k, ∀ v ∈ P k, f u = f v := by
    intro u hu v hv
    exact (hhold Y (by simp) u (by rw [hYT]; exact hu)).1 v (by rw [hYT]; exact hv)
  obtain ⟨D, hDS, hDI, hfS, hDcase⟩ :=
    exchange_remaining_block G T S f hST hS hind
      (fun u hu v hv => hfT u (hST hu) v (hST hv))
  let U : Fin 3 → Finset (Fin G.n) := ![C j, C k, Z]
  let E : Fin 3 → Finset (Fin G.n) := ![P j, P k, D]
  let K : Fin 3 → Finset (Fin G.n) := fun l => U l ∪ E l
  have hCsee (l : Fin 3) : ∀ x ∈ P l, ∃ z ∈ C l, G.graph.Adj x z := by
    intro x hx
    simp only [P, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h
    · rw [h]; exact (hC l).2.2.2.2.1
    · rw [h]; exact (hC l).2.2.2.2.2
  have hUdata (l : Fin 3) : U l ⊆ A ∧ (U l).Nonempty ∧
      (∀ u ∈ U l, ∀ v ∈ U l, Within G.graph (fun z => z ∈ U l) u v) ∧
      (∀ u ∈ E l, ∃ z ∈ U l, G.graph.Adj u z) := by
    fin_cases l
    · exact ⟨(hC j).2.1, (hC j).2.2.1, (hC j).2.2.2.1, hCsee j⟩
    · exact ⟨(hC k).2.1, (hC k).2.2.1, (hC k).2.2.2.1, hCsee k⟩
    · obtain ⟨z, hz, _⟩ := hZr
      exact ⟨hZA, ⟨z, hz⟩, hZconn, fun x hx => hSsee x (hDS hx)⟩
  have hET (l : Fin 3) : E l ⊆ T := by
    fin_cases l
    · exact hPT j
    · exact hPT k
    · exact fun _ hx => hST (hDS hx)
  have hEI (l : Fin 3) : G.graph.IsIndepSet (↑(E l) : Set (Fin G.n)) := by
    fin_cases l
    · exact hPI j
    · exact hPI k
    · exact hDI
  have hUD (l m : Fin 3) (hlm : l ≠ m) : Disjoint (U l) (U m) := by
    fin_cases l <;> fin_cases m <;> try exact (hlm rfl).elim
    · exact hCD j k hjk
    · exact (hZD j hji).symm
    · exact (hCD j k hjk).symm
    · exact (hZD k hki).symm
    · exact hZD j hji
    · exact hZD k hki
  have hDj : Disjoint D (P j) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_sdiff.mp (hDS hx)).2 (Finset.mem_union.mpr (Or.inl hy))
  have hDk : Disjoint D (P k) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    exact (Finset.mem_sdiff.mp (hDS hx)).2 (Finset.mem_union.mpr (Or.inr hy))
  have hED (l m : Fin 3) (hlm : l ≠ m) : Disjoint (E l) (E m) := by
    fin_cases l <;> fin_cases m <;> try exact (hlm rfl).elim
    · exact hPdis j k hjk
    · exact hDj.symm
    · exact (hPdis j k hjk).symm
    · exact hDk.symm
    · exact hDj
    · exact hDk
  have hKD (l m : Fin 3) (hlm : l ≠ m) : Disjoint (K l) (K m) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    rcases Finset.mem_union.mp hx with hx | hx <;> rcases Finset.mem_union.mp hy with hy | hy
    · exact (Finset.disjoint_left.mp (hUD l m hlm)) hx hy
    · exact ((hpart x).mp (hET m hy)).1 ((hUdata l).1 hx)
    · exact ((hpart x).mp (hET l hx)).1 ((hUdata m).1 hy)
    · exact (Finset.disjoint_left.mp (hED l m hlm)) hx hy
  have htrace (l : Fin 3) (u : Fin G.n) (hu : u ∈ B ∪ T) : u ∈ K l ↔ u ∈ E l :=
    ⟨fun h => (Finset.mem_union.mp h).resolve_left (fun hU => haway hu ((hUdata l).1 hU)),
      fun h => Finset.mem_union.mpr (Or.inr h)⟩
  have hlarge : ∃ l u v, u ∈ K l ∧ v ∈ K l ∧ u ≠ v := by
    refine ⟨0, p j, q j, ?_, ?_, hneq j⟩
    · exact Finset.mem_union.mpr (Or.inr (show p j ∈ P j by simp [P]))
    · exact Finset.mem_union.mpr (Or.inr (show q j ∈ P j by simp [P]))
  obtain ⟨g, hg, hgconst, hgS⟩ :=
    exchange_colour_three_blocks G B T S K E hc hind hST hS
      (fun l => (hUdata l).2.1.mono (fun _ hx => Finset.mem_union.mpr (Or.inl hx)))
      (fun l => exchange_absorb_terminals G (U l) (E l) (hUdata l).2.2.1 (hUdata l).2.2.2)
      hKD hlarge htrace hEI hDS
      (fun u hu => by
        obtain ⟨z, hz, e⟩ := hSsee u hu
        exact ⟨z, Finset.mem_union.mpr (Or.inl hz), e⟩)
      hDcase
  have hgT : ∀ u ∈ T, ∀ v ∈ T, G.graph.Adj u v → g u ≠ g v :=
    fun u hu v hv => hg u (Finset.mem_union.mpr (Or.inr hu))
      v (Finset.mem_union.mpr (Or.inr hv))
  have hgPair (l : Fin 3) (h : E l ⊆ T) :
      ∀ u ∈ E l, ∀ v ∈ E l, g u = g v := by
    intro u hu v hv
    exact hgconst l u (Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (h hu)), hu⟩)
      v (Finset.mem_inter.mpr ⟨Finset.mem_union.mpr (Or.inr (h hv)), hv⟩)
  have hagree : ∀ u ∈ T, ∀ v ∈ T, f u = f v ↔ g u = g v := by
    refine exchange_match_partition G T (P j) (P k) S f g (hPT j) (hPT k) (hPc j) (hPc k)
      ?_ hind hfT hgT hfJ (hgPair 0 (hET 0)) hfK (hgPair 1 (hET 1)) ?_
    · intro u hu
      by_cases hm : u ∈ P j ∪ P k
      · rcases Finset.mem_union.mp hm with h | h
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Finset.mem_sdiff.mpr ⟨hu, hm⟩))
    · intro u hu v hv
      exact (hfS u hu v hv).trans (hgS u hu v hv).symm
  have htoAT {u : Fin G.n} (hu : u ∉ B) : u ∈ A ∪ T := by
    by_cases ha : u ∈ A
    · exact Finset.mem_union.mpr (Or.inl ha)
    · exact Finset.mem_union.mpr (Or.inr ((hpart u).mpr ⟨ha, hu⟩))
  have htoBT {u : Fin G.n} (hu : u ∉ A) : u ∈ B ∪ T := by
    by_cases hb : u ∈ B
    · exact Finset.mem_union.mpr (Or.inl hb)
    · exact Finset.mem_union.mpr (Or.inr ((hpart u).mpr ⟨hu, hb⟩))
  have hcolour : G.graph.Colorable 6 :=
    PaperFour.Glue.partition_glue G 6 A B f g hsep
      (fun u hu v hv => hf u (htoAT hu) v (htoAT hv))
      (fun u hu v hv => hg u (htoBT hu) v (htoBT hv))
      (fun u huA huB v hvA hvB =>
        hagree u ((hpart u).mpr ⟨huA, huB⟩) v ((hpart v).mpr ⟨hvA, hvB⟩))
  exact ((G.critical_iff_paper2).mp ((SevenColour.six_critical G).mp hc)).1 hcolour

end PaperFour.ExchangeTripleLinkCloseCriticalSix

#print axioms PaperFour.ExchangeTripleLinkCloseCriticalSix.exchange_triple_link_close_critical_six
