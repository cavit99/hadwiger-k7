import PaperFour.CriticalSixNeighbourhoodStableBudget
import PaperFour.AdjacentFoldRestorationBudgetCriticalSix

namespace PaperFour.UncliquedDegreeSevenNeighbourBoundsCriticalSix
open C21 C21.Graph Finset
open scoped Classical
private abbrev NoFiveAt (G : Graph) (z : Fin G.n) : Prop :=
  ∀ K : Finset (Fin G.n), K.card = 5 → z ∈ K →
    (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b) → False

private theorem uf_pair_card {V : Type*} [DecidableEq V] {a b : V} (hab : a ≠ b) :
    ({a, b} : Finset V).card = 2 := by
  have h : a ∉ ({b} : Finset V) := by simpa only [Finset.mem_singleton] using hab
  rw [Finset.card_insert_of_notMem h, Finset.card_singleton]

private theorem uf_triple_card {V : Type*} [DecidableEq V] {a b c : V}
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ({a, b, c} : Finset V).card = 3 := by
  have h : a ∉ ({b, c} : Finset V) := by simp [hab, hac]
  rw [Finset.card_insert_of_notMem h, uf_pair_card hbc]

private theorem uf_triple_pairwise {V : Type*} [DecidableEq V] {R : V → V → Prop}
    (hs : ∀ ⦃x y⦄, R x y → R y x) {a b c : V}
    (hab : R a b) (hac : R a c) (hbc : R b c) :
    ∀ x ∈ ({a, b, c} : Finset V), ∀ y ∈ ({a, b, c} : Finset V), x ≠ y → R x y := by
  intro x hx y hy hxy
  simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
    first
    | exact (hxy rfl).elim
    | exact hab
    | exact hac
    | exact hbc
    | exact hs hab
    | exact hs hac
    | exact hs hbc

private theorem uf_four_nonedge (G : Graph) {z : Fin G.n} (hk : NoFiveAt G z)
    {S : Finset (Fin G.n)} (hS : S ⊆ G.neighbours z) (hcard : 4 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.graph.Adj a b := by
  obtain ⟨T, hTS, hT⟩ := Finset.exists_subset_card_eq hcard
  have hzT : z ∉ T := fun hz =>
    ((G.mem_neighbours z z).mp (hS (hTS hz))).ne rfl
  by_contra hn
  apply hk (insert z T) (by rw [Finset.card_insert_of_notMem hzT, hT]) (by simp)
  intro a ha b hb hab
  rcases Finset.mem_insert.mp ha with haz | haT
  · rcases Finset.mem_insert.mp hb with hbz | hbT
    · exact (hab (haz.trans hbz.symm)).elim
    · rw [haz]
      exact (G.mem_neighbours z b).mp (hS (hTS hbT))
  · rcases Finset.mem_insert.mp hb with hbz | hbT
    · rw [hbz]
      exact ((G.mem_neighbours z a).mp (hS (hTS haT))).symm
    · by_contra he
      exact hn ⟨a, hTS haT, b, hTS hbT, hab, he⟩

private theorem uf_common_nonedge (G : Graph) {z v : Fin G.n} (hk : NoFiveAt G z)
    (hzv : G.graph.Adj z v) {S : Finset (Fin G.n)}
    (hS : S ⊆ G.neighbours z ∩ G.neighbours v) (hcard : 3 ≤ S.card) :
    ∃ a ∈ S, ∃ b ∈ S, a ≠ b ∧ ¬ G.graph.Adj a b := by
  have hvadj {x} (hx : x ∈ S) : G.graph.Adj v x :=
    (G.mem_neighbours v x).mp (Finset.mem_inter.mp (hS hx)).2
  have hvS : v ∉ S := fun hv => (hvadj hv).ne rfl
  have hsub : insert v S ⊆ G.neighbours z := by
    intro x hx
    rcases Finset.mem_insert.mp hx with hxv | hxS
    · rw [hxv]
      exact (G.mem_neighbours z v).mpr hzv
    · exact (Finset.mem_inter.mp (hS hxS)).1
  have hfour : 4 ≤ (insert v S).card := by
    rw [Finset.card_insert_of_notMem hvS]
    omega
  obtain ⟨a, ha, b, hb, hab, he⟩ := uf_four_nonedge G hk hsub hfour
  rcases Finset.mem_insert.mp ha with hav | haS
  · rcases Finset.mem_insert.mp hb with hbv | hbS
    · exact (hab (hav.trans hbv.symm)).elim
    · exfalso
      apply he
      rw [hav]
      exact hvadj hbS
  · rcases Finset.mem_insert.mp hb with hbv | hbS
    · exfalso
      apply he
      rw [hbv]
      exact (hvadj haS).symm
    · exact ⟨a, haS, b, hbS, hab, he⟩
private theorem uf_no_stable_triple (G : Graph) {z a b c : Fin G.n}
    (hcrit : SevenColour.CriticalAt 6 G) (hz : G.deg z = 7)
    (ha : a ∈ G.neighbours z) (hb : b ∈ G.neighbours z) (hc : c ∈ G.neighbours z)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (eab : ¬ G.graph.Adj a b) (eac : ¬ G.graph.Adj a c) (ebc : ¬ G.graph.Adj b c) :
    False := by
  let S : Finset (Fin G.n) := {a, b, c}
  have hS : S ⊆ G.neighbours z := by
    intro x hx
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with h | h | h
    · rw [h]
      exact ha
    · rw [h]
      exact hb
    · rw [h]
      exact hc
  have hi : G.graph.IsIndepSet ↑S := by
    intro x hx y hy hxy
    change x ∈ ({a, b, c} : Finset (Fin G.n)) at hx
    change y ∈ ({a, b, c} : Finset (Fin G.n)) at hy
    exact uf_triple_pairwise (R := fun u w => ¬ G.graph.Adj u w)
      (by
        intro u w e f
        exact e f.symm) eab eac ebc x hx y hy hxy
  have hcard : S.card = 3 := uf_triple_card hab hac hbc
  have h := PaperFour.CriticalSixNeighbourhoodStableBudget.critical_six_neighbourhood_stable_budget
    G z S hcrit hS hi
  omega
private theorem uf_restore (G : Graph) {z v a b c d : Fin G.n}
    (hcrit : SevenColour.CriticalAt 6 G) (hz : G.deg z = 7) (hzv : G.graph.Adj z v)
    (ha : a ∈ G.neighbours z \ {v}) (hb : b ∈ G.neighbours z \ {v})
    (hc : c ∈ G.neighbours z ∩ G.neighbours v) (hd : d ∈ G.neighbours z ∩ G.neighbours v)
    (hab : a ≠ b) (hcd : c ≠ d) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (eab : ¬ G.graph.Adj a b) (ecd : ¬ G.graph.Adj c d)
    (hv : G.deg v ≤ 7 ∨ G.deg v ≤ 8 ∧ a ∈ G.neighbours v ∧ b ∈ G.neighbours v) :
    False := by
  have subPair {x y : Fin G.n} {T : Finset (Fin G.n)} (hx : x ∈ T) (hy : y ∈ T) :
      ({x, y} : Finset (Fin G.n)) ⊆ T := by
    intro w hw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw
    rcases hw with h | h
    · rw [h]
      exact hx
    · rw [h]
      exact hy
  have indepPair {x y : Fin G.n} (e : ¬ G.graph.Adj x y) :
      G.graph.IsIndepSet ↑({x, y} : Finset (Fin G.n)) := by
    intro p hp q hq hpq
    change p ∈ ({x, y} : Finset (Fin G.n)) at hp
    change q ∈ ({x, y} : Finset (Fin G.n)) at hq
    simp only [Finset.mem_insert, Finset.mem_singleton] at hp hq
    rcases hp with hpx | hpy <;> rcases hq with hqx | hqy
    · exact (hpq (hpx.trans hqx.symm)).elim
    · rw [hpx, hqy]
      exact e
    · rw [hpy, hqx]
      exact fun f => e f.symm
    · exact (hpq (hpy.trans hqy.symm)).elim
  have common {x : Fin G.n} (hx : x ∈ G.neighbours z ∩ G.neighbours v) :
      x ∈ G.neighbours z \ {v} ∧ x ∈ G.neighbours v \ {z} := by
    obtain ⟨hxz, hxv⟩ := Finset.mem_inter.mp hx
    exact ⟨Finset.mem_sdiff.mpr ⟨hxz, by
      simpa only [Finset.mem_singleton] using ((G.mem_neighbours v x).mp hxv).ne.symm⟩,
      Finset.mem_sdiff.mpr ⟨hxv, by
        simpa only [Finset.mem_singleton] using ((G.mem_neighbours z x).mp hxz).ne.symm⟩⟩
  have hdis : Disjoint ({a, b} : Finset (Fin G.n)) {c, d} := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hy
    rcases hx with hxa | hxb
    · rw [hxa] at hy
      exact hy.elim hac had
    · rw [hxb] at hy
      exact hy.elim hbc hbd
  apply PaperFour.AdjacentFoldRestorationBudgetCriticalSix.adjacent_fold_restoration_budget_critical_six
    G z v {a, b} {c, d} hcrit hzv (by omega) (uf_pair_card hab) (uf_pair_card hcd)
    hdis (subPair ha hb) (subPair (common hc).1 (common hd).1)
    (subPair (common hc).2 (common hd).2) (indepPair eab) (indepPair ecd)
  rcases hv with h | ⟨h, hav, hbv⟩
  · exact Or.inl h
  · exact Or.inr ⟨h, subPair hav hbv⟩
theorem uncliqued_degree_seven_neighbour_bounds_critical_six : ∀ (G : Graph) (z : Fin G.n), SevenColour.CriticalAt 6 G → G.deg z = 7 → (∀ K : Finset (Fin G.n), K.card = 5 → z ∈ K → (∀ a ∈ K, ∀ b ∈ K, a ≠ b → G.graph.Adj a b) → False) → ∀ v : Fin G.n, G.graph.Adj z v → G.deg v ≠ 7 ∧ (4 ≤ (G.neighbours z ∩ G.neighbours v).card → 9 ≤ G.deg v) := by
  classical
  intro G z hcrit hz hk v hzv
  let C := G.neighbours z ∩ G.neighbours v
  let M := G.neighbours z \ ({v} : Finset (Fin G.n))
  have hvN := (G.mem_neighbours z v).mpr hzv
  have hCM : C ⊆ M := by
    intro x hx
    obtain ⟨hxz, hxv⟩ := Finset.mem_inter.mp hx
    exact Finset.mem_sdiff.mpr ⟨hxz, by
      simpa only [Finset.mem_singleton] using ((G.mem_neighbours v x).mp hxv).ne.symm⟩
  have hMz : M ⊆ G.neighbours z := by
    intro x hx
    exact (Finset.mem_sdiff.mp hx).1
  have interLeft {A B : Finset (Fin G.n)} (h : A ⊆ B) : A ∩ B = A := by
    ext x
    constructor
    · intro hx
      exact (Finset.mem_inter.mp hx).1
    · intro hx
      exact Finset.mem_inter.mpr ⟨hx, h hx⟩
  have hM : M.card = 6 := by
    have hsub : ({v} : Finset (Fin G.n)) ⊆ G.neighbours z := by
      intro x hx
      rw [Finset.mem_singleton] at hx
      rw [hx]
      exact hvN
    change (G.neighbours z \ ({v} : Finset (Fin G.n))).card = 6
    rw [Finset.card_sdiff, interLeft hsub, Finset.card_singleton, G.card_neighbours z, hz]
  have rem {S : Finset (Fin G.n)} {a b : Fin G.n}
      (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
      ((S.erase a).erase b).card = S.card - 1 - 1 := by
    have hb' : b ∈ S.erase a := Finset.mem_erase.mpr ⟨hab.symm, hb⟩
    rw [Finset.card_erase_of_mem hb', Finset.card_erase_of_mem ha]
  have commonNonedge (hC : 3 ≤ C.card) :
      ∃ a ∈ C, ∃ b ∈ C, a ≠ b ∧ ¬ G.graph.Adj a b :=
    uf_common_nonedge G hk hzv (S := C) (by intro x hx; exact hx) hC
  constructor
  · intro hv
    by_cases hC : 3 ≤ C.card
    · obtain ⟨a, ha, b, hb, hab, eab⟩ := commonNonedge hC
      have hD : 4 ≤ ((M.erase a).erase b).card := by
        rw [rem (hCM ha) (hCM hb) hab, hM] <;> decide
      have hsub : (M.erase a).erase b ⊆ G.neighbours z := by
        intro x hx
        exact hMz (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).2
      obtain ⟨c, hc, d, hd, hcd, ecd⟩ := uf_four_nonedge G hk hsub hD
      obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hc
      obtain ⟨hca, hcM⟩ := Finset.mem_erase.mp hc'
      obtain ⟨hdb, hd'⟩ := Finset.mem_erase.mp hd
      obtain ⟨hda, hdM⟩ := Finset.mem_erase.mp hd'
      exact uf_restore G hcrit hz hzv hcM hdM ha hb hcd hab
        hca hcb hda hdb ecd eab (Or.inl hv.le)
    · have hO : 4 ≤ (M \ C).card := by
        rw [Finset.card_sdiff, interLeft hCM, hM]
        omega
      have hsub : M \ C ⊆ G.neighbours z := by
        intro x hx
        exact hMz (Finset.mem_sdiff.mp hx).1
      obtain ⟨a, ha, b, hb, hab, eab⟩ := uf_four_nonedge G hk hsub hO
      obtain ⟨haM, haC⟩ := Finset.mem_sdiff.mp ha
      obtain ⟨hbM, hbC⟩ := Finset.mem_sdiff.mp hb
      have hva : ¬ G.graph.Adj v a := by
        intro e
        exact haC (Finset.mem_inter.mpr ⟨hMz haM, (G.mem_neighbours v a).mpr e⟩)
      have hvb : ¬ G.graph.Adj v b := by
        intro e
        exact hbC (Finset.mem_inter.mpr ⟨hMz hbM, (G.mem_neighbours v b).mpr e⟩)
      have hav : a ≠ v := by
        simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp haM).2
      have hbv : b ≠ v := by
        simpa only [Finset.mem_singleton] using (Finset.mem_sdiff.mp hbM).2
      exact uf_no_stable_triple G hcrit hz hvN (hMz haM) (hMz hbM)
        hav.symm hbv.symm hab hva hvb eab
  · change 4 ≤ C.card → 9 ≤ G.deg v
    intro hC
    by_contra hn
    have hv : G.deg v ≤ 8 := by omega
    obtain ⟨a, ha, b, hb, hab, eab⟩ := commonNonedge (by omega)
    let D := (C.erase a).erase b
    have hD : 2 ≤ D.card := by
      change 2 ≤ ((C.erase a).erase b).card
      rw [rem ha hb hab]
      omega
    obtain ⟨c, hcD⟩ := Finset.card_pos.mp (show 0 < D.card by omega)
    have hD' : 0 < (D.erase c).card := by
      rw [Finset.card_erase_of_mem hcD]
      omega
    obtain ⟨d, hd'⟩ := Finset.card_pos.mp hD'
    obtain ⟨hdc, hdD⟩ := Finset.mem_erase.mp hd'
    change c ∈ (C.erase a).erase b at hcD
    change d ∈ (C.erase a).erase b at hdD
    obtain ⟨hcb, hc'⟩ := Finset.mem_erase.mp hcD
    obtain ⟨hca, hc⟩ := Finset.mem_erase.mp hc'
    obtain ⟨hdb, hd''⟩ := Finset.mem_erase.mp hdD
    obtain ⟨hda, hd⟩ := Finset.mem_erase.mp hd''
    have fire {p q r s : Fin G.n} (hp : p ∈ C) (hq : q ∈ C) (hr : r ∈ C) (hs : s ∈ C)
        (hpq : p ≠ q) (hrs : r ≠ s) (hpr : p ≠ r) (hps : p ≠ s) (hqr : q ≠ r) (hqs : q ≠ s)
        (epq : ¬ G.graph.Adj p q) (ers : ¬ G.graph.Adj r s) : False :=
      uf_restore G hcrit hz hzv (hCM hp) (hCM hq) hr hs hpq hrs hpr hps hqr hqs epq ers
        (Or.inr ⟨hv, (Finset.mem_inter.mp hp).2, (Finset.mem_inter.mp hq).2⟩)
    by_cases ecd : G.graph.Adj c d
    · have cross {x : Fin G.n} (hx : x ∈ C) (hxc : x ≠ c) (hxd : x ≠ d) :
          ¬ G.graph.Adj x c ∨ ¬ G.graph.Adj x d := by
        by_cases exc : G.graph.Adj x c
        · right
          intro exd
          have hsub : ({x, c, d} : Finset (Fin G.n)) ⊆ C := by
            intro w hw
            simp only [Finset.mem_insert, Finset.mem_singleton] at hw
            rcases hw with rfl | rfl | rfl <;> assumption
          have hthree : 3 ≤ ({x, c, d} : Finset (Fin G.n)).card := by
            rw [uf_triple_card hxc hxd hdc.symm]
          obtain ⟨p, hp, q, hq, hpq, epq⟩ := uf_common_nonedge G hk hzv hsub hthree
          exact epq (uf_triple_pairwise (R := G.graph.Adj)
            (by intro i j e; exact e.symm) exc exd ecd p hp q hq hpq)
        · exact Or.inl exc
      rcases cross ha hca.symm hda.symm with eac | ead <;>
        rcases cross hb hcb.symm hdb.symm with ebc | ebd
      · exact uf_no_stable_triple G hcrit hz (hMz (hCM ha)) (hMz (hCM hb)) (hMz (hCM hc))
          hab hca.symm hcb.symm eab eac ebc
      · exact fire ha hc hb hd hca.symm hdb.symm hab hda.symm hcb hdc.symm eac ebd
      · exact fire ha hd hb hc hda.symm hcb.symm hab hca.symm hdb hdc ead ebc
      · exact uf_no_stable_triple G hcrit hz (hMz (hCM ha)) (hMz (hCM hb)) (hMz (hCM hd))
          hab hda.symm hdb.symm eab ead ebd
    · exact fire ha hb hc hd hab hdc.symm hca.symm hda.symm hcb.symm hdb.symm eab ecd

end PaperFour.UncliquedDegreeSevenNeighbourBoundsCriticalSix

#print axioms PaperFour.UncliquedDegreeSevenNeighbourBoundsCriticalSix.uncliqued_degree_seven_neighbour_bounds_critical_six
