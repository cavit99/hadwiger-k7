import PaperFour.FourSplit

namespace PaperFour.TriangleFreeFour
open C21 C21.Graph Finset
open scoped Classical
theorem indep_of_no_adj {G : Graph} {S : Finset (Fin G.n)}
    (h : ∀ x ∈ S, ∀ y ∈ S, ¬ G.graph.Adj x y) :
    G.graph.IsIndepSet (↑S : Set (Fin G.n)) := by
  intro x hx y hy _hne
  exact h x (mem_coe.mp hx) y (mem_coe.mp hy)

theorem indep_of_card_le_one {G : Graph} {S : Finset (Fin G.n)} (hS : S.card ≤ 1) :
    G.graph.IsIndepSet (↑S : Set (Fin G.n)) := by
  intro x hx y hy hne
  exact absurd ((card_le_one.mp hS) x (mem_coe.mp hx) y (mem_coe.mp hy)) hne

theorem clique_card_le_two {G : Graph} {W Q : Finset (Fin G.n)} (hQW : Q ⊆ W)
    (htri : ∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W,
      G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a)
    (hcl : ∀ x ∈ Q, ∀ y ∈ Q, x ≠ y → G.graph.Adj x y) : Q.card ≤ 2 := by
  by_contra h
  have h3 : 3 ≤ Q.card := Nat.succ_le_of_lt ((Nat.not_le).mp h)
  obtain ⟨t, htQ, htcard⟩ := exists_subset_card_eq h3
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := card_eq_three.mp htcard
  have hxQ : x ∈ Q := htQ (mem_insert_self x {y, z})
  have hyQ : y ∈ Q := htQ (mem_insert_of_mem (mem_insert_self y {z}))
  have hzQ : z ∈ Q := htQ (mem_insert_of_mem (mem_insert_of_mem (mem_singleton_self z)))
  exact htri x (hQW hxQ) y (hQW hyQ) z (hQW hzQ) (hcl x hxQ y hyQ hxy)
    (hcl y hyQ z hzQ hyz) (hcl z hzQ x hxQ hxz.symm)

theorem four_bipartite : ∀ (G : Graph) (W : Finset (Fin G.n)), W.card = 4 →
    (∀ a ∈ W, ∀ b ∈ W, ∀ c ∈ W, G.graph.Adj a b → G.graph.Adj b c → ¬ G.graph.Adj c a) →
    ∃ P Q : Finset (Fin G.n), P ∪ Q = W ∧ Disjoint P Q ∧
      G.graph.IsIndepSet (↑P : Set (Fin G.n)) ∧ G.graph.IsIndepSet (↑Q : Set (Fin G.n)) := by
  intro G W hW htri
  obtain ⟨P, Q, hU, hD, _, hP, hOr⟩ := PaperFour.FourSplit.split_or_pairs G W hW
  have hPW : P ⊆ W := by
    intro x hx
    rw [← hU]
    exact mem_union.mpr (Or.inl hx)
  have hQW : Q ⊆ W := by
    intro x hx
    rw [← hU]
    exact mem_union.mpr (Or.inr hx)
  rcases hOr with hCl | hPair
  · have hQle : Q.card ≤ 2 := clique_card_le_two hQW htri hCl
    by_cases hle1 : Q.card ≤ 1
    · exact ⟨P, Q, hU, hD, indep_of_no_adj hP, indep_of_card_le_one hle1⟩
    · have h2 : Q.card = 2 :=
        le_antisymm hQle (Nat.succ_le_of_lt ((Nat.not_le).mp hle1))
      obtain ⟨a, b, hab, hQeq⟩ := card_eq_two.mp h2
      have haQ : a ∈ Q := by
        rw [hQeq]
        exact mem_insert_self a {b}
      have hbQ : b ∈ Q := by
        rw [hQeq]
        exact mem_insert_of_mem (mem_singleton_self b)
      have haW : a ∈ W := hQW haQ
      have hbW : b ∈ W := hQW hbQ
      have hedge : G.graph.Adj a b := hCl a haQ b hbQ hab
      have haP : a ∉ P := by
        intro haPin
        exact (disjoint_left.mp hD haPin) haQ
      have hbP : b ∉ P := by
        intro hbPin
        exact (disjoint_left.mp hD hbPin) hbQ
      haveI : DecidablePred (fun x : Fin G.n => G.graph.Adj x a) :=
        fun x => Classical.propDecidable (G.graph.Adj x a)
      haveI : DecidablePred (fun x : Fin G.n => ¬ G.graph.Adj x a) :=
        fun x => Classical.propDecidable (¬ G.graph.Adj x a)
      let N : Finset (Fin G.n) := P.filter (fun x => G.graph.Adj x a)
      let R : Finset (Fin G.n) := P.filter (fun x => ¬ G.graph.Adj x a)
      have hN : N = P.filter (fun x => G.graph.Adj x a) := rfl
      have hR : R = P.filter (fun x => ¬ G.graph.Adj x a) := rfl
      have hmemN : ∀ {z}, z ∈ N ↔ z ∈ P ∧ G.graph.Adj z a := by
        intro z
        rw [hN]
        exact mem_filter (s := P) (a := z)
      have hmemR : ∀ {z}, z ∈ R ↔ z ∈ P ∧ ¬ G.graph.Adj z a := by
        intro z
        rw [hR]
        exact mem_filter (s := P) (a := z)
      have hABD : Disjoint (insert a R) (insert b N) := by
        rw [disjoint_left]
        intro z hzA hzB
        rcases mem_insert.mp hzA with hzAeq | hzAR
        · rcases mem_insert.mp hzB with hzBeq | hzBN
          · exact hab (hzAeq.symm.trans hzBeq)
          · have haPin : a ∈ P := by
              rw [← hzAeq]
              exact (hmemN.mp hzBN).1
            exact haP haPin
        · rcases mem_insert.mp hzB with hzBeq | hzBN
          · have hbPin : b ∈ P := by
              rw [← hzBeq]
              exact (hmemR.mp hzAR).1
            exact hbP hbPin
          · exact (hmemR.mp hzAR).2 (hmemN.mp hzBN).2
      have hABU : insert a R ∪ insert b N = W := by
        ext z
        constructor
        · intro hz
          rcases mem_union.mp hz with hz | hz
          · rcases mem_insert.mp hz with hz_eq | hzR
            · rw [hz_eq]
              exact haW
            · exact hPW (hmemR.mp hzR).1
          · rcases mem_insert.mp hz with hz_eq | hzN
            · rw [hz_eq]
              exact hbW
            · exact hPW (hmemN.mp hzN).1
        · intro hz
          rw [← hU] at hz
          rcases mem_union.mp hz with hzP | hzQ
          · by_cases hza : G.graph.Adj z a
            · exact mem_union.mpr
                (Or.inr (mem_insert.mpr (Or.inr (hmemN.mpr ⟨hzP, hza⟩))))
            · exact mem_union.mpr
                (Or.inl (mem_insert.mpr (Or.inr (hmemR.mpr ⟨hzP, hza⟩))))
          · rw [hQeq] at hzQ
            rcases mem_insert.mp hzQ with hz_eq | hz_sb
            · rw [hz_eq]
              exact mem_union.mpr (Or.inl (mem_insert_self a R))
            · have hz_eqb : z = b := mem_singleton.mp hz_sb
              rw [hz_eqb]
              exact mem_union.mpr (Or.inr (mem_insert_self b N))
      have hAind : G.graph.IsIndepSet (↑(insert a R) : Set (Fin G.n)) := by
        intro u hu v hv hne
        have hu' : u ∈ insert a R := mem_coe.mp hu
        have hv' : v ∈ insert a R := mem_coe.mp hv
        rcases mem_insert.mp hu' with hu_eq | huR
        · rcases mem_insert.mp hv' with hv_eq | hvR
          · exact absurd (hu_eq.trans hv_eq.symm) hne
          · intro huv
            have hav : G.graph.Adj a v := by
              rw [hu_eq] at huv
              exact huv
            exact (hmemR.mp hvR).2 (G.graph.symm.symm a v hav)
        · rcases mem_insert.mp hv' with hv_eq | hvR
          · intro huv
            have hua : G.graph.Adj u a := by
              rw [hv_eq] at huv
              exact huv
            exact (hmemR.mp huR).2 hua
          · exact hP u (hmemR.mp huR).1 v (hmemR.mp hvR).1
      have hBind : G.graph.IsIndepSet (↑(insert b N) : Set (Fin G.n)) := by
        intro u hu v hv hne
        have hu' : u ∈ insert b N := mem_coe.mp hu
        have hv' : v ∈ insert b N := mem_coe.mp hv
        rcases mem_insert.mp hu' with hu_eq | huN
        · rcases mem_insert.mp hv' with hv_eq | hvN
          · exact absurd (hu_eq.trans hv_eq.symm) hne
          · intro huv
            have hbv : G.graph.Adj b v := by
              rw [hu_eq] at huv
              exact huv
            exact htri v (hPW (hmemN.mp hvN).1) a haW b hbW (hmemN.mp hvN).2 hedge hbv
        · rcases mem_insert.mp hv' with hv_eq | hvN
          · intro huv
            have hub : G.graph.Adj u b := by
              rw [hv_eq] at huv
              exact huv
            have hbu : G.graph.Adj b u := G.graph.symm.symm u b hub
            exact htri u (hPW (hmemN.mp huN).1) a haW b hbW (hmemN.mp huN).2 hedge hbu
          · exact hP u (hmemN.mp huN).1 v (hmemN.mp hvN).1
      exact ⟨insert a R, insert b N, hABU, hABD, hAind, hBind⟩
  · rcases hPair with ⟨_, _, hQind, _⟩
    exact ⟨P, Q, hU, hD, indep_of_no_adj hP, indep_of_no_adj hQind⟩

end PaperFour.TriangleFreeFour

#print axioms PaperFour.TriangleFreeFour.four_bipartite
