import PaperFour.FailureGeometry

namespace PaperFour.CliqueDiskThreeTerminalEulerTransfer
open C21 C21.Graph Finset
open scoped Classical
theorem clique_disk_three_terminal_euler_transfer : ∀ (G : Graph) (P : SimpleGraph (Fin G.n)) (E L : Finset (Fin G.n)) (a b c : Fin G.n) (f : ℕ), [a,b,c].Nodup → let C : Finset (Fin G.n) := {a,b,c}; Disjoint E C → L ⊆ E → (∀ x y, P.Adj x y → x ∈ E ∪ C ∧ y ∈ E ∪ C) → (∀ x ∈ E, ∀ y ∈ E ∪ C, P.Adj x y ↔ G.graph.Adj x y) → ¬ P.Adj a b → P.Adj a c → P.Adj b c → P.edgeFinset.card + 2 = E.card + 3 + f → 3 * f + L.card ≤ 2 * P.edgeFinset.card → let I := E \ L; let p := fun x => ((E ∪ C) ∩ G.neighbours x).card; let k := ∑ x ∈ C, (E ∩ G.neighbours x).card; 6 + (∑ x ∈ I, p x) + (∑ x ∈ L, p x) + k ≤ 6 * I.card + 4 * L.card + 8 := by
  classical
  intro G P E L a b c f hn C hdis hLE hsupp hhost hab hac hbc heu hfaces I p k
  have habne : a ≠ b := by
    intro h
    exact (List.nodup_cons.mp hn).1 (by simp [h])
  have hacne : a ≠ c := by
    intro h
    exact (List.nodup_cons.mp hn).1 (by simp [h])
  have hbcne : b ≠ c := by
    intro h
    exact (List.nodup_cons.mp (List.nodup_cons.mp hn).2).1 (by simp [h])
  have hdegE : ∀ v ∈ E, (P.neighborFinset v).card = p v := by
    intro v hv
    change (P.neighborFinset v).card = ((E ∪ C) ∩ G.neighbours v).card
    apply congrArg Finset.card
    ext w
    simp only [SimpleGraph.mem_neighborFinset, Finset.mem_inter, C21.Graph.mem_neighbours]
    constructor
    · intro h
      have hw := (hsupp v w h).2
      exact ⟨hw, (hhost v hv w hw).mp h⟩
    · rintro ⟨hw, h⟩
      exact (hhost v hv w hw).mpr h
  have hdegC : ∀ v ∈ C, (P.neighborFinset v).card =
      (E ∩ G.neighbours v).card + (C ∩ P.neighborFinset v).card := by
    intro v hv
    have hv' : v ∈ E ∪ C := Finset.mem_union.mpr (Or.inr hv)
    have hset : P.neighborFinset v =
        (E ∩ G.neighbours v) ∪ (C ∩ P.neighborFinset v) := by
      ext w
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_union, Finset.mem_inter,
        C21.Graph.mem_neighbours]
      constructor
      · intro h
        rcases Finset.mem_union.mp (hsupp v w h).2 with hw | hw
        · exact Or.inl ⟨hw, ((hhost w hw v hv').mp h.symm).symm⟩
        · exact Or.inr ⟨hw, h⟩
      · rintro (⟨hw, h⟩ | ⟨_, h⟩)
        · exact ((hhost w hw v hv').mpr h.symm).symm
        · exact h
    calc
      _ = ((E ∩ G.neighbours v) ∪ (C ∩ P.neighborFinset v)).card :=
        congrArg Finset.card hset
      _ = _ := by
        apply Finset.card_union_of_disjoint
        apply Finset.disjoint_left.mpr
        intro w hwE hwC
        exact (Finset.disjoint_left.mp hdis) (Finset.mem_inter.mp hwE).1
          (Finset.mem_inter.mp hwC).1
  have haa : ¬ P.Adj a a := by simp
  have hbb : ¬ P.Adj b b := by simp
  have hcc : ¬ P.Adj c c := by simp
  have hba : ¬ P.Adj b a := fun h => hab h.symm
  have hCa : C ∩ P.neighborFinset a = {c} := by
    ext x
    simp only [C, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx, he⟩
      rcases hx with h | h | h
      · exact (haa (by simpa only [h] using he)).elim
      · exact (hab (by simpa only [h] using he)).elim
      · exact h
    · intro h
      subst x
      exact ⟨Or.inr (Or.inr rfl), hac⟩
  have hCb : C ∩ P.neighborFinset b = {c} := by
    ext x
    simp only [C, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx, he⟩
      rcases hx with h | h | h
      · exact (hba (by simpa only [h] using he)).elim
      · exact (hbb (by simpa only [h] using he)).elim
      · exact h
    · intro h
      subst x
      exact ⟨Or.inr (Or.inr rfl), hbc⟩
  have hCc : C ∩ P.neighborFinset c = {a,b} := by
    ext x
    simp only [C, Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    constructor
    · rintro ⟨hx, he⟩
      rcases hx with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hcc (by simpa only [h] using he)).elim
    · rintro (h | h)
      · exact ⟨Or.inl h, by simpa only [h] using hac.symm⟩
      · exact ⟨Or.inr (Or.inl h), by simpa only [h] using hbc.symm⟩
  have hcountA : (C ∩ P.neighborFinset a).card = 1 := by simp [hCa]
  have hcountB : (C ∩ P.neighborFinset b).card = 1 := by simp [hCb]
  have hcountC : (C ∩ P.neighborFinset c).card = 2 :=
    Finset.card_eq_two.mpr ⟨a, b, habne, hCc⟩
  have hCsum (q : Fin G.n → ℕ) : (∑ v ∈ C, q v) = q a + (q b + q c) := by
    have ha' : a ∉ ({b,c} : Finset (Fin G.n)) := by simp [habne, hacne]
    have hb' : b ∉ ({c} : Finset (Fin G.n)) := by simp [hbcne]
    change (∑ v ∈ ({a,b,c} : Finset (Fin G.n)), q v) = _
    rw [Finset.sum_insert ha', Finset.sum_insert hb', Finset.sum_singleton]
  have hsumC : (∑ v ∈ C, (P.neighborFinset v).card) = k + 4 := by
    calc
      _ = ∑ v ∈ C, ((E ∩ G.neighbours v).card + (C ∩ P.neighborFinset v).card) :=
        Finset.sum_congr rfl hdegC
      _ = _ := by
        rw [Finset.sum_add_distrib]
        change k + (∑ v ∈ C, (C ∩ P.neighborFinset v).card) = k + 4
        rw [hCsum (fun v => (C ∩ P.neighborFinset v).card), hcountA, hcountB, hcountC]
  have hsumE : (∑ v ∈ E, (P.neighborFinset v).card) = ∑ v ∈ E, p v :=
    Finset.sum_congr rfl hdegE
  have hsum : (∑ v ∈ E ∪ C, (P.neighborFinset v).card) = 2 * P.edgeFinset.card := by
    calc
      _ = ∑ v : Fin G.n, (P.neighborFinset v).card := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro v _ hv
        have hz : P.neighborFinset v = ∅ := by
          ext w
          constructor
          · intro hw
            have he : P.Adj v w := by
              simpa only [SimpleGraph.mem_neighborFinset] using hw
            exact (hv (hsupp v w he).1).elim
          · intro hw
            simp at hw
        simp [hz]
      _ = _ := by
        first
        | simpa only [SimpleGraph.card_neighborFinset_eq_degree]
            using P.sum_degrees_eq_twice_card_edges
        | simpa [Nat.mul_comm] using P.sum_degrees_eq_twice_card_edges
        | calc
            _ = ∑ v : Fin G.n, P.degree v := by
              apply Finset.sum_congr rfl
              intro v _
              first | rfl | exact?
            _ = _ := by exact?
  rw [Finset.sum_union hdis, hsumE, hsumC] at hsum
  have hIL : Disjoint I L := by
    apply Finset.disjoint_left.mpr
    intro x hx hxL
    exact (Finset.mem_sdiff.mp hx).2 hxL
  have hsplit : I ∪ L = E := by
    change (E \ L) ∪ L = E
    ext x
    simp only [Finset.mem_union, Finset.mem_sdiff]
    constructor
    · rintro (⟨hx, _⟩ | hx)
      · exact hx
      · exact hLE hx
    · intro hx
      by_cases hxL : x ∈ L
      · exact Or.inr hxL
      · exact Or.inl ⟨hx, hxL⟩
  have hcard : I.card + L.card = E.card := by
    rw [← Finset.card_union_of_disjoint hIL, hsplit]
  have hsumsplit : (∑ v ∈ I, p v) + (∑ v ∈ L, p v) = ∑ v ∈ E, p v := by
    rw [← Finset.sum_union hIL, hsplit]
  rw [← hsumsplit] at hsum
  omega

end PaperFour.CliqueDiskThreeTerminalEulerTransfer

#print axioms PaperFour.CliqueDiskThreeTerminalEulerTransfer.clique_disk_three_terminal_euler_transfer
