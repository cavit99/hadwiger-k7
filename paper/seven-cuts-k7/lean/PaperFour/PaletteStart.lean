import PaperFour.Minimal

namespace PaperFour.PaletteStart
open C21 C21.Graph Finset
open scoped Classical
theorem exists_minimal_covered_cut
    (G : Graph) (T I : Finset (Fin G.n))
    (hcut : PaperFour.Cut G T) (hI : I ⊆ T)
    (hind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.graph.Adj x y)
    (hcard : T.card < I.card + 4) :
    ∃ S ⊆ T, PaperFour.Cut G S ∧ (∀ R ⊂ S, ¬ PaperFour.Cut G R) ∧
      ∃ D ⊆ S, D.card ≤ 3 ∧
        ∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → x ∈ D ∨ y ∈ D := by
  have hle : T.card ≤ I.card + 3 := Nat.le_of_lt_succ hcard
  have hW : (T \ I).card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hI]
    exact (Nat.sub_le_sub_right hle I.card).trans_eq (Nat.add_sub_cancel_left _ _)
  have hcover : ∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → x ∈ T \ I ∨ y ∈ T \ I := by
    intro x hx y hy hxy
    by_cases hxW : x ∈ T \ I
    · exact Or.inl hxW
    · by_cases hyW : y ∈ T \ I
      · exact Or.inr hyW
      · have hxI : x ∈ I := by
          by_contra hxni
          exact hxW (Finset.mem_sdiff.mpr ⟨hx, hxni⟩)
        have hyI : y ∈ I := by
          by_contra hyni
          exact hyW (Finset.mem_sdiff.mpr ⟨hy, hyni⟩)
        exact False.elim (hind x hxI y hyI hxy)
  exact PaperFour.Minimal.minimal_cover_cut G T (T \ I) hcut hW hcover
theorem cut_card_ge_of_kConnected
    (G : Graph) (k : ℕ) (S : Finset (Fin G.n))
    (hk : KConnected k G) (hcut : PaperFour.Cut G S) : k ≤ S.card := by
  rcases hcut with ⟨A, hA, _, hboundary, b, hbA, hbS⟩
  have hsep : G.Separated A ({b} : Finset (Fin G.n)) := by
    constructor
    · exact disjoint_singleton_right.mpr hbA
    · intro a ha x hx hadj
      have hxb : x = b := mem_singleton.mp hx
      rw [hxb] at hadj
      have hbmem : b ∈ G.boundary A := by
        first
          | exact (mem_vertexBoundary G.graph A b).mpr ⟨hbA, ⟨a, ha, hadj⟩⟩
          | exact (mem_vertexBoundary G.graph A b).mpr ⟨hbA, ⟨a, ha, hadj.symm⟩⟩
          | simp only [boundary, mem_filter, mem_univ, true_and]; exact ⟨hbA, ⟨a, ha, hadj⟩⟩
          | simp only [boundary, mem_filter, mem_univ, true_and]; exact ⟨hbA, ⟨a, ha, hadj.symm⟩⟩
          | simp only [boundary, neighbours, mem_sdiff, mem_biUnion, mem_filter, mem_univ, true_and];
              exact ⟨⟨a, ha, hadj⟩, hbA⟩
          | simp only [boundary, neighbours, mem_sdiff, mem_biUnion, mem_filter, mem_univ, true_and];
              exact ⟨⟨a, ha, hadj.symm⟩, hbA⟩
          | simp only [boundary, mem_sdiff, mem_biUnion, mem_filter, mem_univ, true_and];
              exact ⟨⟨a, ha, hadj⟩, hbA⟩
          | simp only [boundary, mem_sdiff, mem_biUnion, mem_filter, mem_univ, true_and];
              exact ⟨⟨a, ha, hadj.symm⟩, hbA⟩
          | simp only [boundary, mem_sdiff, mem_biUnion, SimpleGraph.mem_neighborFinset];
              exact ⟨⟨a, ha, hadj⟩, hbA⟩
          | simp only [boundary, mem_sdiff, mem_biUnion, SimpleGraph.mem_neighborFinset];
              exact ⟨⟨a, ha, hadj.symm⟩, hbA⟩
      apply hbS
      first
        | exact mem_of_subset hboundary hbmem
        | exact hboundary hbmem
        | exact hboundary b hbmem
  exact le_trans (hk.2 A ({b} : Finset (Fin G.n)) hA (singleton_nonempty b) hsep)
      (card_le_card hboundary)
theorem exists_indep_three_complement
    (G : Graph) (S D : Finset (Fin G.n))
    (hD : D ⊆ S) (hDcard : D.card ≤ 3) (hScard : 3 ≤ S.card)
    (hcover : ∀ x ∈ S, ∀ y ∈ S, G.graph.Adj x y → x ∈ D ∨ y ∈ D) :
    ∃ U W : Finset (Fin G.n),
      U ∪ W = S ∧ Disjoint U W ∧ W.card = 3 ∧
        U.card = S.card - 3 ∧ ∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y := by
  have hcap : D ∩ S = D := by
    ext x
    constructor
    · intro hx
      exact (mem_inter.mp hx).1
    · intro hx
      exact mem_inter.mpr ⟨hx, hD hx⟩
  have hgap : 3 - D.card ≤ (S \ D).card := by
    rw [card_sdiff, hcap]
    exact Nat.sub_le_sub_right hScard D.card
  obtain ⟨E, hEsub, hEcard⟩ := exists_subset_card_eq hgap
  have hDE : Disjoint D E := by
    rw [disjoint_left]
    intro x hxD hxE
    exact (mem_sdiff.mp (hEsub hxE)).2 hxD
  have hES : E ⊆ S := by
    intro x hx
    exact (mem_sdiff.mp (hEsub hx)).1
  have hWsub : D ∪ E ⊆ S := union_subset hD hES
  have hWcard : (D ∪ E).card = 3 := by
    rw [card_union_of_disjoint hDE, hEcard, Nat.add_sub_of_le hDcard]
  have hcapW : (D ∪ E) ∩ S = D ∪ E := by
    ext x
    constructor
    · intro hx
      exact (mem_inter.mp hx).1
    · intro hx
      exact mem_inter.mpr ⟨hx, hWsub hx⟩
  refine ⟨S \ (D ∪ E), D ∪ E, ?_, ?_, hWcard, ?_, ?_⟩
  · ext x
    constructor
    · intro hx
      rcases mem_union.mp hx with hxU | hxW
      · exact (mem_sdiff.mp hxU).1
      · exact hWsub hxW
    · intro hxS
      by_cases hxW : x ∈ D ∪ E
      · exact mem_union.mpr (Or.inr hxW)
      · exact mem_union.mpr (Or.inl (mem_sdiff.mpr ⟨hxS, hxW⟩))
  · rw [disjoint_left]
    intro x hx hxW
    exact (mem_sdiff.mp hx).2 hxW
  · rw [card_sdiff, hcapW, hWcard]
  · intro x hx y hy hxy
    have hxS : x ∈ S := (mem_sdiff.mp hx).1
    have hyS : y ∈ S := (mem_sdiff.mp hy).1
    rcases hcover x hxS y hyS hxy with hxD | hyD
    · exact (mem_sdiff.mp hx).2 (mem_union.mpr (Or.inl hxD))
    · exact (mem_sdiff.mp hy).2 (mem_union.mpr (Or.inl hyD))
theorem palette_obstruction : ∀ (G : Graph) (q : ℕ) (T I : Finset (Fin G.n)), KConnected 7 G →
    PaperFour.Cut G T → T.card ≤ q + 1 → I ⊆ T →
    (∀ x ∈ I, ∀ y ∈ I, ¬ G.graph.Adj x y) → T.card < I.card + 4 →
    ∃ S ⊆ T, PaperFour.Cut G S ∧ (∀ R ⊂ S, ¬ PaperFour.Cut G R) ∧
      ∃ U W : Finset (Fin G.n), U ∪ W = S ∧ Disjoint U W ∧ W.card = 3 ∧
      4 ≤ U.card ∧ U.card + 2 ≤ q ∧ (∀ x ∈ U, ∀ y ∈ U, ¬ G.graph.Adj x y) := by
  intro G q T I hk hcut hTq hIT hind hgap
  obtain ⟨S, hST, hScut, hmin, D, hDS, hDcard, hcover⟩ :=
    exists_minimal_covered_cut G T I hcut hIT hind hgap
  have h7 : 7 ≤ S.card := cut_card_ge_of_kConnected G 7 S hk hScut
  have h3 : 3 ≤ S.card := by
    have h37 : 3 ≤ 7 := Nat.le_add_right 3 4
    exact h37.trans h7
  obtain ⟨U, W, hunion, hdisj, hW, hUeq, hindep⟩ :=
    exists_indep_three_complement G S D hDS hDcard h3 hcover
  have hSle : S.card ≤ q + 1 := (Finset.card_le_card hST).trans hTq
  refine ⟨S, hST, hScut, hmin, U, W, hunion, hdisj, hW, ?_, ?_, hindep⟩
  · rw [hUeq]
    exact Nat.le_sub_of_add_le h7
  · rw [hUeq]
    have h1 : 1 ≤ S.card := by
      have h17 : 1 ≤ 7 := Nat.le_add_right 1 6
      exact h17.trans h7
    have hEq : S.card - 3 + 2 = S.card - 1 := by
      calc S.card - 3 + 2
          = S.card - 3 + 2 + 1 - 1 := (Nat.add_sub_cancel (S.card - 3 + 2) 1).symm
        _ = S.card - 3 + 3 - 1 := by rw [Nat.add_assoc]
        _ = S.card - 1 := by rw [Nat.sub_add_cancel h3]
    rw [hEq]
    have hcancel : S.card - 1 + 1 ≤ q + 1 := by
      rw [Nat.sub_add_cancel h1]
      exact hSle
    exact Nat.le_of_add_le_add_right hcancel

end PaperFour.PaletteStart

#print axioms PaperFour.PaletteStart.palette_obstruction
