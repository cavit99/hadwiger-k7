import PaperFour.TransportedFinishWithIndependentAbsorptionLabels

namespace PaperFour.CTenFinishWithTransportedTwoSets
open C21 C21.Graph Finset
open scoped Classical
private def ctTouch (G : Graph) (R S : Finset (Fin G.n)) : Prop :=
  ∃ x ∈ R, ∃ y ∈ S, G.graph.Adj x y

private theorem ctTouch_symm {G : Graph} {R S : Finset (Fin G.n)}
    (h : ctTouch G R S) : ctTouch G S R := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨y, hy, x, hx, hxy.symm⟩

private theorem ctTouch_mono {G : Graph} {R S R' S' : Finset (Fin G.n)}
    (h : ctTouch G R S) (hR : R ⊆ R') (hS : S ⊆ S') : ctTouch G R' S' := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨x, hR hx, y, hS hy, hxy⟩

private theorem ctConnected_union {G : Graph} {R S : Finset (Fin G.n)}
    (hR : ∀ x ∈ R, ∀ y ∈ R, Within G.graph (fun z => z ∈ R) x y)
    (hS : ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun z => z ∈ S) x y)
    (hRS : ctTouch G R S) :
    ∀ x ∈ R ∪ S, ∀ y ∈ R ∪ S, Within G.graph (fun z => z ∈ R ∪ S) x y := by
  obtain ⟨r, hr, s, hs, hrs⟩ := hRS
  have toR : ∀ x ∈ R ∪ S, Within G.graph (fun z => z ∈ R ∪ S) x r := by
    intro x hx
    rcases Finset.mem_union.mp hx with hx | hx
    · exact (hR x hx r hr).mono (fun _ hz => Finset.mem_union.mpr (Or.inl hz))
    · have p : Within G.graph (fun z => z ∈ R ∪ S) x s :=
        (hS x hx s hs).mono (fun _ hz => Finset.mem_union.mpr (Or.inr hz))
      exact p.step hrs.symm (Finset.mem_union.mpr (Or.inl hr))
  intro x hx y hy
  exact (toR x hx).trans (toR y hy).reverse

private theorem ctOnMissing {F : Fin 7 → Fin 7 → Prop}
    (h02 : F 0 2) (h03 : F 0 3) (h04 : F 0 4)
    (h15 : F 1 5) (h35 : F 3 5) (h45 : F 4 5)
    (h16 : F 1 6) (h26 : F 2 6) (h46 : F 4 6) :
    ∀ i j, (i,j) ∈ ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] :
      List (Fin 7 × Fin 7)) → F i j := by
  intro i j he
  simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at he
  rcases he with ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ |
    ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩ <;> subst i <;> subst j <;> assumption

theorem cten_finish_with_transported_two_sets : ∀ (G : Graph) (A B H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ i j, (i,j) ∈ ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)) ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, Within G.graph (fun z => z ∈ P i) x y) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ i, Disjoint (P i) H ∧ Disjoint (P i) L) → (∀ U ∈ [H,L], ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y) → let touch := fun (R S : Finset (Fin G.n)) => ∃ x ∈ R, ∃ y ∈ S, G.graph.Adj x y; touch H L → touch H (P 4) → (∀ i ∈ ([0,2,3] : List (Fin 7)), touch H (P i) ∧ touch L (P i)) → (∀ i, touch H (P i) ∨ touch L (P i)) → (∀ k ∈ ({2,3,4} : Finset (Fin 7)), ∃ X : Fin 7 → Finset (Fin G.n), (∀ i, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ i j, i ≠ j → i ∉ ({0,k} : Finset (Fin 7)) → j ∉ ({0,k} : Finset (Fin 7)) → ¬ G.graph.Adj (t i) (t j) → touch (X i) (X j))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G A B H L t P ht hAB htAB hrow hP hPd hPc hHB hLB hHLd hPdHL hHLc
  dsimp only
  intro hHL hH4 hBoth hCover hModels
  have finishCase (u v k : Fin 7) (hk : k ∈ ({2,3,4} : Finset (Fin 7)))
      (huv : u ≠ v) (hHU : ctTouch G H (P u)) (hLV : ctTouch G L (P v))
      (hmiss : ∀ i j, (i,j) ∈ ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] :
          List (Fin 7 × Fin 7)) →
        (i ∈ ({0,k} : Finset (Fin 7)) ∨ j ∈ ({0,k} : Finset (Fin 7))) →
        (i = u ∧ ctTouch G H (P j)) ∨ (j = u ∧ ctTouch G H (P i)) ∨
        (i = v ∧ ctTouch G L (P j)) ∨ (j = v ∧ ctTouch G L (P i)) ∨
        (i = u ∧ j = v) ∨ (i = v ∧ j = u)) :
      C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    let Y (i : Fin 7) := if i = u then P i ∪ H else if i = v then P i ∪ L else P i
    have hPY (i : Fin 7) : P i ⊆ Y i := by
      intro x hx
      by_cases hi : i = u
      · simpa [Y, hi] using (Finset.mem_union.mpr (Or.inl hx) : x ∈ P i ∪ H)
      · by_cases hj : i = v
        · simpa only [Y, if_neg hi, if_pos hj] using
            (Finset.mem_union.mpr (Or.inl hx) : x ∈ P i ∪ L)
        · simpa [Y, hi, hj] using hx
    have hHY : H ⊆ Y u := by
      intro x hx
      simpa [Y] using (Finset.mem_union.mpr (Or.inr hx) : x ∈ P u ∪ H)
    have hLY : L ⊆ Y v := by
      intro x hx
      simpa [Y, Ne.symm huv] using (Finset.mem_union.mpr (Or.inr hx) : x ∈ P v ∪ L)
    have hparts (i : Fin 7) {x : Fin G.n} (hx : x ∈ Y i) :
        x ∈ P i ∨ (i = u ∧ x ∈ H) ∨ (i = v ∧ x ∈ L) := by
      by_cases hi : i = u
      · have hx' : x ∈ P i ∪ H := by simpa [Y, hi] using hx
        rcases Finset.mem_union.mp hx' with hp | hh
        · exact Or.inl hp
        · exact Or.inr (Or.inl ⟨hi, hh⟩)
      · by_cases hj : i = v
        · have hx' : x ∈ P i ∪ L := by
            simpa only [Y, if_neg hi, if_pos hj] using hx
          rcases Finset.mem_union.mp hx' with hp | hl
          · exact Or.inl hp
          · exact Or.inr (Or.inr ⟨hj, hl⟩)
        · exact Or.inl (by simpa [Y, hi, hj] using hx)
    have hYloc (i : Fin 7) : Y i ⊆ insert (t i) B := by
      intro x hx
      rcases hparts i hx with hp | ⟨_, hh⟩ | ⟨_, hl⟩
      · exact (hP i).2 hp
      · exact Finset.mem_insert.mpr (Or.inr (hHB hh))
      · exact Finset.mem_insert.mpr (Or.inr (hLB hl))
    have hYd (i j : Fin 7) (hij : i ≠ j) : Disjoint (Y i) (Y j) := by
      apply Finset.disjoint_left.mpr
      intro x hxi hxj
      rcases hparts i hxi with hi | ⟨hi, hhi⟩ | ⟨hi, hli⟩ <;>
        rcases hparts j hxj with hj | ⟨hj, hhj⟩ | ⟨hj, hlj⟩
      · exact Finset.disjoint_left.mp (hPd i j hij) hi hj
      · exact Finset.disjoint_left.mp (hPdHL i).1 hi hhj
      · exact Finset.disjoint_left.mp (hPdHL i).2 hi hlj
      · exact Finset.disjoint_left.mp (hPdHL j).1 hj hhi
      · exact hij (hi.trans hj.symm)
      · exact Finset.disjoint_left.mp hHLd hhi hlj
      · exact Finset.disjoint_left.mp (hPdHL j).2 hj hli
      · exact Finset.disjoint_left.mp hHLd hhj hli
      · exact hij (hi.trans hj.symm)
    have hYc (i : Fin 7) :
        ∀ x ∈ Y i, ∀ y ∈ Y i, Within G.graph (fun z => z ∈ Y i) x y := by
      by_cases hi : i = u
      · rw [hi]
        simpa [Y] using ctConnected_union (hPc u) (hHLc H (by simp)) (ctTouch_symm hHU)
      · by_cases hj : i = v
        · rw [hj]
          simpa [Y, Ne.symm huv] using
            ctConnected_union (hPc v) (hHLc L (by simp)) (ctTouch_symm hLV)
        · simpa [Y, hi, hj] using hPc i
    obtain ⟨X, hX, hXd, hXc, hXtouch⟩ := hModels k hk
    refine PaperFour.RootUnion.union_minor G t X Y ht ?_ ?_ ?_ ?_ ?_
    · exact fun i => ⟨(hX i).1, hPY i (hP i).1⟩
    · exact fun i j hij => ⟨hXd i j hij, hYd i j hij⟩
    · exact PaperFour.TwoCompletions.completion_cross_disjoint t X Y A B ht hAB htAB
        (fun i => ⟨(hX i).2, hYloc i⟩)
    · exact fun i => ⟨hXc i, hYc i⟩
    · have ordered (i j : Fin 7) (hij : i < j) :
          ctTouch G (X i) (X j) ∨ ctTouch G (Y i) (Y j) := by
        by_cases hadj : G.graph.Adj (t i) (t j)
        · exact Or.inl ⟨t i, (hX i).1, t j, (hX j).1, hadj⟩
        · by_cases hq : i ∈ ({0,k} : Finset (Fin 7)) ∨ j ∈ ({0,k} : Finset (Fin 7))
          · right
            rcases hmiss i j ((hrow i j).mpr ⟨hij, hadj⟩) hq with
              ⟨hi, hc⟩ | ⟨hj, hc⟩ | ⟨hi, hc⟩ | ⟨hj, hc⟩ | ⟨hi, hj⟩ | ⟨hi, hj⟩
            · exact ctTouch_mono hc (by rw [hi]; exact hHY) (hPY j)
            · exact ctTouch_mono (ctTouch_symm hc) (hPY i) (by rw [hj]; exact hHY)
            · exact ctTouch_mono hc (by rw [hi]; exact hLY) (hPY j)
            · exact ctTouch_mono (ctTouch_symm hc) (hPY i) (by rw [hj]; exact hLY)
            · rw [hi, hj]
              exact ctTouch_mono hHL hHY hLY
            · rw [hi, hj]
              exact ctTouch_mono (ctTouch_symm hHL) hLY hHY
          · exact Or.inl (hXtouch i j (ne_of_lt hij)
              (fun hi => hq (Or.inl hi)) (fun hj => hq (Or.inr hj)) hadj)
      intro i j hij
      rcases lt_or_gt_of_ne hij with h | h
      · exact ordered i j h
      · exact (ordered j i h).elim
          (fun hc => Or.inl (ctTouch_symm hc)) (fun hc => Or.inr (ctTouch_symm hc))
  obtain ⟨hH0, hL0⟩ := hBoth 0 (by simp)
  obtain ⟨hH2, hL2⟩ := hBoth 2 (by simp)
  obtain ⟨hH3, hL3⟩ := hBoth 3 (by simp)
  by_cases hL5 : ctTouch G L (P 5)
  · apply finishCase 0 3 3 (by decide) (by decide) hH0 hL3
    apply ctOnMissing <;> intro hq
    all_goals
      first
      | (exfalso; revert hq; decide)
      | exact Or.inl ⟨rfl, hH2⟩
      | exact Or.inl ⟨rfl, hH4⟩
      | exact Or.inr (Or.inr (Or.inl ⟨rfl, hL5⟩))
      | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
  · by_cases hL6 : ctTouch G L (P 6)
    · apply finishCase 0 2 2 (by decide) (by decide) hH0 hL2
      apply ctOnMissing <;> intro hq
      all_goals
        first
        | (exfalso; revert hq; decide)
        | exact Or.inl ⟨rfl, hH3⟩
        | exact Or.inl ⟨rfl, hH4⟩
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, hL6⟩))
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
    · have hH5 : ctTouch G H (P 5) := (hCover 5).resolve_right hL5
      have hH6 : ctTouch G H (P 6) := (hCover 6).resolve_right hL6
      apply finishCase 4 0 4 (by decide) (by decide) hH4 hL0
      apply ctOnMissing <;> intro hq
      all_goals
        first
        | (exfalso; revert hq; decide)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, hL2⟩))
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, hL3⟩))
        | exact Or.inl ⟨rfl, hH5⟩
        | exact Or.inl ⟨rfl, hH6⟩
        | exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))

end PaperFour.CTenFinishWithTransportedTwoSets

#print axioms PaperFour.CTenFinishWithTransportedTwoSets.cten_finish_with_transported_two_sets
