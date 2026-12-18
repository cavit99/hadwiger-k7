import PaperFour.TransportedFinishWithIndependentAbsorptionLabels

namespace PaperFour.CNineFinishWithTransportedTwoSets
open C21 C21.Graph Finset
open scoped Classical
theorem cnine_finish_with_transported_two_sets : ∀ (G : Graph) (A B H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ i j, (i,j) ∈ ([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, Within G.graph (fun z => z ∈ P i) x y) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ i, Disjoint (P i) H ∧ Disjoint (P i) L) → (∀ U ∈ [H,L], ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y) → let touch := fun (R S : Finset (Fin G.n)) => ∃ x ∈ R, ∃ y ∈ S, G.graph.Adj x y; touch H L → touch H (P 1) → (∀ i ∈ ([6,3,4] : List (Fin 7)), touch H (P i) ∧ touch L (P i)) → (∀ i, touch H (P i) ∨ touch L (P i)) → (∀ k ∈ ({3,5} : Finset (Fin 7)), ∃ X : Fin 7 → Finset (Fin G.n), (∀ i, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ i j, i ≠ j → i ∉ ({1,k} : Finset (Fin 7)) → j ∉ ({1,k} : Finset (Fin 7)) → ¬ G.graph.Adj (t i) (t j) → touch (X i) (X j))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G A B H L t P ht hAB htAB hnon hP hdP hcP hHB hLB hdHL hdPHL hcHL
  intro touch hHL hH1 hD hcover hcompletion
  have hD3 := hD 3 (by simp)
  have hD4 := hD 4 (by simp)
  have hD6 := hD 6 (by simp)
  obtain ⟨k, hk, hLk, hchoice⟩ :
      ∃ k : Fin 7, (k = 3 ∨ k = 5) ∧ touch L (P k) ∧
        (k = 5 ∨ touch H (P 5)) := by
    by_cases h : touch L (P 5)
    · exact ⟨5, Or.inr rfl, h, Or.inl rfl⟩
    · exact ⟨3, Or.inl rfl, hD3.2, Or.inr ((hcover 5).resolve_right h)⟩
  have hk1 : k ≠ 1 := by
    rcases hk with h | h <;> rw [h] <;> decide
  obtain ⟨X, hX, hdX, hcX, heX⟩ :=
    hcompletion k (by rcases hk with h | h <;> simp [h])
  have row_one (j : Fin 7) (hj : j ≠ 1) (hn : ¬ G.graph.Adj (t 1) (t j)) :
      j = 3 ∨ j = 4 ∨ j = 5 := by
    rcases lt_or_gt_of_ne hj.symm with hlt | hlt
    · have hm := (hnon 1 j).2 ⟨hlt, hn⟩
      simpa (config := { decide := true }) using hm
    · have hm := (hnon j 1).2 ⟨hlt, fun e => hn e.symm⟩
      simp (config := { decide := true }) at hm
  have row_k (j : Fin 7) (hjk : j ≠ k) (hj1 : j ≠ 1)
      (hn : ¬ G.graph.Adj (t k) (t j)) : j = 6 := by
    rcases hk with h | h <;> subst k
    all_goals
      rcases lt_or_gt_of_ne hjk.symm with hlt | hlt
      · have hm := (hnon _ _).2 ⟨hlt, hn⟩
        simpa (config := { decide := true }) using hm
      · have hm := (hnon _ _).2 ⟨hlt, fun e => hn e.symm⟩
        simp (config := { decide := true }) [hj1] at hm
  have flip {R S : Finset (Fin G.n)} (h : touch R S) : touch S R := by
    obtain ⟨x, hx, y, hy, e⟩ := h
    exact ⟨y, hy, x, hx, e.symm⟩
  have enlarge {R S R' S' : Finset (Fin G.n)} (hR : R ⊆ R') (hS : S ⊆ S')
      (h : touch R S) : touch R' S' := by
    obtain ⟨x, hx, y, hy, e⟩ := h
    exact ⟨x, hR hx, y, hS hy, e⟩
  have union_conn (R S : Finset (Fin G.n))
      (hR : ∀ x ∈ R, ∀ y ∈ R, Within G.graph (fun z => z ∈ R) x y)
      (hS : ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun z => z ∈ S) x y)
      (h : touch R S) :
      ∀ x ∈ R ∪ S, ∀ y ∈ R ∪ S, Within G.graph (fun z => z ∈ R ∪ S) x y := by
    obtain ⟨a, ha, b, hb, e⟩ := h
    have pR (x : Fin G.n) (hx : x ∈ R) (y : Fin G.n) (hy : y ∈ R) :
        Within G.graph (fun z => z ∈ R ∪ S) x y :=
      (hR x hx y hy).mono (fun _ hz => Finset.mem_union.mpr (Or.inl hz))
    have pS (x : Fin G.n) (hx : x ∈ S) (y : Fin G.n) (hy : y ∈ S) :
        Within G.graph (fun z => z ∈ R ∪ S) x y :=
      (hS x hx y hy).mono (fun _ hz => Finset.mem_union.mpr (Or.inr hz))
    have p : Within G.graph (fun z => z ∈ R ∪ S) a b :=
      .step (.refl (Finset.mem_union.mpr (Or.inl ha))) e (Finset.mem_union.mpr (Or.inr hb))
    intro x hx y hy
    rcases Finset.mem_union.mp hx with hx | hx <;>
      rcases Finset.mem_union.mp hy with hy | hy
    · exact pR x hx y hy
    · exact (pR x hx a ha).trans (p.trans (pS b hb y hy))
    · exact (pS x hx b hb).trans (p.reverse.trans (pR a ha y hy))
    · exact pS x hx y hy
  let E : Fin 7 → Finset (Fin G.n) := fun i =>
    if i = 1 then H else if i = k then L else ∅
  let Y : Fin 7 → Finset (Fin G.n) := fun i => P i ∪ E i
  have hE {i : Fin 7} {z : Fin G.n} (hz : z ∈ E i) :
      (i = 1 ∧ z ∈ H) ∨ (i = k ∧ z ∈ L) := by
    by_cases hi : i = 1
    · exact Or.inl ⟨hi, by simpa [E, hi] using hz⟩
    by_cases hik : i = k
    · exact Or.inr ⟨hik, by simpa only [E, if_neg hi, if_pos hik] using hz⟩
    · simp [E, hi, hik] at hz
  have hPY (i : Fin 7) : P i ⊆ Y i := by
    intro z hz
    change z ∈ P i ∪ E i
    exact Finset.mem_union.mpr (Or.inl hz)
  have hHY : H ⊆ Y 1 := by
    intro z hz
    change z ∈ P 1 ∪ E 1
    exact Finset.mem_union.mpr (Or.inr (by simpa [E] using hz))
  have hLY : L ⊆ Y k := by
    intro z hz
    change z ∈ P k ∪ E k
    exact Finset.mem_union.mpr (Or.inr (by simpa [E, hk1] using hz))
  have hYloc (i : Fin 7) : Y i ⊆ insert (t i) B := by
    intro z hz
    change z ∈ P i ∪ E i at hz
    rcases Finset.mem_union.mp hz with hp | he
    · exact (hP i).2 hp
    · rcases hE he with ⟨_, hh⟩ | ⟨_, hl⟩
      · exact Finset.mem_insert_of_mem (hHB hh)
      · exact Finset.mem_insert_of_mem (hLB hl)
  have hdPE (i j : Fin 7) : Disjoint (P i) (E j) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hp he
    rcases hE he with ⟨_, hh⟩ | ⟨_, hl⟩
    · exact Finset.disjoint_left.mp (hdPHL i).1 hp hh
    · exact Finset.disjoint_left.mp (hdPHL i).2 hp hl
  have hdY (i j : Fin 7) (hij : i ≠ j) : Disjoint (Y i) (Y j) := by
    refine Finset.disjoint_left.mpr ?_
    intro z hz hw
    change z ∈ P i ∪ E i at hz
    change z ∈ P j ∪ E j at hw
    rcases Finset.mem_union.mp hz with hp | he <;>
      rcases Finset.mem_union.mp hw with hq | hf
    · exact Finset.disjoint_left.mp (hdP i j hij) hp hq
    · exact Finset.disjoint_left.mp (hdPE i j) hp hf
    · exact Finset.disjoint_left.mp (hdPE j i) hq he
    · rcases hE he with ⟨hi, hh⟩ | ⟨hi, hl⟩ <;>
        rcases hE hf with ⟨hj, hh'⟩ | ⟨hj, hl'⟩
      · exact hij (hi.trans hj.symm)
      · exact Finset.disjoint_left.mp hdHL hh hl'
      · exact Finset.disjoint_left.mp hdHL hh' hl
      · exact hij (hi.trans hj.symm)
  have hcY (i : Fin 7) :
      ∀ x ∈ Y i, ∀ y ∈ Y i, Within G.graph (fun z => z ∈ Y i) x y := by
    by_cases hi : i = 1
    · subst i
      simpa [Y, E] using union_conn (P 1) H (hcP 1) (hcHL H (by simp)) (flip hH1)
    by_cases hik : i = k
    · subst i
      simpa [Y, E, hk1] using union_conn (P k) L (hcP k) (hcHL L (by simp)) (flip hLk)
    · simpa [Y, E, hi, hik] using hcP i
  have heOne (j : Fin 7) (hj : j ≠ 1) (hn : ¬ G.graph.Adj (t 1) (t j)) :
      touch (Y 1) (Y j) := by
    rcases row_one j hj hn with h | h | h
    · rw [h]
      exact enlarge hHY (hPY 3) hD3.1
    · rw [h]
      exact enlarge hHY (hPY 4) hD4.1
    · rw [h]
      rcases hchoice with hk5 | hH5
      · exact enlarge hHY (by simpa only [hk5] using hLY) hHL
      · exact enlarge hHY (hPY 5) hH5
  have heK (j : Fin 7) (hjk : j ≠ k) (hj1 : j ≠ 1)
      (hn : ¬ G.graph.Adj (t k) (t j)) : touch (Y k) (Y j) := by
    rw [row_k j hjk hj1 hn]
    exact enlarge hLY (hPY 6) hD6.2
  refine PaperFour.RootUnion.union_minor G t X Y ht
    (fun i => ⟨(hX i).1, hPY i (hP i).1⟩)
    (fun i j hij => ⟨hdX i j hij, hdY i j hij⟩) ?_
    (fun i => ⟨hcX i, hcY i⟩) ?_
  · intro i j hij
    exact PaperFour.TwoCompletions.completion_cross_disjoint t X Y A B ht hAB htAB
      (fun i => ⟨(hX i).2, hYloc i⟩) i j hij
  · intro i j hij
    by_cases e : G.graph.Adj (t i) (t j)
    · exact Or.inl ⟨t i, (hX i).1, t j, (hX j).1, e⟩
    by_cases hi : i = 1
    · subst i
      exact Or.inr (heOne j hij.symm e)
    by_cases hj : j = 1
    · subst j
      exact Or.inr (flip (heOne i hij (fun h => e h.symm)))
    by_cases hik : i = k
    · subst i
      exact Or.inr (heK j hij.symm hj e)
    by_cases hjk : j = k
    · subst j
      exact Or.inr (flip (heK i hij hi (fun h => e h.symm)))
    exact Or.inl (heX i j hij (by simp [hi, hik]) (by simp [hj, hjk]) e)

end PaperFour.CNineFinishWithTransportedTwoSets

#print axioms PaperFour.CNineFinishWithTransportedTwoSets.cnine_finish_with_transported_two_sets
