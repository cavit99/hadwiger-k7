import PaperFour.TransportedFinishWithIndependentAbsorptionLabels

namespace PaperFour.CSevenAbsorptionFromTwoRowCompletions
open C21 C21.Graph Finset
open scoped Classical
theorem cseven_absorption_from_two_row_completions : ∀ (G : Graph) (A B H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n)), Function.Injective t → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ i j, (i,j) ∈ ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, Within G.graph (fun z => z ∈ P i) x y) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ i, Disjoint (P i) H ∧ Disjoint (P i) L) → (∀ U ∈ [H,L], ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y) → let touch := fun (U V : Finset (Fin G.n)) => ∃ x ∈ U, ∃ y ∈ V, G.graph.Adj x y; touch H L → (∀ i ∈ ([2,3,6] : List (Fin 7)), touch H (P i) ∧ touch L (P i)) → (∀ i, touch H (P i) ∨ touch L (P i)) → (∀ u v : Fin 7, (u = 1 ∨ u = 6) → (v = 2 ∨ v = 4) → ∃ X : Fin 7 → Finset (Fin G.n), (∀ i, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i k, i ≠ k → Disjoint (X i) (X k)) ∧ (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧ (∀ i k, i ≠ k → i ∉ ({u,v} : Finset (Fin 7)) → k ∉ ({u,v} : Finset (Fin 7)) → ¬ G.graph.Adj (t i) (t k) → touch (X i) (X k))) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  intro G A B H L t P ht hAB htAB hmissing hP hPP hPc hHB hLB hHLdis hPdis hconn
  dsimp only
  intro hHL hboth hseen hcomp
  let touch (S T : Finset (Fin G.n)) := ∃ x ∈ S, ∃ y ∈ T, G.graph.Adj x y
  let connected (S : Finset (Fin G.n)) :=
    ∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun z => z ∈ S) x y
  have touch_symm {S T : Finset (Fin G.n)} (h : touch S T) : touch T S := by
    rcases h with ⟨x, hx, y, hy, e⟩
    exact ⟨y, hy, x, hx, e.symm⟩
  have touch_mono {S T S' T' : Finset (Fin G.n)}
      (hS : S ⊆ S') (hT : T ⊆ T') (h : touch S T) : touch S' T' := by
    rcases h with ⟨x, hx, y, hy, e⟩
    exact ⟨x, hS hx, y, hT hy, e⟩
  have join (S T : Finset (Fin G.n)) (hS : connected S) (hT : connected T)
      (h : touch T S) : connected (S ∪ T) := by
    rcases h with ⟨b, hb, c, hc, e⟩
    have hs (x : Fin G.n) (hx : x ∈ S) : x ∈ S ∪ T :=
      Finset.mem_union.mpr (Or.inl hx)
    have htu (x : Fin G.n) (hx : x ∈ T) : x ∈ S ∪ T :=
      Finset.mem_union.mpr (Or.inr hx)
    have reach : ∀ x ∈ S ∪ T, Within G.graph (fun z => z ∈ S ∪ T) c x := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (hS c hc x hx).mono hs
      · exact ((Within.refl (hs c hc)).step e.symm (htu b hb)).trans
          ((hT b hb x hx).mono htu)
    intro x hx y hy
    exact (reach x hx).reverse.trans (reach y hy)
  have core (U V : Finset (Fin G.n)) (hUB : U ⊆ B) (hVB : V ⊆ B)
      (hUVdis : Disjoint U V) (hPd : ∀ i, Disjoint (P i) U ∧ Disjoint (P i) V)
      (hUc : connected U) (hVc : connected V) (hUV : touch U V)
      (hb : ∀ i ∈ ([2,3,6] : List (Fin 7)), touch U (P i) ∧ touch V (P i))
      (hs : ∀ i, touch U (P i) ∨ touch V (P i)) (hU5 : touch U (P 5)) :
      C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    let u : Fin 7 := if touch U (P 1) then 1 else 6
    let v : Fin 7 := if touch V (P 4) then 4 else 2
    have hu : u = 1 ∨ u = 6 := by
      by_cases h : touch U (P 1) <;> simp [u, h]
    have hv : v = 2 ∨ v = 4 := by
      by_cases h : touch V (P 4) <;> simp [v, h]
    have huv : u ≠ v := by
      rcases hu with h | h <;> rcases hv with h' | h' <;> rw [h, h'] <;> decide
    have hUu : touch U (P u) := by
      by_cases h : touch U (P 1)
      · simpa only [u, if_pos h] using h
      · simpa only [u, if_neg h] using (hb 6 (by decide)).1
    have hVv : touch V (P v) := by
      by_cases h : touch V (P 4)
      · simpa only [v, if_pos h] using h
      · simpa only [v, if_neg h] using (hb 2 (by decide)).2
    have other (r : Fin 7) (hr : r = 1 ∨ r = 6) (hru : r ≠ u) :
        touch V (P r) := by
      rcases hr with hr | hr
      · subst r
        apply (hs 1).resolve_left
        intro h
        exact hru (by simp [u, h])
      · subst r
        exact (hb 6 (by decide)).2
    have onrow (s : Fin 7) (hs' : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) (hsv : s ≠ v) :
        touch U (P s) := by
      rcases hs' with h | h | h | h
      · subst s
        exact (hb 2 (by decide)).1
      · subst s
        exact (hb 3 (by decide)).1
      · subst s
        apply (hs 4).resolve_right
        intro h
        exact hsv (by simp [v, h])
      · subst s
        exact hU5
    obtain ⟨X, hX, hXX, hXc, hXmiss⟩ := hcomp u v hu hv
    let R (i : Fin 7) := if i = u then U else if i = v then V else ∅
    let Y (i : Fin 7) := P i ∪ R i
    have hRB (i : Fin 7) : R i ⊆ B := by
      by_cases hi : i = u
      · simpa only [R, if_pos hi] using hUB
      · by_cases hj : i = v
        · simpa only [R, if_neg hi, if_pos hj] using hVB
        · simp [R, hi, hj]
    have hPR (i j : Fin 7) : Disjoint (P i) (R j) := by
      by_cases hj : j = u
      · simpa only [R, if_pos hj] using (hPd i).1
      · by_cases hj' : j = v
        · simpa only [R, if_neg hj, if_pos hj'] using (hPd i).2
        · simp [R, hj, hj']
    have hRR (i j : Fin 7) (hij : i ≠ j) : Disjoint (R i) (R j) := by
      by_cases hi : i = u
      · have hj : j ≠ u := fun h => hij (hi.trans h.symm)
        by_cases hj' : j = v
        · simpa only [R, if_pos hi, if_neg hj, if_pos hj'] using hUVdis
        · simp [R, hi, hj, hj']
      · by_cases hi' : i = v
        · have hj' : j ≠ v := fun h => hij (hi'.trans h.symm)
          by_cases hj : j = u
          · simpa only [R, if_neg hi, if_pos hi', if_pos hj] using hUVdis.symm
          · simp [R, hi, hi', hj, hj']
        · simp [R, hi, hi']
    have hPin (i : Fin 7) : P i ⊆ Y i := by
      intro x hx
      exact Finset.mem_union.mpr (Or.inl hx)
    have hUin : U ⊆ Y u := by
      intro x hx
      apply Finset.mem_union.mpr
      exact Or.inr (by simpa [R] using hx)
    have hVin : V ⊆ Y v := by
      intro x hx
      apply Finset.mem_union.mpr
      exact Or.inr (by simpa [R, Ne.symm huv] using hx)
    have hYloc (i : Fin 7) : Y i ⊆ insert (t i) B := by
      intro x hx
      rcases Finset.mem_union.mp hx with hx | hx
      · exact (hP i).2 hx
      · exact Finset.mem_insert.mpr (Or.inr (hRB i hx))
    have hYY (i j : Fin 7) (hij : i ≠ j) : Disjoint (Y i) (Y j) := by
      apply Finset.disjoint_left.mpr
      intro x hx hy
      rcases Finset.mem_union.mp hx with hx | hx <;>
        rcases Finset.mem_union.mp hy with hy | hy
      · exact Finset.disjoint_left.mp (hPP i j hij) hx hy
      · exact Finset.disjoint_left.mp (hPR i j) hx hy
      · exact Finset.disjoint_left.mp (hPR j i) hy hx
      · exact Finset.disjoint_left.mp (hRR i j hij) hx hy
    have hYc (i : Fin 7) : connected (Y i) := by
      by_cases hi : i = u
      · subst i
        simpa [Y, R] using join (P u) U (hPc u) hUc hUu
      · by_cases hj : i = v
        · subst i
          simpa [Y, R, hi] using join (P v) V (hPc v) hVc hVv
        · simpa [Y, R, hi, hj] using hPc i
    have row (r s : Fin 7) (hr : r = 1 ∨ r = 6)
        (hs' : s = 2 ∨ s = 3 ∨ s = 4 ∨ s = 5) (hrs : r ≠ s)
        (hn : ¬ G.graph.Adj (t r) (t s)) :
        touch (X r) (X s) ∨ touch (Y r) (Y s) := by
      have hrv : r ≠ v := by
        rcases hr with h | h <;> rcases hv with h' | h' <;> rw [h, h'] <;> decide
      have hsu : s ≠ u := by
        rcases hs' with h | h | h | h <;> rcases hu with h' | h' <;>
          rw [h, h'] <;> decide
      by_cases hru : r = u
      · subst r
        by_cases hsv : s = v
        · subst s
          exact Or.inr (touch_mono hUin hVin hUV)
        · exact Or.inr (touch_mono hUin (hPin s) (onrow s hs' hsv))
      · by_cases hsv : s = v
        · subst s
          exact Or.inr (touch_symm (touch_mono hVin (hPin r) (other r hr hru)))
        · exact Or.inl (hXmiss r s hrs (by simp [hru, hrv]) (by simp [hsu, hsv]) hn)
    have flip {i j : Fin 7} (h : touch (X j) (X i) ∨ touch (Y j) (Y i)) :
        touch (X i) (X j) ∨ touch (Y i) (Y j) :=
      h.elim (fun e => Or.inl (touch_symm e)) (fun e => Or.inr (touch_symm e))
    have increasing (i j : Fin 7) (hij : i < j) :
        touch (X i) (X j) ∨ touch (Y i) (Y j) := by
      by_cases he : G.graph.Adj (t i) (t j)
      · exact Or.inl ⟨t i, (hX i).1, t j, (hX j).1, he⟩
      · have hm := (hmissing i j).mpr ⟨hij, he⟩
        simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hm
        rcases hm with h | h | h | h | h | h | h | h | h <;>
          rcases h with ⟨hi, hj⟩ <;> subst i <;> subst j
        · refine Or.inl (hXmiss 0 5 (by decide) ?_ ?_ he) <;>
            rcases hu with h | h <;> rcases hv with h' | h' <;>
            rw [h, h'] <;> decide
        all_goals
          first
          | exact row _ _ (by decide) (by decide) (by decide) he
          | exact flip (row _ _ (by decide) (by decide) (by decide) (fun e => he e.symm))
    refine PaperFour.TwoCompletions.two_completions G t X Y ht A B hAB htAB
      (fun i => ⟨(hX i).2, hYloc i⟩)
      (fun i => ⟨(hX i).1, hPin i (hP i).1⟩)
      (fun i j hij => ⟨hXX i j hij, hYY i j hij⟩)
      (fun i => ⟨hXc i, hYc i⟩) ?_
    intro i j hij
    rcases lt_or_gt_of_ne hij with h | h
    · exact increasing i j h
    · exact flip (increasing j i h)
  have hHc : connected H := hconn H (by simp)
  have hLc : connected L := hconn L (by simp)
  rcases hseen 5 with h | h
  · exact core H L hHB hLB hHLdis hPdis hHc hLc hHL hboth hseen h
  · exact core L H hLB hHB hHLdis.symm
      (fun i => ⟨(hPdis i).2, (hPdis i).1⟩) hLc hHc (touch_symm hHL)
      (fun i hi => ⟨(hboth i hi).2, (hboth i hi).1⟩)
      (fun i => (hseen i).elim Or.inr Or.inl) h

end PaperFour.CSevenAbsorptionFromTwoRowCompletions

#print axioms PaperFour.CSevenAbsorptionFromTwoRowCompletions.cseven_absorption_from_two_row_completions
