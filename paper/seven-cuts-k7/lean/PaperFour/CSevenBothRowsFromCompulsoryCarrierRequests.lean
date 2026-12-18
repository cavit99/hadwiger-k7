import PaperFour.CSevenSwappedRowProtectedSeed
import PaperFour.DegreeOneProtectedSeedFromCompulsoryDoubleLink
import PaperFour.DegreeOneForestRelabelsToOwnedSevenRootCompletions

namespace PaperFour.CSevenBothRowsFromCompulsoryCarrierRequests
open C21 C21.Graph Finset
open scoped Classical
theorem cseven_protected_seed_for_selected_row
    (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G) (hsep : G.Separated A B)
    (hT : ∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B)
    (ht : Function.Injective t)
    (hcover : ∀ z : Fin G.n, z ∈ T ↔ ∃ k : Fin 7, t k = z)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) :
    let E : List (Fin 7 × Fin 7) :=
      [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
    (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) →
    let pair := fun (S : Finset (Fin G.n)) (a b c d : Fin 7) =>
      ∃ U V : Finset (Fin G.n),
        U ⊆ S ∪ T ∧ V ⊆ S ∪ T ∧ Disjoint U V ∧
        U ∩ T = {t a,t b} ∧ V ∩ T = {t c,t d} ∧
        ∀ Z ∈ [U,V], ∀ u ∈ Z, ∀ v ∈ Z,
          Within G.graph (fun z => z ∈ Z) u v
    let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) =>
      (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)
    (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ g, owns {q,e} g) →
    ∀ x ∈ ({1,6} : Finset (Fin 7)), ∀ j ∈ ({2,3,4} : Finset (Fin 7)),
      let y : Fin 7 := if x = 1 then 6 else 1
      pair A x j y 5 → pair B x j 0 5 →
      let q := if x < j then (x,j) else (j,x)
      ∃ g, owns {q} g ∧
        Within G.graph (fun z => z ∈ A ∪ T ∧
          (g z = g (t y) ∨ g z = g (t 5))) (t y) (t 5) := by
  classical
  intro E hE pair owns hno x hx j hj y hA hB q
  have hx' : x = 1 ∨ x = 6 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  rcases hx' with hx1 | hx6
  · subst x
    have hy : y = (6 : Fin 7) := by
      simp only [y, if_pos rfl]
    rw [hy] at hA ⊢
    exact
      PaperFour.DegreeOneProtectedSeedFromCompulsoryDoubleLink.degree_one_protected_seed_from_compulsory_double_link
        G A B T t E 1 6 j hcrit hsep hT ht hcover hind
        (Or.inl ⟨rfl, rfl, rfl⟩) hj hE hA hB
        (fun e he p hp hn => hno q
          (by
            have hj' : j = 2 ∨ j = 3 ∨ j = 4 := by
              simpa only [Finset.mem_insert, Finset.mem_singleton] using hj
            rcases hj' with h | h | h <;> subst j <;> decide)
          e he p hp hn)
  · subst x
    have h61 : (6 : Fin 7) ≠ 1 := by decide
    have hy : y = (1 : Fin 7) := by
      simp only [y, if_neg h61]
    have h6j : ¬ (6 : Fin 7) < j := by
      intro h
      change 6 < j.val at h
      have hjlt := j.isLt
      omega
    rw [hy] at hA ⊢
    simpa only [q, if_neg h6j] using
      (PaperFour.CSevenSwappedRowProtectedSeed.cseven_swapped_row_protected_seed
        G A B T t j hcrit hsep hT ht hcover hind hE hj hA hB hno)
theorem cseven_select_protected_carrier
    (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (hcrit : SevenColour.CriticalAt 6 G) (hsep : G.Separated A B)
    (hT : ∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B)
    (ht : Function.Injective t)
    (hcover : ∀ z : Fin G.n, z ∈ T ↔ ∃ k : Fin 7, t k = z)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) :
    let E : List (Fin 7 × Fin 7) :=
      [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
    (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) →
    let pair := fun (S : Finset (Fin G.n)) (a b c d : Fin 7) =>
      ∃ U V : Finset (Fin G.n),
        U ⊆ S ∪ T ∧ V ⊆ S ∪ T ∧ Disjoint U V ∧
        U ∩ T = {t a,t b} ∧ V ∩ T = {t c,t d} ∧
        ∀ Z ∈ [U,V], ∀ u ∈ Z, ∀ v ∈ Z,
          Within G.graph (fun z => z ∈ Z) u v
    let I : Finset (Fin 7) := {2,3,4}
    (∀ x ∈ ({1,6} : Finset (Fin 7)), ∃ j ∈ I,
      pair A x j (if x = 1 then 6 else 1) 5 ∧ pair B x j 0 5) →
    let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) =>
      (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
      ∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)
    let linked := fun (m : Finset (Fin 7 × Fin 7)) =>
      ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ e ∈ m, L e ⊆ A ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧
          ∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v) ∧
        (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p))
    (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
      (¬ ∃ g : Fin G.n → Fin 6, owns {q,e} g) ∧ ¬ linked {q,e,p}) →
    ∀ x ∈ ({1,6} : Finset (Fin 7)), ∃ j ∈ I,
      let y : Fin 7 := if x = 1 then 6 else 1
      let q := if x < j then (x,j) else (j,x)
      q ∈ E ∧ pair A x j y 5 ∧ pair B x j 0 5 ∧
      (∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
        (¬ ∃ g : Fin G.n → Fin 6, owns {q,e} g) ∧ ¬ linked {q,e,p}) ∧
      ∃ g, owns {q} g ∧
        Within G.graph (fun z => z ∈ A ∪ T ∧
          (g z = g (t y) ∨ g z = g (t 5))) (t y) (t 5) := by
  classical
  intro E hE pair I hrequests owns linked hforbid x hx
  obtain ⟨j, hj, hA, hB⟩ := hrequests x hx
  have hx' : x = 1 ∨ x = 6 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hj' : j = 2 ∨ j = 3 ∨ j = 4 := by
    simpa only [I, Finset.mem_insert, Finset.mem_singleton] using hj
  have hq : (if x < j then (x,j) else (j,x)) ∈ E := by
    rcases hx' with hx1 | hx6
    · subst x
      rcases hj' with h | h | h <;> subst j <;> decide
    · subst x
      rcases hj' with h | h | h <;> subst j <;> decide
  have hno : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ g, owns {q,e} g := by
    intro q hq' e he p hp hn
    exact (hforbid q hq' e he p hp hn).1
  exact ⟨j, hj, hq, hA, hB, hforbid _ hq,
    cseven_protected_seed_for_selected_row G A B T t hcrit hsep hT ht hcover hind
      hE hno x hx j hj hA hB⟩

theorem cseven_both_rows_from_compulsory_carrier_requests : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ k : Fin 7, t k = z) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let pair := fun (S : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ U V : Finset (Fin G.n), U ⊆ S ∪ T ∧ V ⊆ S ∪ T ∧ Disjoint U V ∧ U ∩ T = {t a,t b} ∧ V ∩ T = {t c,t d} ∧ (∀ Z ∈ [U,V], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v); let I : Finset (Fin 7) := {2,3,4}; (∀ x ∈ ({1,6} : Finset (Fin 7)), ∃ j ∈ I, pair A x j (if x = 1 then 6 else 1) 5 ∧ pair B x j 0 5) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)); let linked := fun (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ A ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ g : Fin G.n → Fin 6, owns {q,e} g) ∧ ¬ linked {q,e,p}) → ∀ x ∈ ({1,6} : Finset (Fin 7)), ∀ k ∈ I, ∃ X : Fin 7 → Finset (Fin G.n), (∀ i : Fin 7, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧ (∀ i j : Fin 7, i ≠ j → Disjoint (X i) (X j)) ∧ (∀ i : Fin 7, ∀ u ∈ X i, ∀ v ∈ X i, Within G.graph (fun z => z ∈ X i) u v) ∧ (∀ i j : Fin 7, i ≠ j → i ∉ ({x,k} : Finset (Fin 7)) → j ∉ ({x,k} : Finset (Fin 7)) → ¬ G.graph.Adj (t i) (t j) → ∃ u ∈ X i, ∃ v ∈ X j, G.graph.Adj u v) := by
  classical
  intro G A B T t hcrit hsep hT ht hcover hind E hE pair I hrequests owns linked hforbid x hx k hk
  obtain ⟨j, hj, _, _, _, _, g, hg, hpath⟩ :=
    cseven_select_protected_carrier G A B T t hcrit hsep hT ht hcover hind
      hE hrequests hforbid x hx
  have hAT : Disjoint A T :=
    Finset.disjoint_left.mpr (fun z hzA hzT => ((hT z).mp hzT).1 hzA)
  have hx' : x = 1 ∨ x = 6 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hx
  have hfamily :
      (((x = 1 ∧ (if x = 1 then (6 : Fin 7) else 1) = 6) ∨
        (x = 6 ∧ (if x = 1 then (6 : Fin 7) else 1) = 1)) ∧
        E = [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]) ∨
      (x = 6 ∧ (if x = 1 then (6 : Fin 7) else 1) = 1 ∧
        E = [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)]) := by
    rcases hx' with rfl | rfl
    · exact Or.inl ⟨Or.inl ⟨rfl, rfl⟩, rfl⟩
    · exact Or.inl ⟨Or.inr ⟨rfl, rfl⟩, rfl⟩
  exact
    PaperFour.DegreeOneForestRelabelsToOwnedSevenRootCompletions.degree_one_forest_relabels_to_owned_seven_root_completions
      G T A t E x (if x = 1 then 6 else 1) j g ht hcover hAT hfamily hE hj hg hpath
      (fun q hq e he p hp hn => (hforbid q hq e he p hp hn).1)
      (fun q hq e he p hp hn => (hforbid q hq e he p hp hn).2)
      k hk

end PaperFour.CSevenBothRowsFromCompulsoryCarrierRequests

#print axioms PaperFour.CSevenBothRowsFromCompulsoryCarrierRequests.cseven_both_rows_from_compulsory_carrier_requests
