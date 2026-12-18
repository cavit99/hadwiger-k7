import PaperFour.TransportedPairAndSingletonQuotientColour
import PaperFour.CutColourMatching

namespace PaperFour.CompletionForcingTestThroughTransportedTwoSets
open C21 C21.Graph Finset
open scoped Classical
theorem completion_forcing_test_through_transported_two_sets : ∀ (G : Graph) (A B T H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)) (E : List (Fin 7 × Fin 7)) (q : Fin 7 × Fin 7) (w : Fin 7) (D J : Finset (Fin 7)), SevenColour.CriticalAt 6 G → Disjoint B (A ∪ T) → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → q ∈ E → [q.1,q.2,w].Nodup → (∀ i : Fin 7, t i ∈ M i ∧ M i ⊆ insert (t i) B ∧ Disjoint (M i) H ∧ Disjoint (M i) L ∧ (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z : Fin G.n => z ∈ M i) x y)) → (∀ i j : Fin 7, i ≠ j → Disjoint (M i) (M j)) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ U ∈ ([H,L] : List (Finset (Fin G.n))), ∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z : Fin G.n => z ∈ U) u v) → let sees := fun (U : Finset (Fin G.n)) (i : Fin 7) => ∃ u ∈ U, ∃ v ∈ M i, G.graph.Adj u v; sees H q.1 → sees H q.2 → sees L w → (∀ i ∈ D ∪ J, sees L i) → let survives := fun (e : Fin 7 × Fin 7) => e ∈ E ∧ [q.1,q.2,e.1,e.2].Nodup ∧ ¬ ((e.1 = w ∧ e.2 ∈ D ∪ J) ∨ (e.2 = w ∧ e.1 ∈ D ∪ J)); (∀ e : Fin 7 × Fin 7, survives e → ∃ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) → (∀ e p : Fin 7 × Fin 7, survives e → survives p → ¬ [e.1,e.2,p.1,p.2].Nodup) → let owns := fun (m : Finset (Fin 7 × Fin 7)) => ∃ f : Fin G.n → Fin 6, (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ owns {q,e}) → owns {q} := by
  classical
  intro G A B T H L t M E q w D J hcrit hB ht hT hInd hE hq hqw
    hM hMdisj hHB hLB hHL hconn
  dsimp only
  intro hHa hHb hLw hLtouch hext hno hforbid
  have hEspec (e : Fin 7 × Fin 7) :
      e ∈ E ↔ e.1 < e.2 ∧ ¬ G.graph.Adj (t e.1) (t e.2) := by
    rcases e with ⟨i, j⟩
    exact hE i j
  obtain ⟨f, hf, hqeq, hw⟩ :=
    PaperFour.TransportedPairAndSingletonQuotientColour.transported_pair_and_singleton_quotient_colour
      G A B T H L t M q.1 q.2 w hcrit ht hT hB hqw ((hEspec q).mp hq).2
      (fun i => ⟨(hM i).1, (hM i).2.1⟩) hMdisj
      (fun i => (hM i).2.2.2.2) hHB hLB hHL
      (fun i => ⟨(hM i).2.2.1, (hM i).2.2.2.1⟩) hconn hHa hHb hLw
  have hfT : ∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → f x ≠ f y := by
    intro x hx y hy hxy
    exact hf x (Finset.mem_union.mpr (Or.inr hx))
      y (Finset.mem_union.mpr (Or.inr hy)) hxy
  have hEF (i j : Fin 7) :
      (i, j) ∈ E.toFinset ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) := by
    simpa only [List.mem_toFinset] using hE i j
  obtain ⟨_, _, hdisj, hmatch⟩ :=
    PaperFour.CutColourMatching.cut_colour_matching
      G T t E.toFinset f ht hT hEF hInd hfT
  let m := E.toFinset.filter (fun e => f (t e.1) = f (t e.2))
  have hqm : q ∈ m := by
    change q ∈ E.toFinset.filter (fun e => f (t e.1) = f (t e.2))
    exact Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hq, hqeq⟩
  have hmE (e : Fin 7 × Fin 7) (he : e ∈ m) : e ∈ E := by
    change e ∈ E.toFinset.filter (fun p => f (t p.1) = f (t p.2)) at he
    exact List.mem_toFinset.mp (Finset.mem_filter.mp he).1
  have hmOrd (e : Fin 7 × Fin 7) (he : e ∈ m) : e.1 < e.2 :=
    ((hEspec e).mp (hmE e he)).1
  have hpattern (i j : Fin 7) (hij : i < j) :
      f (t i) = f (t j) ↔ (i, j) ∈ m := by
    have h := hmatch i j (ne_of_lt hij)
    change f (t i) = f (t j) ↔ (i, j) ∈ m ∨ (j, i) ∈ m at h
    constructor
    · intro heq
      rcases h.mp heq with hmem | hrev
      · exact hmem
      · exact (not_lt_of_ge (le_of_lt hij) (hmOrd (j, i) hrev)).elim
    · intro hmem
      exact h.mpr (Or.inl hmem)
  have hfour (e p : Fin 7 × Fin 7) (he : e ∈ m) (hp : p ∈ m) (hne : e ≠ p) :
      [e.1, e.2, p.1, p.2].Nodup := by
    have hd : Disjoint ({e.1, e.2} : Finset (Fin 7)) {p.1, p.2} :=
      hdisj e he p hp hne
    have hsep (x : Fin 7) (hx : x ∈ ({e.1, e.2} : Finset (Fin 7))) :
        x ∉ ({p.1, p.2} : Finset (Fin 7)) :=
      fun hy => Finset.disjoint_left.mp hd hx hy
    have h₁ : e.1 ≠ p.1 ∧ e.1 ≠ p.2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
        hsep e.1 (by simp)
    have h₂ : e.2 ≠ p.1 ∧ e.2 ≠ p.2 := by
      simpa only [Finset.mem_insert, Finset.mem_singleton, not_or] using
        hsep e.2 (by simp)
    simp [List.nodup_cons, ne_of_lt (hmOrd e he), ne_of_lt (hmOrd p hp),
      h₁.1, h₁.2, h₂.1, h₂.2]
  have hsurv (e : Fin 7 × Fin 7) (he : e ∈ m) (hne : e ≠ q) :
      e ∈ E ∧ [q.1, q.2, e.1, e.2].Nodup ∧
        ¬ ((e.1 = w ∧ e.2 ∈ D ∪ J) ∨ (e.2 = w ∧ e.1 ∈ D ∪ J)) := by
    refine ⟨hmE e he, hfour q e hqm he (Ne.symm hne), ?_⟩
    have ho := hmOrd e he
    have hc := (hpattern e.1 e.2 ho).mpr he
    rintro (⟨hew, hi⟩ | ⟨hew, hi⟩)
    · have hn : e.2 ≠ w := fun h => ne_of_lt ho (hew.trans h.symm)
      apply hw e.2 hn (hLtouch e.2 hi)
      simpa only [hew] using hc
    · have hn : e.1 ≠ w := fun h => ne_of_lt ho (h.trans hew.symm)
      apply hw e.1 hn (hLtouch e.1 hi)
      simpa only [hew] using hc.symm
  by_cases hex : ∃ e ∈ m, e ≠ q
  · obtain ⟨e, he, hne⟩ := hex
    have hse := hsurv e he hne
    obtain ⟨p, hp, h6⟩ := hext e hse
    have hmEq : m = {q, e} := by
      ext r
      constructor
      · intro hr
        by_cases hrq : r = q
        · simp [hrq]
        by_cases hre : r = e
        · simp [hre]
        exact (hno r e (hsurv r hr hrq) hse (hfour r e hr he hre)).elim
      · intro hr
        rcases Finset.mem_insert.mp hr with hrq | hre
        · simpa only [hrq] using hqm
        · have h : r = e := Finset.mem_singleton.mp hre
          simpa only [h] using he
    exfalso
    apply hforbid e (hmE e he) p hp h6
    refine ⟨f, hf, ?_⟩
    intro i j hij
    simpa only [hmEq] using hpattern i j hij
  · refine ⟨f, hf, ?_⟩
    intro i j hij
    rw [hpattern i j hij, Finset.mem_singleton]
    constructor
    · intro hm
      by_contra hn
      exact hex ⟨(i, j), hm, hn⟩
    · intro h
      rw [h]
      exact hqm

end PaperFour.CompletionForcingTestThroughTransportedTwoSets

#print axioms PaperFour.CompletionForcingTestThroughTransportedTwoSets.completion_forcing_test_through_transported_two_sets
