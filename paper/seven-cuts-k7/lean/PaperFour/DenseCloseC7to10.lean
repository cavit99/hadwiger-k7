import PaperFour.DenseLiterature
import PaperFour.DenseCNineFullSideStarClose
import PaperFour.CEightOrientedDataFromSideDiskRule
import PaperFour.CEightExcludedFromOrientedExchange
import PaperFour.DegreeOneExchangeOrientedSideRequests
import PaperFour.CSevenExcludedFromOrientedFailuresAndFinalTripod
import PaperFour.CriticalSixSelectedTripodFromLiterature
import PaperFour.CTenExchangeOrientationFromSideDiskRestriction
import PaperFour.CTenNormalizedSingleAfterWholeSideAbsorption
import PaperFour.CTenExcludedFromNormalizedSingleAndFinalTripod

namespace PaperFour.DenseCloseC7to10
open C21 C21.Graph Finset
open scoped Classical

private theorem dense_side_conn_hit {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B) :
    ∀ U ∈ [A, B],
      (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v) ∧
      (∀ z ∈ T, ∃ u ∈ U, G.graph.Adj z u) := by
  intro U hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl
  · refine ⟨h.connA, fun z hz => ?_⟩
    obtain ⟨u, hu, hadj⟩ := h.hitA z hz
    exact ⟨u, hu, hadj.symm⟩
  · refine ⟨h.connB, fun z hz => ?_⟩
    obtain ⟨u, hu, hadj⟩ := h.hitB z hz
    exact ⟨u, hu, hadj.symm⟩

private theorem dense_omitted_pair_linked {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.RouteLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x) :
    let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) =>
      ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {s e.1, s e.2} ∧
          (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧
        (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p))
    ∀ U ∈ [A, B], ∀ a b c d i j k : Fin 7, [a, b, c, d, i, j, k].Nodup →
      ¬ linked U {(a, b), (c, d)} → ¬ G.graph.Adj (s i) (s j) →
      ∀ u ∈ ([a, b, c, d] : List (Fin 7)), G.graph.Adj (s k) (s u) := by
  dsimp only
  intro U hU a b c d i j k hnd hnot hnij
  have hrule := PaperFour.DenseLiterature.dense_omitted_pair_rule h lit s hs hrange
  refine (hrule U hU a b c d i j k hnd ?_ hnij).1
  rintro ⟨P, Q, hdis, haP, hbP, hcQ, hdQ, hPsub, hQsub, hPconn, hQconn⟩
  have hUT : Disjoint U T := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact h.disjointA
    · exact h.disjointB
  have hP := (PaperFour.DenseLiterature.carrier_iff_insert hUT
    ((hrange _).mpr ⟨a, rfl⟩) ((hrange _).mpr ⟨b, rfl⟩)).mpr ⟨haP, hbP, hPsub⟩
  have hQ := (PaperFour.DenseLiterature.carrier_iff_insert hUT
    ((hrange _).mpr ⟨c, rfl⟩) ((hrange _).mpr ⟨d, rfl⟩)).mpr ⟨hcQ, hdQ, hQsub⟩
  have habcd : (a, b) ≠ (c, d) := by
    intro heq
    have hac : a = c := congrArg Prod.fst heq
    subst c
    simp [List.nodup_cons] at hnd
  apply hnot
  refine ⟨fun e => if e = (a, b) then P else Q, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simpa using ⟨hP.1, hP.2, hPconn⟩
    · simpa [habcd.symm] using ⟨hQ.1, hQ.2, hQconn⟩
  · intro e he p hp hep
    simp only [Finset.mem_insert, Finset.mem_singleton] at he hp
    rcases he with rfl | rfl <;> rcases hp with rfl | rfl
    · exact (hep rfl).elim
    · simpa [habcd.symm] using hdis
    · simpa [habcd.symm] using hdis.symm
    · exact (hep rfl).elim

theorem close_c9 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let _ := lit
  exact PaperFour.DenseCNineFullSideStarClose.dense_cnine_full_side_star_close
    G T A B s h.crit h.card h.cut hs hrange h.sep.1
    (fun i => (h.part (s i)).mp ((hrange _).mpr ⟨i, rfl⟩))
    h.connA h.connB
    (fun i => by
      obtain ⟨x, hxA, hadj⟩ := h.hitA (s i) ((hrange _).mpr ⟨i, rfl⟩)
      exact ⟨x, hxA, hadj.symm⟩)
    (fun i => by
      obtain ⟨y, hyB, hadj⟩ := h.hitB (s i) ((hrange _).mpr ⟨i, rfl⟩)
      exact ⟨y, hyB, hadj.symm⟩)
    hM

theorem close_c8 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)]
  have hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j) :=
    PaperFour.DenseLiterature.edge_list_ordered_iff E (by decide) hM
  have hdisk :
      ∀ U ∈ [A, B], ∀ a b c d i j k : Fin 7, [a, b, c, d, i, j, k].Nodup →
        ¬ (∃ P Q : Finset (Fin G.n), Disjoint P Q ∧
            P ⊆ insert (s a) (insert (s b) U) ∧ Q ⊆ insert (s c) (insert (s d) U) ∧
            s a ∈ P ∧ s b ∈ P ∧ s c ∈ Q ∧ s d ∈ Q ∧
            (∀ u ∈ P, ∀ v ∈ P, Within G.graph (fun z => z ∈ P) u v) ∧
            (∀ u ∈ Q, ∀ v ∈ Q, Within G.graph (fun z => z ∈ Q) u v)) →
        (E.contains (i, j) || E.contains (j, i)) = true →
        [a, b, c, d].any (fun y => E.contains (k, y) || E.contains (y, k)) = false := by
    intro U hU a b c d i j k hnd hnot hij
    have hne_ij : i ≠ j := by
      intro heq; subst j; simp [List.nodup_cons] at hnd
    have hnij : ¬ G.graph.Adj (s i) (s j) := (hM i j hne_ij).mp hij
    have hrule := PaperFour.DenseLiterature.dense_omitted_pair_rule h lit.route s hs hrange
    have hadj := (hrule U hU a b c d i j k hnd (by
      rintro ⟨P, Q, hdis, ha, hb, hc, hd, hP, hQ, hPc, hQc⟩
      exact hnot ⟨P, Q, hdis, hP, hQ, ha, hb, hc, hd, hPc, hQc⟩) hnij).1
    rw [List.any_eq_false]
    intro u hu
    have hne_ku : k ≠ u := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hu
      rcases hu with rfl | rfl | rfl | rfl <;> (intro heq; subst heq; simp [List.nodup_cons] at hnd)
    intro htrue
    exact ((hM k u hne_ku).mp htrue) (hadj u hu)
  obtain ⟨X, Y, hXY, hB_raw, hX_forbid⟩ :=
    PaperFour.CEightOrientedDataFromSideDiskRule.ceight_oriented_data_from_side_disk_rule
      G A B T s h.crit h.sep h.part hs hrange (dense_side_conn_hit h) hE hdisk
  have close_oriented (X Y : Finset (Fin G.n))
      (hXYcut : PaperFour.DenseLiterature.DenseCut G T X Y)
      (hB_raw : ∀ i ∈ ({2, 3, 4} : Finset (Fin 7)),
        ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
          (∀ e ∈ ({(i, 6), (0, 5)} : Finset (Fin 7 × Fin 7)),
            L e ⊆ Y ∪ T ∧ L e ∩ T = {s e.1, s e.2} ∧
            (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧
          (∀ e ∈ ({(i, 6), (0, 5)} : Finset (Fin 7 × Fin 7)),
            ∀ p ∈ ({(i, 6), (0, 5)} : Finset (Fin 7 × Fin 7)), e ≠ p → Disjoint (L e) (L p)))
      (hX_forbid : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup →
        (¬ ∃ g : Fin G.n → Fin 6,
          (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
          (∀ i j : Fin 7, i < j → (g (s i) = g (s j) ↔ (i, j) ∈ ({q, e} : Finset (Fin 7 × Fin 7))))) ∧
        ¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
          (∀ k ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
            L k ⊆ X ∪ T ∧ L k ∩ T = {s k.1, s k.2} ∧
            (∀ u ∈ L k, ∀ v ∈ L k, Within G.graph (fun z => z ∈ L k) u v)) ∧
          (∀ k ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
            ∀ l ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)), k ≠ l → Disjoint (L k) (L l))) :
      False := by
    have hA : ∃ i ∈ ({2, 3, 4} : Finset (Fin 7)),
        ∃ P Q : Finset (Fin G.n), P ⊆ X ∪ T ∧ Q ⊆ X ∪ T ∧ Disjoint P Q ∧
          P ∩ T = {s 6, s i} ∧ Q ∩ T = {s 1, s 5} ∧
          (∀ Z ∈ [P, Q], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) := by
      by_contra hnoA
      let W : Finset (Fin G.n) := ({0, 2, 3, 4} : Finset (Fin 7)).image s
      let F : Finset (Fin G.n) := ({2, 3, 4} : Finset (Fin 7)).image s
      let r : Fin 3 → Fin G.n := ![s 1, s 5, s 6]
      have hWcard : W.card = 4 := by
        rw [Finset.card_image_of_injective _ hs]; decide
      have hFcard : F.card = 3 := by
        rw [Finset.card_image_of_injective _ hs]; decide
      have hr : Function.Injective r := by
        intro a b hab
        fin_cases a <;> fin_cases b <;> simp [r, hs.eq_iff] at hab ⊢
      have hWr : Disjoint W ((univ : Finset (Fin 3)).image r) := by
        rw [Finset.disjoint_left]
        intro x hxW hxr
        rcases Finset.mem_image.mp hxW with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hxr with ⟨j, _, hj⟩
        fin_cases j <;> simp [r, hs.eq_iff] at hj <;> subst hj <;> exact absurd hi (by decide)
      have hTr : T = W ∪ (univ : Finset (Fin 3)).image r := by
        ext x
        rw [hrange x, Finset.mem_union]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i
          · exact Or.inl (Finset.mem_image.mpr ⟨0, by decide, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨2, by decide, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨3, by decide, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨4, by decide, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)
        · rintro (hxW | hxr)
          · rcases Finset.mem_image.mp hxW with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
          · rcases Finset.mem_image.mp hxr with ⟨j, _, rfl⟩
            fin_cases j <;> exact ⟨_, rfl⟩
      have hFW : F ⊆ W := Finset.image_subset_image (by decide)
      have hclique : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v := by
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun heq => huv (congrArg s heq)
        by_contra hna
        have hmem := (hM i j hij).mpr hna
        revert hmem hij
        fin_cases i <;> fin_cases j <;> simp at hi hj <;> decide
      have hcap := PaperFour.DenseLiterature.dense_single_side_clique_disk_cap
        hXYcut lit r hWcard hr hWr hTr hFW hclique (by
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
          rintro ⟨P, Q, hPsub, hQsub, hdis, hPint, hQint, hconn⟩
          refine hnoA ⟨i, hi, Q, P, hQsub, hPsub, hdis.symm, hQint, hPint, ?_⟩
          intro Z hZ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
          rcases hZ with rfl | rfl
          · exact hconn _ (by simp)
          · exact hconn _ (by simp))
      omega
    have hB : ∀ i ∈ ({2, 3, 4} : Finset (Fin 7)),
        ∃ P Q : Finset (Fin G.n), P ⊆ Y ∪ T ∧ Q ⊆ Y ∪ T ∧ Disjoint P Q ∧
          P ∩ T = {s 6, s i} ∧ Q ∩ T = {s 0, s 5} ∧
          (∀ Z ∈ [P, Q], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v) := by
      intro i hi
      obtain ⟨L, hL, hLD⟩ := hB_raw i hi
      have hne : (i, (6 : Fin 7)) ≠ (0, 5) := fun heq => (by decide : (6 : Fin 7) ≠ 5) (congrArg Prod.snd heq)
      obtain ⟨hPsub, hPint, hPconn⟩ := hL (i, 6) (by simp)
      obtain ⟨hQsub, hQint, hQconn⟩ := hL (0, 5) (by simp)
      refine ⟨L (i, 6), L (0, 5), hPsub, hQsub, hLD (i, 6) (by simp) (0, 5) (by simp) hne,
        ?_, hQint, ?_⟩
      · rw [hPint]; ext z; simp [or_comm]
      · intro Z hZ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
        rcases hZ with rfl | rfl
        · exact hPconn
        · exact hQconn
    exact PaperFour.CEightExcludedFromOrientedExchange.ceight_excluded_from_oriented_exchange
      G X Y T s hXYcut.crit hXYcut.card hXYcut.cut hXYcut.sep hXYcut.part hs hrange
      hXYcut.connB
      (fun i => by
        obtain ⟨b, hbY, hadj⟩ := hXYcut.hitB (s i) ((hrange _).mpr ⟨i, rfl⟩)
        exact ⟨b, hbY, hadj.symm⟩)
      hXYcut.ind hE hA hB
      (fun q hq e he p hp hn => (hX_forbid q hq e he p hp hn).1)
      (fun q hq e he p hp hn => (hX_forbid q hq e he p hp hn).2)
  rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_oriented _ _ h hB_raw hX_forbid
  · exact close_oriented _ _ h.swap hB_raw hX_forbid

theorem close_c7 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
  have hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j) :=
    PaperFour.DenseLiterature.edge_list_ordered_iff E (by decide) hM
  obtain ⟨X, Y, hXY, hB_raw, hX_forbid⟩ :=
    PaperFour.DegreeOneExchangeOrientedSideRequests.degree_one_exchange_oriented_side_requests
      G A B T s true h.crit h.sep h.card h.part hs hrange (dense_side_conn_hit h) h.ind hE
      (dense_omitted_pair_linked h lit.route s hs hrange)
  simp only [ite_true] at hB_raw hX_forbid
  have close_oriented (X Y : Finset (Fin G.n))
      (hXYcut : PaperFour.DenseLiterature.DenseCut G T X Y)
      (hB_raw : ∀ x ∈ ({1, 6} : Finset (Fin 7)), ∀ j ∈ ({2, 3, 4} : Finset (Fin 7)),
        ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
          (∀ e ∈ ({if x < j then (x, j) else (j, x), (0, 5)} : Finset (Fin 7 × Fin 7)),
            L e ⊆ Y ∪ T ∧ L e ∩ T = {s e.1, s e.2} ∧
            (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧
          (∀ e ∈ ({if x < j then (x, j) else (j, x), (0, 5)} : Finset (Fin 7 × Fin 7)),
            ∀ p ∈ ({if x < j then (x, j) else (j, x), (0, 5)} : Finset (Fin 7 × Fin 7)),
              e ≠ p → Disjoint (L e) (L p)))
      (hX_forbid : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup →
        (¬ ∃ g : Fin G.n → Fin 6,
          (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
          (∀ i j : Fin 7, i < j → (g (s i) = g (s j) ↔ (i, j) ∈ ({q, e} : Finset (Fin 7 × Fin 7))))) ∧
        ¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
          (∀ k ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
            L k ⊆ X ∪ T ∧ L k ∩ T = {s k.1, s k.2} ∧
            (∀ u ∈ L k, ∀ v ∈ L k, Within G.graph (fun z => z ∈ L k) u v)) ∧
          (∀ k ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
            ∀ l ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)), k ≠ l → Disjoint (L k) (L l))) :
      False := by
    let pair := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) =>
      ∃ P Q : Finset (Fin G.n), P ⊆ U ∪ T ∧ Q ⊆ U ∪ T ∧ Disjoint P Q ∧
        P ∩ T = {s a, s b} ∧ Q ∩ T = {s c, s d} ∧
        (∀ Z ∈ [P, Q], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v)
    have hA_fail : ∀ x ∈ ({1, 6} : Finset (Fin 7)),
        (({2, 3, 4} : Finset (Fin 7)).filter (fun j => ¬ pair X x j (if x = 1 then 6 else 1) 5)).card ≤ 2 := by
      intro x hx
      let W : Finset (Fin G.n) := ({0, 2, 3, 4} : Finset (Fin 7)).image s
      let Fidx : Finset (Fin 7) := ({2, 3, 4} : Finset (Fin 7)).filter
        (fun j => ¬ pair X x j (if x = 1 then 6 else 1) 5)
      let F : Finset (Fin G.n) := Fidx.image s
      let y : Fin 7 := if x = 1 then 6 else 1
      let r : Fin 3 → Fin G.n := ![s y, s 5, s x]
      have hx' : x = 1 ∨ x = 6 := by simpa using hx
      have hWcard : W.card = 4 := by
        rw [Finset.card_image_of_injective _ hs]; decide
      have hr : Function.Injective r := by
        intro a b hab
        rcases hx' with rfl | rfl <;> fin_cases a <;> fin_cases b <;> simp [r, y, hs.eq_iff] at hab ⊢
      have hWr : Disjoint W ((univ : Finset (Fin 3)).image r) := by
        rw [Finset.disjoint_left]
        intro v hvW hvr
        rcases Finset.mem_image.mp hvW with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hvr with ⟨j, _, hj⟩
        rcases hx' with rfl | rfl <;> fin_cases j <;> simp [r, y, hs.eq_iff] at hj <;>
          subst hj <;> exact absurd hi (by decide)
      have hTr : T = W ∪ (univ : Finset (Fin 3)).image r := by
        ext v
        rw [hrange v, Finset.mem_union]
        constructor
        · rintro ⟨i, rfl⟩
          rcases hx' with rfl | rfl <;> fin_cases i
          · exact Or.inl (Finset.mem_image.mpr ⟨0, by decide, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨2, by decide, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨3, by decide, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨4, by decide, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨0, by decide, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨2, by decide, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨3, by decide, rfl⟩)
          · exact Or.inl (Finset.mem_image.mpr ⟨4, by decide, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨1, Finset.mem_univ _, rfl⟩)
          · exact Or.inr (Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩)
        · rintro (hvW | hvr)
          · rcases Finset.mem_image.mp hvW with ⟨i, _, rfl⟩; exact ⟨i, rfl⟩
          · rcases Finset.mem_image.mp hvr with ⟨j, _, rfl⟩
            fin_cases j <;> exact ⟨_, rfl⟩
      have hFW : F ⊆ W := Finset.image_subset_image (Finset.Subset.trans (Finset.filter_subset _ _) (by decide))
      have hclique : ∀ u ∈ W, ∀ v ∈ W, u ≠ v → G.graph.Adj u v := by
        intro u hu v hv huv
        rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
        rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
        have hij : i ≠ j := fun heq => huv (congrArg s heq)
        by_contra hna
        have hmem := (hM i j hij).mpr hna
        revert hmem hij
        fin_cases i <;> fin_cases j <;> simp at hi hj <;> decide
      have hcap := PaperFour.DenseLiterature.dense_single_side_clique_disk_cap
        hXYcut lit r hWcard hr hWr hTr hFW hclique (by
          intro v hv
          rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
          have hnot := (Finset.mem_filter.mp hj).2
          rintro ⟨P, Q, hPsub, hQsub, hdis, hPint, hQint, hconn⟩
          refine hnot ⟨Q, P, hQsub, hPsub, hdis.symm, hQint, hPint, ?_⟩
          intro Z hZ
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
          rcases hZ with rfl | rfl
          · exact hconn _ (by simp)
          · exact hconn _ (by simp))
      simpa only [F, Finset.card_image_of_injective _ hs] using hcap
    have hB_pair : ∀ x ∈ ({1, 6} : Finset (Fin 7)), ∀ j ∈ ({2, 3, 4} : Finset (Fin 7)),
        pair Y x j 0 5 := by
      intro x hx j hj
      obtain ⟨L, hL, hLD⟩ := hB_raw x hx j hj
      let q : Fin 7 × Fin 7 := if x < j then (x, j) else (j, x)
      have hne : q ≠ (0, 5) := by
        have hx' : x = 1 ∨ x = 6 := by simpa using hx
        have hj' : j = 2 ∨ j = 3 ∨ j = 4 := by simpa using hj
        rcases hx' with rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> decide
      obtain ⟨hPsub, hPint, hPconn⟩ := hL q (by simp [q])
      obtain ⟨hQsub, hQint, hQconn⟩ := hL (0, 5) (by simp)
      refine ⟨L q, L (0, 5), hPsub, hQsub, hLD q (by simp [q]) (0, 5) (by simp) hne,
        ?_, hQint, ?_⟩
      · rw [hPint]
        by_cases hlt : x < j
        · simp [q, hlt]
        · ext z; simp [q, hlt, or_comm]
      · intro Z hZ
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hZ
        rcases hZ with rfl | rfl
        · exact hPconn
        · exact hQconn
    let W : Finset (Fin G.n) := T \ ({2, 3, 6} : Finset (Fin 7)).image s
    have hWeq : W = ({0, 1, 4, 5} : Finset (Fin 7)).image s := by
      ext v
      simp only [W, Finset.mem_sdiff, Finset.mem_image, hrange v]
      constructor
      · rintro ⟨⟨i, rfl⟩, hnot⟩
        refine ⟨i, ?_, rfl⟩
        fin_cases i
        · decide
        · decide
        · exact (hnot ⟨2, by decide, rfl⟩).elim
        · exact (hnot ⟨3, by decide, rfl⟩).elim
        · decide
        · decide
        · exact (hnot ⟨6, by decide, rfl⟩).elim
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        rintro ⟨j, hj, hji⟩
        have heq := hs hji
        subst heq
        revert hi hj; fin_cases j <;> decide
    have hWsub : W ⊆ G.boundary Y := by
      rw [hXYcut.bdB]; exact Finset.sdiff_subset
    have hWcard : W.card = 4 := by
      rw [hWeq, Finset.card_image_of_injective _ hs]; decide
    let p : Fin G.n → Bool := fun v => decide (v = s 0 ∨ v = s 5)
    have hp : ∀ u ∈ W, ∀ v ∈ W, G.graph.Adj u v → p u ≠ p v := by
      intro u hu v hv hadj
      rw [hWeq] at hu hv
      rcases Finset.mem_image.mp hu with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hv with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun heq => G.graph.ne_of_adj hadj (congrArg s heq)
      have hfalse : (E.contains (i, j) || E.contains (j, i)) = false := by
        cases hval : (E.contains (i, j) || E.contains (j, i))
        · rfl
        · exact ((hM i j hij).mp hval hadj).elim
      have hpval : ∀ k : Fin 7, p (s k) = decide (k = 0 ∨ k = 5) := fun k => by
        simp [p, hs.eq_iff]
      rw [hpval i, hpval j]
      revert hfalse hij
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> decide
    obtain ⟨S, hSY, hScard, hSbd, hWS, hSconn, htripod⟩ :=
      PaperFour.CriticalSixSelectedTripodFromLiterature.critical_six_selected_tripod_from_literature
        G Y X W p hXYcut.crit hXYcut.conn hXYcut.swap.sep hXYcut.nonemptyA
        (le_trans (by decide) hXYcut.cardB) (by rw [hXYcut.bdB]; exact hXYcut.card)
        hWsub hWcard hp lit.route.web lit.route.euler lit.route.four lit.route.rst
    exact PaperFour.CSevenExcludedFromOrientedFailuresAndFinalTripod.cseven_excluded_from_oriented_failures_and_final_tripod
      G X Y T S s hXYcut.crit hXYcut.conn hXYcut.card hXYcut.cut hXYcut.sep hXYcut.bdB
      hXYcut.part hs hrange hXYcut.ind hE hA_fail hB_pair hX_forbid
      hSY hScard hSbd hWS hSconn htripod
  rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_oriented _ _ h hB_raw hX_forbid
  · exact close_oriented _ _ h.swap hB_raw hX_forbid

theorem close_c10 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)]
  have hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j) :=
    PaperFour.DenseLiterature.edge_list_ordered_iff E (by decide) hM
  obtain ⟨X, Y, hXY, hX_forbid⟩ :=
    PaperFour.CTenExchangeOrientationFromSideDiskRestriction.cten_exchange_orientation_from_side_disk_restriction
      G A B T s h.crit h.sep h.card h.part hs hrange (dense_side_conn_hit h) h.ind hE
      (dense_omitted_pair_linked h lit.route s hs hrange)
  have close_oriented (X Y : Finset (Fin G.n))
      (hXYcut : PaperFour.DenseLiterature.DenseCut G T X Y)
      (hX_forbid : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup →
        (¬ ∃ g : Fin G.n → Fin 6,
          (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
          (∀ i j : Fin 7, i < j → (g (s i) = g (s j) ↔ (i, j) ∈ ({q, e} : Finset (Fin 7 × Fin 7))))) ∧
        ¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
          (∀ k ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
            L k ⊆ X ∪ T ∧ L k ∩ T = {s k.1, s k.2} ∧
            (∀ u ∈ L k, ∀ v ∈ L k, Within G.graph (fun z => z ∈ L k) u v)) ∧
          (∀ k ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
            ∀ l ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)), k ≠ l → Disjoint (L k) (L l))) :
      False := by
    obtain ⟨π, k, f, hk, hπ, hf_proper, hf_single⟩ :=
      PaperFour.CTenNormalizedSingleAfterWholeSideAbsorption.cten_normalized_single_after_whole_side_absorption
        G X Y T s hXYcut.crit hXYcut.sep hXYcut.part hs hrange hXYcut.ind hXYcut.connB
        (fun i => hXYcut.hitB (s i) ((hrange _).mpr ⟨i, rfl⟩)) hE
        (fun q hq e he p hp hn => (hX_forbid q hq e he p hp hn).1)
    let u : Fin 7 → Fin G.n := s ∘ π
    have hu : Function.Injective u := hs.comp π.injective
    have hurange : ∀ v, v ∈ T ↔ ∃ i : Fin 7, u i = v := by
      intro v
      rw [hrange v]
      constructor
      · rintro ⟨i, rfl⟩; exact ⟨π.symm i, by simp [u]⟩
      · rintro ⟨i, rfl⟩; exact ⟨π i, rfl⟩
    let W : Finset (Fin G.n) := T \ ({0, 2, 3} : Finset (Fin 7)).image u
    have hWeq : W = ({1, 4, 5, 6} : Finset (Fin 7)).image u := by
      ext v
      simp only [W, Finset.mem_sdiff, Finset.mem_image, hurange v]
      constructor
      · rintro ⟨⟨i, rfl⟩, hnot⟩
        refine ⟨i, ?_, rfl⟩
        fin_cases i
        · exact (hnot ⟨0, by decide, rfl⟩).elim
        · decide
        · exact (hnot ⟨2, by decide, rfl⟩).elim
        · exact (hnot ⟨3, by decide, rfl⟩).elim
        · decide
        · decide
        · decide
      · rintro ⟨i, hi, rfl⟩
        refine ⟨⟨i, rfl⟩, ?_⟩
        rintro ⟨j, hj, hji⟩
        have heq := hu hji
        subst heq
        revert hi hj; fin_cases j <;> decide
    have hWsub : W ⊆ G.boundary Y := by
      rw [hXYcut.bdB]; exact Finset.sdiff_subset
    have hWcard : W.card = 4 := by
      rw [hWeq, Finset.card_image_of_injective _ hu]; decide
    let p : Fin G.n → Bool := fun v => decide (v = u 1 ∨ v = u 5)
    have hp : ∀ x ∈ W, ∀ y ∈ W, G.graph.Adj x y → p x ≠ p y := by
      intro x hx y hy hadj
      rw [hWeq] at hx hy
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨j, hj, rfl⟩
      have hij : i ≠ j := fun heq => G.graph.ne_of_adj hadj (congrArg u heq)
      have hπij : π i ≠ π j := fun heq => hij (π.injective heq)
      have hnotE : ¬ ((i, j) ∈ E ∨ (j, i) ∈ E) := by
        intro hmem
        have hmem' := (hπ i j).mp hmem
        have htrue : (E.contains (π i, π j) || E.contains (π j, π i)) = true := by
          simp only [Bool.or_eq_true, List.contains_iff_mem]
          exact hmem'
        exact ((hM (π i) (π j) hπij).mp htrue) hadj
      have hpval : ∀ a : Fin 7, p (u a) = decide (a = 1 ∨ a = 5) := fun a => by
        simp [p, hu.eq_iff]
      rw [hpval i, hpval j]
      revert hnotE hij
      fin_cases i <;> fin_cases j <;> simp at hi hj <;> decide
    obtain ⟨S, hSY, hScard, hSbd, hWS, hSconn, htripod⟩ :=
      PaperFour.CriticalSixSelectedTripodFromLiterature.critical_six_selected_tripod_from_literature
        G Y X W p hXYcut.crit hXYcut.conn hXYcut.swap.sep hXYcut.nonemptyA
        (le_trans (by decide) hXYcut.cardB) (by rw [hXYcut.bdB]; exact hXYcut.card)
        hWsub hWcard hp lit.route.web lit.route.euler lit.route.four lit.route.rst
    let F : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(1,2),(1,3),(2,4)}
    have hcycle :
        ∀ (D : Finset (Fin G.n)) (r : Fin 5 → Fin G.n) (c : Fin G.n → Fin 5) (K : SimpleGraph (Fin 5)),
          (∀ a b : Fin 5, K.Adj a b ↔ (a, b) ∈ F ∨ (b, a) ∈ F) →
          (∀ a : Fin 5, r a ∈ D ∧ c (r a) = a) →
          (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → c x ≠ c y) →
          (∀ e ∈ F, Within G.graph (fun z => z ∈ D ∧ (c z = e.1 ∨ c z = e.2)) (r e.1) (r e.2)) →
          ∃ N : C21.Model K G.graph,
            (∀ a : Fin 5, N.bag a (r a)) ∧ (∀ (a : Fin 5) (z : Fin G.n), N.bag a z → z ∈ D) :=
      fun D r c K hK hr hc hpaths =>
        PaperFour.DenseLiterature.dense_kriesell_mohr_finset lit D r c F K hr hc
          (by decide) hK (by decide) hpaths
    exact PaperFour.CTenExcludedFromNormalizedSingleAndFinalTripod.cten_excluded_from_normalized_single_and_final_tripod
      G X Y T S s π k f hXYcut.crit hXYcut.conn hXYcut.card hXYcut.cut hXYcut.sep hXYcut.bdB
      hXYcut.part hs hrange hE hπ hk hf_proper hf_single hX_forbid
      hSY hScard hSbd hWS hSconn htripod hcycle
  rcases hXY with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact close_oriented _ _ h hX_forbid
  · exact close_oriented _ _ h.swap hX_forbid

#print axioms close_c9
#print axioms close_c8
#print axioms close_c7
#print axioms close_c10

end PaperFour.DenseCloseC7to10
