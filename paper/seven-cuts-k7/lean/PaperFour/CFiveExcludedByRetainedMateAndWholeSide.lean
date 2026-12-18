import PaperFour.FamilyOneOrientedExchangeFromOmittedTriple
import PaperFour.ExactSingleFromNonedgeAndRetainedMate
import PaperFour.CompletionSinglePropagation
import PaperFour.CompletionTableForestRowsWithOwnedBags
import PaperFour.DenseFullSideStarPairMinor
import PaperFour.CriticalSixNoSevenAtCut

namespace PaperFour.CFiveExcludedByRetainedMateAndWholeSide
open C21 C21.Graph Finset
open scoped Classical
private theorem vertexPair_eq {G : Graph} {t : Fin 7 → Fin G.n}
    (ht : Function.Injective t) {i j a b : Fin 7} (hij : i < j) (hab : a < b) :
    ({t i, t j} : Finset (Fin G.n)) = {t a, t b} ↔ (i, j) = (a, b) := by
  constructor
  · intro h
    have hi : t i ∈ ({t a, t b} : Finset (Fin G.n)) := by rw [← h]; simp
    have hj : t j ∈ ({t a, t b} : Finset (Fin G.n)) := by rw [← h]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton, ht.eq_iff] at hi hj
    rcases hi with hi | hi <;> rcases hj with hj | hj
    · exact False.elim ((ne_of_lt hij) (hi.trans hj.symm))
    · exact Prod.ext hi hj
    · have hji : j < i := by simpa only [hi, hj] using hab
      exact False.elim (lt_asymm hij hji)
    · exact False.elim ((ne_of_lt hij) (hi.trans hj.symm))
  · intro h
    have hi : i = a := congrArg Prod.fst h
    have hj : j = b := congrArg Prod.snd h
    rw [hi, hj]

theorem cfive_excluded_by_retained_mate_and_whole_side : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → T.card = 7 → PaperFour.Cut G T → G.Separated A B → (∀ x : Fin G.n, x ∈ T ↔ x ∉ A ∧ x ∉ B) → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ U ∈ ([A,B] : List (Finset (Fin G.n))), (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z : Fin G.n => z ∈ U) u v) ∧ (∀ x ∈ T, ∃ u ∈ U, G.graph.Adj x u)) → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∀ i j : Fin 7, (i,j) ∈ ([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z : Fin G.n => z ∈ L e) u v)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); (∀ U ∈ ([A,B] : List (Finset (Fin G.n))), ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked U {(a,b),(c,d)} → ¬ G.graph.Adj (t i) (t j) → ∀ h ∈ ([a,b,c,d] : List (Fin 7)), G.graph.Adj (t k) (t h)) → False := by
  intro G A B T t hcrit hTcard hcut hsep hpart ht hrange hside hind hEdges linked homit
  let E : List (Fin 7 × Fin 7) := [(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
  have hElist : E ∈
      ([[(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)]] :
        List (List (Fin 7 × Fin 7))) :=
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_cons_of_mem _ List.mem_cons_self)))
  obtain ⟨X, Y, hXYcase, hXY⟩ :=
    PaperFour.FamilyOneOrientedExchangeFromOmittedTriple.family_one_oriented_exchange_from_omitted_triple
      G A B T t E hcrit hsep hTcard hpart ht hrange hside hind hEdges hElist homit
  have hXYsep : G.Separated X Y := by
    rcases hXYcase with ⟨hXA, hYB⟩ | ⟨hXB, hYA⟩
    · rw [hXA, hYB]; exact hsep
    · rw [hXB, hYA]; exact ⟨hsep.1.symm, fun b hb a ha hba => hsep.2 a ha b hb hba.symm⟩
  have hXYpart : ∀ x : Fin G.n, x ∈ T ↔ x ∉ X ∧ x ∉ Y := by
    intro x
    rcases hXYcase with ⟨hXA, hYB⟩ | ⟨hXB, hYA⟩
    · rw [hXA, hYB]; exact hpart x
    · rw [hXB, hYA, hpart x]; exact and_comm
  have hYside : (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z : Fin G.n => z ∈ Y) u v) ∧
      (∀ x ∈ T, ∃ u ∈ Y, G.graph.Adj x u) := by
    rcases hXYcase with ⟨_, hYB⟩ | ⟨_, hYA⟩
    · rw [hYB]; exact hside B (by simp)
    · rw [hYA]; exact hside A (by simp)
  have hXT : Disjoint X T := Finset.disjoint_left.mpr fun x hx hxT => ((hXYpart x).mp hxT).1 hx
  have hYT : Disjoint Y T := Finset.disjoint_left.mpr fun x hx hxT => ((hXYpart x).mp hxT).2 hx
  have htT (i : Fin 7) : t i ∈ T := (hrange (t i)).mpr ⟨i, rfl⟩
  have h56_in : ((5, 6) : Fin 7 × Fin 7) ∈ E := by decide
  have h03_in : ((0, 3) : Fin 7 × Fin 7) ∈ E := by decide
  have h14_in : ((1, 4) : Fin 7 × Fin 7) ∈ E := by decide
  have h26_in : ((2, 6) : Fin 7 × Fin 7) ∈ E := by decide
  have h560314 := hXY (5, 6) h56_in (0, 3) h03_in (1, 4) h14_in (by decide)
  have h561403 := hXY (5, 6) h56_in (1, 4) h14_in (0, 3) h03_in (by decide)
  have h260314 := hXY (2, 6) h26_in (0, 3) h03_in (1, 4) h14_in (by decide)
  obtain ⟨L, hLcov, hLdis⟩ := h560314.1
  have hL56 := hLcov (5, 6) (by simp)
  have hL03 := hLcov (0, 3) (by simp)
  have hLdis' : Disjoint (L (5, 6)) (L (0, 3)) := hLdis (5, 6) (by simp) (0, 3) (by simp) (by decide)
  have h56non : ¬ G.graph.Adj (t 5) (t 6) := ((hEdges 5 6).mp h56_in).2
  have h03non : ¬ G.graph.Adj (t 0) (t 3) := ((hEdges 0 3).mp h03_in).2
  have h14non : ¬ G.graph.Adj (t 1) (t 4) := ((hEdges 1 4).mp h14_in).2
  have h26non : ¬ G.graph.Adj (t 2) (t 6) := ((hEdges 2 6).mp h26_in).2
  have hmates56 : ∀ r : Fin 7 × Fin 7, r.1 < r.2 → [(5 : Fin 7), 6, r.1, r.2].Nodup →
      ¬ G.graph.Adj (t r.1) (t r.2) → r = (0, 3) ∨ r = (1, 4) := by
    intro r hrlt hrnod hrnon
    have hrE : r ∈ E := (hEdges r.1 r.2).mpr ⟨hrlt, hrnon⟩
    rcases r with ⟨a, b⟩
    simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hrE
    rcases hrE with h | h | h | h | h | h | h | h <;> rw [h] at hrnod
    · exact Or.inl h
    · simp [List.nodup_cons] at hrnod
    · exact Or.inr h
    · simp [List.nodup_cons] at hrnod
    · simp [List.nodup_cons] at hrnod
    · simp [List.nodup_cons] at hrnod
    · simp [List.nodup_cons] at hrnod
    · simp [List.nodup_cons] at hrnod
  obtain ⟨f, hfadj, hfcol⟩ :=
    PaperFour.ExactSingleFromNonedgeAndRetainedMate.exact_single_from_nonedge_and_retained_mate
      G X Y T (L (5, 6)) (L (0, 3)) t (5, 6) (0, 3) (1, 4)
      hcrit hXYsep hXYpart ht hrange hind
      (by decide) (by decide) (by decide) (by decide) h56non
      hL56.1 hL03.1 hL56.2.1 hL03.2.1 hLdis' hL56.2.2 hL03.2.2 hmates56 h561403.2.2.2.2.2
  have hnod7 : [t 0, t 3, t 1, t 4, t 6, t 5, t 2].Nodup := by
    have h : [(0 : Fin 7), 3, 1, 4, 6, 5, 2].Nodup := by decide
    simpa only [List.map_cons, List.map_nil] using h.map ht
  have hTset : ({t 0, t 3, t 1, t 4, t 6, t 5, t 2} : Finset (Fin G.n)) = T := by
    ext x
    rw [hrange]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl | rfl | rfl | rfl | rfl | rfl) <;> exact ⟨_, rfl⟩
    · rintro ⟨i, rfl⟩
      fin_cases i <;> simp
  have hf_exact : (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
      ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (f u = f v ↔ ({u, v} : Finset (Fin G.n)) ∈ ({{t 6, t 5}} : Finset (Finset (Fin G.n)))) := by
    refine ⟨hfadj, ?_⟩
    intro u hu v hv huv
    obtain ⟨i, rfl⟩ := (hrange u).mp hu
    obtain ⟨j, rfl⟩ := (hrange v).mp hv
    have hij : i ≠ j := fun e => huv (congrArg t e)
    rw [Finset.mem_singleton, Finset.pair_comm (t 6) (t 5)]
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · rw [hfcol i j hlt, Finset.mem_singleton, vertexPair_eq ht hlt (by decide : (5 : Fin 7) < 6)]
    · rw [eq_comm, hfcol j i hlt, Finset.mem_singleton, Finset.pair_comm (t i) (t j),
        vertexPair_eq ht hlt (by decide : (5 : Fin 7) < 6)]
  have hforbid_pair (a b : Fin 7) (hab : a < b)
      (hno : ¬ ∃ k : Fin G.n → Fin 6,
        (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → k u ≠ k v) ∧
        ∀ i j : Fin 7, i < j → (k (t i) = k (t j) ↔ (i, j) ∈ ({(5, 6), (a, b)} : Finset (Fin 7 × Fin 7)))) :
      ¬ ∃ k : Fin G.n → Fin 6,
        (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → k u ≠ k v) ∧
        ∀ u ∈ T, ∀ v ∈ T, u ≠ v →
          (k u = k v ↔ ({u, v} : Finset (Fin G.n)) ∈ ({{t 6, t 5}, {t a, t b}} : Finset (Finset (Fin G.n)))) := by
    rintro ⟨k, hkadj, hkcol⟩
    apply hno
    refine ⟨k, hkadj, ?_⟩
    intro i j hij
    have hne : t i ≠ t j := fun e => (ne_of_lt hij) (ht e)
    rw [hkcol (t i) (htT i) (t j) (htT j) hne]
    simp only [Finset.mem_insert, Finset.mem_singleton, Finset.pair_comm (t 6) (t 5),
      vertexPair_eq ht hij (by decide : (5 : Fin 7) < 6), vertexPair_eq ht hij hab]
  have hnly : ¬ ∃ Lx Ly Lz : Finset (Fin G.n),
      Lx ⊆ X ∪ T ∧ Ly ⊆ X ∪ T ∧ Lz ⊆ X ∪ T ∧
      Disjoint Lx Ly ∧ Disjoint Lx Lz ∧ Disjoint Ly Lz ∧
      Lx ∩ T = {t 0, t 3} ∧ Ly ∩ T = {t 1, t 4} ∧ Lz ∩ T = {t 6, t 5} ∧
      (∀ S : Finset (Fin G.n), S = Lx ∨ S = Ly ∨ S = Lz →
        ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun z => z ∈ S) u v) := by
    rintro ⟨Lx, Ly, Lz, hxs, hys, hzs, hxy, hxz, hyz, hxi, hyi, hzi, hcon⟩
    apply h560314.2.1
    let L' : (Fin 7 × Fin 7) → Finset (Fin G.n) := fun e =>
      if e = (0, 3) then Lx else if e = (1, 4) then Ly else Lz
    refine ⟨L', ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · refine ⟨hzs, ?_, hcon Lz (Or.inr (Or.inr rfl))⟩
        simpa [L', Finset.pair_comm] using hzi
      · refine ⟨hxs, hxi, hcon Lx (Or.inl rfl)⟩
      · refine ⟨hys, hyi, hcon Ly (Or.inr (Or.inl rfl))⟩
    · intro e he p hp hep
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hp
      rcases he with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl
      all_goals
        first
        | exact (hep rfl).elim
        | exact hxy
        | exact hxy.symm
        | exact hxz
        | exact hxz.symm
        | exact hyz
        | exact hyz.symm
  have hnlz : ¬ ∃ Lx Ly Lz : Finset (Fin G.n),
      Lx ⊆ X ∪ T ∧ Ly ⊆ X ∪ T ∧ Lz ⊆ X ∪ T ∧
      Disjoint Lx Ly ∧ Disjoint Lx Lz ∧ Disjoint Ly Lz ∧
      Lx ∩ T = {t 0, t 3} ∧ Ly ∩ T = {t 1, t 4} ∧ Lz ∩ T = {t 6, t 2} ∧
      (∀ S : Finset (Fin G.n), S = Lx ∨ S = Ly ∨ S = Lz →
        ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun z => z ∈ S) u v) := by
    rintro ⟨Lx, Ly, Lz, hxs, hys, hzs, hxy, hxz, hyz, hxi, hyi, hzi, hcon⟩
    apply h260314.2.1
    let L' : (Fin 7 × Fin 7) → Finset (Fin G.n) := fun e =>
      if e = (0, 3) then Lx else if e = (1, 4) then Ly else Lz
    refine ⟨L', ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl
      · refine ⟨hzs, ?_, hcon Lz (Or.inr (Or.inr rfl))⟩
        simpa [L', Finset.pair_comm] using hzi
      · refine ⟨hxs, hxi, hcon Lx (Or.inl rfl)⟩
      · refine ⟨hys, hyi, hcon Ly (Or.inr (Or.inl rfl))⟩
    · intro e he p hp hep
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hp
      rcases he with rfl | rfl | rfl <;> rcases hp with rfl | rfl | rfl
      all_goals
        first
        | exact (hep rfl).elim
        | exact hxy
        | exact hxy.symm
        | exact hxz
        | exact hxz.symm
        | exact hyz
        | exact hyz.symm
  obtain ⟨g, hg_exact, _⟩ :=
    PaperFour.CompletionSinglePropagation.completion_single_propagation
      G X T (t 0) (t 3) (t 1) (t 4) (t 6) (t 5) (t 2) f
      hXT hnod7 hTset h03non h14non (fun h => h56non h.symm) (fun h => h26non h.symm)
      hf_exact
      (hforbid_pair 0 3 (by decide) h560314.2.2.2.2.2)
      (hforbid_pair 1 4 (by decide) h561403.2.2.2.2.2)
      hnly hnlz
  have hg_owns : (∀ x ∈ X ∪ T, ∀ y ∈ X ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
      ∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i, j) ∈ ({(2, 6)} : Finset (Fin 7 × Fin 7))) := by
    refine ⟨hg_exact.1, ?_⟩
    intro i j hij
    have hne : t i ≠ t j := fun e => (ne_of_lt hij) (ht e)
    rw [hg_exact.2 (t i) (htT i) (t j) (htT j) hne, Finset.mem_singleton, Finset.mem_singleton,
      Finset.pair_comm (t 6) (t 2), vertexPair_eq ht hij (by decide : (2 : Fin 7) < 6)]
  have hno_ext : ∀ e ∈ E, [(2 : Fin 7), 6, e.1, e.2].Nodup →
      ¬ ∃ h : Fin G.n → Fin 6,
        (∀ x ∈ X ∪ T, ∀ y ∈ X ∪ T, G.graph.Adj x y → h x ≠ h y) ∧
        ∀ i j : Fin 7, i < j → (h (t i) = h (t j) ↔ (i, j) ∈ ({(2, 6), e} : Finset (Fin 7 × Fin 7))) := by
    intro e he hnod ⟨h, hadj, hcol⟩
    have h5 := PaperFour.CompletionC5.completion_c5 (2, 6) (by simp)
    have he_disj : e.1 ≠ 2 ∧ e.1 ≠ 6 ∧ e.2 ≠ 2 ∧ e.2 ≠ 6 := by
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnod
      rcases hnod with ⟨⟨_, h21, h22⟩, ⟨h61, h62⟩, _⟩
      exact ⟨fun h => h21 h.symm, fun h => h61 h.symm, fun h => h22 h.symm, fun h => h62 h.symm⟩
    obtain ⟨p, hpE, hpe, hpq⟩ := h5.2 e he he_disj
    rcases he_disj with ⟨he12, he16, he22, he26⟩
    rcases hpe with ⟨hp1e1, hp1e2, hp2e1, hp2e2⟩
    rcases hpq with ⟨hp12, hp16, hp22, hp26⟩
    have he_lt : e.1 < e.2 := ((hEdges e.1 e.2).mp he).1
    have hp_lt : p.1 < p.2 := ((hEdges p.1 p.2).mp hpE).1
    have hnod3 : [(2 : Fin 7), 6, e.1, e.2, p.1, p.2].Nodup := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true]
      refine ⟨⟨by decide, he12.symm, he22.symm, hp12.symm, hp22.symm⟩,
        ⟨he16.symm, he26.symm, hp16.symm, hp26.symm⟩,
        ⟨ne_of_lt he_lt, hp1e1.symm, hp2e1.symm⟩,
        ⟨hp1e2.symm, hp2e2.symm⟩,
        ne_of_lt hp_lt⟩
    have hno26e := (hXY (2, 6) h5.1 e he p hpE hnod3).2.2.2.2.2
    exact hno26e ⟨h, hadj, hcol⟩
  have hrow : ∃ Q, (E, Q) ∈
      ([([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], [(2,6)]),
        ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)], [(4,6),(5,6)]),
        ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
          [(1,2),(1,3),(1,4),(2,6),(3,6),(4,6)]),
        ([(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], [(2,6),(3,6),(4,6)]),
        ([(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], [(1,3),(1,4),(1,5)])] :
        List (List (Fin 7 × Fin 7) × List (Fin 7 × Fin 7))) ∧ (2, 6) ∈ Q :=
    ⟨[(2, 6)], List.mem_cons_self, List.mem_cons_self⟩
  obtain ⟨M, hMroot, hMsub⟩ :=
    PaperFour.CompletionTableForestRowsWithOwnedBags.completion_table_forest_rows_with_owned_bags
      G X T t E (2, 6) g ht hrange hXT hEdges hrow hg_owns hno_ext
  let R : Finset (Fin 7) := Finset.univ \ {(2 : Fin 7), 6}
  let bag : Fin 7 → Fin G.n → Prop := fun i x =>
    if h : i ∈ R then M.bag ⟨i, h⟩ x
    else if i = 2 then x = t 2
    else x = t 6 ∨ x ∈ Y
  have hR_iff (i : Fin 7) : i ∈ R ↔ i ≠ 2 ∧ i ≠ 6 := by
    simp [R, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton]
  have hbag_in_R {i : Fin 7} (hi : i ∈ R) (x : Fin G.n) :
      bag i x ↔ M.bag ⟨i, hi⟩ x := by
    simp [bag, hi]
  have hbag_2 (x : Fin G.n) : bag 2 x ↔ x = t 2 := by
    have h2 : (2 : Fin 7) ∉ R := by simp [hR_iff]
    simp [bag, h2]
  have hbag_6 (x : Fin G.n) : bag 6 x ↔ x = t 6 ∨ x ∈ Y := by
    have h6 : (6 : Fin 7) ∉ R := by simp [hR_iff]
    have h62 : (6 : Fin 7) ≠ 2 := by decide
    simp [bag, h6, h62]
  have hbag_cases (i : Fin 7) : i ∈ R ∨ i = 2 ∨ i = 6 := by
    by_cases hi : i ∈ R
    · exact Or.inl hi
    · rw [hR_iff] at hi
      by_cases h2 : i = 2
      · exact Or.inr (Or.inl h2)
      · exact Or.inr (Or.inr (by tauto))
  have hbag_root_ne6 {i : Fin 7} (hi : i ≠ 6) : bag i (t i) := by
    by_cases hi2 : i = 2
    · rw [hi2, hbag_2]
    · have hiR : i ∈ R := (hR_iff i).mpr ⟨hi2, hi⟩
      rw [hbag_in_R hiR]
      exact hMroot ⟨i, hiR⟩
  have hMsub' {i : Fin 7} (hi : i ∈ R) {x : Fin G.n} (hx : M.bag ⟨i, hi⟩ x) :
      x = t i ∨ x ∈ X := by
    simpa [Finset.mem_insert] using (hMsub ⟨i, hi⟩ x hx).1
  have hminor : C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    refine ⟨{
      bag := bag
      inhabited := ?_
      exclusive := ?_
      connected := ?_
      contact := ?_
    }⟩
    · intro i
      rcases hbag_cases i with hiR | rfl | rfl
      · exact ⟨t i, hbag_root_ne6 ((hR_iff i).mp hiR).2⟩
      · exact ⟨t 2, (hbag_2 (t 2)).mpr rfl⟩
      · exact ⟨t 6, (hbag_6 (t 6)).mpr (Or.inl rfl)⟩
    · intro i j x hix hjx
      rcases hbag_cases i with hiR | rfl | rfl <;>
        rcases hbag_cases j with hjR | rfl | rfl
      · rw [hbag_in_R hiR] at hix
        rw [hbag_in_R hjR] at hjx
        exact congrArg Subtype.val (M.exclusive hix hjx)
      · rw [hbag_in_R hiR] at hix
        rw [hbag_2] at hjx
        rcases hMsub' hiR hix with hxt | hxX
        · exact ht (hxt.symm.trans hjx)
        · exact False.elim (Finset.disjoint_left.mp hXT hxX (hjx ▸ htT 2))
      · rw [hbag_in_R hiR] at hix
        rw [hbag_6] at hjx
        rcases hMsub' hiR hix with hxt | hxX <;> rcases hjx with hj6 | hjY
        · exact ht (hxt.symm.trans hj6)
        · exact False.elim (Finset.disjoint_left.mp hYT hjY (hxt ▸ htT i))
        · exact False.elim (Finset.disjoint_left.mp hXT hxX (hj6 ▸ htT 6))
        · exact False.elim (Finset.disjoint_left.mp hXYsep.1 hxX hjY)
      · rw [hbag_2] at hix
        rw [hbag_in_R hjR] at hjx
        rcases hMsub' hjR hjx with hxt | hxX
        · exact ht (hix.symm.trans hxt)
        · exact False.elim (Finset.disjoint_left.mp hXT hxX (hix ▸ htT 2))
      · rfl
      · rw [hbag_2] at hix
        rw [hbag_6] at hjx
        rcases hjx with hj6 | hjY
        · exact ht (hix.symm.trans hj6)
        · exact False.elim (Finset.disjoint_left.mp hYT hjY (hix ▸ htT 2))
      · rw [hbag_6] at hix
        rw [hbag_in_R hjR] at hjx
        rcases hix with hi6 | hiY <;> rcases hMsub' hjR hjx with hxt | hxX
        · exact ht (hi6.symm.trans hxt)
        · exact False.elim (Finset.disjoint_left.mp hXT hxX (hi6 ▸ htT 6))
        · exact False.elim (Finset.disjoint_left.mp hYT hiY (hxt ▸ htT j))
        · exact False.elim (Finset.disjoint_left.mp hXYsep.1 hxX hiY)
      · rw [hbag_6] at hix
        rw [hbag_2] at hjx
        rcases hix with hi6 | hiY
        · exact ht (hi6.symm.trans hjx)
        · exact False.elim (Finset.disjoint_left.mp hYT hiY (hjx ▸ htT 2))
      · rfl
    · intro i x y hx hy
      rcases hbag_cases i with hiR | rfl | rfl
      · have hw := M.connected ((hbag_in_R hiR x).mp hx) ((hbag_in_R hiR y).mp hy)
        exact hw.mono (fun z hz => (hbag_in_R hiR z).mpr hz)
      · rw [hbag_2] at hx hy
        subst x; subst y
        exact Within.refl ((hbag_2 (t 2)).mpr rfl)
      · have hreach (z : Fin G.n) (hz : bag 6 z) : Within G.graph (bag 6) (t 6) z := by
          rcases (hbag_6 z).mp hz with rfl | hzY
          · exact Within.refl ((hbag_6 (t 6)).mpr (Or.inl rfl))
          · obtain ⟨u, huY, h6u⟩ := hYside.2 (t 6) (htT 6)
            have hstep : Within G.graph (bag 6) (t 6) u :=
              Within.step (Within.refl ((hbag_6 (t 6)).mpr (Or.inl rfl))) h6u
                ((hbag_6 u).mpr (Or.inr huY))
            exact hstep.trans ((hYside.1 u huY z hzY).mono (fun w hw => (hbag_6 w).mpr (Or.inr hw)))
        exact (hreach x hx).reverse.trans (hreach y hy)
    · intro i j hij
      change i ≠ j at hij
      have h2_adj (k : Fin 7) (hk : k ∈ R) : G.graph.Adj (t 2) (t k) := by
        have hk26 := (hR_iff k).mp hk
        by_contra hna
        rcases lt_or_gt_of_ne hk26.1.symm with hlt | hlt
        · have hkE := (hEdges 2 k).mpr ⟨hlt, hna⟩
          fin_cases k <;> first
            | exact False.elim (hk26.1 rfl)
            | exact False.elim (hk26.2 rfl)
            | exact False.elim (by revert hlt; decide)
            | exact False.elim (by revert hkE; decide)
        · have hkE := (hEdges k 2).mpr ⟨hlt, fun h => hna h.symm⟩
          fin_cases k <;> first
            | exact False.elim (hk26.1 rfl)
            | exact False.elim (hk26.2 rfl)
            | exact False.elim (by revert hlt; decide)
            | exact False.elim (by revert hkE; decide)
      rcases hbag_cases i with hiR | rfl | rfl <;>
        rcases hbag_cases j with hjR | rfl | rfl
      · have hadj : (⊤ : SimpleGraph ↥R).Adj ⟨i, hiR⟩ ⟨j, hjR⟩ := fun e => hij (congrArg Subtype.val e)
        obtain ⟨x, y, hx, hy, hxy⟩ := M.contact hadj
        exact ⟨x, y, (hbag_in_R hiR x).mpr hx, (hbag_in_R hjR y).mpr hy, hxy⟩
      · exact ⟨t i, t 2, hbag_root_ne6 ((hR_iff i).mp hiR).2, (hbag_2 (t 2)).mpr rfl,
          (h2_adj i hiR).symm⟩
      · obtain ⟨u, huY, hiu⟩ := hYside.2 (t i) (htT i)
        exact ⟨t i, u, hbag_root_ne6 ((hR_iff i).mp hiR).2, (hbag_6 u).mpr (Or.inr huY), hiu⟩
      · exact ⟨t 2, t j, (hbag_2 (t 2)).mpr rfl, hbag_root_ne6 ((hR_iff j).mp hjR).2,
          h2_adj j hjR⟩
      · exact (hij rfl).elim
      · obtain ⟨u, huY, h2u⟩ := hYside.2 (t 2) (htT 2)
        exact ⟨t 2, u, (hbag_2 (t 2)).mpr rfl, (hbag_6 u).mpr (Or.inr huY), h2u⟩
      · obtain ⟨u, huY, hju⟩ := hYside.2 (t j) (htT j)
        exact ⟨u, t j, (hbag_6 u).mpr (Or.inr huY), hbag_root_ne6 ((hR_iff j).mp hjR).2, hju.symm⟩
      · obtain ⟨u, huY, h2u⟩ := hYside.2 (t 2) (htT 2)
        exact ⟨u, t 2, (hbag_6 u).mpr (Or.inr huY), (hbag_2 (t 2)).mpr rfl, h2u.symm⟩
      · exact (hij rfl).elim
  exact PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut
    G T hcrit hTcard hcut hminor
end PaperFour.CFiveExcludedByRetainedMateAndWholeSide

#print axioms PaperFour.CFiveExcludedByRetainedMateAndWholeSide.cfive_excluded_by_retained_mate_and_whole_side
