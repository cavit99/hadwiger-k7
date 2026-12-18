import PaperFour.DenseLiterature
import PaperFour.CTwelveExcludedFromDiskRuleAndCompletion
import PaperFour.NonbipartiteCompletionDoublesFromDiskRestriction
import PaperFour.WalkCompleteC11
import PaperFour.ExchangeWalkC11
import PaperFour.WalkCoverC11
import PaperFour.CutExchangeDecode
import PaperFour.ExchangeTripleLinkCloseCriticalSix
import PaperFour.ExchangeOwnersFromSideLinkages
import PaperFour.CriticalSixRoutedTwoSetsFromLiterature
import PaperFour.CElevenExactSingleFromTransportedTwoSets
import PaperFour.CElevenFinishUsingSavedCycleEdge
import PaperFour.CriticalSixNoSevenAtCut

namespace PaperFour.DenseCloseC11to12
open C21 C21.Graph Finset
open scoped Classical

private theorem pair_iff_linked_double
    (G : Graph) (U T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (q e : Fin 7 × Fin 7) (hUT : Disjoint U T)
    (htT : ∀ i, t i ∈ T) (hqe : q ≠ e) :
    (∃ X Y : Finset (Fin G.n),
      Disjoint X Y ∧ t q.1 ∈ X ∧ t q.2 ∈ X ∧ t e.1 ∈ Y ∧ t e.2 ∈ Y ∧
      X ⊆ insert (t q.1) (insert (t q.2) U) ∧
      Y ⊆ insert (t e.1) (insert (t e.2) U) ∧
      (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
      (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)) ↔
    (∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
      (∀ r ∈ ({q, e} : Finset (Fin 7 × Fin 7)),
        L r ⊆ U ∪ T ∧ L r ∩ T = {t r.1, t r.2} ∧
        (∀ u ∈ L r, ∀ v ∈ L r, Within G.graph (fun z => z ∈ L r) u v)) ∧
      (∀ r ∈ ({q, e} : Finset (Fin 7 × Fin 7)),
        ∀ s ∈ ({q, e} : Finset (Fin 7 × Fin 7)), r ≠ s → Disjoint (L r) (L s))) := by
  constructor
  · rintro ⟨X, Y, hXY, hX₁, hX₂, hY₁, hY₂, hXs, hYs, hXc, hYc⟩
    obtain ⟨hXu, hXt⟩ := (PaperFour.DenseLiterature.carrier_iff_insert (G := G) hUT (htT q.1) (htT q.2)).mpr
      ⟨hX₁, hX₂, hXs⟩
    obtain ⟨hYu, hYt⟩ := (PaperFour.DenseLiterature.carrier_iff_insert (G := G) hUT (htT e.1) (htT e.2)).mpr
      ⟨hY₁, hY₂, hYs⟩
    let L : (Fin 7 × Fin 7) → Finset (Fin G.n) := fun r => if r = q then X else Y
    refine ⟨L, ?_, ?_⟩
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with rfl | rfl
      · simpa [L] using And.intro hXu (And.intro hXt hXc)
      · simpa [L, Ne.symm hqe] using And.intro hYu (And.intro hYt hYc)
    · intro r hr s hs hrs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
      rcases hr with rfl | rfl <;> rcases hs with rfl | rfl
      · exact (hrs rfl).elim
      · simpa [L, Ne.symm hqe] using hXY
      · simpa [L, Ne.symm hqe] using hXY.symm
      · exact (hrs rfl).elim
  · rintro ⟨L, hL, hdisj⟩
    have hq : q ∈ ({q, e} : Finset (Fin 7 × Fin 7)) := by simp
    have he : e ∈ ({q, e} : Finset (Fin 7 × Fin 7)) := by simp
    obtain ⟨hqu, hqt, hqc⟩ := hL q hq
    obtain ⟨heu, het, hec⟩ := hL e he
    obtain ⟨hq₁, hq₂, hqs⟩ := (PaperFour.DenseLiterature.carrier_iff_insert (G := G) hUT (htT q.1) (htT q.2)).mp
      ⟨hqu, hqt⟩
    obtain ⟨he₁, he₂, hes⟩ := (PaperFour.DenseLiterature.carrier_iff_insert (G := G) hUT (htT e.1) (htT e.2)).mp
      ⟨heu, het⟩
    exact ⟨L q, L e, hdisj q hq e he hqe, hq₁, hq₂, he₁, he₂, hqs, hes, hqc, hec⟩

private theorem matching_nodup
    (m : Finset (Fin 7 × Fin 7))
    (hord : ∀ r ∈ m, r.1 < r.2)
    (hdis : ∀ r ∈ m, ∀ s ∈ m, r ≠ s →
      Disjoint ({r.1, r.2} : Finset (Fin 7)) {s.1, s.2})
    (q e p : Fin 7 × Fin 7) (hq : q ∈ m) (he : e ∈ m) (hp : p ∈ m)
    (hqe : q ≠ e) (hqp : q ≠ p) (hep : e ≠ p) :
    [q.1, q.2, e.1, e.2, p.1, p.2].Nodup := by
  have cross (r s : Fin 7 × Fin 7) (hr : r ∈ m) (hs : s ∈ m) (hrs : r ≠ s) :
      r.1 ≠ s.1 ∧ r.1 ≠ s.2 ∧ r.2 ≠ s.1 ∧ r.2 ≠ s.2 := by
    have hd := Finset.disjoint_left.mp (hdis r hr s hs hrs)
    have h₁ : r.1 ∈ ({r.1, r.2} : Finset (Fin 7)) := by simp
    have h₂ : r.2 ∈ ({r.1, r.2} : Finset (Fin 7)) := by simp
    exact ⟨fun h => hd h₁ (by simp [h]), fun h => hd h₁ (by simp [h]),
      fun h => hd h₂ (by simp [h]), fun h => hd h₂ (by simp [h])⟩
  have hq' := (hord q hq).ne
  have he' := (hord e he).ne
  have hp' := (hord p hp).ne
  have hqe' := cross q e hq he hqe
  have hqp' := cross q p hq hp hqp
  have hep' := cross e p he hp hep
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    List.nodup_nil, and_true, not_false_eq_true]
  tauto

private theorem no_linked_triple
    {G : Graph} {T U V : Finset (Fin G.n)}
    (hUV : PaperFour.DenseLiterature.DenseCut G T U V)
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t) (hroot : ∀ i, t i ∈ T)
    (m : Finset (Fin 7 × Fin 7)) (hcard : m.card = 3)
    (hmatch : ∀ r ∈ m, r.1 < r.2 ∧ ¬ G.graph.Adj (t r.1) (t r.2))
    (hdis : ∀ r ∈ m, ∀ s ∈ m, r ≠ s →
      Disjoint ({r.1, r.2} : Finset (Fin 7)) {s.1, s.2}) :
    let linked := fun (W : Finset (Fin G.n)) (n : Finset (Fin 7 × Fin 7)) =>
      ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ r ∈ n, L r ⊆ W ∪ T ∧ L r ∩ T = {t r.1, t r.2} ∧
          (∀ x ∈ L r, ∀ y ∈ L r, Within G.graph (fun z => z ∈ L r) x y)) ∧
        (∀ r ∈ n, ∀ s ∈ n, r ≠ s → Disjoint (L r) (L s))
    (∀ n ⊆ m, n.card = 2 → linked V n) → ¬ linked U m := by
  intro linked hdoubles htriple
  have hm : m.Nonempty := Finset.card_pos.mp (by rw [hcard]; decide)
  obtain ⟨p, hp⟩ := hm
  have hc : (m.erase p).card = 2 := by
    rw [Finset.card_erase_of_mem hp, hcard]
  obtain ⟨q, e, hqe, hset⟩ := Finset.card_eq_two.mp hc
  have hq' : q ∈ m.erase p := by rw [hset]; simp
  have he' : e ∈ m.erase p := by rw [hset]; simp
  have hq := (Finset.mem_erase.mp hq').2
  have he := (Finset.mem_erase.mp he').2
  have hpq : p ≠ q := Ne.symm (Finset.mem_erase.mp hq').1
  have hpe : p ≠ e := Ne.symm (Finset.mem_erase.mp he').1
  have hn := matching_nodup m (fun r hr => (hmatch r hr).1)
    hdis p q e hp hq he hpq hpe hqe
  have hn' : [p.1, q.1, e.1, p.2, q.2, e.2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.nodup_nil, and_true, not_false_eq_true] at hn ⊢
    grind
  let d : Fin 3 → Fin 7 × Fin 7 := fun i => if i = 0 then p else if i = 1 then q else e
  let a : Fin 3 → Fin G.n := fun i => t (d i).1
  let b : Fin 3 → Fin G.n := fun i => t (d i).2
  have hdm (i : Fin 3) : d i ∈ m := by
    fin_cases i
    · exact hp
    · exact hq
    · exact he
  have hdi : Function.Injective d := by
    intro i j hij
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact (hpq hij).elim
      | exact (hpq hij.symm).elim
      | exact (hpe hij).elim
      | exact (hpe hij.symm).elim
      | exact (hqe hij).elim
      | exact (hqe hij.symm).elim
  have hnd : (List.ofFn a ++ List.ofFn b).Nodup := by
    change [t p.1, t q.1, t e.1, t p.2, t q.2, t e.2].Nodup
    simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      ht.eq_iff] using hn'
  have hattach : ∀ z ∈ T, ∃ x ∈ U, G.graph.Adj z x := by
    intro z hz
    obtain ⟨x, hx, hxz⟩ := hUV.hitA z hz
    exact ⟨x, hx, hxz.symm⟩
  refine PaperFour.ExchangeTripleLinkCloseCriticalSix.exchange_triple_link_close_critical_six
    G U V T a b hUV.crit hUV.sep hUV.part hUV.card hUV.connA hattach hUV.ind hnd ?_ ?_ ?_
  · intro i
    exact ⟨hroot _, hroot _, (hmatch _ (hdm i)).2⟩
  · intro i j hij
    have hne : d i ≠ d j := fun h => hij (hdi h)
    have hsub : ({d i, d j} : Finset (Fin 7 × Fin 7)) ⊆ m :=
      Finset.insert_subset (hdm i) (Finset.singleton_subset_iff.mpr (hdm j))
    have htwo : ({d i, d j} : Finset (Fin 7 × Fin 7)).card = 2 :=
      Finset.card_eq_two.mpr ⟨d i, d j, hne, rfl⟩
    obtain ⟨L, hL, hLdis⟩ := hdoubles _ hsub htwo
    exact ⟨L (d i), L (d j), hL _ (by simp), hL _ (by simp),
      hLdis _ (by simp) _ (by simp) hne⟩
  · obtain ⟨L, hL, hLdis⟩ := htriple
    exact ⟨fun i => L (d i), fun i => hL _ (hdm i),
      fun i j hij => hLdis _ (hdm i) _ (hdm j) (fun h => hij (hdi h))⟩

private theorem celeven_oriented_exchange
    {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.RouteLiterature.Literature G)
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (hE : ∀ i j : Fin 7,
      (i, j) ∈ ([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ↔
        i < j ∧ ¬ G.graph.Adj (t i) (t j)) :
    let E : List (Fin 7 × Fin 7) := [(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
    let owns := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) =>
      (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
      (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i, j) ∈ m))
    let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) =>
      ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1, t e.2} ∧
          (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧
        (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p))
    ∃ X Y : Finset (Fin G.n),
      ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧
      (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup →
        (¬ ∃ f : Fin G.n → Fin 6, owns X {q, e} f) ∧ ¬ linked X {q, e, p}) := by
  intro E owns linked
  let w : List (List (Fin 7 × Fin 7)) :=
    [[(0,1),(2,4),(3,6)],[(0,1),(2,4),(5,6)],[(1,3),(2,4),(5,6)],[(0,4),(1,3),(5,6)],
     [(0,4),(1,3),(2,5)],[(0,4),(2,5),(3,6)],[(0,1),(2,5),(3,6)],[(0,1),(2,5),(4,6)],
     [(1,3),(2,5),(4,6)],[(0,1),(2,5),(4,6)],[(0,1),(2,5),(3,6)],[(0,4),(2,5),(3,6)],
     [(0,4),(1,5),(3,6)],[(1,5),(2,4),(3,6)]]
  let S := (w.map List.toFinset).toFinset
  obtain ⟨hw, hstep, hvalid⟩ := PaperFour.ExchangeWalkC11.exchange_walk_c11 w rfl
  have hcover := PaperFour.WalkCoverC11.walk_cover_c11 w rfl
  have hcomplete : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [q.1, q.2, e.1, e.2, p.1, p.2].Nodup → ({q, e, p} : Finset (Fin 7 × Fin 7)) ∈ S :=
    PaperFour.WalkCompleteC11.walk_complete_c11 w rfl
  have hinfo :=
    (PaperFour.CutExchangeDecode.cut_exchange_decode G t E w hE hw hstep hvalid hcover).2.1
  have hroot (i : Fin 7) : t i ∈ T := (hrange (t i)).mpr ⟨i, rfl⟩
  have hDisk := PaperFour.DenseLiterature.dense_omitted_pair_rule h lit t ht hrange
  have hUT (U : Finset (Fin G.n)) (hU : U ∈ [A, B]) : Disjoint U T := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact h.disjointA
    · exact h.disjointB
  have hdoublesOn :
      ∀ U ∈ [A, B], ∀ m ∈ S, ∀ n ⊆ m, n.card = 2 → linked U n := by
    intro U hU m hm n hnm hn
    obtain ⟨q, e, hqe, rfl⟩ := Finset.card_eq_two.mp hn
    obtain ⟨hc, hmatch, hdis⟩ := (hinfo m).mp hm
    have hq : q ∈ m := hnm (by simp)
    have he : e ∈ m := hnm (by simp)
    have hex : ∃ p ∈ m, p ∉ ({q, e} : Finset (Fin 7 × Fin 7)) := by
      by_contra hnone
      have hsub : m ⊆ ({q, e} : Finset (Fin 7 × Fin 7)) := fun p hp => by
        by_contra hp'
        exact hnone ⟨p, hp, hp'⟩
      have hle := Finset.card_le_card hsub
      rw [hc, hn] at hle
      exact (by decide : ¬ (3 : ℕ) ≤ 2) hle
    obtain ⟨p, hp, hp'⟩ := hex
    have hqp : q ≠ p := fun h' => hp' (by simp [← h'])
    have hep : e ≠ p := fun h' => hp' (by simp [← h'])
    have hnodup := matching_nodup m (fun r hr => (hmatch r hr).1)
      hdis q e p hq he hp hqe hqp hep
    have hedge (r : Fin 7 × Fin 7) (hr : r ∈ m) : r ∈ E :=
      (hE r.1 r.2).mpr (hmatch r hr)
    apply (pair_iff_linked_double G U T t q e (hUT U hU) hroot hqe).mp
    exact PaperFour.NonbipartiteCompletionDoublesFromDiskRestriction.nonbipartite_completion_doubles_from_disk_restriction
      G U t E ht hE (Or.inl rfl) (hDisk U hU)
      q (hedge q hq) e (hedge e he) p (hedge p hp) hnodup
  have hdoubles :
      ∀ m ∈ S, ∀ n ⊆ m, n.card = 2 → linked A n ∧ linked B n := fun m hm n hnm hn =>
    ⟨hdoublesOn A (by simp) m hm n hnm hn, hdoublesOn B (by simp) m hm n hnm hn⟩
  have htriples : ∀ m ∈ S, ¬ linked A m ∧ ¬ linked B m := by
    intro m hm
    obtain ⟨hc, hmatch, hdis⟩ := (hinfo m).mp hm
    exact ⟨no_linked_triple h t ht hroot m hc hmatch hdis (hdoublesOn B (by simp) m hm),
      no_linked_triple h.swap t ht hroot m hc hmatch hdis (hdoublesOn A (by simp) m hm)⟩
  obtain ⟨X, Y, horient, _, hnoOwn⟩ :=
    PaperFour.ExchangeOwnersFromSideLinkages.exchange_owners_from_side_linkages
      G A B T t E w h.crit h.sep h.part ht hrange h.ind hE hw hstep hvalid hcover
      hdoubles htriples
  refine ⟨X, Y, horient, ?_⟩
  intro q hq e he p hp hn
  have hm : ({q, e, p} : Finset (Fin 7 × Fin 7)) ∈ S := hcomplete q hq e he p hp hn
  have hqe : q ≠ e := fun h' => (List.nodup_cons.mp hn).1 (by simp [h'])
  have htwo : ({q, e} : Finset (Fin 7 × Fin 7)).card = 2 :=
    Finset.card_eq_two.mpr ⟨q, e, hqe, rfl⟩
  have hsub : ({q, e} : Finset (Fin 7 × Fin 7)) ⊆ {q, e, p} :=
    Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr (by simp))
  refine ⟨(hnoOwn {q, e} htwo ⟨{q, e, p}, hm, hsub⟩).2, ?_⟩
  rcases horient with ⟨rfl, _⟩ | ⟨rfl, _⟩
  · exact (htriples _ hm).1
  · exact (htriples _ hm).2

theorem close_c12 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  refine PaperFour.CTwelveExcludedFromDiskRuleAndCompletion.ctwelve_excluded_from_disk_rule_and_completion
    G A B T s h.crit h.card h.cut h.sep h.part hs hrange ?_ h.ind
    (PaperFour.DenseLiterature.edge_list_ordered_iff _ (by decide) hM)
    (PaperFour.DenseLiterature.dense_omitted_pair_rule h lit.route s hs hrange)
    (fun D r c J K hr hc hJord hK _ hJcard hpaths =>
      PaperFour.DenseLiterature.dense_kriesell_mohr_finset lit D r c J K hr hc hJord hK hJcard hpaths)
  intro U hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl
  · exact ⟨h.connA, fun z hz => by obtain ⟨x, hx, hxz⟩ := h.hitA z hz; exact ⟨x, hx, hxz.symm⟩⟩
  · exact ⟨h.connB, fun z hz => by obtain ⟨x, hx, hxz⟩ := h.hitB z hz; exact ⟨x, hx, hxz.symm⟩⟩

theorem close_c11 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  have hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j) :=
    PaperFour.DenseLiterature.edge_list_ordered_iff E (by decide) hM
  obtain ⟨X, Y, horient, hforbid⟩ := celeven_oriented_exchange h lit.route s hs hrange hE
  have hXY : PaperFour.DenseLiterature.DenseCut G T X Y := by
    rcases horient with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h
    · exact h.swap
  have hYX : PaperFour.DenseLiterature.DenseCut G T Y X := hXY.swap
  let Q : Finset (Fin G.n) := {s 0, s 1, s 3}
  have hQT : Q ⊆ T := by
    intro z hz
    simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl <;> exact (hrange _).mpr ⟨_, rfl⟩
  have hQcard : Q.card = 3 := by
    have h01 : s 0 ≠ s 1 := fun h' => (by decide : (0 : Fin 7) ≠ 1) (hs h')
    have h03 : s 0 ≠ s 3 := fun h' => (by decide : (0 : Fin 7) ≠ 3) (hs h')
    have h13 : s 1 ≠ s 3 := fun h' => (by decide : (1 : Fin 7) ≠ 3) (hs h')
    simp [Q, Finset.card_insert_of_notMem, h01, h03, h13]
  let bip : Fin G.n → Bool := fun z => decide (z = s 5 ∨ z = s 6)
  have hbip : ∀ x ∈ T \ Q, ∀ y ∈ T \ Q, G.graph.Adj x y → bip x ≠ bip y := by
    intro x hx y hy hxy
    rcases Finset.mem_sdiff.mp hx with ⟨hxT, hxQ⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hyT, hyQ⟩
    obtain ⟨i, rfl⟩ := (hrange x).mp hxT
    obtain ⟨j, rfl⟩ := (hrange y).mp hyT
    have hi : i ≠ 0 ∧ i ≠ 1 ∧ i ≠ 3 := by
      refine ⟨fun h' => hxQ (by simp [Q, h']), fun h' => hxQ (by simp [Q, h']),
        fun h' => hxQ (by simp [Q, h'])⟩
    have hj : j ≠ 0 ∧ j ≠ 1 ∧ j ≠ 3 := by
      refine ⟨fun h' => hyQ (by simp [Q, h']), fun h' => hyQ (by simp [Q, h']),
        fun h' => hyQ (by simp [Q, h'])⟩
    have hij : i ≠ j := fun h' => G.graph.ne_of_adj hxy (congrArg s h')
    have hnotE : (i, j) ∉ E ∧ (j, i) ∉ E :=
      ⟨fun hm => ((hE i j).mp hm).2 hxy, fun hm => ((hE j i).mp hm).2 hxy.symm⟩
    have hcases : (i = 2 ∧ j = 6) ∨ (i = 6 ∧ j = 2) ∨ (i = 4 ∧ j = 5) ∨ (i = 5 ∧ j = 4) := by
      have split4 : ∀ k : Fin 7, k ≠ 0 ∧ k ≠ 1 ∧ k ≠ 3 →
          k = 2 ∨ k = 4 ∨ k = 5 ∨ k = 6 := by
        intro k hk
        have h0 : k.val ≠ 0 := fun hv => hk.1 (Fin.ext hv)
        have h1 : k.val ≠ 1 := fun hv => hk.2.1 (Fin.ext hv)
        have h3 : k.val ≠ 3 := fun hv => hk.2.2 (Fin.ext hv)
        have hval : k.val = 2 ∨ k.val = 4 ∨ k.val = 5 ∨ k.val = 6 := by omega
        rcases hval with hv | hv | hv | hv
        · exact Or.inl (Fin.ext hv)
        · exact Or.inr (Or.inl (Fin.ext hv))
        · exact Or.inr (Or.inr (Or.inl (Fin.ext hv)))
        · exact Or.inr (Or.inr (Or.inr (Fin.ext hv)))
      rcases split4 i hi with rfl | rfl | rfl | rfl <;>
        rcases split4 j hj with rfl | rfl | rfl | rfl
      all_goals
        first
        | exact (hij rfl).elim
        | (exfalso; apply hnotE.1; simp only [E, List.mem_cons, List.not_mem_nil, or_false]; simp; done)
        | (exfalso; apply hnotE.2; simp only [E, List.mem_cons, List.not_mem_nil, or_false]; simp; done)
        | exact Or.inl ⟨rfl, rfl⟩
        | exact Or.inr (Or.inl ⟨rfl, rfl⟩)
        | exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
        | exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
    rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp [bip, hs.eq_iff]
  obtain ⟨H0, L0, M, hH0Y, hL0Y, _, _, hH0L0, hH0c, hL0c, htouch0, hMbags, hMdisj, hQboth, hRest⟩ :=
    PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
      G T Y X Q bip hYX.crit hYX.conn hYX.card hYX.sep (le_trans (by decide) hYX.cardA)
      hYX.nonemptyB hYX.part hQT hQcard hbip
      lit.route.web lit.route.euler lit.route.four lit.route.rst
  let P : Fin 7 → Finset (Fin G.n) := fun i => M (s i)
  let touch : Finset (Fin G.n) → Finset (Fin G.n) → Prop :=
    fun U V => ∃ x ∈ U, ∃ y ∈ V, G.graph.Adj x y
  have touchSymm {U V : Finset (Fin G.n)} (huv : touch U V) : touch V U := by
    obtain ⟨x, hx, y, hy, hxy⟩ := huv
    exact ⟨y, hy, x, hx, hxy.symm⟩
  have hP0 : ∀ i : Fin 7, s i ∈ P i ∧ P i ⊆ insert (s i) Y := fun i =>
    let hb := hMbags (s i) ((hrange _).mpr ⟨i, rfl⟩)
    ⟨hb.1, hb.2.1⟩
  have hPP : ∀ i j : Fin 7, i ≠ j → Disjoint (P i) (P j) := fun i j hij =>
    hMdisj (s i) ((hrange _).mpr ⟨i, rfl⟩) (s j) ((hrange _).mpr ⟨j, rfl⟩) (fun h' => hij (hs h'))
  have hPc : ∀ i : Fin 7, ∀ x ∈ P i, ∀ y ∈ P i, Within G.graph (fun z => z ∈ P i) x y := fun i =>
    (hMbags (s i) ((hrange _).mpr ⟨i, rfl⟩)).2.2.2.1
  have hPdis0 : ∀ i : Fin 7, Disjoint (P i) H0 ∧ Disjoint (P i) L0 := fun i =>
    let hb := (hMbags (s i) ((hrange _).mpr ⟨i, rfl⟩)).2.2.2.2
    ⟨hb.1, hb.2⟩
  have hboth0 : ∀ i ∈ ({0, 1, 3} : Finset (Fin 7)), touch H0 (P i) ∧ touch L0 (P i) := by
    intro i hi
    have hsi : s i ∈ Q := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [Q]
    obtain ⟨h1, h2⟩ := hQboth (s i) hsi
    exact ⟨touchSymm h1, touchSymm h2⟩
  have hall0 : ∀ i : Fin 7, touch H0 (P i) ∨ touch L0 (P i) := by
    intro i
    by_cases hi : s i ∈ Q
    · exact Or.inl (touchSymm (hQboth (s i) hi).1)
    · have hmem : s i ∈ T \ Q := Finset.mem_sdiff.mpr ⟨(hrange _).mpr ⟨i, rfl⟩, hi⟩
      rcases hRest (s i) hmem with h1 | h2
      · exact Or.inl (touchSymm h1)
      · exact Or.inr (touchSymm h2)
  have hHL_oriented :
      ∃ H L : Finset (Fin G.n),
        H ⊆ Y ∧ L ⊆ Y ∧ Disjoint H L ∧
        (∀ i : Fin 7, Disjoint (P i) H ∧ Disjoint (P i) L) ∧
        (∀ U ∈ [H, L], ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y) ∧
        touch H L ∧ touch H (P 5) ∧
        (∀ i ∈ ({0, 1, 3} : Finset (Fin 7)), touch H (P i) ∧ touch L (P i)) ∧
        (∀ i : Fin 7, touch H (P i) ∨ touch L (P i)) := by
    rcases hall0 5 with h5H | h5L
    · refine ⟨H0, L0, hH0Y, hL0Y, hH0L0, hPdis0, ?_, htouch0, h5H, hboth0, hall0⟩
      intro U hU
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl
      · exact hH0c
      · exact hL0c
    · refine ⟨L0, H0, hL0Y, hH0Y, hH0L0.symm, fun i => ⟨(hPdis0 i).2, (hPdis0 i).1⟩,
        ?_, touchSymm htouch0, h5L, fun i hi => ⟨(hboth0 i hi).2, (hboth0 i hi).1⟩,
        fun i => (hall0 i).symm⟩
      intro U hU
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
      rcases hU with rfl | rfl
      · exact hL0c
      · exact hH0c
  obtain ⟨H, L, hHY, hLY, hHL, hPHL, hHLc, htouch, hH5, hboth, hall⟩ := hHL_oriented
  obtain ⟨q₀, hq₀E, g, hg⟩ :=
    PaperFour.CElevenExactSingleFromTransportedTwoSets.celeven_exact_single_from_transported_two_sets
      G X Y T H L s P hXY.crit hXY.sep hXY.part hs hrange hXY.ind hE hP0 hPP hPc
      hHY hLY hHL hPHL hHLc htouch hH5
      (fun i hi => hboth i (by simpa using hi))
      hall
      (fun q hq e he p hp hn => (hforbid q hq e he p hp hn).1)
  let Ef : Finset (Fin 7 × Fin 7) := {(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)}
  have hEf_iff (e : Fin 7 × Fin 7) : e ∈ Ef ↔ e ∈ E := by
    simp [Ef, E]
  have hminor : C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph :=
    PaperFour.CElevenFinishUsingSavedCycleEdge.celeven_finish_using_saved_cycle_edge
      G X Y T H L s P q₀ g hs hrange hXY.sep.1 hXY.disjointA hXY.disjointB
      (fun i j => (hEf_iff (i, j)).trans (hE i j))
      hP0 hPP hPc hHY hLY hHL hPHL hHLc htouch hH5 hboth hall
      ((hEf_iff q₀).mpr hq₀E) hg
      (fun q e p hq he hp hn => hforbid q ((hEf_iff q).mp hq) e ((hEf_iff e).mp he) p ((hEf_iff p).mp hp) hn)
      (fun U r c K hK hr hc hpaths =>
        PaperFour.DenseLiterature.dense_kriesell_mohr_finset lit U r c
          {(0,2),(0,3),(1,2),(1,3),(2,4)} K hr hc (by decide) hK (by decide) hpaths)
  exact PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T h.crit h.card h.cut hminor

#print axioms close_c12
#print axioms close_c11
end PaperFour.DenseCloseC11to12
