import PaperFour.CTwelveOwnedFourRootsFromExtendibleDouble
import PaperFour.NonbipartiteCompletionDoublesFromDiskRestriction
import PaperFour.WalkCompleteC12
import PaperFour.CutExchangeDecode
import PaperFour.ExchangeTripleLinkCloseCriticalSix
import PaperFour.ExchangeOwnersFromSideLinkages

namespace PaperFour.CTwelveOrientedExchangeWithOwnedFourRoots
open C21 C21.Graph Finset
open scoped Classical
private theorem ctwelve_pair_iff_linked_double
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
      (∀ r ∈ ({q,e} : Finset (Fin 7 × Fin 7)),
        L r ⊆ U ∪ T ∧ L r ∩ T = {t r.1,t r.2} ∧
        (∀ u ∈ L r, ∀ v ∈ L r, Within G.graph (fun z => z ∈ L r) u v)) ∧
      (∀ r ∈ ({q,e} : Finset (Fin 7 × Fin 7)),
        ∀ s ∈ ({q,e} : Finset (Fin 7 × Fin 7)), r ≠ s → Disjoint (L r) (L s))) := by
  have carrier (r : Fin 7 × Fin 7) (W : Finset (Fin G.n)) :
      (t r.1 ∈ W ∧ t r.2 ∈ W ∧ W ⊆ insert (t r.1) (insert (t r.2) U)) ↔
      (W ⊆ U ∪ T ∧ W ∩ T = {t r.1,t r.2}) := by
    constructor
    · rintro ⟨h₁, h₂, hsub⟩
      have split {z : Fin G.n} (hz : z ∈ W) :
          z = t r.1 ∨ z = t r.2 ∨ z ∈ U := by
        simpa only [Finset.mem_insert] using hsub hz
      refine ⟨?_, ?_⟩
      · intro z hz
        rcases split hz with h | h | h
        · exact Finset.mem_union.mpr (Or.inr (h.symm ▸ htT r.1))
        · exact Finset.mem_union.mpr (Or.inr (h.symm ▸ htT r.2))
        · exact Finset.mem_union.mpr (Or.inl h)
      · ext z
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hzW, hzT⟩
          rcases split hzW with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact (Finset.disjoint_left.mp hUT h hzT).elim
        · rintro (h | h)
          · subst z
            exact ⟨h₁, htT r.1⟩
          · subst z
            exact ⟨h₂, htT r.2⟩
    · rintro ⟨hsub, htrace⟩
      have h₁ : t r.1 ∈ W ∩ T := by rw [htrace]; simp
      have h₂ : t r.2 ∈ W ∩ T := by rw [htrace]; simp
      refine ⟨(Finset.mem_inter.mp h₁).1, (Finset.mem_inter.mp h₂).1, ?_⟩
      intro z hz
      simp only [Finset.mem_insert]
      rcases Finset.mem_union.mp (hsub hz) with hzU | hzT
      · exact Or.inr (Or.inr hzU)
      · have hz' := Finset.mem_inter.mpr ⟨hz, hzT⟩
        rw [htrace] at hz'
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz'
        exact hz'.imp id Or.inl
  constructor
  · rintro ⟨X, Y, hXY, hX₁, hX₂, hY₁, hY₂, hXs, hYs, hXc, hYc⟩
    obtain ⟨hXu, hXt⟩ := (carrier q X).mp ⟨hX₁, hX₂, hXs⟩
    obtain ⟨hYu, hYt⟩ := (carrier e Y).mp ⟨hY₁, hY₂, hYs⟩
    let L := fun r : Fin 7 × Fin 7 => if r = q then X else Y
    refine ⟨L, ?_, ?_⟩
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with hr | hr
      · subst r
        simpa [L] using And.intro hXu (And.intro hXt hXc)
      · subst r
        simpa [L, Ne.symm hqe] using And.intro hYu (And.intro hYt hYc)
    · intro r hr s hs hrs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
      rcases hr with hr | hr <;> rcases hs with hs | hs
      · exact (hrs (hr.trans hs.symm)).elim
      · subst r
        subst s
        simpa [L, Ne.symm hqe] using hXY
      · subst r
        subst s
        simpa [L, Ne.symm hqe] using hXY.symm
      · exact (hrs (hr.trans hs.symm)).elim
  · rintro ⟨L, hL, hdisj⟩
    have hq : q ∈ ({q,e} : Finset (Fin 7 × Fin 7)) := by simp
    have he : e ∈ ({q,e} : Finset (Fin 7 × Fin 7)) := by simp
    obtain ⟨hqu, hqt, hqc⟩ := hL q hq
    obtain ⟨heu, het, hec⟩ := hL e he
    obtain ⟨hq₁, hq₂, hqs⟩ := (carrier q (L q)).mpr ⟨hqu, hqt⟩
    obtain ⟨he₁, he₂, hes⟩ := (carrier e (L e)).mpr ⟨heu, het⟩
    exact ⟨L q, L e, hdisj q hq e he hqe, hq₁, hq₂, he₁, he₂, hqs, hes, hqc, hec⟩
private theorem ctwelve_extendible_pair_of_disk
    (G : Graph) (t : Fin 7 → Fin G.n) (P : Fin 7 → Fin 7 → Fin 7 → Fin 7 → Prop) :
    let E := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] :
      List (Fin 7 × Fin 7))
    (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) →
    (∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup →
      ¬ P a b c d → ¬ G.graph.Adj (t i) (t j) →
      ∀ u ∈ [a,b,c,d], G.graph.Adj (t k) (t u)) →
    ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → P q.1 q.2 e.1 e.2 := by
  intro E hE hDisk
  have hcert :
      (E.all fun q => E.all fun e => E.all fun p =>
        !decide ([q.1,q.2,e.1,e.2,p.1,p.2].Nodup) ||
          ([0,1,2,3,4,5,6] : List (Fin 7)).any fun k =>
            decide ([q.1,q.2,e.1,e.2,p.1,p.2,k].Nodup) &&
              [q.1,q.2,e.1,e.2].any (fun u => decide ((k,u) ∈ E ∨ (u,k) ∈ E))) =
        true := by
    dsimp only [E]
    decide
  intro q hq e he p hp hn
  have hqcert := List.all_eq_true.mp hcert q hq
  have hecert := List.all_eq_true.mp hqcert e he
  have hpcert := List.all_eq_true.mp hecert p hp
  have hd : decide ([q.1,q.2,e.1,e.2,p.1,p.2].Nodup) = true := decide_eq_true hn
  rw [hd] at hpcert
  simp only [Bool.not_true, Bool.false_or, List.any_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at hpcert
  obtain ⟨k, _, hk, u, hu, hku⟩ := hpcert
  by_contra hP
  have hkp := hDisk q.1 q.2 e.1 e.2 p.1 p.2 k hk hP ((hE p.1 p.2).mp hp).2 u hu
  rcases hku with hku | huk
  · exact ((hE k u).mp hku).2 hkp
  · exact ((hE u k).mp huk).2 hkp.symm
private theorem ctwelve_matching_nodup
    (m : Finset (Fin 7 × Fin 7))
    (hord : ∀ r ∈ m, r.1 < r.2)
    (hdis : ∀ r ∈ m, ∀ s ∈ m, r ≠ s →
      Disjoint ({r.1,r.2} : Finset (Fin 7)) {s.1,s.2})
    (q e p : Fin 7 × Fin 7) (hq : q ∈ m) (he : e ∈ m) (hp : p ∈ m)
    (hqe : q ≠ e) (hqp : q ≠ p) (hep : e ≠ p) :
    [q.1,q.2,e.1,e.2,p.1,p.2].Nodup := by
  have cross (r s : Fin 7 × Fin 7) (hr : r ∈ m) (hs : s ∈ m) (hrs : r ≠ s) :
      r.1 ≠ s.1 ∧ r.1 ≠ s.2 ∧ r.2 ≠ s.1 ∧ r.2 ≠ s.2 := by
    have hd := Finset.disjoint_left.mp (hdis r hr s hs hrs)
    have h₁ : r.1 ∈ ({r.1,r.2} : Finset (Fin 7)) := by simp
    have h₂ : r.2 ∈ ({r.1,r.2} : Finset (Fin 7)) := by simp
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

private theorem ctwelve_no_linked_triple
    (G : Graph) (U V T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (m : Finset (Fin 7 × Fin 7))
    (hcrit : SevenColour.CriticalAt 6 G) (hsep : G.Separated U V)
    (hpart : ∀ z : Fin G.n, z ∈ T ↔ z ∉ U ∧ z ∉ V)
    (hT : T.card = 7)
    (hconn : ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y)
    (hattach : ∀ z ∈ T, ∃ x ∈ U, G.graph.Adj z x)
    (hind : ∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (ht : Function.Injective t) (hroot : ∀ i, t i ∈ T)
    (hcard : m.card = 3)
    (hmatch : ∀ r ∈ m, r.1 < r.2 ∧ ¬ G.graph.Adj (t r.1) (t r.2))
    (hdis : ∀ r ∈ m, ∀ s ∈ m, r ≠ s →
      Disjoint ({r.1,r.2} : Finset (Fin 7)) {s.1,s.2}) :
    let linked := fun (W : Finset (Fin G.n)) (n : Finset (Fin 7 × Fin 7)) =>
      ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ r ∈ n, L r ⊆ W ∪ T ∧ L r ∩ T = {t r.1,t r.2} ∧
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
  have hn := ctwelve_matching_nodup m (fun r hr => (hmatch r hr).1)
    hdis p q e hp hq he hpq hpe hqe
  have hn' : [p.1,q.1,e.1,p.2,q.2,e.2].Nodup := by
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
    change [t p.1,t q.1,t e.1,t p.2,t q.2,t e.2].Nodup
    simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, List.nodup_nil,
      ht.eq_iff] using hn'
  refine PaperFour.ExchangeTripleLinkCloseCriticalSix.exchange_triple_link_close_critical_six
    G U V T a b hcrit hsep hpart hT hconn hattach hind hnd ?_ ?_ ?_
  · intro i
    exact ⟨hroot _, hroot _, (hmatch _ (hdm i)).2⟩
  · intro i j hij
    have hne : d i ≠ d j := fun h => hij (hdi h)
    have hsub : ({d i,d j} : Finset (Fin 7 × Fin 7)) ⊆ m :=
      Finset.insert_subset (hdm i) (Finset.singleton_subset_iff.mpr (hdm j))
    have htwo : ({d i,d j} : Finset (Fin 7 × Fin 7)).card = 2 :=
      Finset.card_eq_two.mpr ⟨d i, d j, hne, rfl⟩
    obtain ⟨L, hL, hLdis⟩ := hdoubles _ hsub htwo
    exact ⟨L (d i), L (d j), hL _ (by simp), hL _ (by simp),
      hLdis _ (by simp) _ (by simp) hne⟩
  · obtain ⟨L, hL, hLdis⟩ := htriple
    exact ⟨fun i => L (d i), fun i => hL _ (hdm i),
      fun i j hij => hLdis _ (hdm i) _ (hdm j) (fun h => hij (hdi h))⟩
theorem ctwelve_oriented_exchange_with_owned_four_roots : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → G.Separated A B → T.card = 7 → (∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, t i = z) → (∀ U ∈ [A,B], (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v) ∧ (∀ z ∈ T, ∃ u ∈ U, G.graph.Adj z u)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let pair := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ X ⊆ insert (t a) (insert (t b) U) ∧ Y ⊆ insert (t c) (insert (t d) U) ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ U ∈ [A,B], ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ pair U a b c d → ¬ G.graph.Adj (t i) (t j) → (∀ u ∈ [a,b,c,d], G.graph.Adj (t k) (t u)) ∧ G.graph.Adj (t a) (t c) ∧ G.graph.Adj (t a) (t d) ∧ G.graph.Adj (t b) (t c) ∧ G.graph.Adj (t b) (t d)) → let R : Finset (Fin 7) := {0,2,3,6}; let owns := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) => (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); ∃ (X Y : Finset (Fin G.n)) (M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧ (∀ i : ↥R, M.bag i (t i.val)) ∧ (∀ (i : ↥R) (x : Fin G.n), M.bag i x → x ∈ insert (t i.val) Y) ∧ (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ f : Fin G.n → Fin 6, owns X {q,e} f) ∧ ¬ linked X {q,e,p}) := by
  intro G A B T t hcrit hsep hT hpart ht hrange hside hind E hE pair hDisk R owns linked
  let w : List (List (Fin 7 × Fin 7)) :=
    [[(0,2),(1,4),(3,6)], [(0,2),(1,4),(5,6)], [(0,3),(1,4),(5,6)],
     [(0,3),(1,2),(5,6)], [(0,3),(1,2),(4,6)], [(0,3),(2,5),(4,6)],
     [(0,3),(1,4),(2,5)], [(1,4),(2,5),(3,6)]]
  let S := (List.map List.toFinset w).toFinset
  have hw : w ≠ [] := by dsimp only [w]; decide
  have hstep :
      ((w.zip w.tail).all fun p =>
        (List.filter (fun e => p.2.contains e) p.1).length == 2) = true := by
    dsimp only [w]
    decide
  have hvalid :
      (w.all fun x =>
        decide (x.length = 3 ∧ (List.flatMap (fun e => [e.1,e.2]) x).Nodup) &&
          x.all fun e => E.contains e) = true := by
    dsimp only [w, E]
    decide
  have hcover :
      (E.all fun q => E.all fun e => E.all fun p =>
        !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup ||
          w.any fun x => x.contains q && x.contains e && x.contains p) = true := by
    dsimp only [w, E]
    decide
  have hcomplete : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → {q,e,p} ∈ S :=
    PaperFour.WalkCompleteC12.walk_complete_c12 w rfl
  have hinfo :=
    (PaperFour.CutExchangeDecode.cut_exchange_decode G t E w hE hw hstep hvalid hcover).2.1
  have hroot (i : Fin 7) : t i ∈ T := (hrange (t i)).mpr ⟨i, rfl⟩
  have hUT (U : Finset (Fin G.n)) (hU : U ∈ [A,B]) : Disjoint U T := by
    apply Finset.disjoint_left.mpr
    intro z hz hzT
    have hz' := (hpart z).mp hzT
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with hU | hU
    · subst U
      exact hz'.1 hz
    · subst U
      exact hz'.2 hz
  have hdoublesOn :
      ∀ U ∈ [A,B], ∀ m ∈ S, ∀ n ⊆ m, n.card = 2 → linked U n := by
    intro U hU m hm n hnm hn
    obtain ⟨q, e, hqe, rfl⟩ := Finset.card_eq_two.mp hn
    obtain ⟨hc, hmatch, hdis⟩ := (hinfo m).mp hm
    have hq : q ∈ m := hnm (by simp)
    have he : e ∈ m := hnm (by simp)
    have hnot : ¬ m ⊆ ({q,e} : Finset (Fin 7 × Fin 7)) := by
      intro hsub
      have hle := Finset.card_le_card hsub
      rw [hc, hn] at hle
      exact (by decide : ¬ (3 : ℕ) ≤ 2) hle
    have hex : ∃ p ∈ m, p ∉ ({q,e} : Finset (Fin 7 × Fin 7)) := by
      by_contra hnone
      apply hnot
      intro p hp
      by_contra hp'
      exact hnone ⟨p, hp, hp'⟩
    obtain ⟨p, hp, hp'⟩ := hex
    have hqp : q ≠ p := by
      intro h
      exact hp' (by simp [← h])
    have hep : e ≠ p := by
      intro h
      exact hp' (by simp [← h])
    have hnodup := ctwelve_matching_nodup m (fun r hr => (hmatch r hr).1)
      hdis q e p hq he hp hqe hqp hep
    have hedge (r : Fin 7 × Fin 7) (hr : r ∈ m) : r ∈ E :=
      (hE r.1 r.2).mpr (hmatch r hr)
    apply (ctwelve_pair_iff_linked_double G U T t q e (hUT U hU) hroot hqe).mp
    exact ctwelve_extendible_pair_of_disk G t (pair U) hE
      (fun a b c d i j k h₁ h₂ h₃ => (hDisk U hU a b c d i j k h₁ h₂ h₃).1)
      q (hedge q hq) e (hedge e he) p (hedge p hp) hnodup
  have hdoubles :
      ∀ m ∈ S, ∀ n ⊆ m, n.card = 2 → linked A n ∧ linked B n := by
    intro m hm n hnm hn
    exact ⟨hdoublesOn A (by simp) m hm n hnm hn, hdoublesOn B (by simp) m hm n hnm hn⟩
  have hsep' : G.Separated B A := by
    refine ⟨hsep.1.symm, ?_⟩
    intro b hb a ha hba
    exact hsep.2 a ha b hb hba.symm
  have hpart' : ∀ z : Fin G.n, z ∈ T ↔ z ∉ B ∧ z ∉ A :=
    fun z => (hpart z).trans and_comm
  have htriples : ∀ m ∈ S, ¬ linked A m ∧ ¬ linked B m := by
    intro m hm
    obtain ⟨hc, hmatch, hdis⟩ := (hinfo m).mp hm
    have hA := hside A (by simp)
    have hB := hside B (by simp)
    exact ⟨ctwelve_no_linked_triple G A B T t m hcrit hsep hpart hT
        hA.1 hA.2 hind ht hroot hc hmatch hdis (hdoublesOn B (by simp) m hm),
      ctwelve_no_linked_triple G B A T t m hcrit hsep' hpart' hT
        hB.1 hB.2 hind ht hroot hc hmatch hdis (hdoublesOn A (by simp) m hm)⟩
  obtain ⟨X, Y, hXY, _, hnoOwn⟩ :=
    PaperFour.ExchangeOwnersFromSideLinkages.exchange_owners_from_side_linkages
      G A B T t E w hcrit hsep hpart ht hrange hind hE hw hstep hvalid hcover
      hdoubles htriples
  have hY : Y ∈ [A,B] := by
    rcases hXY with ⟨_, hY⟩ | ⟨_, hY⟩ <;> simp [hY]
  have hm₀ : ({(0,2),(3,6),(1,4)} : Finset (Fin 7 × Fin 7)) ∈ S :=
    hcomplete (0,2) (by dsimp only [E]; decide)
      (3,6) (by dsimp only [E]; decide) (1,4) (by dsimp only [E]; decide) (by decide)
  have hsub₀ :
      ({(0,2),(3,6)} : Finset (Fin 7 × Fin 7)) ⊆ {(0,2),(3,6),(1,4)} :=
    Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr (by simp))
  have hlinked₀ : linked Y {(0,2),(3,6)} :=
    hdoublesOn Y hY _ hm₀ _ hsub₀ (by decide)
  have hpair₀ : pair Y 0 2 3 6 :=
    (ctwelve_pair_iff_linked_double G Y T t (0,2) (3,6)
      (hUT Y hY) hroot (by decide)).mpr hlinked₀
  have hYout (i : Fin 7) : t i ∉ Y :=
    fun hi => Finset.disjoint_left.mp (hUT Y hY) hi (hroot i)
  have hYs := hside Y hY
  obtain ⟨M, hMroot, hMowned⟩ :=
    PaperFour.CTwelveOwnedFourRootsFromExtendibleDouble.ctwelve_owned_four_roots_from_extendible_double
      G Y t ht hYout hYs.1 (fun i => hYs.2 (t i) (hroot i)) hE hpair₀
  refine ⟨X, Y, M, hXY, hMroot, hMowned, ?_⟩
  intro q hq e he p hp hn
  have hm : ({q,e,p} : Finset (Fin 7 × Fin 7)) ∈ S :=
    hcomplete q hq e he p hp hn
  have hqe : q ≠ e := by
    intro h
    exact (List.nodup_cons.mp hn).1 (by simp [h])
  have htwo : ({q,e} : Finset (Fin 7 × Fin 7)).card = 2 :=
    Finset.card_eq_two.mpr ⟨q, e, hqe, rfl⟩
  have hsub : ({q,e} : Finset (Fin 7 × Fin 7)) ⊆ {q,e,p} :=
    Finset.insert_subset (by simp) (Finset.singleton_subset_iff.mpr (by simp))
  refine ⟨(hnoOwn {q,e} htwo ⟨{q,e,p}, hm, hsub⟩).2, ?_⟩
  rcases hXY with ⟨hX, _⟩ | ⟨hX, _⟩
  · rw [hX]
    exact (htriples _ hm).1
  · rw [hX]
    exact (htriples _ hm).2

end PaperFour.CTwelveOrientedExchangeWithOwnedFourRoots

#print axioms PaperFour.CTwelveOrientedExchangeWithOwnedFourRoots.ctwelve_oriented_exchange_with_owned_four_roots
