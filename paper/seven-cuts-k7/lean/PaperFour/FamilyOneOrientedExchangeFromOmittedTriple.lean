import PaperFour.CompletionTableRelabelledDoubleLinks
import PaperFour.FamilyOneExchangeFromCanonicalCarriers
import PaperFour.ExchangeTripleLinkCloseCriticalSix

namespace PaperFour.FamilyOneOrientedExchangeFromOmittedTriple
open C21 C21.Graph Finset
open scoped Classical
private abbrev IndexedLink (G : Graph) (U T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (m : Finset (Fin 7 × Fin 7)) : Prop :=
  ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
    (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1, t e.2} ∧
      ∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y) ∧
    ∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)

private abbrev ArrayLink (G : Graph) (U : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (a b c d : Fin 7) : Prop :=
  ∃ X Y : Finset (Fin G.n),
    Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧
      X ⊆ insert (t a) (insert (t b) U) ∧ Y ⊆ insert (t c) (insert (t d) U) ∧
      (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
      ∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y

private theorem indexed_pair_iff_array_link (G : Graph) (U T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (hUT : Disjoint U T) (htT : ∀ i, t i ∈ T)
    (a b c d : Fin 7) (hne : (a, b) ≠ (c, d)) :
    IndexedLink G U T t {(a, b), (c, d)} ↔ ArrayLink G U t a b c d := by
  have shape (i j : Fin 7) (L : Finset (Fin G.n)) :
      (L ⊆ U ∪ T ∧ L ∩ T = {t i, t j}) ↔
        t i ∈ L ∧ t j ∈ L ∧ L ⊆ insert (t i) (insert (t j) U) := by
    constructor
    · rintro ⟨hsub, htrace⟩
      have ends (x : Fin G.n) (hx : x ∈ ({t i, t j} : Finset (Fin G.n))) :
          x ∈ L := by
        rw [← htrace] at hx
        exact (Finset.mem_inter.mp hx).1
      refine ⟨ends _ (by simp), ends _ (by simp), ?_⟩
      intro x hx
      rcases Finset.mem_union.mp (hsub hx) with hu | ht
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu)
      · have he : x ∈ ({t i, t j} : Finset (Fin G.n)) := by
          rw [← htrace]
          exact Finset.mem_inter.mpr ⟨hx, ht⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at he
        simp only [Finset.mem_insert]
        rcases he with he | he
        · exact Or.inl he
        · exact Or.inr (Or.inl he)
    · rintro ⟨hi, hj, hsub⟩
      have cases_mem (x : Fin G.n) (hx : x ∈ L) :
          x = t i ∨ x = t j ∨ x ∈ U := by
        simpa only [Finset.mem_insert] using hsub hx
      refine ⟨?_, Finset.ext ?_⟩
      · intro x hx
        rcases cases_mem x hx with h | h | hu
        · exact Finset.mem_union.mpr (Or.inr (h.symm ▸ htT i))
        · exact Finset.mem_union.mpr (Or.inr (h.symm ▸ htT j))
        · exact Finset.mem_union.mpr (Or.inl hu)
      · intro x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx, ht⟩
          rcases cases_mem x hx with h | h | hu
          · exact Or.inl h
          · exact Or.inr h
          · exact (Finset.disjoint_left.mp hUT hu ht).elim
        · rintro (h | h)
          · rw [h]
            exact ⟨hi, htT i⟩
          · rw [h]
            exact ⟨hj, htT j⟩
  constructor
  · rintro ⟨L, hL, hdis⟩
    obtain ⟨hx, hxt, hxc⟩ := hL (a, b) (by simp)
    obtain ⟨hy, hyt, hyc⟩ := hL (c, d) (by simp)
    obtain ⟨ha, hb, hxs⟩ := (shape a b _).mp ⟨hx, hxt⟩
    obtain ⟨hc, hd, hys⟩ := (shape c d _).mp ⟨hy, hyt⟩
    exact ⟨L (a, b), L (c, d), hdis _ (by simp) _ (by simp) hne,
      ha, hb, hc, hd, hxs, hys, hxc, hyc⟩
  · rintro ⟨X, Y, hdis, ha, hb, hc, hd, hxs, hys, hxc, hyc⟩
    let L (e : Fin 7 × Fin 7) := if e = (a, b) then X else Y
    have hLX : L (a, b) = X := by simp [L]
    have hLY : L (c, d) = Y := by simp [L, Ne.symm hne]
    obtain ⟨hx, hxt⟩ := (shape a b X).mpr ⟨ha, hb, hxs⟩
    obtain ⟨hy, hyt⟩ := (shape c d Y).mpr ⟨hc, hd, hys⟩
    refine ⟨L, ?_, ?_⟩
    · intro e he
      simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with he | he
      · rw [he, hLX]
        exact ⟨hx, hxt, hxc⟩
      · rw [he, hLY]
        exact ⟨hy, hyt, hyc⟩
    · intro e he p hp h
      simp only [Finset.mem_insert, Finset.mem_singleton] at he hp
      rcases he with he | he <;> rcases hp with hp | hp
      · exact (h (he.trans hp.symm)).elim
      · simpa only [he, hp, hLX, hLY] using hdis
      · simpa only [he, hp, hLX, hLY] using hdis.symm
      · exact (h (he.trans hp.symm)).elim

private theorem omitted_triple_in_array_coordinates
    (G : Graph) (U T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (f : Fin 7 → Fin 7 → Bool) (hUT : Disjoint U T) (htT : ∀ i, t i ∈ T)
    (hf : ∀ i j, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (t i) (t j)))
    (homit : ∀ a b c d i j k : Fin 7, [a, b, c, d, i, j, k].Nodup →
      ¬ IndexedLink G U T t {(a, b), (c, d)} →
      ¬ G.graph.Adj (t i) (t j) →
      ∀ h ∈ ([a, b, c, d] : List (Fin 7)), G.graph.Adj (t k) (t h)) :
    ∀ a b c d i j k : Fin 7, [a, b, c, d, i, j, k].Nodup →
      ¬ ArrayLink G U t a b c d → f i j = true → [a, b, c, d].any (f k) = false := by
  intro a b c d i j k hn hfail hij
  have hac : a ≠ c := by
    intro h
    rw [h] at hn
    simp [List.nodup_cons] at hn
  have hpairs : (a, b) ≠ (c, d) := fun h => hac (congrArg Prod.fst h)
  have hine : i ≠ j := by
    intro h
    rw [h] at hn
    simp [List.nodup_cons] at hn
  have hadj := homit a b c d i j k hn
    (fun h => hfail ((indexed_pair_iff_array_link G U T t hUT htT a b c d hpairs).mp h))
    ((hf i j hine).mp hij)
  have hfalse (x : Fin 7) (hx : x ∈ ([a, b, c, d] : List (Fin 7))) (hkx : k ≠ x) :
      f k x = false := by
    cases he : f k x with
    | false => rfl
    | true => exact ((hf k x hkx).mp he (hadj x hx)).elim
  have ha : k ≠ a := by
    intro h
    rw [h] at hn
    simp [List.nodup_cons] at hn
  have hb : k ≠ b := by
    intro h
    rw [h] at hn
    simp [List.nodup_cons] at hn
  have hc : k ≠ c := by
    intro h
    rw [h] at hn
    simp [List.nodup_cons] at hn
  have hd : k ≠ d := by
    intro h
    rw [h] at hn
    simp [List.nodup_cons] at hn
  simp [hfalse a (by simp) ha, hfalse b (by simp) hb,
    hfalse c (by simp) hc, hfalse d (by simp) hd]
private def familyOneFlag (E : List (Fin 7 × Fin 7)) (i j : Fin 7) : Bool :=
  decide ((i, j) ∈ E ∨ (j, i) ∈ E)

private theorem family_one_double_links_on_side
    (G : Graph) (U T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (E : List (Fin 7 × Fin 7))
    (hUT : Disjoint U T) (htT : ∀ i, t i ∈ T) (ht : Function.Injective t)
    (hEdges : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j))
    (hE : E ∈
      ([[(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)]] :
        List (List (Fin 7 × Fin 7))))
    (homit : ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup →
      ¬ IndexedLink G U T t {(a,b),(c,d)} → ¬ G.graph.Adj (t i) (t j) →
      ∀ h ∈ ([a,b,c,d] : List (Fin 7)), G.graph.Adj (t k) (t h)) :
    ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → IndexedLink G U T t {q,e} := by
  have hf (i j : Fin 7) (hne : i ≠ j) :
      familyOneFlag E i j = true ↔ ¬ G.graph.Adj (t i) (t j) := by
    simp only [familyOneFlag, decide_eq_true_eq, hEdges]
    constructor
    · rintro (⟨_, h⟩ | ⟨_, h⟩)
      · exact h
      · exact fun ha => h ha.symm
    · intro h
      rcases lt_or_gt_of_ne hne with hij | hji
      · exact Or.inl ⟨hij, h⟩
      · exact Or.inr ⟨hji, fun ha => h ha.symm⟩
  have hskip :=
    omitted_triple_in_array_coordinates G U T t (familyOneFlag E) hUT htT hf homit
  have replay (N : List (List (Fin 4))) (p : List (Fin 7)) :=
    PaperFour.CompletionTableRelabelledDoubleLinks.completion_table_relabelled_double_links
      G U t (familyOneFlag E) N p ht hf
  have finish (N : List (List (Fin 4))) (perm : List (Fin 7)) :
      let r := fun i : Fin 3 => perm.getD (4 + i.val) 0
      let s := fun j : Fin 4 => perm.getD j.val 0
      (∀ (a b c : Fin 3) (j k : Fin 4), [a,b,c].Nodup → j ≠ k →
        j ∈ N.getD a.val [] → k ∈ N.getD b.val [] →
        (∃ l, l ≠ j ∧ l ≠ k ∧ l ∈ N.getD c.val []) →
        ArrayLink G U t (r a) (s j) (r b) (s k)) →
      (∀ i j : Fin 7, (i,j) ∈ E → ∃ (a : Fin 3) (b : Fin 4),
        ((i,j) = (r a,s b) ∨ (i,j) = (s b,r a)) ∧ b ∈ N.getD a.val []) →
      ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
        [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → IndexedLink G U T t {q,e} := by
    intro r s hresult hcover q hq e he p hp hn
    obtain ⟨a, j, hqa, hj⟩ := hcover q.1 q.2 hq
    obtain ⟨b, k, heb, hk⟩ := hcover e.1 e.2 he
    obtain ⟨c, l, hpc, hl⟩ := hcover p.1 p.2 hp
    change q = (r a,s j) ∨ q = (s j,r a) at hqa
    change e = (r b,s k) ∨ e = (s k,r b) at heb
    change p = (r c,s l) ∨ p = (s l,r c) at hpc
    have hdistinct : [a,b,c].Nodup ∧ j ≠ k ∧ l ≠ j ∧ l ≠ k := by
      rcases hqa with hqa | hqa <;> rcases heb with heb | heb <;>
        rcases hpc with hpc | hpc
      all_goals
        rw [hqa, heb, hpc] at hn
        simp only [Prod.fst, Prod.snd, List.nodup_cons, List.nodup_nil,
          List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true] at hn ⊢
        grind
    obtain ⟨habc, hjk, hlj, hlk⟩ := hdistinct
    have hbase := hresult a b c j k habc hjk hj hk ⟨l, hlj, hlk, hl⟩
    have harray : ArrayLink G U t q.1 q.2 e.1 e.2 := by
      obtain ⟨X, Y, hXY, hXa, hXj, hYb, hYk, hXs, hYs, hXc, hYc⟩ := hbase
      rcases hqa with hqa | hqa <;> rcases heb with heb | heb <;>
        rw [hqa, heb] <;>
        refine ⟨X, Y, hXY, ?_, ?_, ?_, ?_, ?_, ?_, hXc, hYc⟩ <;>
        first
        | assumption
        | simpa only [Finset.insert_comm] using hXs
        | simpa only [Finset.insert_comm] using hYs
    have hne : (q.1,q.2) ≠ (e.1,e.2) := by
      change q ≠ e
      intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
    exact (indexed_pair_iff_array_link G U T t hUT htT q.1 q.2 e.1 e.2 hne).mpr harray
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hE
  rcases hE with h | h | h | h | h | h
  all_goals subst E
  · refine finish [[0,1],[0,1,2,3],[0,1,2,3]] [4,5,2,3,0,1,6] ?_ ?_
    · exact replay [[0,1],[0,1,2,3],[0,1,2,3]] [4,5,2,3,0,1,6]
        (by decide) (by decide) hskip
    · decide
  · refine finish [[0,1,2],[0,1,3],[0,1,2,3]] [4,5,2,3,0,1,6] ?_ ?_
    · exact replay [[0,1,2],[0,1,3],[0,1,2,3]] [4,5,2,3,0,1,6]
        (by decide) (by decide) hskip
    · decide
  · refine finish [[0,1],[0,1,2],[0,1,2,3]] [4,5,3,2,0,1,6] ?_ ?_
    · exact replay [[0,1],[0,1,2],[0,1,2,3]] [4,5,3,2,0,1,6]
        (by decide) (by decide) hskip
    · decide
  · refine finish [[0,1],[0,2,3],[0,1,2,3]] [5,2,3,4,0,1,6] ?_ ?_
    · exact replay [[0,1],[0,2,3],[0,1,2,3]] [5,2,3,4,0,1,6]
        (by decide) (by decide) hskip
    · decide
  · refine finish [[0,1],[0,2],[0,1,2,3]] [5,3,4,2,0,1,6] ?_ ?_
    · exact replay [[0,1],[0,2],[0,1,2,3]] [5,3,4,2,0,1,6]
        (by decide) (by decide) hskip
    · decide
  · refine finish [[0,1],[0,2,3],[1,2,3]] [0,3,4,5,1,2,6] ?_ ?_
    · exact replay [[0,1],[0,2,3],[1,2,3]] [0,3,4,5,1,2,6]
        (by decide) (by decide) hskip
    · decide
theorem family_one_oriented_exchange_from_omitted_triple : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)), SevenColour.CriticalAt 6 G → G.Separated A B → T.card = 7 → (∀ x : Fin G.n, x ∈ T ↔ x ∉ A ∧ x ∉ B) → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ U ∈ ([A,B] : List (Finset (Fin G.n))), (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z : Fin G.n => z ∈ U) u v) ∧ (∀ x ∈ T, ∃ u ∈ U, G.graph.Adj x u)) → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → E ∈ ([[(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)]] : List (List (Fin 7 × Fin 7))) → let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z : Fin G.n => z ∈ L e) u v)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); let owns := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ f : Fin G.n → Fin 6, (∀ u ∈ U ∪ T, ∀ v ∈ U ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∀ U ∈ ([A,B] : List (Finset (Fin G.n))), ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked U {(a,b),(c,d)} → ¬ G.graph.Adj (t i) (t j) → ∀ h ∈ ([a,b,c,d] : List (Fin 7)), G.graph.Adj (t k) (t h)) → ∃ X Y : Finset (Fin G.n), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧ (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → linked Y {q,e} ∧ ¬ linked X {q,e,p} ∧ ¬ linked Y {q,e,p} ∧ owns X {q,e,p} ∧ owns Y {q,e} ∧ ¬ owns X {q,e}) := by
  intro G A B T t E hcrit hsep hcard hpart ht hrange hside hind hEdges hE linked owns homit
  have htT (i : Fin 7) : t i ∈ T := (hrange (t i)).mpr ⟨i, rfl⟩
  have hAT : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro x hx hxT
    exact ((hpart x).mp hxT).1 hx
  have hBT : Disjoint B T := by
    apply Finset.disjoint_left.mpr
    intro x hx hxT
    exact ((hpart x).mp hxT).2 hx
  have hA := family_one_double_links_on_side G A T t E hAT htT ht hEdges hE
    (homit A (by simp))
  have hB := family_one_double_links_on_side G B T t E hBT htT ht hEdges hE
    (homit B (by simp))
  have hdouble : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
      linked A {q,e} ∧ linked B {q,e} := by
    intro q hq e he p hp hn
    exact ⟨hA q hq e he p hp hn, hB q hq e he p hp hn⟩
  have hclose (U V : Finset (Fin G.n))
      (hUV : G.Separated U V)
      (hUVT : ∀ x : Fin G.n, x ∈ T ↔ x ∉ U ∧ x ∉ V)
      (hUT : Disjoint U T) (hVT : Disjoint V T)
      (hUside : U ∈ ([A,B] : List (Finset (Fin G.n))))
      (hVside : V ∈ ([A,B] : List (Finset (Fin G.n)))) :
      ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
        ¬ linked U {q,e,p} := by
    intro q hq e he p hp hn htriple
    obtain ⟨hUconn, hUadj⟩ := hside U hUside
    have hVdouble :=
      family_one_double_links_on_side G V T t E hVT htT ht hEdges hE (homit V hVside)
    obtain ⟨hqlt, hqnon⟩ := (hEdges q.1 q.2).mp hq
    obtain ⟨helt, henon⟩ := (hEdges e.1 e.2).mp he
    obtain ⟨hplt, hpnon⟩ := (hEdges p.1 p.2).mp hp
    have hqe : q ≠ e := by
      intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
    have hqp : q ≠ p := by
      intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
    have hep : e ≠ p := by
      intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
    have hn' := hn
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, not_false_eq_true, and_true] at hn'
    rcases hn' with ⟨⟨hq12, hq1e1, hq1e2, hq1p1, hq1p2⟩,
      ⟨hq2e1, hq2e2, hq2p1, hq2p2⟩, ⟨he12, he1p1, he1p2⟩, ⟨he2p1, he2p2⟩, hp12⟩
    have hn_qpe : [q.1,q.2,p.1,p.2,e.1,e.2].Nodup := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨hq12, hq1p1, hq1p2, hq1e1, hq1e2⟩, ⟨hq2p1, hq2p2, hq2e1, hq2e2⟩,
        ⟨hp12, Ne.symm he1p1, Ne.symm he2p1⟩, ⟨Ne.symm he1p2, Ne.symm he2p2⟩, he12⟩
    have hn_epq : [e.1,e.2,p.1,p.2,q.1,q.2].Nodup := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨he12, he1p1, he1p2, Ne.symm hq1e1, Ne.symm hq2e1⟩,
        ⟨he2p1, he2p2, Ne.symm hq1e2, Ne.symm hq2e2⟩,
        ⟨hp12, Ne.symm hq1p1, Ne.symm hq2p1⟩, ⟨Ne.symm hq1p2, Ne.symm hq2p2⟩, hq12⟩
    have hn_perm : [q.1,e.1,p.1,q.2,e.2,p.2].Nodup := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, not_false_eq_true, and_true]
      exact ⟨⟨hq1e1, hq1p1, hq12, hq1e2, hq1p2⟩,
        ⟨he1p1, Ne.symm hq2e1, he12, he1p2⟩,
        ⟨Ne.symm hq2p1, Ne.symm he2p1, hp12⟩, ⟨hq2e2, hq2p2⟩, he2p2⟩
    let p_fn : Fin 3 → Fin G.n := fun i =>
      if i.val = 0 then t q.1 else if i.val = 1 then t e.1 else t p.1
    let q_fn : Fin 3 → Fin G.n := fun i =>
      if i.val = 0 then t q.2 else if i.val = 1 then t e.2 else t p.2
    have hof : List.ofFn p_fn ++ List.ofFn q_fn =
        [q.1, e.1, p.1, q.2, e.2, p.2].map t := by
      simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append,
        List.map_cons, List.map_nil]
      rfl
    have hnodup_fn : (List.ofFn p_fn ++ List.ofFn q_fn).Nodup := by
      rw [hof]
      exact hn_perm.map ht
    have hfin3 : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by
      rintro ⟨_ | _ | _ | k, hk⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
      · omega
    have hpair_ok : ∀ i : Fin 3, p_fn i ∈ T ∧ q_fn i ∈ T ∧ ¬ G.graph.Adj (p_fn i) (q_fn i) := by
      intro i
      rcases hfin3 i with rfl | rfl | rfl
      · exact ⟨htT q.1, htT q.2, hqnon⟩
      · exact ⟨htT e.1, htT e.2, henon⟩
      · exact ⟨htT p.1, htT p.2, hpnon⟩
    have hV_pairs : ∀ i j : Fin 3, i ≠ j →
        ∃ X Y, (X ⊆ V ∪ T ∧ X ∩ T = {p_fn i, q_fn i} ∧
          ∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
          (Y ⊆ V ∪ T ∧ Y ∩ T = {p_fn j, q_fn j} ∧
          ∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y) ∧
          Disjoint X Y := by
      intro i j hij
      rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
      · exact (hij rfl).elim
      · obtain ⟨L, hL, hLD⟩ := hVdouble q hq e he p hp hn
        exact ⟨L q, L e, hL q (by simp), hL e (by simp), hLD q (by simp) e (by simp) hqe⟩
      · obtain ⟨L, hL, hLD⟩ := hVdouble q hq p hp e he hn_qpe
        exact ⟨L q, L p, hL q (by simp), hL p (by simp), hLD q (by simp) p (by simp) hqp⟩
      · obtain ⟨L, hL, hLD⟩ := hVdouble q hq e he p hp hn
        exact ⟨L e, L q, hL e (by simp), hL q (by simp), hLD e (by simp) q (by simp) hqe.symm⟩
      · exact (hij rfl).elim
      · obtain ⟨L, hL, hLD⟩ := hVdouble e he p hp q hq hn_epq
        exact ⟨L e, L p, hL e (by simp), hL p (by simp), hLD e (by simp) p (by simp) hep⟩
      · obtain ⟨L, hL, hLD⟩ := hVdouble q hq p hp e he hn_qpe
        exact ⟨L p, L q, hL p (by simp), hL q (by simp), hLD p (by simp) q (by simp) hqp.symm⟩
      · obtain ⟨L, hL, hLD⟩ := hVdouble e he p hp q hq hn_epq
        exact ⟨L p, L e, hL p (by simp), hL e (by simp), hLD p (by simp) e (by simp) hep.symm⟩
      · exact (hij rfl).elim
    have hU_triple : ∃ L : Fin 3 → Finset (Fin G.n),
        (∀ i : Fin 3, L i ⊆ U ∪ T ∧ L i ∩ T = {p_fn i, q_fn i} ∧
          ∀ x ∈ L i, ∀ y ∈ L i, Within G.graph (fun z => z ∈ L i) x y) ∧
        ∀ i j : Fin 3, i ≠ j → Disjoint (L i) (L j) := by
      obtain ⟨L, hL, hLD⟩ := htriple
      refine ⟨fun i => if i.val = 0 then L q else if i.val = 1 then L e else L p, ?_, ?_⟩
      · intro i
        rcases hfin3 i with rfl | rfl | rfl
        · exact hL q (by simp)
        · exact hL e (by simp)
        · exact hL p (by simp)
      · intro i j hij
        rcases hfin3 i with rfl | rfl | rfl <;> rcases hfin3 j with rfl | rfl | rfl
        · exact (hij rfl).elim
        · exact hLD q (by simp) e (by simp) hqe
        · exact hLD q (by simp) p (by simp) hqp
        · exact hLD e (by simp) q (by simp) hqe.symm
        · exact (hij rfl).elim
        · exact hLD e (by simp) p (by simp) hep
        · exact hLD p (by simp) q (by simp) hqp.symm
        · exact hLD p (by simp) e (by simp) hep.symm
        · exact (hij rfl).elim
    exact PaperFour.ExchangeTripleLinkCloseCriticalSix.exchange_triple_link_close_critical_six
      G U V T p_fn q_fn hcrit hUV hUVT hcard hUconn hUadj hind hnodup_fn hpair_ok
      hV_pairs hU_triple
  have hsep' : G.Separated B A := by
    refine ⟨hsep.1.symm, ?_⟩
    intro b hb a ha h
    exact hsep.2 a ha b hb h.symm
  have hpart' (x : Fin G.n) : x ∈ T ↔ x ∉ B ∧ x ∉ A :=
    (hpart x).trans and_comm
  have hnoA := hclose A B hsep hpart hAT hBT (by simp) (by simp)
  have hnoB := hclose B A hsep' hpart' hBT hAT (by simp) (by simp)
  have hno : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
      ¬ linked A {q,e,p} ∧ ¬ linked B {q,e,p} := by
    intro q hq e he p hp hn
    exact ⟨hnoA q hq e he p hp hn, hnoB q hq e he p hp hn⟩
  obtain ⟨X, Y, horient, hexchange⟩ :=
    PaperFour.FamilyOneExchangeFromCanonicalCarriers.family_one_exchange_from_canonical_carriers
      G A B T t E hcrit hsep hpart ht hrange hind hEdges hE hdouble hno
  refine ⟨X, Y, horient, ?_⟩
  intro q hq e he p hp hn
  have hd := hdouble q hq e he p hp hn
  have ht' := hno q hq e he p hp hn
  obtain ⟨hx, hy, hnot⟩ := hexchange q hq e he p hp hn
  rcases horient with ⟨hX, hY⟩ | ⟨hX, hY⟩
  · exact ⟨hY.symm ▸ hd.2, hX.symm ▸ ht'.1, hY.symm ▸ ht'.2, hx, hy, hnot⟩
  · exact ⟨hY.symm ▸ hd.1, hX.symm ▸ ht'.2, hY.symm ▸ ht'.1, hx, hy, hnot⟩

end PaperFour.FamilyOneOrientedExchangeFromOmittedTriple

#print axioms PaperFour.FamilyOneOrientedExchangeFromOmittedTriple.family_one_oriented_exchange_from_omitted_triple
