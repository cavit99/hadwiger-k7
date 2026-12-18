import PaperFour.ExchangeOwnersFromSideLinkages
import PaperFour.WalkCompleteC1
import PaperFour.WalkCompleteC2
import PaperFour.WalkCompleteC3
import PaperFour.WalkCompleteC4
import PaperFour.WalkCompleteC5
import PaperFour.WalkCompleteC6

namespace PaperFour.FamilyOneExchangeFromCanonicalCarriers
open C21 C21.Graph Finset
open scoped Classical
private theorem familyOne_replay (E : List (Fin 7 × Fin 7))
    (h : E ∈ ([[(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
      [(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
      [(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
      [(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
      [(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
      [(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)]] :
        List (List (Fin 7 × Fin 7)))) :
    ∃ w : List (List (Fin 7 × Fin 7)), w ≠ [] ∧
      ((w.zip w.tail).all fun p =>
        (p.1.filter (fun e => p.2.contains e)).length == 2) = true ∧
      (w.all fun x =>
        decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1, e.2])).Nodup) &&
          x.all (fun e => E.contains e)) = true ∧
      ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
        [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
          {q,e,p} ∈ (w.map List.toFinset).toFinset := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at h
  rcases h with h | h | h | h | h | h <;> subst E
  · refine ⟨[[(0,4),(1,2),(3,6)],[(0,4),(1,2),(5,6)],[(0,4),(1,3),(5,6)],
        [(0,4),(1,3),(2,6)],[(0,4),(1,5),(2,6)],[(0,4),(1,5),(3,6)],
        [(0,4),(1,5),(2,6)],[(0,4),(1,3),(2,6)],[(0,5),(1,3),(2,6)],
        [(0,5),(1,3),(4,6)],[(0,5),(1,2),(4,6)],[(0,5),(1,2),(3,6)],
        [(0,5),(1,4),(3,6)],[(0,5),(1,4),(2,6)]],
      by decide, by decide, by decide, ?_⟩
    exact WalkCompleteC1.walk_complete_c1 _ rfl
  · refine ⟨[[(0,2),(1,3),(4,6)],[(0,2),(1,3),(5,6)],[(0,2),(1,4),(5,6)],
        [(0,2),(1,4),(3,6)],[(0,2),(1,5),(3,6)],[(0,2),(1,5),(4,6)],
        [(0,2),(1,5),(3,6)],[(0,4),(1,5),(3,6)],[(0,4),(1,5),(2,6)],
        [(0,4),(1,3),(2,6)],[(0,4),(1,3),(5,6)],[(0,4),(1,3),(2,6)],
        [(0,5),(1,3),(2,6)],[(0,5),(1,3),(4,6)],[(0,5),(1,3),(2,6)],
        [(0,5),(1,4),(2,6)],[(0,5),(1,4),(3,6)]],
      by decide, by decide, by decide, ?_⟩
    exact WalkCompleteC2.walk_complete_c2 _ rfl
  · refine ⟨[[(0,4),(1,3),(2,6)],[(0,4),(1,3),(5,6)],[(0,4),(1,3),(2,6)],
        [(0,4),(1,5),(2,6)],[(0,4),(1,5),(3,6)],[(0,4),(1,5),(2,6)],
        [(0,4),(1,3),(2,6)],[(0,5),(1,3),(2,6)],[(0,5),(1,3),(4,6)],
        [(0,5),(1,3),(2,6)],[(0,5),(1,4),(2,6)],[(0,5),(1,4),(3,6)]],
      by decide, by decide, by decide, ?_⟩
    exact WalkCompleteC3.walk_complete_c3 _ rfl
  · refine ⟨[[(0,2),(1,3),(4,6)],[(0,2),(1,3),(5,6)],[(0,2),(1,4),(5,6)],
        [(0,2),(1,4),(3,6)],[(0,2),(1,5),(3,6)],[(0,2),(1,5),(4,6)],
        [(0,2),(1,5),(3,6)],[(0,2),(1,4),(3,6)],[(0,5),(1,4),(3,6)],
        [(0,5),(1,4),(2,6)],[(0,5),(1,3),(2,6)],[(0,5),(1,3),(4,6)]],
      by decide, by decide, by decide, ?_⟩
    exact WalkCompleteC4.walk_complete_c4 _ rfl
  · refine ⟨[[(0,3),(1,4),(2,6)],[(0,3),(1,4),(5,6)],[(0,3),(1,4),(2,6)],
        [(0,3),(1,5),(2,6)],[(0,3),(1,5),(4,6)],[(0,3),(1,5),(2,6)],
        [(0,3),(1,4),(2,6)],[(0,5),(1,4),(2,6)],[(0,5),(1,4),(3,6)]],
      by decide, by decide, by decide, ?_⟩
    exact WalkCompleteC5.walk_complete_c5 _ rfl
  · refine ⟨[[(0,1),(2,4),(3,6)],[(0,1),(2,4),(5,6)],[(1,3),(2,4),(5,6)],
        [(0,2),(1,3),(5,6)],[(0,2),(1,3),(4,6)],[(1,3),(2,5),(4,6)],
        [(0,1),(2,5),(4,6)],[(0,1),(2,5),(3,6)]],
      by decide, by decide, by decide, ?_⟩
    exact WalkCompleteC6.walk_complete_c6 _ rfl

private theorem familyOne_entry {E : List (Fin 7 × Fin 7)}
    {w : List (List (Fin 7 × Fin 7))}
    (hgood : (w.all fun x =>
      decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1,e.2])).Nodup) &&
        x.all (fun e => E.contains e)) = true)
    {m : Finset (Fin 7 × Fin 7)} (hm : m ∈ (w.map List.toFinset).toFinset) :
    ∃ a ∈ E, ∃ b ∈ E, ∃ c ∈ E,
      [a.1,a.2,b.1,b.2,c.1,c.2].Nodup ∧ m = {a,b,c} := by
  obtain ⟨l, hl, hEq⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
  simp only [List.all_eq_true, Bool.and_eq_true, decide_eq_true_eq,
    List.contains_iff_mem] at hgood
  obtain ⟨⟨hlen, hn⟩, hE⟩ := hgood l hl
  rcases l with _ | ⟨a, l⟩
  · simp at hlen
  rcases l with _ | ⟨b, l⟩
  · simp at hlen
  rcases l with _ | ⟨c, l⟩
  · simp at hlen
  rcases l with _ | ⟨d, l⟩
  · refine ⟨a, hE a (by simp), b, hE b (by simp), c, hE c (by simp), hn, ?_⟩
    rw [← hEq]
    ext z
    simp
  · simp only [List.length_cons] at hlen
    omega

private theorem familyOne_third {a b c q e : Fin 7 × Fin 7}
    (hn : [a.1,a.2,b.1,b.2,c.1,c.2].Nodup)
    (hq : q ∈ ({a,b,c} : Finset (Fin 7 × Fin 7)))
    (he : e ∈ ({a,b,c} : Finset (Fin 7 × Fin 7))) (hne : q ≠ e) :
    ∃ p ∈ ({a,b,c} : Finset (Fin 7 × Fin 7)), [q.1,q.2,e.1,e.2,p.1,p.2].Nodup := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hq he
  rcases hq with h | h | h <;> rcases he with k | k | k <;> subst q <;> subst e
  all_goals
    first
    | exact (hne rfl).elim
    | exact ⟨a, by simp, by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, eq_comm]
          at hn ⊢
        tauto⟩
    | exact ⟨b, by simp, by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, eq_comm]
          at hn ⊢
        tauto⟩
    | exact ⟨c, by simp, by
        simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, eq_comm]
          at hn ⊢
        tauto⟩

theorem family_one_exchange_from_canonical_carriers : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ x, x ∈ T ↔ x ∉ A ∧ x ∉ B) → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → E ∈ ([[(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],[(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)]] : List (List (Fin 7 × Fin 7))) → let Pair := Fin 7 × Fin 7; let linked := fun (U : Finset (Fin G.n)) (m : Finset Pair) => ∃ L : Pair → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ ∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); let owns := fun (U : Finset (Fin G.n)) (m : Finset Pair) => ∃ f : Fin G.n → Fin 6, (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → linked A {q,e} ∧ linked B {q,e}) → (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ linked A {q,e,p} ∧ ¬ linked B {q,e,p}) → ∃ X Y : Finset (Fin G.n), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧ ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → owns X {q,e,p} ∧ owns Y {q,e} ∧ ¬ owns X {q,e} := by
  intro G A B T t E hcrit hsep hT ht hrange hind hE hfamily
  dsimp only
  intro hdouble htriple
  obtain ⟨w, hw, hzip, hgood, hcomplete⟩ := familyOne_replay E hfamily
  have hcover : (E.all fun q => E.all fun e => E.all fun p =>
      !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup ||
        w.any (fun x => x.contains q && x.contains e && x.contains p)) = true := by
    simp only [List.all_eq_true]
    intro q hq e he p hp
    by_cases hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup
    · obtain ⟨l, hl, hEq⟩ :=
        List.mem_map.mp (List.mem_toFinset.mp (hcomplete q hq e he p hp hn))
      have hmem : ∀ z ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), z ∈ l := by
        intro z hz
        apply List.mem_toFinset.mp
        rw [hEq]
        exact hz
      have hq' := hmem q (by simp)
      have he' := hmem e (by simp)
      have hp' := hmem p (by simp)
      have hany : (w.any fun x => x.contains q && x.contains e && x.contains p) = true := by
        simp only [List.any_eq_true]
        refine ⟨l, hl, ?_⟩
        simp only [Bool.and_eq_true, List.contains_iff_mem]
        tauto
      rw [hany] <;> cases (decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) <;> rfl
    · simp [hn]
  have hexchange := ExchangeOwnersFromSideLinkages.exchange_owners_from_side_linkages
    G A B T t E w hcrit hsep hT ht hrange hind hE hw hzip hgood hcover
  obtain ⟨X, Y, hXY, howns, hdoubles⟩ := hexchange (by
    intro m hm D hsub hcard
    obtain ⟨a, ha, b, hb, c, hc, hn, hmEq⟩ := familyOne_entry hgood hm
    obtain ⟨q, e, hne, hD⟩ := Finset.card_eq_two.mp hcard
    subst D
    have hsub' : ({q,e} : Finset (Fin 7 × Fin 7)) ⊆ {a,b,c} := by
      rw [← hmEq]
      exact hsub
    have hq := hsub' (show q ∈ ({q,e} : Finset (Fin 7 × Fin 7)) by simp)
    have he := hsub' (show e ∈ ({q,e} : Finset (Fin 7 × Fin 7)) by simp)
    obtain ⟨p, hp, hn'⟩ := familyOne_third hn hq he hne
    have hmem : ∀ z ∈ ({a,b,c} : Finset (Fin 7 × Fin 7)), z ∈ E := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with hz | hz | hz <;> rw [hz] <;> assumption
    exact hdouble q (hmem q hq) e (hmem e he) p (hmem p hp) hn') (by
    intro m hm
    obtain ⟨a, ha, b, hb, c, hc, hn, hmEq⟩ := familyOne_entry hgood hm
    rw [hmEq]
    exact htriple a ha b hb c hc hn)
  refine ⟨X, Y, hXY, ?_⟩
  intro q hq e he p hp hn
  have hm := hcomplete q hq e he p hp hn
  have hne : q ≠ e := by
    intro h
    subst e
    exact (List.nodup_cons.mp hn).1 (by simp)
  have hcard : ({q,e} : Finset (Fin 7 × Fin 7)).card = 2 :=
    Finset.card_eq_two.mpr ⟨q, e, hne, rfl⟩
  have hsub : ({q,e} : Finset (Fin 7 × Fin 7)) ⊆ {q,e,p} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    tauto
  obtain ⟨hy, hx⟩ := hdoubles {q,e} hcard ⟨{q,e,p}, hm, hsub⟩
  exact ⟨howns {q,e,p} hm, hy, hx⟩

end PaperFour.FamilyOneExchangeFromCanonicalCarriers

#print axioms PaperFour.FamilyOneExchangeFromCanonicalCarriers.family_one_exchange_from_canonical_carriers
