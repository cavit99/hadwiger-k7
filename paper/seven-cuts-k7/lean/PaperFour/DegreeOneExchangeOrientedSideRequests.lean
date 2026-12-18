import PaperFour.DegreeOneArrayCertifiedCarriers
import PaperFour.ExchangeOwnersFromSideLinkages
import PaperFour.CutExchangeDecode
import PaperFour.WalkCompleteC7
import PaperFour.WalkCompleteC9

namespace PaperFour.DegreeOneExchangeOrientedSideRequests
open C21 C21.Graph Finset
open scoped Classical
private def degreeOneWalkEdges (c7 : Bool) : List (Fin 7 × Fin 7) :=
  if c7 = true then
    [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
  else
    [(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]

private def degreeOneRegisteredWalk (c7 : Bool) : List (List (Fin 7 × Fin 7)) :=
  if c7 = true then
    [[(0,5),(1,2),(3,6)], [(0,5),(1,2),(4,6)], [(0,5),(1,3),(4,6)],
      [(0,5),(1,3),(2,6)], [(0,5),(1,4),(2,6)], [(0,5),(1,4),(3,6)]]
  else
    [[(0,2),(1,3),(4,6)], [(0,2),(1,3),(5,6)], [(0,2),(1,4),(5,6)],
      [(0,2),(1,4),(3,6)], [(0,2),(1,5),(3,6)], [(0,2),(1,5),(4,6)]]

private theorem degreeOneWalkChecks (c7 : Bool) :
    let E := degreeOneWalkEdges c7
    let w := degreeOneRegisteredWalk c7
    w ≠ [] ∧
      ((w.zip w.tail).all fun p =>
        (List.filter (fun e => p.2.contains e) p.1).length == 2) = true ∧
      (w.all fun x =>
        decide (x.length = 3 ∧ (List.flatMap (fun e => [e.1, e.2]) x).Nodup) &&
          x.all (fun e => E.contains e)) = true ∧
      (E.all fun q => E.all fun e => E.all fun p =>
        !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup ||
          w.any (fun x => x.contains q && x.contains e && x.contains p)) = true := by
  cases c7 <;> refine ⟨?_, ?_, ?_, ?_⟩ <;> decide

private theorem degreeOneWalkCarriers (c7 : Bool) :
    let E := degreeOneWalkEdges c7
    let S := (List.map List.toFinset (degreeOneRegisteredWalk c7)).toFinset
    (∀ m ∈ S, ∃ q ∈ m, ∃ e ∈ m, ∃ p ∈ m,
      q ∈ E ∧ e ∈ E ∧ p ∈ E ∧ [q.1,q.2,e.1,e.2,p.1,p.2].Nodup ∧
        m = {q,e,p}) ∧
    (∀ m ∈ S, ∀ q ∈ m, ∀ e ∈ m, q ≠ e → ∃ p ∈ m,
      q ∈ E ∧ e ∈ E ∧ p ∈ E ∧ [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) := by
  intro E S
  let N := fun (a b c : Fin 7 × Fin 7) => [a.1,a.2,b.1,b.2,c.1,c.2].Nodup
  have hrows : ∀ l ∈ degreeOneRegisteredWalk c7, ∃ a b c, l = [a,b,c] ∧
      a ∈ degreeOneWalkEdges c7 ∧ b ∈ degreeOneWalkEdges c7 ∧
      c ∈ degreeOneWalkEdges c7 ∧
      N a b c ∧ N a c b ∧ N b a c ∧ N b c a ∧ N c a b ∧ N c b a := by
    intro l hl
    cases c7 <;>
      simp only [degreeOneRegisteredWalk, Bool.false_eq_true, if_false, if_true,
        eq_self, List.mem_cons, List.not_mem_nil, or_false] at hl <;>
      rcases hl with h | h | h | h | h | h <;>
      subst l <;>
      refine ⟨_, _, _, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
      (try dsimp only [N]) <;> decide
  have hrepr : ∀ m ∈ S, ∃ a b c : Fin 7 × Fin 7, m = {a,b,c} ∧
      a ∈ E ∧ b ∈ E ∧ c ∈ E ∧
      N a b c ∧ N a c b ∧ N b a c ∧ N b c a ∧ N c a b ∧ N c b a := by
    intro m hm
    change m ∈ (List.map List.toFinset (degreeOneRegisteredWalk c7)).toFinset at hm
    obtain ⟨l, hl, hlm⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    obtain ⟨a, b, c, hlabc, ha, hb, hc, habc, hacb, hbac, hbca, hcab, hcba⟩ :=
      hrows l hl
    have hme : m = {a,b,c} := by
      rw [← hlm, hlabc] <;> ext z <;> simp
    exact ⟨a, b, c, hme, ha, hb, hc, habc, hacb, hbac, hbca, hcab, hcba⟩
  constructor
  · intro m hm
    obtain ⟨a, b, c, hme, ha, hb, hc, habc, _⟩ := hrepr m hm
    exact ⟨a, by simp [hme], b, by simp [hme], c, by simp [hme],
      ha, hb, hc, habc, hme⟩
  · intro m hm q hq e he hne
    obtain ⟨a, b, c, hme, ha, hb, hc, habc, hacb, hbac, hbca, hcab, hcba⟩ :=
      hrepr m hm
    rw [hme] at hq he ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq he
    rcases hq with hq | hq | hq <;> rcases he with he | he | he <;>
      subst q <;> subst e
    · exact (hne rfl).elim
    · exact ⟨c, by simp, ha, hb, hc, habc⟩
    · exact ⟨b, by simp, ha, hc, hb, hacb⟩
    · exact ⟨c, by simp, hb, ha, hc, hbac⟩
    · exact (hne rfl).elim
    · exact ⟨a, by simp, hb, hc, ha, hbca⟩
    · exact ⟨b, by simp, hc, ha, hb, hcab⟩
    · exact ⟨a, by simp, hc, hb, ha, hcba⟩
    · exact (hne rfl).elim
private theorem degreeOneWalkContains (c7 : Bool) :
    let E := degreeOneWalkEdges c7
    let w := degreeOneRegisteredWalk c7
    ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
      {q,e,p} ∈ (List.map List.toFinset w).toFinset := by
  cases c7
  · exact PaperFour.WalkCompleteC9.walk_complete_c9 (degreeOneRegisteredWalk false) rfl
  · exact PaperFour.WalkCompleteC7.walk_complete_c7 (degreeOneRegisteredWalk true) rfl

private theorem degreeOneWalkRequests (c7 : Bool) :
    let E := degreeOneWalkEdges c7
    let I : Finset (Fin 7) := if c7 = true then {2,3,4} else {3,4,5}
    let R : Finset (Fin 7) := if c7 = true then {1,6} else {1}
    let f : Fin 7 := if c7 = true then 5 else 2
    ∀ x ∈ R, ∀ j ∈ I,
      let q := if x < j then (x,j) else (j,x)
      let e : Fin 7 × Fin 7 := (0,f)
      ∃ p ∈ E, q ∈ E ∧ e ∈ E ∧ [q.1,q.2,e.1,e.2,p.1,p.2].Nodup := by
  cases c7
  · intro E I R f x hx j hj
    change x ∈ ({1} : Finset (Fin 7)) at hx
    change j ∈ ({3,4,5} : Finset (Fin 7)) at hj
    simp only [Finset.mem_singleton] at hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj
    subst x
    rcases hj with h | h | h <;> subst j
    · refine ⟨(4,6), ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [E, f]) <;> decide
    · refine ⟨(5,6), ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [E, f]) <;> decide
    · refine ⟨(3,6), ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [E, f]) <;> decide
  · intro E I R f x hx j hj
    change x ∈ ({1,6} : Finset (Fin 7)) at hx
    change j ∈ ({2,3,4} : Finset (Fin 7)) at hj
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hj
    rcases hx with h | h <;> subst x <;> rcases hj with h | h | h <;> subst j
    · refine ⟨(3,6), ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [E, f]) <;> decide
    · refine ⟨(4,6), ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [E, f]) <;> decide
    · refine ⟨(2,6), ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [E, f]) <;> decide
    · refine ⟨(1,3), ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [E, f]) <;> decide
    · refine ⟨(1,4), ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [E, f]) <;> decide
    · refine ⟨(1,2), ?_, ?_, ?_, ?_⟩ <;> (try dsimp only [E, f]) <;> decide

theorem degree_one_exchange_oriented_side_requests : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (c7 : Bool), SevenColour.CriticalAt 6 G → G.Separated A B → T.card = 7 → (∀ x : Fin G.n, x ∈ T ↔ x ∉ A ∧ x ∉ B) → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ U ∈ [A,B], (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v) ∧ (∀ x ∈ T, ∃ u ∈ U, G.graph.Adj x u)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E : List (Fin 7 × Fin 7) := if c7 = true then [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] else [(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]; (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); (∀ U ∈ [A,B], ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked U {(a,b),(c,d)} → ¬ G.graph.Adj (t i) (t j) → ∀ h ∈ ([a,b,c,d] : List (Fin 7)), G.graph.Adj (t k) (t h)) → let owns := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ u ∈ U ∪ T, ∀ v ∈ U ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)); let I : Finset (Fin 7) := if c7 = true then {2,3,4} else {3,4,5}; let R : Finset (Fin 7) := if c7 = true then {1,6} else {1}; let f : Fin 7 := if c7 = true then 5 else 2; ∃ X Y : Finset (Fin G.n), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧ (∀ x ∈ R, ∀ j ∈ I, linked Y {if x < j then (x,j) else (j,x), (0,f)}) ∧ (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ g : Fin G.n → Fin 6, owns X {q,e} g) ∧ ¬ linked X {q,e,p}) := by
  intro G A B T t c7 hcrit hsep hcard hpart ht henum hconn hind
  intro E hE linked hobs owns I R f
  let w := degreeOneRegisteredWalk c7
  let S := (List.map List.toFinset w).toFinset
  have hcert : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
      linked A {q,e} ∧ linked B {q,e} ∧ ¬ linked A {q,e,p} ∧ ¬ linked B {q,e,p} :=
    PaperFour.DegreeOneArrayCertifiedCarriers.degree_one_array_certified_carriers
      G A B T t c7 hcrit hsep hcard hpart ht henum hconn hind hE hobs
  obtain ⟨hwne, hwzip, hwall, hwcover⟩ := degreeOneWalkChecks c7
  obtain ⟨htriples, hextend⟩ := degreeOneWalkCarriers c7
  have hpairs : ∀ m ∈ S, ∀ k ⊆ m, k.card = 2 → linked A k ∧ linked B k := by
    intro m hm k hkm hk
    obtain ⟨q, e, hqe, hke⟩ := Finset.card_eq_two.mp hk
    have hqm : q ∈ m := hkm (by rw [hke]; simp)
    have hem : e ∈ m := hkm (by rw [hke]; simp)
    obtain ⟨p, _, hq, he, hp, hn⟩ := hextend m hm q hqm e hem hqe
    obtain ⟨hA, hB, _, _⟩ := hcert q hq e he p hp hn
    rw [hke]
    exact ⟨hA, hB⟩
  have hnotriples : ∀ m ∈ S, ¬ linked A m ∧ ¬ linked B m := by
    intro m hm
    obtain ⟨q, _, e, _, p, _, hq, he, hp, hn, hme⟩ := htriples m hm
    rw [hme]
    exact (hcert q hq e he p hp hn).2.2
  obtain ⟨X, Y, hXY, _, hYowns⟩ :=
    PaperFour.ExchangeOwnersFromSideLinkages.exchange_owners_from_side_linkages
      G A B T t E w hcrit hsep hpart ht henum hind hE hwne hwzip hwall hwcover
      hpairs hnotriples
  refine ⟨X, Y, hXY, ?_, ?_⟩
  · intro x hx j hj
    obtain ⟨p, hp, hq, he, hn⟩ := degreeOneWalkRequests c7 x hx j hj
    obtain ⟨hA, hB, _, _⟩ := hcert _ hq _ he p hp hn
    rcases hXY with ⟨_, hY⟩ | ⟨_, hY⟩
    · rw [hY]
      exact hB
    · rw [hY]
      exact hA
  · intro q hq e he p hp hn
    have hqe : q ≠ e := by
      intro h
      exact (List.nodup_cons.mp hn).1 (by simp [h])
    have hpairCard : ({q,e} : Finset (Fin 7 × Fin 7)).card = 2 := by
      have hnot : q ∉ ({e} : Finset (Fin 7 × Fin 7)) := by simpa using hqe
      rw [Finset.card_insert_of_notMem hnot, Finset.card_singleton]
    have hmem : {q,e,p} ∈ S := degreeOneWalkContains c7 q hq e he p hp hn
    have hsub : ({q,e} : Finset (Fin 7 × Fin 7)) ⊆ {q,e,p} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      exact hz.elim Or.inl (fun h => Or.inr (Or.inl h))
    refine ⟨(hYowns {q,e} hpairCard ⟨{q,e,p}, hmem, hsub⟩).2, ?_⟩
    obtain ⟨_, _, hA, hB⟩ := hcert q hq e he p hp hn
    rcases hXY with ⟨hX, _⟩ | ⟨hX, _⟩
    · rw [hX]
      exact hA
    · rw [hX]
      exact hB

end PaperFour.DegreeOneExchangeOrientedSideRequests

#print axioms PaperFour.DegreeOneExchangeOrientedSideRequests.degree_one_exchange_oriented_side_requests
