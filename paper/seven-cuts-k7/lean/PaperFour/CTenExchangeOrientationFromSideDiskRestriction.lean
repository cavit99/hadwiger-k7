import PaperFour.BipartiteCompletionDoubleLinks
import PaperFour.ExchangeTripleLinkCloseCriticalSix
import PaperFour.ExchangeOwnersFromSideLinkages
import PaperFour.CutExchangeDecode
import PaperFour.WalkCompleteC10

namespace PaperFour.CTenExchangeOrientationFromSideDiskRestriction
open C21 C21.Graph Finset
open scoped Classical
theorem cten_exchange_orientation_from_side_disk_restriction : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → G.Separated A B → T.card = 7 → (∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, t i = z) → (∀ U ∈ [A,B], (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v) ∧ (∀ z ∈ T, ∃ u ∈ U, G.graph.Adj z u)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); (∀ U ∈ [A,B], ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked U {(a,b),(c,d)} → ¬ G.graph.Adj (t i) (t j) → ∀ h ∈ ([a,b,c,d] : List (Fin 7)), G.graph.Adj (t k) (t h)) → let owns := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → g x ≠ g y) ∧ (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ m)); ∃ X Y : Finset (Fin G.n), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧ (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ g : Fin G.n → Fin 6, owns X {q,e} g) ∧ ¬ linked X {q,e,p}) := by
  intro G A B T t critical hAB hT hpart ht henum hside hind E hE linked hdisk owns
  let K := Fin 7 × Fin 7
  let key (i j : Fin 7) : K := if i < j then (i,j) else (j,i)
  let carrier (U X : Finset (Fin G.n)) (e : K) :=
    X ⊆ U ∪ T ∧ X ∩ T = {t e.1,t e.2} ∧
      ∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y
  let two (U : Finset (Fin G.n)) (a b c d : Fin 7) :=
    ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧
      t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧
      X ⊆ insert (t a) (insert (t b) U) ∧
      Y ⊆ insert (t c) (insert (t d) U) ∧
      (∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) ∧
      (∀ x ∈ Y, ∀ y ∈ Y, Within G.graph (fun z => z ∈ Y) x y)
  have terminals (i : Fin 7) : t i ∈ T := (henum _).mpr ⟨i, rfl⟩
  have outside (U : Finset (Fin G.n)) (hU : U ∈ [A,B]) ⦃x⦄
      (hx : x ∈ U) : x ∉ T := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with h | h
    · exact fun hxt => ((hpart x).mp hxt).1 (h ▸ hx)
    · exact fun hxt => ((hpart x).mp hxt).2 (h ▸ hx)
  have toTwo (U : Finset (Fin G.n)) (a b c d : Fin 7)
      (hne : (a,b) ≠ (c,d)) (hl : linked U {(a,b),(c,d)}) : two U a b c d := by
    obtain ⟨L,hL,hD⟩ := hl
    have get (e : K) (he : e ∈ ({(a,b),(c,d)} : Finset K)) :
        t e.1 ∈ L e ∧ t e.2 ∈ L e ∧ L e ⊆ insert (t e.1) (insert (t e.2) U) := by
      obtain ⟨hu,hi,_⟩ := hL e he
      have hx : t e.1 ∈ L e ∩ T := by rw [hi]; simp
      have hy : t e.2 ∈ L e ∩ T := by rw [hi]; simp
      refine ⟨(Finset.mem_inter.mp hx).1, (Finset.mem_inter.mp hy).1, ?_⟩
      intro z hz
      rcases Finset.mem_union.mp (hu hz) with hzU | hzT
      · simp [hzU]
      · have hz' : z ∈ L e ∩ T := Finset.mem_inter.mpr ⟨hz,hzT⟩
        rw [hi] at hz'
        exact Finset.mem_insert.mpr ((Finset.mem_insert.mp hz').imp id
          (fun hz'' => Finset.mem_insert.mpr (.inl (Finset.mem_singleton.mp hz''))))
    have hab : (a,b) ∈ ({(a,b),(c,d)} : Finset K) := by simp
    have hcd : (c,d) ∈ ({(a,b),(c,d)} : Finset K) := by simp
    obtain ⟨ha,hb,hX⟩ := get _ hab
    obtain ⟨hc,hd,hY⟩ := get _ hcd
    exact ⟨L (a,b), L (c,d), hD _ hab _ hcd hne, ha,hb,hc,hd,hX,hY,
      (hL _ hab).2.2, (hL _ hcd).2.2⟩
  have makeCarrier (U X : Finset (Fin G.n)) (hU : U ∈ [A,B]) (a b : Fin 7)
      (ha : t a ∈ X) (hb : t b ∈ X) (hsub : X ⊆ insert (t a) (insert (t b) U))
      (hconn : ∀ x ∈ X, ∀ y ∈ X, Within G.graph (fun z => z ∈ X) x y) :
      carrier U X (key a b) := by
    have hi : X ∩ T = ({t a,t b} : Finset (Fin G.n)) := by
      ext x
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hx,hxt⟩
        rcases Finset.mem_insert.mp (hsub hx) with h | h
        · exact .inl h
        · rcases Finset.mem_insert.mp h with h' | h'
          · exact .inr h'
          · exact (outside U hU h' hxt).elim
      · rintro (h | h)
        · rw [h]
          exact ⟨ha, terminals a⟩
        · rw [h]
          exact ⟨hb, terminals b⟩
    refine ⟨?_, ?_, hconn⟩
    · intro x hx
      rcases Finset.mem_insert.mp (hsub hx) with h | h
      · exact Finset.mem_union.mpr (.inr (h.symm ▸ terminals a))
      · rcases Finset.mem_insert.mp h with h' | h'
        · exact Finset.mem_union.mpr (.inr (h'.symm ▸ terminals b))
        · exact Finset.mem_union.mpr (.inl h')
    · rw [hi]
      by_cases hab : a < b <;> ext x <;> simp [key, hab, or_comm]
  have fromCarriers (U X Y : Finset (Fin G.n)) (e p : K) (hne : e ≠ p)
      (hX : carrier U X e) (hY : carrier U Y p) (hD : Disjoint X Y) :
      linked U {e,p} := by
    refine ⟨fun z => if z = e then X else Y, ?_, ?_⟩
    · intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with h | h
      · subst z
        simpa using hX
      · subst z
        simpa [hne.symm] using hY
    · intro z hz v hv h
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz hv
      rcases hz with hz | hz <;> rcases hv with hv | hv <;> subst z <;> subst v
      · exact (h rfl).elim
      · simpa [hne.symm] using hD
      · simpa [hne.symm] using hD.symm
      · exact (h rfl).elim
  let r (i : Fin 3) : Fin 7 := if i = 0 then 6 else if i = 1 then 5 else 0
  let s (j : Fin 4) : Fin 7 := if j = 0 then 4 else if j = 1 then 1 else if j = 2 then 2 else 3
  let N (i : Fin 3) : Finset (Fin 4) :=
    if i = 0 then {0,1,2} else if i = 1 then {0,1,3} else {0,2,3}
  let f (a b : Fin 7) : Bool := decide (key a b ∈ E)
  have hr : Function.Injective r := by decide
  have hs : Function.Injective s := by decide
  have hrs : ∀ i j, r i ≠ s j := by decide
  have hN : ∀ i j, f (r i) (s j) = true ↔ j ∈ N i := by decide
  have coords : ∀ e ∈ E, ∃ i j, j ∈ N i ∧ key (r i) (s j) = e := by decide
  have leftSub (a b : Fin 7) : [a].Sublist [(key a b).1,(key a b).2] := by
    by_cases h : a < b
    · simpa only [key, h, ↓reduceIte] using
        (List.Sublist.cons_cons a (List.Sublist.cons b (List.Sublist.refl ([] : List (Fin 7)))))
    · simpa only [key, h, ↓reduceIte] using (List.Sublist.cons b (List.Sublist.refl [a]))
  have rightSub (a b : Fin 7) : [b].Sublist [(key a b).1,(key a b).2] := by
    by_cases h : a < b
    · simpa only [key, h, ↓reduceIte] using (List.Sublist.cons a (List.Sublist.refl [b]))
    · simpa only [key, h, ↓reduceIte] using
        (List.Sublist.cons_cons b (List.Sublist.cons a (List.Sublist.refl ([] : List (Fin 7)))))
  have subNodup {l m : List (Fin 7)} (h : l.Sublist m) (hn : m.Nodup) : l.Nodup :=
    h.nodup hn
  have distinctCoords (a b c : Fin 3) (j k l : Fin 4)
      (hn : [(key (r a) (s j)).1,(key (r a) (s j)).2,
             (key (r b) (s k)).1,(key (r b) (s k)).2,
             (key (r c) (s l)).1,(key (r c) (s l)).2].Nodup) :
      [a,b,c].Nodup ∧ [j,k,l].Nodup := by
    have hrow : [r a,r b,r c].Nodup :=
      subNodup ((leftSub (r a) (s j)).append
        ((leftSub (r b) (s k)).append (leftSub (r c) (s l)))) hn
    have hcol : [s j,s k,s l].Nodup :=
      subNodup ((rightSub (r a) (s j)).append
        ((rightSub (r b) (s k)).append (rightSub (r c) (s l)))) hn
    exact ⟨by simpa [List.nodup_cons, hr.eq_iff] using hrow,
      by simpa [List.nodup_cons, hs.eq_iff] using hcol⟩
  have hf (a b : Fin 7) (h : a ≠ b) :
      f a b = true ↔ ¬ G.graph.Adj (t a) (t b) := by
    by_cases hab : a < b
    · simp [f, key, hab, hE]
    · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hab) h.symm
      simp [f, key, hab, hba, hE, G.graph.adj_comm]
  have disk (U : Finset (Fin G.n)) (hU : U ∈ [A,B]) (a b c d i j k : Fin 7)
      (hn : [a,b,c,d,i,j,k].Nodup) (hno : ¬ two U a b c d) (hij : f i j = true) :
      [a,b,c,d].any (f k) = false := by
    have hac : (a,b) ≠ (c,d) := by
      intro h
      have h' := congrArg Prod.fst h
      change a = c at h'
      subst c
      simp [List.nodup_cons] at hn
    have hij' : i ≠ j := by
      intro h
      subst j
      simp [List.nodup_cons] at hn
    have ha := hdisk U hU a b c d i j k hn
      (fun hl => hno (toTwo U a b c d hac hl)) ((hf i j hij').mp hij)
    cases hh : [a,b,c,d].any (f k) with
    | false => rfl
    | true =>
      obtain ⟨x,hx,hfx⟩ := List.any_eq_true.mp hh
      have hkx : k ≠ x := by
        intro h
        subst x
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with h | h | h | h <;> subst k <;> simp [List.nodup_cons] at hn
      exact (((hf k x hkx).mp hfx) (ha x hx)).elim
  have differentKeys (q e p : K) (hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) :
      q ≠ e ∧ q ≠ p ∧ e ≠ p := by
    refine ⟨?_, ?_, ?_⟩
    · intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
    · intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
    · intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
  have pairLink (U : Finset (Fin G.n)) (hU : U ∈ [A,B])
      (q e p : K) (hq : q ∈ E) (he : e ∈ E) (hp : p ∈ E)
      (hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) : linked U {q,e} := by
    obtain ⟨a,j,hj,ha⟩ := coords q hq
    obtain ⟨b,k,hk,hb⟩ := coords e he
    obtain ⟨c,l,hl,hc⟩ := coords p hp
    have hnd := distinctCoords a b c j k l (by simpa only [ha,hb,hc] using hn)
    have htwo : two U (r a) (s j) (r b) (s k) :=
      BipartiteCompletionDoubleLinks.bipartite_completion_double_links
        G t U r s f N hr hs hrs hf hN (by decide) (disk U hU)
        a b c j k l hnd.1 hnd.2 hj hk hl
    obtain ⟨X,Y,hD,hxa,hxb,hyc,hyd,hX,hY,hXC,hYC⟩ := htwo
    have hCX := makeCarrier U X hU (r a) (s j) hxa hxb hX hXC
    have hCY := makeCarrier U Y hU (r b) (s k) hyc hyd hY hYC
    rw [ha] at hCX
    rw [hb] at hCY
    exact fromCarriers U X Y q e (differentKeys q e p hn).1 hCX hCY hD
  let w : List (List K) :=
    [[(0,2),(1,5),(4,6)], [(0,2),(3,5),(4,6)], [(0,2),(1,6),(3,5)],
     [(0,2),(1,6),(4,5)], [(0,3),(1,6),(4,5)], [(0,3),(2,6),(4,5)],
     [(0,3),(1,5),(2,6)], [(0,3),(1,5),(4,6)], [(0,3),(1,5),(2,6)],
     [(0,4),(1,5),(2,6)], [(0,4),(2,6),(3,5)], [(0,4),(1,6),(3,5)]]
  let S := (w.map List.toFinset).toFinset
  have complete : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → {q,e,p} ∈ S :=
    WalkCompleteC10.walk_complete_c10 w rfl
  have walkTriple : ∀ l ∈ w,
      let q := l.headD (0,0)
      let e := l.tail.headD (0,0)
      let p := l.tail.tail.headD (0,0)
      l = [q,e,p] ∧ q ∈ E ∧ e ∈ E ∧ p ∈ E ∧ [q.1,q.2,e.1,e.2,p.1,p.2].Nodup := by
    intro l hl
    simp only [w, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with h | h | h | h | h | h | h | h | h | h | h | h <;> subst l <;> decide
  have triples (m : Finset K) (hm : m ∈ S) :
      ∃ q e p : K, m = {q,e,p} ∧ q ∈ E ∧ e ∈ E ∧ p ∈ E ∧
        [q.1,q.2,e.1,e.2,p.1,p.2].Nodup := by
    change m ∈ (w.map List.toFinset).toFinset at hm
    obtain ⟨l,hl,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
    let q := l.headD (0,0)
    let e := l.tail.headD (0,0)
    let p := l.tail.tail.headD (0,0)
    have hdata : l = [q,e,p] ∧ q ∈ E ∧ e ∈ E ∧ p ∈ E ∧
        [q.1,q.2,e.1,e.2,p.1,p.2].Nodup := walkTriple l hl
    obtain ⟨hl',hq,he,hp,hn⟩ := hdata
    exact ⟨q,e,p,heq.symm.trans ((congrArg List.toFinset hl').trans (by simp)),
      hq,he,hp,hn⟩
  have flipLink (U : Finset (Fin G.n)) (a b : K) (h : linked U {a,b}) :
      linked U {b,a} := by
    have heq : ({b,a} : Finset K) = {a,b} := by
      ext x
      simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
    rwa [heq]
  have allPairs (U : Finset (Fin G.n)) (hU : U ∈ [A,B])
      (m : Finset K) (hm : m ∈ S) (d : Finset K) (hd : d ⊆ m) (hdc : d.card = 2) :
      linked U d := by
    obtain ⟨q,e,hne,hde⟩ := Finset.card_eq_two.mp hdc
    subst d
    obtain ⟨a,b,c,heq,ha,hb,hc,hn⟩ := triples m hm
    have hab := pairLink U hU a b c ha hb hc hn
    have hac := pairLink U hU a c b ha hc hb (by
      simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ne_comm, and_assoc, and_left_comm,
        and_comm] using hn)
    have hbc := pairLink U hU b c a hb hc ha (by
      simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ne_comm, and_assoc, and_left_comm,
        and_comm] using hn)
    have hqm : q ∈ m := hd (by simp)
    have hem : e ∈ m := hd (by simp)
    rw [heq] at hqm hem
    simp only [Finset.mem_insert, Finset.mem_singleton] at hqm hem
    rcases hqm with hq | hq | hq <;> rcases hem with he | he | he <;>
      rw [hq,he] at hne ⊢
    · exact (hne rfl).elim
    · exact hab
    · exact hac
    · exact flipLink U a b hab
    · exact (hne rfl).elim
    · exact hbc
    · exact flipLink U a c hac
    · exact flipLink U b c hbc
    · exact (hne rfl).elim
  have noTriple (U V : Finset (Fin G.n)) (hU : U ∈ [A,B]) (hV : V ∈ [A,B])
      (hsep : G.Separated U V) (hpart' : ∀ z, z ∈ T ↔ z ∉ U ∧ z ∉ V)
      (m : Finset K) (hm : m ∈ S) : ¬ linked U m := by
    intro hlink
    obtain ⟨L,hL,hD⟩ := hlink
    obtain ⟨q,e,p,hme,hq,he,hp,hn⟩ := triples m hm
    obtain ⟨hqe,hqp,hep⟩ := differentKeys q e p hn
    let F (i : Fin 3) : K := if i = 0 then q else if i = 1 then e else p
    have hindex : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    have hFm (i : Fin 3) : F i ∈ m := by
      rw [hme]
      rcases hindex i with h | h | h <;> subst i <;> simp [F]
    have hFE (i : Fin 3) : F i ∈ E := by
      rcases hindex i with h | h | h <;> subst i
      · exact hq
      · exact he
      · exact hp
    have hFi : Function.Injective F := by
      intro i j h
      rcases hindex i with hi | hi | hi <;> rcases hindex j with hj | hj | hj <;>
        subst i <;> subst j
      all_goals first | rfl | exact (hqe h).elim | exact (hqe h.symm).elim |
        exact (hqp h).elim | exact (hqp h.symm).elim |
        exact (hep h).elim | exact (hep h.symm).elim
    let u (i : Fin 3) := t (F i).1
    let v (i : Fin 3) := t (F i).2
    have huv : (List.ofFn u ++ List.ofFn v).Nodup := by
      change [t q.1,t e.1,t p.1,t q.2,t e.2,t p.2].Nodup
      simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_true, ht.eq_iff, ne_comm, and_assoc,
        and_left_comm, and_comm] using hn
    have hends (i : Fin 3) :
        u i ∈ T ∧ v i ∈ T ∧ ¬ G.graph.Adj (u i) (v i) :=
      ⟨terminals _, terminals _, ((hE _ _).mp (hFE i)).2⟩
    have hopposite (i j : Fin 3) (hij : i ≠ j) :
        ∃ X Y, carrier V X (F i) ∧ carrier V Y (F j) ∧ Disjoint X Y := by
      have hne : F i ≠ F j := fun h => hij (hFi h)
      have hsub : ({F i,F j} : Finset K) ⊆ m := by
        intro z hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h
        · exact h.symm ▸ hFm i
        · exact h.symm ▸ hFm j
      obtain ⟨M,hM,hMD⟩ := allPairs V hV m hm {F i,F j} hsub (by simp [hne])
      exact ⟨M (F i), M (F j), hM _ (by simp), hM _ (by simp),
        hMD _ (by simp) _ (by simp) hne⟩
    exact ExchangeTripleLinkCloseCriticalSix.exchange_triple_link_close_critical_six
      G U V T u v critical hsep hpart' hT (hside U hU).1 (hside U hU).2 hind
      huv hends hopposite
      ⟨fun i => L (F i), fun i => hL _ (hFm i),
        fun i j hij => hD _ (hFm i) _ (hFm j) (fun h => hij (hFi h))⟩
  have hBA : G.Separated B A :=
    ⟨hAB.1.symm, fun b hb a ha h => hAB.2 a ha b hb h.symm⟩
  have neither (m : Finset K) (hm : m ∈ S) : ¬ linked A m ∧ ¬ linked B m :=
    ⟨noTriple A B (by simp) (by simp) hAB hpart m hm,
      noTriple B A (by simp) (by simp) hBA
        (fun z => (hpart z).trans and_comm) m hm⟩
  have cover :
      (E.all fun q => E.all fun e => E.all fun p =>
        !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup ||
          w.any fun x => x.contains q && x.contains e && x.contains p) = true := by
    apply List.all_eq_true.mpr
    intro q hq
    apply List.all_eq_true.mpr
    intro e he
    apply List.all_eq_true.mpr
    intro p hp
    by_cases hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup
    · have hm := complete q hq e he p hp hn
      change ({q,e,p} : Finset K) ∈ (w.map List.toFinset).toFinset at hm
      obtain ⟨l,hl,heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hm)
      have hql : q ∈ l := List.mem_toFinset.mp (by rw [heq]; simp)
      have hel : e ∈ l := List.mem_toFinset.mp (by rw [heq]; simp)
      have hpl : p ∈ l := List.mem_toFinset.mp (by rw [heq]; simp)
      have hany : (w.any fun x => x.contains q && x.contains e && x.contains p) = true :=
        List.any_eq_true.mpr ⟨l, hl, by simp [hql, hel, hpl]⟩
      rw [hany, Bool.or_true]
    · have hdec : decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup = false := decide_eq_false hn
      rw [hdec]
      rfl
  obtain ⟨X,Y,hXY,_,howns⟩ :=
    ExchangeOwnersFromSideLinkages.exchange_owners_from_side_linkages
      G A B T t E w critical hAB hpart ht henum hind hE
      (by decide) (by decide) (by decide) cover
      (fun m hm d hd hc =>
        ⟨allPairs A (by simp) m hm d hd hc, allPairs B (by simp) m hm d hd hc⟩)
      neither
  refine ⟨X,Y,hXY,?_⟩
  intro q hq e he p hp hn
  have hm := complete q hq e he p hp hn
  have hne := (differentKeys q e p hn).1
  have hc : ({q,e} : Finset K).card = 2 := by simp [hne]
  have hsub : ({q,e} : Finset K) ⊆ {q,e,p} := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    rcases hz with rfl | rfl <;> simp
  refine ⟨(howns {q,e} hc ⟨{q,e,p},hm,hsub⟩).2, ?_⟩
  rcases hXY with ⟨hX,_⟩ | ⟨hX,_⟩
  · rw [hX]
    exact (neither _ hm).1
  · rw [hX]
    exact (neither _ hm).2

end PaperFour.CTenExchangeOrientationFromSideDiskRestriction

#print axioms PaperFour.CTenExchangeOrientationFromSideDiskRestriction.cten_exchange_orientation_from_side_disk_restriction
