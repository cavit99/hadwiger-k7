import PaperFour.BipartiteCompletionDoubleLinks
import PaperFour.ExchangeTripleLinkCloseCriticalSix

namespace PaperFour.DegreeOneArrayCertifiedCarriers
open C21 C21.Graph Finset
open scoped Classical
private def degreeOneEdges (c : Bool) : List (Fin 7 × Fin 7) :=
  if c = true then [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]
  else [(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]

private def degreeOneRows : Fin 3 → Fin 7 := ![0,1,6]

private def degreeOneCols (c : Bool) : Fin 4 → Fin 7 :=
  if c = true then ![5,2,3,4] else ![2,3,4,5]

private def degreeOneEntries (c : Bool) : Fin 3 → Finset (Fin 4) :=
  if c = true then ![{0},{0,1,2,3},{0,1,2,3}]
  else ![{0},{1,2,3},{0,1,2,3}]

private theorem degreeOneCross (c : Bool) (i : Fin 3) (j : Fin 4) :
    ((degreeOneRows i, degreeOneCols c j) ∈ degreeOneEdges c ∨
      (degreeOneCols c j, degreeOneRows i) ∈ degreeOneEdges c) ↔
      j ∈ degreeOneEntries c i := by
  cases c <;> fin_cases i <;> fin_cases j <;> decide

private theorem degreeOneRepresent (c : Bool) (e : Fin 7 × Fin 7)
    (he : e ∈ degreeOneEdges c) :
    ∃ i j, j ∈ degreeOneEntries c i ∧
      (e = (degreeOneRows i, degreeOneCols c j) ∨
        e = (degreeOneCols c j, degreeOneRows i)) := by
  cases c
  · simp [degreeOneEdges] at he
    rcases he with h | h | h | h | h | h | h | h <;> subst e <;> decide
  · simp [degreeOneEdges] at he
    rcases he with h | h | h | h | h | h | h | h | h <;> subst e <;> decide

private def degreeOneRaw (G : Graph) (t : Fin 7 → Fin G.n)
    (U : Finset (Fin G.n)) (a b c d : Fin 7) : Prop :=
  ∃ X Y, Disjoint X Y ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧
    X ⊆ insert (t a) (insert (t b) U) ∧
    Y ⊆ insert (t c) (insert (t d) U) ∧
    (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧
    (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v)

theorem degree_one_array_certified_carriers : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (c7 : Bool), SevenColour.CriticalAt 6 G → G.Separated A B → T.card = 7 → (∀ x : Fin G.n, x ∈ T ↔ x ∉ A ∧ x ∉ B) → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ U ∈ [A,B], (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v) ∧ (∀ x ∈ T, ∃ u ∈ U, G.graph.Adj x u)) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E : List (Fin 7 × Fin 7) := if c7 = true then [(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] else [(0,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)]; (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); (∀ U ∈ [A,B], ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ linked U {(a,b),(c,d)} → ¬ G.graph.Adj (t i) (t j) → ∀ h ∈ ([a,b,c,d] : List (Fin 7)), G.graph.Adj (t k) (t h)) → ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → linked A {q,e} ∧ linked B {q,e} ∧ ¬ linked A {q,e,p} ∧ ¬ linked B {q,e,p} := by
  intro G A B T t c7 hcrit hsep hcard hT ht htRange hSide hInd E hE linked hForce
  change ∀ i j : Fin 7, (i,j) ∈ degreeOneEdges c7 ↔
    i < j ∧ ¬ G.graph.Adj (t i) (t j) at hE
  have htT (i : Fin 7) : t i ∈ T := (htRange _).2 ⟨i,rfl⟩
  have hOutside (U : Finset (Fin G.n)) (hU : U ∈ [A,B])
      (z : Fin G.n) (hz : z ∈ T) : z ∉ U := by
    simp at hU
    rcases hU with h | h
    · rw [h]
      exact ((hT _).1 hz).1
    · rw [h]
      exact ((hT _).1 hz).2
  have hExact (U X : Finset (Fin G.n)) (hU : U ∈ [A,B]) (a b : Fin 7)
      (ha : t a ∈ X) (hb : t b ∈ X) (hX : X ⊆ insert (t a) (insert (t b) U)) :
      X ⊆ U ∪ T ∧ X ∩ T = {t a,t b} := by
    constructor
    · intro z hz
      have hs := hX hz
      simp only [Finset.mem_insert] at hs
      rw [Finset.mem_union]
      rcases hs with h | h | h
      · exact Or.inr (h.symm ▸ htT a)
      · exact Or.inr (h.symm ▸ htT b)
      · exact Or.inl h
    · ext z
      simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hzX,hzT⟩
        have hs := hX hzX
        simp only [Finset.mem_insert] at hs
        rcases hs with h | h | h
        · exact Or.inl h
        · exact Or.inr h
        · exact (hOutside U hU z hzT h).elim
      · rintro (h | h)
        · rw [h]
          exact ⟨ha,htT a⟩
        · rw [h]
          exact ⟨hb,htT b⟩
  have hBound (U X : Finset (Fin G.n)) (a b : Fin 7)
      (hX : X ⊆ U ∪ T) (hI : X ∩ T = {t a,t b}) :
      t a ∈ X ∧ t b ∈ X ∧ X ⊆ insert (t a) (insert (t b) U) := by
    have ha : t a ∈ X ∩ T := by rw [hI]; simp
    have hb : t b ∈ X ∩ T := by rw [hI]; simp
    refine ⟨(Finset.mem_inter.mp ha).1,(Finset.mem_inter.mp hb).1,?_⟩
    intro z hz
    rcases Finset.mem_union.mp (hX hz) with hzU | hzT
    · simp [hzU]
    · have hi := Finset.mem_inter.mpr ⟨hz,hzT⟩
      rw [hI] at hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_insert]
      exact hi.elim Or.inl (fun h => Or.inr (Or.inl h))
  have hUnpack (U : Finset (Fin G.n)) (a b c d : Fin 7)
      (hne : (a,b) ≠ (c,d)) (h : linked U {(a,b),(c,d)}) :
      degreeOneRaw G t U a b c d := by
    obtain ⟨L,hL,hD⟩ := h
    have hab : (a,b) ∈ ({(a,b),(c,d)} : Finset (Fin 7 × Fin 7)) := by simp
    have hcd : (c,d) ∈ ({(a,b),(c,d)} : Finset (Fin 7 × Fin 7)) := by simp
    obtain ⟨hX,hXT,hCX⟩ := hL (a,b) hab
    obtain ⟨hY,hYT,hCY⟩ := hL (c,d) hcd
    obtain ⟨ha,hb,hXS⟩ := hBound U (L (a,b)) a b hX hXT
    obtain ⟨hc,hd,hYS⟩ := hBound U (L (c,d)) c d hY hYT
    exact ⟨L (a,b),L (c,d),hD (a,b) hab (c,d) hcd hne,ha,hb,hc,hd,hXS,hYS,hCX,hCY⟩
  have hPack (U : Finset (Fin G.n)) (hU : U ∈ [A,B]) (a b c d : Fin 7)
      (q e : Fin 7 × Fin 7) (hne : q ≠ e)
      (hq : ({t a,t b} : Finset (Fin G.n)) = {t q.1,t q.2})
      (he : ({t c,t d} : Finset (Fin G.n)) = {t e.1,t e.2})
      (h : degreeOneRaw G t U a b c d) : linked U {q,e} := by
    obtain ⟨X,Y,hD,ha,hb,hc,hd,hXS,hYS,hCX,hCY⟩ := h
    obtain ⟨hX,hXT⟩ := hExact U X hU a b ha hb hXS
    obtain ⟨hY,hYT⟩ := hExact U Y hU c d hc hd hYS
    let L : (Fin 7 × Fin 7) → Finset (Fin G.n) := fun w => if w = q then X else Y
    have hLq : L q = X := by simp [L]
    have hLe : L e = Y := by simp [L,hne.symm]
    refine ⟨L,?_,?_⟩
    · intro w hw
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw
      rcases hw with h | h
      · subst w
        rw [hLq]
        exact ⟨hX,hXT.trans hq,hCX⟩
      · subst w
        rw [hLe]
        exact ⟨hY,hYT.trans he,hCY⟩
    · intro w hw z hz hwz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hw hz
      rcases hw with h | h <;> rcases hz with h' | h' <;> subst w <;> subst z
      · exact (hwz rfl).elim
      · rw [hLq,hLe]
        exact hD
      · rw [hLe,hLq]
        exact hD.symm
      · exact (hwz rfl).elim
  let f : Fin 7 → Fin 7 → Bool := fun i j =>
    decide ((i,j) ∈ degreeOneEdges c7 ∨ (j,i) ∈ degreeOneEdges c7)
  have hf (i j : Fin 7) (hij : i ≠ j) :
      f i j = true ↔ ¬ G.graph.Adj (t i) (t j) := by
    simp only [f, decide_eq_true_eq, hE]
    constructor
    · rintro (h | h)
      · exact h.2
      · exact fun hAdj => h.2 hAdj.symm
    · intro h
      rcases lt_or_gt_of_ne hij with hlt | hlt
      · exact Or.inl ⟨hlt,h⟩
      · exact Or.inr ⟨hlt,fun hAdj => h hAdj.symm⟩
  have hr : Function.Injective degreeOneRows := by
    change ∀ i j : Fin 3, degreeOneRows i = degreeOneRows j → i = j
    decide
  have hs : Function.Injective (degreeOneCols c7) := by
    change ∀ i j : Fin 4, degreeOneCols c7 i = degreeOneCols c7 j → i = j
    cases c7 <;> decide
  have hrs : ∀ (i : Fin 3) (j : Fin 4), degreeOneRows i ≠ degreeOneCols c7 j := by
    cases c7 <;> decide
  have hfN (i : Fin 3) (j : Fin 4) :
      f (degreeOneRows i) (degreeOneCols c7 j) = true ↔ j ∈ degreeOneEntries c7 i := by
    simpa only [f, decide_eq_true_eq] using degreeOneCross c7 i j
  have hArray (U : Finset (Fin G.n)) (hU : U ∈ [A,B]) :
      ∀ (a b c : Fin 3) (j k l : Fin 4), [a,b,c].Nodup → [j,k,l].Nodup →
        j ∈ degreeOneEntries c7 a → k ∈ degreeOneEntries c7 b →
        l ∈ degreeOneEntries c7 c →
        degreeOneRaw G t U (degreeOneRows a) (degreeOneCols c7 j)
          (degreeOneRows b) (degreeOneCols c7 k) := by
    refine BipartiteCompletionDoubleLinks.bipartite_completion_double_links
      G t U degreeOneRows (degreeOneCols c7) f (degreeOneEntries c7)
      hr hs hrs hf hfN (by cases c7 <;> decide) ?_
    intro a b c d i j k hn hNo hij
    have hn' := hn
    simp [List.nodup_cons, not_or] at hn'
    have hne : (a,b) ≠ (c,d) := by
      intro h
      have hac : a ≠ c := by tauto
      exact hac (congrArg Prod.fst h)
    have hij' : i ≠ j := by tauto
    have hAdj := hForce U hU a b c d i j k hn
      (fun h => hNo (hUnpack U a b c d hne h)) ((hf i j hij').1 hij)
    have hFalse (v : Fin 7) (hv : v ∈ [a,b,c,d]) : f k v = false := by
      have hkv : k ≠ v := by
        simp at hv
        rcases hv with h | h | h | h <;> subst v <;> apply Ne.symm <;> tauto
      cases hvf : f k v with
      | false => rfl
      | true => exact (((hf k v hkv).1 hvf) (hAdj v hv)).elim
    simp [hFalse a (by simp), hFalse b (by simp), hFalse c (by simp), hFalse d (by simp)]
  intro q hq e he p hp hn
  let m : Fin 3 → Fin 7 × Fin 7 := ![q,e,p]
  have hm (i : Fin 3) : m i ∈ degreeOneEdges c7 := by
    fin_cases i
    · exact hq
    · exact he
    · exact hp
  have hDistinct {i j : Fin 3} (hij : i ≠ j) {x y : Fin 7}
      (hx : x = (m i).1 ∨ x = (m i).2) (hy : y = (m j).1 ∨ y = (m j).2) :
      x ≠ y := by
    have hn' := hn
    simp [List.nodup_cons, not_or] at hn'
    fin_cases i <;> fin_cases j <;> simp [m] at hij hx hy
    all_goals
      rcases hx with h | h <;> rcases hy with h' | h' <;> rw [h,h'] <;>
        first | tauto | (apply Ne.symm; tauto)
  have hmNe {i j : Fin 3} (hij : i ≠ j) : m i ≠ m j := by
    intro h
    exact hDistinct hij (Or.inl rfl) (Or.inl rfl) (congrArg Prod.fst h)
  choose row col hEntry hOrder using fun i => degreeOneRepresent c7 (m i) (hm i)
  have hRow (i : Fin 3) :
      degreeOneRows (row i) = (m i).1 ∨ degreeOneRows (row i) = (m i).2 := by
    rcases hOrder i with h | h
    · exact Or.inl (congrArg Prod.fst h).symm
    · exact Or.inr (congrArg Prod.snd h).symm
  have hCol (i : Fin 3) :
      degreeOneCols c7 (col i) = (m i).1 ∨ degreeOneCols c7 (col i) = (m i).2 := by
    rcases hOrder i with h | h
    · exact Or.inr (congrArg Prod.snd h).symm
    · exact Or.inl (congrArg Prod.fst h).symm
  have hri : Function.Injective row := by
    intro i j h
    by_contra hne
    exact hDistinct hne (hRow i) (hRow j) (congrArg degreeOneRows h)
  have hci : Function.Injective col := by
    intro i j h
    by_contra hne
    exact hDistinct hne (hCol i) (hCol j) (congrArg (degreeOneCols c7) h)
  have hTerm (i : Fin 3) :
      ({t (degreeOneRows (row i)), t (degreeOneCols c7 (col i))} : Finset (Fin G.n)) =
        {t (m i).1,t (m i).2} := by
    rcases hOrder i with h | h
    · rw [h]
    · rw [h]
      ext z
      simp [or_comm]
  have hThird : ∀ i j : Fin 3, i ≠ j → ∃ k : Fin 3, i ≠ k ∧ j ≠ k := by decide
  have hDouble (U : Finset (Fin G.n)) (hU : U ∈ [A,B])
      (i j : Fin 3) (hij : i ≠ j) : linked U {m i,m j} := by
    obtain ⟨k,hik,hjk⟩ := hThird i j hij
    have hnr : [row i,row j,row k].Nodup := by
      simp [List.nodup_cons, hri.ne hij, hri.ne hik, hri.ne hjk]
    have hnc : [col i,col j,col k].Nodup := by
      simp [List.nodup_cons, hci.ne hij, hci.ne hik, hci.ne hjk]
    exact hPack U hU _ _ _ _ (m i) (m j) (hmNe hij) (hTerm i) (hTerm j)
      (hArray U hU _ _ _ _ _ _ hnr hnc (hEntry i) (hEntry j) (hEntry k))
  let l : Fin 3 → Fin G.n := fun i => t (m i).1
  let r : Fin 3 → Fin G.n := fun i => t (m i).2
  have hNodup : (List.ofFn l ++ List.ofFn r).Nodup := by
    have h₁ : [q.2,e.1,e.2,p.1,p.2].Perm [e.1,q.2,e.2,p.1,p.2] := by
      apply List.Perm.swap
    have h₂ : [e.2,p.1,p.2].Perm [p.1,e.2,p.2] := by
      apply List.Perm.swap
    have h₃ : [q.2,p.1,e.2,p.2].Perm [p.1,q.2,e.2,p.2] := by
      apply List.Perm.swap
    have hPerm : [q.1,q.2,e.1,e.2,p.1,p.2].Perm [q.1,e.1,p.1,q.2,e.2,p.2] :=
      List.Perm.cons _ (h₁.trans (List.Perm.cons _ ((List.Perm.cons _ h₂).trans h₃)))
    have hsix : [q.1,e.1,p.1,q.2,e.2,p.2].Nodup := hPerm.nodup_iff.mp hn
    have hMapped : ([q.1,e.1,p.1,q.2,e.2,p.2].map t).Nodup := by
      first | exact hsix.map ht | exact List.Nodup.map ht hsix
    have hList : List.ofFn l ++ List.ofFn r = [t q.1,t e.1,t p.1,t q.2,t e.2,t p.2] := by
      first | rfl | simp [List.ofFn_succ,l,r,m]
    rw [hList]
    exact hMapped
  have hEnds (i : Fin 3) : l i ∈ T ∧ r i ∈ T ∧ ¬ G.graph.Adj (l i) (r i) :=
    ⟨htT _,htT _,((hE (m i).1 (m i).2).1 (hm i)).2⟩
  have hTripleMem (i : Fin 3) : m i ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)) := by
    fin_cases i <;> simp [m]
  have hClose (U V : Finset (Fin G.n)) (hU : U ∈ [A,B]) (hV : V ∈ [A,B])
      (hUV : G.Separated U V) (hTUV : ∀ x, x ∈ T ↔ x ∉ U ∧ x ∉ V) :
      ¬ linked U {q,e,p} := by
    intro hTriple
    refine ExchangeTripleLinkCloseCriticalSix.exchange_triple_link_close_critical_six
      G U V T l r hcrit hUV hTUV hcard (hSide U hU).1 (hSide U hU).2
      hInd hNodup hEnds ?_ ?_
    · intro i j hij
      obtain ⟨L,hL,hD⟩ := hDouble V hV i j hij
      have hi : m i ∈ ({m i,m j} : Finset (Fin 7 × Fin 7)) := by simp
      have hj : m j ∈ ({m i,m j} : Finset (Fin 7 × Fin 7)) := by simp
      exact ⟨L (m i),L (m j),hL (m i) hi,hL (m j) hj,
        hD (m i) hi (m j) hj (hmNe hij)⟩
    · obtain ⟨L,hL,hD⟩ := hTriple
      exact ⟨fun i => L (m i),fun i => hL (m i) (hTripleMem i),
        fun i j hij => hD (m i) (hTripleMem i) (m j) (hTripleMem j) (hmNe hij)⟩
  have hsep' : G.Separated B A :=
    ⟨hsep.1.symm,fun b hb a ha h => hsep.2 a ha b hb h.symm⟩
  exact ⟨hDouble A (by simp) 0 1 (by decide),hDouble B (by simp) 0 1 (by decide),
    hClose A B (by simp) (by simp) hsep hT,
    hClose B A (by simp) (by simp) hsep' (fun x => (hT x).trans and_comm)⟩

end PaperFour.DegreeOneArrayCertifiedCarriers

#print axioms PaperFour.DegreeOneArrayCertifiedCarriers.degree_one_array_certified_carriers
