import PaperFour.ArrayDoubleSymmetric
import PaperFour.ExchangeOwnersFromSideLinkages
import PaperFour.ExchangeTripleLinkCloseCriticalSix
import PaperFour.CutExchangeDecode
import PaperFour.WalkCompleteC8

namespace PaperFour.CEightOrientedDataFromSideDiskRule
open C21 C21.Graph Finset
open scoped Classical
private def c8Edges : List (Fin 7 × Fin 7) :=
  [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)]

private def c8Walk : List (List (Fin 7 × Fin 7)) :=
  [[(0,5),(3,6),(1,4)], [(0,5),(2,6),(1,4)],
   [(0,5),(2,6),(1,3)], [(0,5),(4,6),(1,3)]]

private def c8Row (i : Fin 3) : Fin 7 :=
  if i = 0 then 0 else if i = 1 then 6 else 1

private def c8Col (j : Fin 4) : Fin 7 :=
  if j = 0 then 5 else if j = 1 then 2 else if j = 2 then 3 else 4

private def c8Rel (i j : Fin 7) : Bool :=
  c8Edges.contains (i,j) || c8Edges.contains (j,i)

private theorem c8_edge_orientation :
    ∀ i j : Fin 7, (i,j) ∈ c8Edges →
      ∃ a : Fin 3, ∃ l : Fin 4, c8Rel (c8Row a) (c8Col l) = true ∧
        ((i = c8Row a ∧ j = c8Col l) ∨ (i = c8Col l ∧ j = c8Row a)) := by
  decide

private theorem c8_array_columns :
    (∀ l : Fin 4, ∃ i : Fin 3, c8Rel (c8Row i) (c8Col l) = true) ∧
    (∀ (c : Fin 3) (l l' : Fin 4), l ≠ l' →
      (∀ i : Fin 3, c8Rel (c8Row i) (c8Col l) = true ↔ i = c) →
      ¬ ∀ i : Fin 3, c8Rel (c8Row i) (c8Col l') = true ↔ i = c) := by
  decide

private theorem c8_no_triangle :
    ∀ i j k : Fin 7, c8Rel i j = true → c8Rel i k = true → c8Rel j k = false := by
  decide

private theorem c8_walk_covers :
    (c8Edges.all fun q =>
      c8Edges.all fun e =>
        c8Edges.all fun p =>
          !decide [q.1,q.2,e.1,e.2,p.1,p.2].Nodup ||
            c8Walk.any fun x => x.contains q && x.contains e && x.contains p) = true := by
  decide

private def c8Spare (i : Fin 7) : Fin 7 × Fin 7 :=
  if i = 3 then (1,4) else (1,3)

private theorem c8_compulsory :
    ∀ i : Fin 7, i ∈ ({2,3,4} : Finset (Fin 7)) →
      ({(i,6),(0,5),c8Spare i} : Finset (Fin 7 × Fin 7)) ∈
        (c8Walk.map List.toFinset).toFinset := by
  decide

theorem ceight_oriented_data_from_side_disk_rule : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, t i = z) → (∀ U ∈ [A,B], (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z => z ∈ U) u v) ∧ (∀ z ∈ T, ∃ u ∈ U, G.graph.Adj z u)) → let E := ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let f := fun (i j : Fin 7) => E.contains (i,j) || E.contains (j,i); let pair := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), Disjoint X Y ∧ X ⊆ insert (t a) (insert (t b) U) ∧ Y ⊆ insert (t c) (insert (t d) U) ∧ t a ∈ X ∧ t b ∈ X ∧ t c ∈ Y ∧ t d ∈ Y ∧ (∀ u ∈ X, ∀ v ∈ X, Within G.graph (fun z => z ∈ X) u v) ∧ (∀ u ∈ Y, ∀ v ∈ Y, Within G.graph (fun z => z ∈ Y) u v); (∀ U ∈ [A,B], ∀ a b c d i j k : Fin 7, [a,b,c,d,i,j,k].Nodup → ¬ pair U a b c d → f i j = true → [a,b,c,d].any (f k) = false) → let linked := fun (U : Finset (Fin G.n)) (M : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ M, L e ⊆ U ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧ (∀ e ∈ M, ∀ p ∈ M, e ≠ p → Disjoint (L e) (L p)); let owns := fun (U : Finset (Fin G.n)) (M : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ u ∈ U ∪ T, ∀ v ∈ U ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ i j : Fin 7, i < j → (g (t i) = g (t j) ↔ (i,j) ∈ M)); ∃ X Y : Finset (Fin G.n), ((X = A ∧ Y = B) ∨ (X = B ∧ Y = A)) ∧ (∀ i ∈ ({2,3,4} : Finset (Fin 7)), linked Y {(i,6),(0,5)}) ∧ (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ g : Fin G.n → Fin 6, owns X {q,e} g) ∧ ¬ linked X {q,e,p}) := by
  intro G A B T t hcrit hsep hT ht hrange hside E hE f pair hdisk linked owns
  change ∀ i j : Fin 7, (i,j) ∈ c8Edges ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) at hE
  have hcardPair {α : Type} [DecidableEq α] {x y : α} (hxy : x ≠ y) :
      ({x,y} : Finset α).card = 2 := by
    have h : x ∉ ({y} : Finset α) := fun hx => hxy (Finset.mem_singleton.mp hx)
    rw [Finset.card_insert_of_notMem h, Finset.card_singleton]
  have htT (i : Fin 7) : t i ∈ T := (hrange _).2 ⟨i,rfl⟩
  have hcardT : T.card = 7 := by
    have h : Finset.univ.image t = T := by
      ext x
      simp [Finset.mem_image, hrange x]
    rw [← h, Finset.card_image_of_injective _ ht]
    simp
  have horTrue (a b : Bool) : a = true ∨ b = true → (a || b) = true := by
    cases a <;> cases b <;> decide
  have hnon (i j : Fin 7) (hne : i ≠ j) (hn : ¬ G.graph.Adj (t i) (t j)) :
      c8Rel i j = true := by
    change (c8Edges.contains (i,j) || c8Edges.contains (j,i)) = true
    apply horTrue
    rcases lt_or_gt_of_ne hne with hij | hji
    · exact Or.inl (List.contains_iff_mem.mpr ((hE i j).2 ⟨hij, hn⟩))
    · exact Or.inr (List.contains_iff_mem.mpr ((hE j i).2 ⟨hji, fun ha => hn ha.symm⟩))
  have hstable : ∀ I ⊆ T, G.graph.IsIndepSet ↑I → I.card ≤ 2 := by
    intro I hIT hI
    have hp (i j : Fin 7) (hi : t i ∈ I) (hj : t j ∈ I) (hn : t i ≠ t j) :
        c8Rel i j = true :=
      hnon i j (fun h => hn (congrArg t h)) (hI hi hj hn)
    by_cases hne : I.Nonempty
    · obtain ⟨x,hx⟩ := hne
      by_cases herase : (I.erase x).Nonempty
      · obtain ⟨y,hy⟩ := herase
        obtain ⟨hyx,hyI⟩ := Finset.mem_erase.mp hy
        have hsub : I ⊆ {x,y} := by
          intro z hz
          by_contra h
          have hzx : z ≠ x := fun he => h (by simp [he])
          have hzy : z ≠ y := fun he => h (by simp [he])
          obtain ⟨i,hi⟩ := (hrange x).1 (hIT hx)
          obtain ⟨j,hj⟩ := (hrange y).1 (hIT hyI)
          obtain ⟨k,hk⟩ := (hrange z).1 (hIT hz)
          have hxi : t i ∈ I := by simpa only [hi] using hx
          have hyj : t j ∈ I := by simpa only [hj] using hyI
          have hzk : t k ∈ I := by simpa only [hk] using hz
          have hij : t i ≠ t j := by simpa only [hi,hj] using Ne.symm hyx
          have hik : t i ≠ t k := by simpa only [hi,hk] using Ne.symm hzx
          have hjk : t j ≠ t k := by simpa only [hj,hk] using Ne.symm hzy
          exact (by decide : true ≠ false)
            ((hp j k hyj hzk hjk).symm.trans
              (c8_no_triangle i j k (hp i j hxi hyj hij) (hp i k hxi hzk hik)))
        calc
          I.card ≤ ({x,y} : Finset (Fin G.n)).card := Finset.card_le_card hsub
          _ = 2 := hcardPair hyx.symm
      · have hsub : I ⊆ {x} := by
          intro y hy
          by_contra h
          exact herase ⟨y, Finset.mem_erase.mpr ⟨fun he => h (by simp [he]), hy⟩⟩
        exact (Finset.card_le_card hsub).trans (by simp)
    · have hsub : I ⊆ ∅ := fun x hx => (hne ⟨x,hx⟩).elim
      exact (Finset.card_le_card hsub).trans (by simp)
  have hw : c8Walk ≠ [] := by decide
  have hstep :
      ((c8Walk.zip c8Walk.tail).all fun p =>
        (List.filter (fun e => p.2.contains e) p.1).length == 2) = true := by
    decide
  have hmatch :
      (c8Walk.all fun x =>
        decide (x.length = 3 ∧ (List.flatMap (fun e => [e.1,e.2]) x).Nodup) &&
          x.all fun e => c8Edges.contains e) = true := by
    decide
  let S := (c8Walk.map List.toFinset).toFinset
  have hdecode := CutExchangeDecode.cut_exchange_decode G t c8Edges c8Walk
    hE hw hstep hmatch c8_walk_covers
  have hdata (m : Finset (Fin 7 × Fin 7)) (hm : m ∈ S) :=
    (hdecode.2.1 m).mp hm
  have hrow : ∀ i j : Fin 3, c8Row i = c8Row j → i = j := by decide
  have hcol : ∀ i j : Fin 4, c8Col i = c8Col j → i = j := by decide
  have harray (U : Finset (Fin G.n)) (hU : U ∈ [A,B]) :=
    ArrayDoubleSymmetric.array_double_symmetric G t U c8Row c8Col c8Rel
      (fun i j => Bool.or_comm _ _)
      (fun _ _ h => hrow _ _ h)
      (fun _ _ h => hcol _ _ h)
      (by decide : ∀ i j, c8Row i ≠ c8Col j)
      (by
        intro a b c d i j k hn hnot hij
        refine hdisk U hU a b c d i j k hn ?_ hij
        rintro ⟨X,Y,hD,hX,hY,ha,hb,hc,hd,hcX,hcY⟩
        exact hnot ⟨X,Y,hD,ha,hb,hc,hd,hX,hY,hcX,hcY⟩)
      c8_array_columns.1 c8_array_columns.2
  have hdouble (U : Finset (Fin G.n)) (hU : U ∈ [A,B])
      (m : Finset (Fin 7 × Fin 7)) (hm : m ∈ S)
      (e p : Fin 7 × Fin 7) (he : e ∈ m) (hp : p ∈ m) (hep : e ≠ p) :
      linked U {e,p} := by
    obtain ⟨hmcard,hmE,hmD⟩ := hdata m hm
    have hex : ∃ q ∈ m, q ≠ e ∧ q ≠ p := by
      by_contra hn
      have hsub : m ⊆ {e,p} := by
        intro q hq
        by_contra h
        exact hn ⟨q,hq,fun h' => h (by simp [h']),fun h' => h (by simp [h'])⟩
      have hle := Finset.card_le_card hsub
      rw [hmcard,hcardPair hep] at hle
      omega
    obtain ⟨q,hq,hqe,hqp⟩ := hex
    have hor (d : Fin 7 × Fin 7) (hd : d ∈ m) :
        ∃ a j, c8Rel (c8Row a) (c8Col j) = true ∧
          ({c8Row a,c8Col j} : Finset (Fin 7)) = {d.1,d.2} ∧
          ({t (c8Row a),t (c8Col j)} : Finset (Fin G.n)) = {t d.1,t d.2} := by
      obtain ⟨a,j,haj,ho⟩ := c8_edge_orientation d.1 d.2 ((hE _ _).2 (hmE d hd))
      refine ⟨a,j,haj,?_,?_⟩
      all_goals
        rcases ho with ⟨hi,hj⟩ | ⟨hi,hj⟩ <;> ext x <;> simp [hi,hj,or_comm]
    obtain ⟨a,j,haj,hea,heT⟩ := hor e he
    obtain ⟨b,k,hbk,hpb,hpT⟩ := hor p hp
    obtain ⟨c,l,hcl,hqc,_⟩ := hor q hq
    have hne (a b : Fin 3) (j k : Fin 4)
        (h : Disjoint ({c8Row a,c8Col j} : Finset (Fin 7)) {c8Row b,c8Col k}) :
        a ≠ b ∧ j ≠ k := by
      constructor
      · intro hab
        exact Finset.disjoint_left.mp h
          (show c8Row a ∈ ({c8Row a,c8Col j} : Finset (Fin 7)) by simp)
          (by simp [hab])
      · intro hjk
        exact Finset.disjoint_left.mp h
          (show c8Col j ∈ ({c8Row a,c8Col j} : Finset (Fin 7)) by simp)
          (by simp [hjk])
    obtain ⟨hab,hjk⟩ := hne a b j k (by rw [hea,hpb]; exact hmD e he p hp hep)
    obtain ⟨hac,hjl⟩ := hne a c j l (by rw [hea,hqc]; exact hmD e he q hq hqe.symm)
    obtain ⟨hbc,hkl⟩ := hne b c k l (by rw [hpb,hqc]; exact hmD p hp q hq hqp.symm)
    obtain ⟨X,Y,hD,hXa,hXj,hYb,hYk,hX,hY,hcX,hcY⟩ :=
      harray U hU a b c j k (by simp [List.nodup_cons,hab,hac,hbc]) hjk haj hbk
        ⟨l,hjl.symm,hkl.symm,hcl⟩
    have hUT (x : Fin G.n) (hx : x ∈ T) : x ∉ U := by
      rcases (show U = A ∨ U = B by simpa using hU) with h | h
      · rw [h]
        exact ((hT x).1 hx).1
      · rw [h]
        exact ((hT x).1 hx).2
    have hcarrier (Z : Finset (Fin G.n)) (i j : Fin 7)
        (hZ : Z ⊆ insert (t i) (insert (t j) U)) (hi : t i ∈ Z) (hj : t j ∈ Z) :
        Z ⊆ U ∪ T ∧ Z ∩ T = {t i,t j} := by
      have hz (x : Fin G.n) (hx : x ∈ Z) : x = t i ∨ x = t j ∨ x ∈ U := by
        simpa only [Finset.mem_insert] using hZ hx
      constructor
      · intro x hx
        apply Finset.mem_union.mpr
        rcases hz x hx with h | h | h
        · rw [h]
          exact Or.inr (htT i)
        · rw [h]
          exact Or.inr (htT j)
        · exact Or.inl h
      · ext x
        simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hx,hxT⟩
          rcases hz x hx with h | h | h
          · exact Or.inl h
          · exact Or.inr h
          · exact (hUT x hxT h).elim
        · rintro (h | h)
          · rw [h]
            exact ⟨hi,htT i⟩
          · rw [h]
            exact ⟨hj,htT j⟩
    obtain ⟨hXU,hXT⟩ := hcarrier X _ _ hX hXa hXj
    obtain ⟨hYU,hYT⟩ := hcarrier Y _ _ hY hYb hYk
    let K : (Fin 7 × Fin 7) → Finset (Fin G.n) := fun d => if d = e then X else Y
    have hKe : K e = X := by
      change (if e = e then X else Y) = X
      split
      · rfl
      · contradiction
    have hKp : K p = Y := by
      change (if p = e then X else Y) = Y
      split
      · rename_i h
        exact (hep h.symm).elim
      · rfl
    refine ⟨K, ?_, ?_⟩
    · intro d hd
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl
      · rw [hKe]
        exact ⟨hXU,hXT.trans heT,hcX⟩
      · rw [hKp]
        exact ⟨hYU,hYT.trans hpT,hcY⟩
    · intro d hd g hg hne'
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd hg
      rcases hd with rfl | rfl <;> rcases hg with rfl | rfl
      · exact (hne' rfl).elim
      · rw [hKe,hKp]
        exact hD
      · rw [hKp,hKe]
        exact hD.symm
      · exact (hne' rfl).elim
  have hdoubles (U : Finset (Fin G.n)) (hU : U ∈ [A,B])
      (m : Finset (Fin 7 × Fin 7)) (hm : m ∈ S)
      (q : Finset (Fin 7 × Fin 7)) (hqm : q ⊆ m) (hq : q.card = 2) :
      linked U q := by
    obtain ⟨e,p,hep,hpair⟩ := Finset.card_eq_two.mp hq
    rw [hpair] at hqm ⊢
    exact hdouble U hU m hm e p (hqm (by simp)) (hqm (by simp)) hep
  have hclose (U V : Finset (Fin G.n)) (hU : U ∈ [A,B]) (hV : V ∈ [A,B])
      (hUV : G.Separated U V) (hTV : ∀ x, x ∈ T ↔ x ∉ U ∧ x ∉ V)
      (m : Finset (Fin 7 × Fin 7)) (hm : m ∈ S) : ¬ linked U m := by
    rintro ⟨L,hL,hLD⟩
    obtain ⟨hmcard,hmE,hmD⟩ := hdata m hm
    have hc : Fintype.card ↥m = 3 := by simpa using hmcard
    let a : Fin 3 ≃ ↥m := (Fintype.equivFinOfCardEq hc).symm
    let v : Fin 3 → Fin 7 × Fin 7 := fun i => (a i).val
    have hv : Function.Injective v := fun _ _ h => a.injective (Subtype.ext h)
    have hvm (i : Fin 3) : v i ∈ m := (a i).property
    have hvne (i j : Fin 3) (h : i ≠ j) : v i ≠ v j := fun he => h (hv he)
    have hdiag (i : Fin 3) : (v i).1 ≠ (v i).2 := (hmE _ (hvm i)).1.ne
    have hcross (i j : Fin 3) (hij : i ≠ j) :
        (v i).1 ≠ (v j).1 ∧ (v i).1 ≠ (v j).2 ∧
        (v i).2 ≠ (v j).1 ∧ (v i).2 ≠ (v j).2 := by
      have hd := hmD _ (hvm i) _ (hvm j) (hvne i j hij)
      have hn (x : Fin 7) (hx : x ∈ ({(v i).1,(v i).2} : Finset (Fin 7))) :
          x ∉ ({(v j).1,(v j).2} : Finset (Fin 7)) :=
        fun hy => Finset.disjoint_left.mp hd hx hy
      exact ⟨fun h => hn (v i).1 (by simp) (by simp [h]),
        fun h => hn (v i).1 (by simp) (by simp [h]),
        fun h => hn (v i).2 (by simp) (by simp [h]),
        fun h => hn (v i).2 (by simp) (by simp [h])⟩
    have hn :
        (List.ofFn (fun i : Fin 3 => t (v i).1) ++
          List.ofFn (fun i : Fin 3 => t (v i).2)).Nodup := by
      try simp only [List.ofFn_succ, List.ofFn_zero, List.cons_append, List.nil_append]
      change [t (v 0).1,t (v 1).1,t (v 2).1,t (v 0).2,t (v 1).2,t (v 2).2].Nodup
      obtain ⟨h01a,h01b,h01c,h01d⟩ := hcross 0 1 (by decide)
      obtain ⟨h02a,h02b,h02c,h02d⟩ := hcross 0 2 (by decide)
      obtain ⟨h12a,h12b,h12c,h12d⟩ := hcross 1 2 (by decide)
      simp [List.nodup_cons, ht.eq_iff, hdiag 0, hdiag 1, hdiag 2,
        h01a,h01b,Ne.symm h01c,h01d,h02a,h02b,Ne.symm h02c,h02d,
        h12a,h12b,Ne.symm h12c,h12d]
    refine ExchangeTripleLinkCloseCriticalSix.exchange_triple_link_close_critical_six
      G U V T (fun i => t (v i).1) (fun i => t (v i).2)
      hcrit hUV hTV hcardT (hside U hU).1 (hside U hU).2 hstable hn
      (fun i => ⟨htT _,htT _,(hmE _ (hvm i)).2⟩) ?_ ?_
    · intro i j hij
      obtain ⟨K,hK,hKD⟩ := hdouble V hV m hm (v i) (v j) (hvm i) (hvm j) (hvne i j hij)
      exact ⟨K (v i), K (v j), hK _ (by simp), hK _ (by simp),
        hKD _ (by simp) _ (by simp) (hvne i j hij)⟩
    · exact ⟨fun i => L (v i),fun i => hL _ (hvm i),
        fun i j hij => hLD _ (hvm i) _ (hvm j) (hvne i j hij)⟩
  have hsep' : G.Separated B A :=
    ⟨hsep.1.symm, fun b hb a ha hab => hsep.2 a ha b hb hab.symm⟩
  have hT' : ∀ x, x ∈ T ↔ x ∉ B ∧ x ∉ A := fun x => (hT x).trans and_comm
  have hclosed (m : Finset (Fin 7 × Fin 7)) (hm : m ∈ S) :
      ¬ linked A m ∧ ¬ linked B m :=
    ⟨hclose A B (by simp) (by simp) hsep hT m hm,
      hclose B A (by simp) (by simp) hsep' hT' m hm⟩
  obtain ⟨X,Y,hXY,_,howners⟩ :=
    ExchangeOwnersFromSideLinkages.exchange_owners_from_side_linkages
      G A B T t c8Edges c8Walk hcrit hsep hT ht hrange hstable hE
      hw hstep hmatch c8_walk_covers
      (fun m hm q hqm hq =>
        ⟨hdoubles A (by simp) m hm q hqm hq, hdoubles B (by simp) m hm q hqm hq⟩)
      hclosed
  refine ⟨X,Y,hXY,?_,?_⟩
  · intro i hi
    have hY : Y ∈ [A,B] := by
      rcases hXY with ⟨_,hy⟩ | ⟨_,hy⟩ <;> simp [hy]
    have hne : (i,6) ≠ ((0,5) : Fin 7 × Fin 7) :=
      fun h => (by decide : (6 : Fin 7) ≠ 5) (congrArg Prod.snd h)
    refine hdoubles Y hY _ (c8_compulsory i hi) _ ?_ (hcardPair hne)
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
    exact hz.elim Or.inl (fun h => Or.inr (Or.inl h))
  · intro q hq e he p hp hn
    have hq' := List.all_eq_true.mp c8_walk_covers q hq
    have he' := List.all_eq_true.mp hq' e he
    have hp' := List.all_eq_true.mp he' p hp
    have hany : (c8Walk.any fun x => x.contains q && x.contains e && x.contains p) = true := by
      simpa [hn] using hp'
    obtain ⟨l,hl,hmem⟩ := List.any_eq_true.mp hany
    have hmem' : q ∈ l ∧ e ∈ l ∧ p ∈ l := by
      simpa [List.contains_iff_mem, and_assoc] using hmem
    have hlS : l.toFinset ∈ S := by
      change l.toFinset ∈ (c8Walk.map List.toFinset).toFinset
      exact List.mem_toFinset.mpr (List.mem_map.mpr ⟨l,hl,rfl⟩)
    have hqe : q ≠ e := by
      intro h
      subst e
      simp [List.nodup_cons] at hn
    have hqp : q ≠ p := by
      intro h
      subst p
      simp [List.nodup_cons] at hn
    have hep : e ≠ p := by
      intro h
      subst p
      simp [List.nodup_cons] at hn
    have hthree : ({q,e,p} : Finset (Fin 7 × Fin 7)).card = 3 := by
      have hnot : q ∉ ({e,p} : Finset (Fin 7 × Fin 7)) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        exact fun h => h.elim hqe hqp
      rw [Finset.card_insert_of_notMem hnot,hcardPair hep]
    have hsub : ({q,e,p} : Finset (Fin 7 × Fin 7)) ⊆ l.toFinset := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      · exact List.mem_toFinset.mpr hmem'.1
      · exact List.mem_toFinset.mpr hmem'.2.1
      · exact List.mem_toFinset.mpr hmem'.2.2
    have hS : ({q,e,p} : Finset (Fin 7 × Fin 7)) ∈ S := by
      have heq := Finset.eq_of_subset_of_card_le hsub
        (by rw [(hdata _ hlS).1,hthree] <;> exact le_rfl)
      rw [heq]
      exact hlS
    have hsub' : ({q,e} : Finset (Fin 7 × Fin 7)) ⊆ {q,e,p} := by
      intro z hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz ⊢
      exact hz.elim Or.inl (fun h => Or.inr (Or.inl h))
    refine ⟨(howners _ (hcardPair hqe) ⟨_,hS,hsub'⟩).2,?_⟩
    rcases hXY with ⟨hx,_⟩ | ⟨hx,_⟩
    · rw [hx]
      exact (hclosed _ hS).1
    · rw [hx]
      exact (hclosed _ hS).2

end PaperFour.CEightOrientedDataFromSideDiskRule

#print axioms PaperFour.CEightOrientedDataFromSideDiskRule.ceight_oriented_data_from_side_disk_rule
