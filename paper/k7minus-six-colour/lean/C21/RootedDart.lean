import C21.CutFan
import C21.RootedSeparation

/-! A rooted dart obtained by extending four arms from one interior centre. -/

namespace C21.Graph.LocalRooted

open FanBags RootedSeparation

variable {G : Graph} {A : Finset (Fin G.n)}

/-- In a graph of maximum degree one, the component through i consists
of i and at most one neighbour. -/
private theorem smallComponent {k : ℕ} (adj : Fin k → Fin k → Prop)
    (sym : ∀ {i j}, adj i j → adj j i)
    (few : ∀ i j l, adj i j → adj i l → j = l) (i : Fin k) :
    ∃ T : Finset (Fin k), i ∈ T ∧ T.card ≤ 2 ∧ ∀ a ∈ T, ∀ b, adj a b → b ∈ T := by
  classical
  by_cases has : ∃ j, adj i j
  · obtain ⟨j,ij⟩ := has
    refine ⟨{i,j},by simp,(Finset.card_insert_le _ _).trans (by simp),?_⟩
    intro a h b e
    rcases Finset.mem_insert.mp h with rfl | hj
    · simp [few _ _ _ e ij]
    · obtain rfl := Finset.mem_singleton.mp hj
      simp [few _ _ _ e (sym ij)]
  · refine ⟨{i},by simp,by simp,?_⟩
    intro a h b e
    obtain rfl := Finset.mem_singleton.mp h
    exact (has ⟨b,e⟩).elim

private theorem order_four : ∀ i j l : Fin 4, i ≠ j → i ≠ l → j ≠ l →
    ∃ f : Equiv.Perm (Fin 4), f 0 = i ∧ f 1 = j ∧ f 2 = l := by
  intro i j l ij il jl
  let a := Equiv.swap 0 i
  let b := a.trans (Equiv.swap (a 1) j)
  refine ⟨b.trans (Equiv.swap (b 2) l),?_⟩
  fin_cases i <;> fin_cases j <;> fin_cases l <;> first | contradiction | decide

private theorem asDart {r : Fin 4 ↪ Fin G.n} {v : Fin G.n} (hv : v ∈ A)
    (P : Bags G ((A ∪ G.boundary A).erase v) r v)
    (first second third : Fin 4) (fst : P.contact second first) (lst : P.contact second third)
    (different : first ≠ third) (e : ↥(G.boundary A) ≃ Fin 4)
    (roots : ∀ x : ↥(G.boundary A), r (e x) = x.val) :
    ∃ e' : ↥(G.boundary A) ≃ Fin 4, Nonempty (BoundaryModel dart G A (fun x => (e' x).castSucc)) := by
  classical
  obtain ⟨f,h0,h1,h2⟩ := order_four first second third fst.1.symm different lst.1
  let bag (i : Fin 5) (x : Fin G.n) := if h : i.val < 4 then x ∈ P.bag (f ⟨i.val,h⟩) else x = v
  have arms (i : Fin 4) (x) : bag i.castSucc x ↔ x ∈ P.bag (f i) := by simp [bag,i.isLt]
  have centre (x) : bag 4 x ↔ x = v := by simp [bag,show ¬(4 : Fin 5).val < 4 by decide]
  have parts (i : Fin 5) : (∃ j : Fin 4, i = j.castSucc) ∨ i = 4 := by
    by_cases lt : i.val < 4
    · exact .inl ⟨⟨i.val,lt⟩,rfl⟩
    · exact .inr (Fin.ext (by have := i.isLt; change i.val = 4; omega))
  have nv (i : Fin 4) {x : Fin G.n} (h : x ∈ P.bag i) : x ≠ v :=
    (Finset.mem_erase.mp (P.support i h)).1
  let contact (i j : Fin 5) := ∃ x y, bag i x ∧ bag j y ∧ G.graph.Adj x y
  have flip {i j} (c : contact i j) : contact j i := by
    obtain ⟨x,y,hx,hy,edge⟩ := c
    exact ⟨y,x,hy,hx,edge.symm⟩
  have fc (i j : Fin 4) (h : P.contact (f i) (f j)) : contact i.castSucc j.castSucc := by
    obtain ⟨_,x,hx,y,hy,edge⟩ := h
    exact ⟨x,y,(arms _ _).mpr hx,(arms _ _).mpr hy,edge⟩
  have c10 : contact 1 0 := fc 1 0 (by rwa [h1,h0])
  have c12 : contact 1 2 := fc 1 2 (by rwa [h1,h2])
  have rootC (i : Fin 4) : contact 4 i.castSucc := by
    obtain ⟨x,hx,vx⟩ := P.touch (f i)
    exact ⟨v,x,(centre _).mpr rfl,(arms _ _).mpr hx,vx⟩
  refine ⟨e.trans f.symm,⟨{
    bag := bag
    inhabited := ?_
    exclusive := ?_
    connected := ?_
    contact := ?_
    rooted := ?_
    support := ?_ }⟩⟩
  · intro i
    rcases parts i with ⟨j,rfl⟩ | rfl
    · exact ⟨_,(arms _ _).mpr (P.rooted _)⟩
    · exact ⟨_,(centre _).mpr rfl⟩
  · intro i j x hx hy
    rcases parts i with ⟨i,rfl⟩ | rfl <;> rcases parts j with ⟨j,rfl⟩ | rfl
    · exact congrArg Fin.castSucc (f.injective (P.exclusive ((arms _ _).mp hx) ((arms _ _).mp hy)))
    · exact (nv _ ((arms _ _).mp hx) ((centre _).mp hy)).elim
    · exact (nv _ ((arms _ _).mp hy) ((centre _).mp hx)).elim
    · rfl
  · intro i x y hx hy
    rcases parts i with ⟨j,rfl⟩ | rfl
    · exact (P.connected ((arms _ _).mp hx) ((arms _ _).mp hy)).mono (fun z => (arms _ z).mpr)
    · exact (((centre _).mp hx).trans ((centre _).mp hy).symm) ▸ Within.refl hx
  · intro i j edge
    change contact i j
    rcases edge.2 with i4 | j4 | ⟨i1,j0 | j2⟩ | ⟨j1,i0 | i2⟩
    · subst i
      rcases parts j with ⟨q,rfl⟩ | rfl
      · exact rootC q
      · exact (edge.1 rfl).elim
    · subst j
      rcases parts i with ⟨q,rfl⟩ | rfl
      · exact flip (rootC q)
      · exact (edge.1 rfl).elim
    · subst i j; exact c10
    · subst i j; exact c12
    · subst i j; exact flip c10
    · subst i j; exact flip c12
  · intro x
    apply (arms _ _).mpr
    change x.val ∈ P.bag (f (f.symm (e x)))
    rw [f.apply_symm_apply,← roots x]
    exact P.rooted _
  · intro i x hx
    rcases parts i with ⟨j,rfl⟩ | rfl
    · exact (Finset.mem_erase.mp (P.support _ ((arms _ _).mp hx))).2
    · exact Finset.mem_union_left _ ((centre _).mp hx ▸ hv)

/-- An internally four-connected four-rooted graph with at least two
interior vertices contains a rooted dart. The centre is one interior vertex;
the component of a second in the quotient by its four arms has at least
three root bags, and hence two contacts at one root. -/
theorem rootedDart (order : (G.boundary A).card = 4) (two : 2 ≤ A.card)
    (internal : ∀ X ⊆ A, X.Nonempty → 4 ≤ (G.boundary X).card) :
    ∃ e : ↥(G.boundary A) ≃ Fin 4, Nonempty (BoundaryModel dart G A (fun x => (e x).castSucc)) := by
  classical
  obtain ⟨v,hv⟩ := Finset.card_pos.mp (show 0 < A.card by omega)
  have n := Finset.card_erase_add_one hv
  obtain ⟨w,hw⟩ := Finset.card_pos.mp (show 0 < (A.erase v).card by omega)
  obtain ⟨wv,wa⟩ := Finset.mem_erase.mp hw
  let e : ↥(G.boundary A) ≃ Fin 4 := Fintype.equivOfCardEq (by simp [order])
  let r := e.symm.toEmbedding.trans (Function.Embedding.subtype (· ∈ G.boundary A))
  have labels : Finset.univ.image r = G.boundary A := by
    ext x
    constructor
    · intro hx
      obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hx
      exact (e.symm i).property
    · intro h
      exact Finset.mem_image.mpr ⟨e ⟨x,h⟩,Finset.mem_univ _,
        congrArg Subtype.val (e.symm_apply_apply ⟨x,h⟩)⟩
  obtain ⟨P⟩ := initial internal r labels hv
  obtain ⟨Q,cover⟩ := FanBags.cover P labels.symm hv (by decide) internal
  obtain ⟨i,wi⟩ := cover w (Finset.mem_erase.mpr ⟨wv,Finset.mem_union_left _ wa⟩)
  have star : ∃ j l m, Q.contact j l ∧ Q.contact j m ∧ l ≠ m := by
    by_contra! none
    obtain ⟨T,it,small,closed⟩ := smallComponent Q.contact Q.contact_symm none i
    have cap := component_size internal labels Q cover wa wv i wi T it closed
    omega
  obtain ⟨j,l,m,jl,jm,lm⟩ := star
  exact asDart hv Q l j m jl jm lm e (fun x => congrArg Subtype.val (e.symm_apply_apply x))

end C21.Graph.LocalRooted
