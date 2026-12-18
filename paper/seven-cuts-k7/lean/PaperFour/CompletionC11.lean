import PaperFour

namespace PaperFour.CompletionC11
open C21 C21.Graph Finset
open scoped Classical
theorem completion_c11 : let E := ([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ q ∈ ([(1,3),(3,6),(0,1)] : List (Fin 7 × Fin 7)), q ∈ E ∧ ∀ e ∈ E, (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → (∃ p ∈ E, (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2))) ∧ (∀ q ∈ E, ∀ e ∈ E, (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) → (¬ (∃ p ∈ E, (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧ (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)) ↔ ((q ∈ ([(1,5),(4,6)] : List (Fin 7 × Fin 7)) ∧ e ∈ ([(1,5),(4,6)] : List (Fin 7 × Fin 7)))))) := by
  dsimp
  let E : List (Fin 7 × Fin 7) := [(0, 1), (0, 4), (1, 3), (1, 5), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)]
  let Q : List (Fin 7 × Fin 7) := [(1, 3), (3, 6), (0, 1)]
  let S : List (Fin 7 × Fin 7) := [(1, 5), (4, 6)]
  let disj (q e : Fin 7 × Fin 7) : Bool :=
    e.1 != q.1 && e.1 != q.2 && e.2 != q.1 && e.2 != q.2
  let ball (p : (Fin 7 × Fin 7) → Bool) (l : List (Fin 7 × Fin 7)) : Bool :=
    List.foldr (fun a r => p a && r) true l
  let bex (p : (Fin 7 × Fin 7) → Bool) (l : List (Fin 7 × Fin 7)) : Bool :=
    List.foldr (fun a r => p a || r) false l
  let memB (l : List (Fin 7 × Fin 7)) (a : Fin 7 × Fin 7) : Bool :=
    bex (fun x => x == a) l
  let third (q e : Fin 7 × Fin 7) : Bool :=
    bex (fun p => disj q p && disj e p) E
  have bool_and_eq_true (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
    cases a <;> cases b <;> constructor
    · intro h; cases h
    · intro h; cases h.1
    · intro h; cases h
    · intro h; cases h.1
    · intro h; cases h
    · intro h; cases h.2
    · intro _; exact ⟨rfl, rfl⟩
    · intro _; rfl
  have bool_or_eq_true (a b : Bool) : (a || b) = true ↔ a = true ∨ b = true := by
    cases a <;> cases b <;> constructor
    · intro h; cases h
    · intro h
      cases h with
      | inl h => cases h
      | inr h => cases h
    · intro _; exact Or.inr rfl
    · intro _; rfl
    · intro _; exact Or.inl rfl
    · intro _; rfl
    · intro _; exact Or.inl rfl
    · intro _; rfl
  have bool_not_eq_true (a : Bool) : (!a) = true ↔ a = false := by
    cases a <;> constructor
    · intro _; rfl
    · intro _; rfl
    · intro h; cases h
    · intro h; cases h
  have bool_eq_false_iff (a : Bool) : a = false ↔ ¬ a = true := by
    cases a <;> constructor
    · intro _ h; cases h
    · intro _; rfl
    · intro h; cases h
    · intro h; exact False.elim (h rfl)
  have beq_self_all : ∀ {n : Nat} (a : Fin n), (a == a) = true := by
    intro n
    induction n with
    | zero =>
      intro a
      exact Fin.elim0 a
    | succ n ih =>
      intro a
      refine Fin.cases (motive := fun x => (x == x) = true) ?_ ?_ a
      · rfl
      · intro i
        exact ih i
  have beq_eq_fin {a b : Fin 7} : (a == b) = true ↔ a = b := by
    constructor
    · intro h
      exact LawfulBEq.eq_of_beq h
    · intro h
      subst h
      exact beq_self_all a
  have beq_eq_bool {a b : Bool} : (a == b) = true ↔ a = b := by
    cases a <;> cases b <;> constructor <;> intro h <;> first | rfl | cases h
  have beq_eq_pair {a b : Fin 7 × Fin 7} : (a == b) = true ↔ a = b := by
    constructor
    · intro h
      exact LawfulBEq.eq_of_beq h
    · intro h
      subst h
      rcases a with ⟨a1, a2⟩
      show (a1 == a1 && a2 == a2) = true
      exact (bool_and_eq_true _ _).mpr ⟨beq_self_all a1, beq_self_all a2⟩
  have bne_true_iff_ne {a b : Fin 7} : (a != b) = true ↔ a ≠ b := by
    show (!(a == b)) = true ↔ a ≠ b
    rw [bool_not_eq_true]
    constructor
    · intro hf heq
      subst heq
      have hr : (a == a) = true := beq_eq_fin.mpr rfl
      rw [hr] at hf
      cases hf
    · intro hne
      exact (bool_eq_false_iff (a == b)).mpr (fun ht => hne (beq_eq_fin.mp ht))
  have ball_iff (p : (Fin 7 × Fin 7) → Bool) (l : List (Fin 7 × Fin 7)) :
      ball p l = true ↔ ∀ x ∈ l, p x = true := by
    induction l with
    | nil =>
      unfold ball
      rw [List.foldr_nil]
      constructor
      · intro _ x hx
        cases hx
      · intro _
        rfl
    | cons hd tl ih =>
      unfold ball
      rw [List.foldr_cons]
      change (p hd && List.foldr (fun a r => p a && r) true tl = true ↔ ∀ x ∈ (hd :: tl), p x = true)
      have ih' : List.foldr (fun a r => p a && r) true tl = true ↔ ∀ x ∈ tl, p x = true := ih
      constructor
      · intro h y hy
        have hand := (bool_and_eq_true _ _).mp h
        have hall := ih'.mp hand.2
        rcases List.mem_cons.mp hy with heq | hym
        · subst heq
          exact hand.1
        · exact hall y hym
      · intro h
        exact (bool_and_eq_true _ _).mpr
          ⟨h hd (List.mem_cons.mpr (Or.inl rfl)),
           ih'.mpr (fun y hy => h y (List.mem_cons.mpr (Or.inr hy)))⟩
  have bex_iff (p : (Fin 7 × Fin 7) → Bool) (l : List (Fin 7 × Fin 7)) :
      bex p l = true ↔ ∃ x ∈ l, p x = true := by
    induction l with
    | nil =>
      unfold bex
      rw [List.foldr_nil]
      constructor
      · intro h
        cases h
      · intro h
        rcases h with ⟨_, hx, _⟩
        cases hx
    | cons hd tl ih =>
      unfold bex
      rw [List.foldr_cons]
      change (p hd || List.foldr (fun a r => p a || r) false tl = true ↔ ∃ x ∈ (hd :: tl), p x = true)
      have ih' : List.foldr (fun a r => p a || r) false tl = true ↔ ∃ x ∈ tl, p x = true := ih
      constructor
      · intro h
        have hor := (bool_or_eq_true _ _).mp h
        rcases hor with hp | hex
        · exact ⟨hd, List.mem_cons.mpr (Or.inl rfl), hp⟩
        · rcases ih'.mp hex with ⟨y, hy, py⟩
          exact ⟨y, List.mem_cons.mpr (Or.inr hy), py⟩
      · intro h
        rcases h with ⟨y, hy, py⟩
        rcases List.mem_cons.mp hy with heq | hym
        · subst heq
          exact (bool_or_eq_true _ _).mpr (Or.inl py)
        · exact (bool_or_eq_true _ _).mpr (Or.inr (ih'.mpr ⟨y, hym, py⟩))
  have disj_iff (q e : Fin 7 × Fin 7) :
      disj q e = true ↔ e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2 := by
    unfold disj
    constructor
    · intro h
      have h1 := (bool_and_eq_true _ _).mp h
      have h2 := (bool_and_eq_true _ _).mp h1.1
      have h3 := (bool_and_eq_true _ _).mp h2.1
      exact ⟨bne_true_iff_ne.mp h3.1, bne_true_iff_ne.mp h3.2, bne_true_iff_ne.mp h2.2, bne_true_iff_ne.mp h1.2⟩
    · intro h
      exact (bool_and_eq_true _ _).mpr
        ⟨(bool_and_eq_true _ _).mpr
          ⟨(bool_and_eq_true _ _).mpr
            ⟨bne_true_iff_ne.mpr h.1, bne_true_iff_ne.mpr h.2.1⟩,
           bne_true_iff_ne.mpr h.2.2.1⟩,
         bne_true_iff_ne.mpr h.2.2.2⟩
  have memB_iff (l : List (Fin 7 × Fin 7)) (a : Fin 7 × Fin 7) : memB l a = true ↔ a ∈ l := by
    unfold memB
    constructor
    · intro h
      rcases (bex_iff (fun x => x == a) l).mp h with ⟨x, hx, hxbeq⟩
      have hxa : x = a := beq_eq_pair.mp hxbeq
      subst hxa
      exact hx
    · intro h
      exact (bex_iff (fun x => x == a) l).mpr ⟨a, h, beq_eq_pair.mpr rfl⟩
  have third_iff (q e : Fin 7 × Fin 7) :
      third q e = true ↔
        ∃ p ∈ E, (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) ∧
          (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) := by
    unfold third
    constructor
    · intro h
      rcases (bex_iff (fun p => disj q p && disj e p) E).mp h with ⟨p, hp, hde⟩
      have hand := (bool_and_eq_true _ _).mp hde
      exact ⟨p, hp, (disj_iff q p).mp hand.1, (disj_iff e p).mp hand.2⟩
    · intro h
      rcases h with ⟨p, hp, hq, he⟩
      exact (bex_iff (fun p => disj q p && disj e p) E).mpr
        ⟨p, hp, (bool_and_eq_true _ _).mpr ⟨(disj_iff q p).mpr hq, (disj_iff e p).mpr he⟩⟩
  have bridge (t c : Bool) (h : (!t) = c) : t = false ↔ c = true := by
    constructor
    · intro ht
      rw [ht] at h
      exact h.symm
    · intro hc
      rw [hc] at h
      exact (bool_not_eq_true t).mp h
  let P1 : (Fin 7 × Fin 7) → Bool := fun q =>
    memB E q && ball (fun e => !(disj q e) || third q e) E
  let P2 : (Fin 7 × Fin 7) → Bool := fun q =>
    ball (fun e => !(disj q e) || ((!(third q e)) == (memB S q && memB S e))) E
  have h1 : ball P1 Q = true := rfl
  have h2 : ball P2 E = true := rfl
  constructor
  · have h1' := (ball_iff P1 Q).mp h1
    intro q hq
    have hq' := h1' q hq
    have hand := (bool_and_eq_true _ _).mp hq'
    refine ⟨(memB_iff E q).mp hand.1, ?_⟩
    intro e he hdisj
    have hinner : ball (fun e => !(disj q e) || third q e) E = true := hand.2
    have hall := (ball_iff (fun e => !(disj q e) || third q e) E).mp hinner
    have hor := (bool_or_eq_true _ _).mp (hall e he)
    have hdisjB := (disj_iff q e).mpr hdisj
    cases hor with
    | inl hn =>
      have hdf := (bool_not_eq_true _).mp hn
      rw [hdf] at hdisjB
      cases hdisjB
    | inr ht =>
      exact (third_iff q e).mp ht
  · have h2' := (ball_iff P2 E).mp h2
    intro q hq e he hdisj
    have h2q := h2' q hq
    have hinner : ball (fun e => !(disj q e) || ((!(third q e)) == (memB S q && memB S e))) E = true := h2q
    have hall := (ball_iff (fun e => !(disj q e) || ((!(third q e)) == (memB S q && memB S e))) E).mp hinner
    have hor := (bool_or_eq_true _ _).mp (hall e he)
    have hdisjB := (disj_iff q e).mpr hdisj
    have hbeq : ((!(third q e)) == (memB S q && memB S e)) = true := by
      cases hor with
      | inl hn =>
        have hdf := (bool_not_eq_true _).mp hn
        rw [hdf] at hdisjB
        cases hdisjB
      | inr h =>
        exact h
    have heqb : (!(third q e)) = (memB S q && memB S e) := beq_eq_bool.mp hbeq
    have hbr := bridge (third q e) (memB S q && memB S e) heqb
    constructor
    · intro hnotP
      have hneg : ¬ third q e = true := by
        intro ht
        exact hnotP ((third_iff q e).mp ht)
      have htfalse : third q e = false := (bool_eq_false_iff _).mpr hneg
      have hc : (memB S q && memB S e) = true := hbr.mp htfalse
      have hand := (bool_and_eq_true _ _).mp hc
      exact ⟨(memB_iff S q).mp hand.1, (memB_iff S e).mp hand.2⟩
    · intro hmem
      have hc : (memB S q && memB S e) = true :=
        (bool_and_eq_true _ _).mpr ⟨(memB_iff S q).mpr hmem.1, (memB_iff S e).mpr hmem.2⟩
      have htfalse : third q e = false := hbr.mpr hc
      intro hex
      have httrue : third q e = true := (third_iff q e).mpr hex
      rw [htfalse] at httrue
      cases httrue

end PaperFour.CompletionC11

#print axioms PaperFour.CompletionC11.completion_c11
