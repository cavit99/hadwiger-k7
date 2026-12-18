import PaperFour.CompletionC12
import PaperFour.ExchangeWalkC12
import PaperFour.CompletionSinglePropagation
import PaperFour.CompletionFivePaletteInput
import PaperFour.RootBothMinor

namespace PaperFour.CTwelveFinishFromSingleAndSameFourRoots
open C21 C21.Graph Finset
open scoped Classical
private def c12Edges : List (Fin 7 × Fin 7) :=
  [(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)]

private def c12Pair {V : Type*} [DecidableEq V] (t : Fin 7 → V)
    (q : Fin 7 × Fin 7) : Finset V :=
  {t q.1, t q.2}

private def c12Owns (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) : Prop :=
  (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
  (∀ i j, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m))

private def c12Exact (G : Graph) (A T : Finset (Fin G.n))
    (m : Finset (Finset (Fin G.n))) (f : Fin G.n → Fin 6) : Prop :=
  (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧
  (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (f x = f y ↔ {x,y} ∈ m))

private theorem c12_owns_exact (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x)
    (m : Finset (Fin 7 × Fin 7)) (hm : ∀ q ∈ m, q.1 < q.2)
    (f : Fin G.n → Fin 6) :
    c12Owns G A T t m f ↔ c12Exact G A T (m.image (c12Pair t)) f := by
  have hp (i j : Fin 7) (hij : i < j) :
      ({t i,t j} : Finset (Fin G.n)) ∈ m.image (c12Pair t) ↔ (i,j) ∈ m := by
    constructor
    · intro h
      obtain ⟨q,hq,hqeq⟩ := Finset.mem_image.mp h
      have hi : t i ∈ c12Pair t q := by rw [hqeq]; simp
      have hj : t j ∈ c12Pair t q := by rw [hqeq]; simp
      simp only [c12Pair, Finset.mem_insert, Finset.mem_singleton] at hi hj
      have hord := hm q hq
      have heq : (i,j) = q := by
        rcases hi with hi | hi <;> rcases hj with hj | hj
        all_goals
          have hi' := ht hi
          have hj' := ht hj
          first | exact Prod.ext hi' hj' | omega
      rwa [heq]
    · intro h
      exact Finset.mem_image.mpr ⟨(i,j),h,rfl⟩
  constructor
  · rintro ⟨hf,hcol⟩
    refine ⟨hf,?_⟩
    intro x hx y hy hxy
    obtain ⟨i,hi⟩ := (hT x).1 hx
    obtain ⟨j,hj⟩ := (hT y).1 hy
    rw [← hi, ← hj] at hxy ⊢
    have hij : i ≠ j := fun h => hxy (congrArg t h)
    rcases lt_or_gt_of_ne hij with h | h
    · exact (hcol i j h).trans (hp i j h).symm
    · have hs : ({t i,t j} : Finset (Fin G.n)) = {t j,t i} := by
        ext w
        simp [or_comm]
      rw [hs, eq_comm (a := f (t i)) (b := f (t j))]
      exact (hcol j i h).trans (hp j i h).symm
  · rintro ⟨hf,hcol⟩
    exact ⟨hf, fun i j hij =>
      (hcol (t i) ((hT _).2 ⟨i,rfl⟩) (t j) ((hT _).2 ⟨j,rfl⟩)
        (fun h => hij.ne (ht h))).trans (hp i j hij)⟩

private theorem c12_single_zero_three (G : Graph) (A T : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (ht : Function.Injective t)
    (hT : ∀ x, x ∈ T ↔ ∃ i, t i = x) (hAT : Disjoint A T)
    (hE : ∀ i j, (i,j) ∈ c12Edges ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j))
    (hs : ∃ q ∈ c12Edges, ∃ f, c12Owns G A T t {q} f)
    (hd : ∀ q ∈ c12Edges, ∀ e ∈ c12Edges, ∀ p ∈ c12Edges,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f, c12Owns G A T t {q,e} f)
    (hl : ∀ q ∈ c12Edges, ∀ e ∈ c12Edges, ∀ p ∈ c12Edges,
      [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
      ¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)),
          L k ⊆ A ∪ T ∧ L k ∩ T = {t k.1,t k.2} ∧
          (∀ x ∈ L k, ∀ y ∈ L k, Within G.graph (fun z => z ∈ L k) x y)) ∧
        (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)),
          ∀ l ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)),
            k ≠ l → Disjoint (L k) (L l))) :
    ∃ f, c12Owns G A T t {(0,3)} f := by
  have ord (q : Fin 7 × Fin 7) (hq : q ∈ c12Edges) : q.1 < q.2 :=
    ((hE q.1 q.2).1 hq).1
  have noAdj (q : Fin 7 × Fin 7) (hq : q ∈ c12Edges) :
      ¬ G.graph.Adj (t q.1) (t q.2) := ((hE q.1 q.2).1 hq).2
  have pairEq (q : Fin 7 × Fin 7) (x y : Fin 7)
      (h : q = (x,y) ∨ q = (y,x)) : c12Pair t q = {t x,t y} := by
    rcases h with h | h
    · rw [h]; rfl
    · rw [h]
      ext w
      simp [c12Pair, or_comm]
  have noAdj' (q : Fin 7 × Fin 7) (hq : q ∈ c12Edges) (x y : Fin 7)
      (h : q = (x,y) ∨ q = (y,x)) : ¬ G.graph.Adj (t x) (t y) := by
    intro hadj
    rcases h with h | h
    · exact noAdj q hq (by simpa only [h] using hadj)
    · exact noAdj q hq (by simpa only [h] using hadj.symm)
  have noLink (q e p : Fin 7 × Fin 7) (hq : q ∈ c12Edges)
      (he : e ∈ c12Edges) (hp : p ∈ c12Edges)
      (hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) (u v : Fin G.n)
      (huv : c12Pair t q = {u,v}) :
      ¬ ∃ X Y Z : Finset (Fin G.n),
        X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧
        Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
        X ∩ T = {t e.1,t e.2} ∧ Y ∩ T = {t p.1,t p.2} ∧ Z ∩ T = {u,v} ∧
        (∀ S : Finset (Fin G.n), S = X ∨ S = Y ∨ S = Z →
          ∀ a ∈ S, ∀ b ∈ S, Within G.graph (fun w => w ∈ S) a b) := by
    rintro ⟨X,Y,Z,hX,hY,hZ,hXY,hXZ,hYZ,hXT,hYT,hZT,hconn⟩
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
    let L (k : Fin 7 × Fin 7) := if k = q then Z else if k = e then X else Y
    have hLq : L q = Z := if_pos rfl
    have hLe : L e = X := by simp [L, Ne.symm hqe]
    have hLp : L p = Y := by simp [L, Ne.symm hqp, Ne.symm hep]
    apply hl q hq e he p hp hn
    refine ⟨L, ?_, ?_⟩
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk
      rcases hk with hk | hk | hk
      · rw [hk, hLq]
        exact ⟨hZ, hZT.trans huv.symm, hconn Z (Or.inr (Or.inr rfl))⟩
      · rw [hk, hLe]
        exact ⟨hX, hXT, hconn X (Or.inl rfl)⟩
      · rw [hk, hLp]
        exact ⟨hY, hYT, hconn Y (Or.inr (Or.inl rfl))⟩
    · intro k hk l hkl hne
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk hkl
      rcases hk with hk | hk | hk <;> rcases hkl with hkl | hkl | hkl <;>
        rw [hk,hkl] at hne ⊢
      all_goals
        first
        | exact (hne rfl).elim
        | simpa only [hLq,hLe,hLp] using hXY
        | simpa only [hLq,hLe,hLp] using hXY.symm
        | simpa only [hLq,hLe,hLp] using hXZ
        | simpa only [hLq,hLe,hLp] using hXZ.symm
        | simpa only [hLq,hLe,hLp] using hYZ
        | simpa only [hLq,hLe,hLp] using hYZ.symm
  let S (q : Fin 7 × Fin 7) := ∃ f, c12Owns G A T t {q} f
  have move (q r e p : Fin 7 × Fin 7) (x y z : Fin 7) (h : S q)
      (hq : q ∈ c12Edges) (hr : r ∈ c12Edges) (he : e ∈ c12Edges)
      (hp : p ∈ c12Edges)
      (hqxy : q = (x,y) ∨ q = (y,x)) (hrxz : r = (x,z) ∨ r = (z,x))
      (hn : [e.1,e.2,p.1,p.2,x,y,z].Nodup)
      (hc : ∀ i : Fin 7, i ∈ ({e.1,e.2,p.1,p.2,x,y,z} : Finset (Fin 7)))
      (hqe : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup)
      (hqp : [q.1,q.2,p.1,p.2,e.1,e.2].Nodup)
      (hre : [r.1,r.2,e.1,e.2,p.1,p.2].Nodup) : S r := by
    obtain ⟨f,hf⟩ := h
    have hqpair := pairEq q x y hqxy
    have hrpair := pairEq r x z hrxz
    have hnf : [t e.1,t e.2,t p.1,t p.2,t x,t y,t z].Nodup := by
      simpa [List.nodup_cons, ht.eq_iff] using hn
    have hset : ({t e.1,t e.2,t p.1,t p.2,t x,t y,t z} : Finset (Fin G.n)) = T := by
      ext w
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hw
        rcases hw with h | h | h | h | h | h | h <;>
          exact (hT w).2 ⟨_,h.symm⟩
      · intro hw
        obtain ⟨i,hi⟩ := (hT w).1 hw
        rw [← hi]
        simpa only [Finset.mem_insert, Finset.mem_singleton, ht.eq_iff] using hc i
    have hsingle := (c12_owns_exact G A T t ht hT {q}
      (by simpa using ord q hq) f).1 hf
    rw [Finset.image_singleton,hqpair] at hsingle
    have forbid (k l : Fin 7 × Fin 7) (hk : k ∈ c12Edges) (hL : l ∈ c12Edges)
        (hnd : [q.1,q.2,k.1,k.2,l.1,l.2].Nodup) :
        ¬ ∃ g, c12Exact G A T {{t x,t y},{t k.1,t k.2}} g := by
      rintro ⟨g,hg⟩
      apply hd q hq k hk l hL hnd
      refine ⟨g,(c12_owns_exact G A T t ht hT {q,k} ?_ g).2 ?_⟩
      · intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with hw | hw
        · rw [hw]; exact ord q hq
        · rw [hw]; exact ord k hk
      · rw [Finset.image_insert, Finset.image_singleton, hqpair]
        exact hg
    obtain ⟨g,hg,_⟩ :=
      PaperFour.CompletionSinglePropagation.completion_single_propagation
        G A T (t e.1) (t e.2) (t p.1) (t p.2) (t x) (t y) (t z) f
        hAT hnf hset (noAdj e he) (noAdj p hp) (noAdj' q hq x y hqxy)
        (noAdj' r hr x z hrxz) hsingle (forbid e p he hp hqe)
        (forbid p e hp he hqp) (noLink q e p hq he hp hqe _ _ hqpair)
        (noLink r e p hr he hp hre _ _ hrpair)
    refine ⟨g,(c12_owns_exact G A T t ht hT {r}
      (by simpa using ord r hr) g).2 ?_⟩
    rwa [Finset.image_singleton, hrpair]
  have m02 (h : S (0,2)) : S (0,3) := by
    apply move (0,2) (0,3) (1,4) (5,6) 0 2 3 h <;> decide
  have m25 (h : S (2,5)) : S (0,2) := by
    apply move (2,5) (0,2) (1,4) (3,6) 2 5 0 h <;> decide
  have m36 (h : S (3,6)) : S (0,3) := by
    apply move (3,6) (0,3) (1,4) (2,5) 3 6 0 h <;> decide
  have m56 (h : S (5,6)) : S (3,6) := by
    apply move (5,6) (3,6) (0,2) (1,4) 6 5 3 h <;> decide
  have m46 (h : S (4,6)) : S (5,6) := by
    apply move (4,6) (5,6) (0,3) (1,2) 6 4 5 h <;> decide
  have m14 (h : S (1,4)) : S (4,6) := by
    apply move (1,4) (4,6) (0,3) (2,5) 4 1 6 h <;> decide
  have m12 (h : S (1,2)) : S (2,5) := by
    apply move (1,2) (2,5) (0,3) (4,6) 2 1 5 h <;> decide
  obtain ⟨q,hq,h⟩ := hs
  simp only [c12Edges, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with hq | hq | hq | hq | hq | hq | hq | hq <;> subst q
  · exact m02 h
  · exact h
  · exact m02 (m25 (m12 h))
  · exact m36 (m56 (m46 (m14 h)))
  · exact m02 (m25 h)
  · exact m36 h
  · exact m36 (m56 (m46 h))
  · exact m36 (m56 h)

private theorem c12_model_contact {U V : Type*} {K : SimpleGraph U} {H : SimpleGraph V}
    (N : C21.Model K H) (i j : U) (h : K.Adj i j) :
    ∃ x, N.bag i x ∧ ∃ y, N.bag j y ∧ H.Adj x y := by
  cases N
  first | solve_by_elim | aesop

private theorem c12_complete_reindex {U W V : Type*}
    {K : SimpleGraph U} {H : SimpleGraph V} (N : C21.Model K H)
    (r : W → U) (hr : Function.Injective r)
    (hc : ∀ i j, i ≠ j → ∃ x, N.bag (r i) x ∧ ∃ y, N.bag (r j) y ∧ H.Adj x y) :
    ∃ M : C21.Model (⊤ : SimpleGraph W) H, M.bag = fun i => N.bag (r i) := by
  cases N with
  | mk bag =>
    let M : C21.Model (⊤ : SimpleGraph W) H := by
      fconstructor
      · exact fun i => bag (r i)
      all_goals
        first
        | (intro i j hij
           change i ≠ j at hij
           obtain ⟨x,hx,y,hy,hxy⟩ := hc i j hij
           first
           | exact ⟨x,hx,y,hy,hxy⟩
           | exact ⟨x,hx,y,hxy,hy⟩
           | exact ⟨x,y,hx,hy,hxy⟩
           | exact ⟨x,y,hx,hxy,hy⟩
           | exact ⟨x,y,hxy,hx,hy⟩
           | exact ⟨x,y,⟨hx,hy⟩,hxy⟩
           | exact ⟨⟨x,hx⟩,⟨y,hy⟩,hxy⟩)
        | (clear hc
           intro i
           solve_by_elim (maxDepth := 3))
        | (clear hc
           intro i j
           have heq : r i = r j → i = j := fun h => hr h
           have hne : i ≠ j → r i ≠ r j := fun h e => h (heq e)
           first
           | (intro x hx hy
              apply heq
              solve_by_elim (maxDepth := 4))
           | (intros
              first
              | solve_by_elim (maxDepth := 4)
              | grind))
        | (clear hc
           intros
           first
           | solve_by_elim (maxDepth := 4)
           | grind)
    exact ⟨M,rfl⟩
theorem ctwelve_finish_from_single_and_same_four_roots : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → Disjoint A B → (∀ i, t i ∉ A ∧ t i ∉ B) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let R : Finset (Fin 7) := {0,2,3,6}; ∀ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph, (∀ i : ↥R, M.bag i (t i.val)) → (∀ (i : ↥R) x, M.bag i x → x ∈ insert (t i.val) B) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ i j, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∃ q ∈ E, ∃ f, owns {q} f) → (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f, owns {q,e} f) → (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), L k ⊆ A ∪ T ∧ L k ∩ T = {t k.1,t k.2} ∧ (∀ x ∈ L k, ∀ y ∈ L k, Within G.graph (fun z => z ∈ L k) x y)) ∧ (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), ∀ l ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), k ≠ l → Disjoint (L k) (L l))) → (∀ (D : Finset (Fin G.n)) (s : Fin 5 → Fin G.n) (c : Fin G.n → Fin 5) (J : Finset (Fin 5 × Fin 5)) (K : SimpleGraph (Fin 5)), (∀ i, s i ∈ D ∧ c (s i) = i) → (∀ x ∈ D, ∀ y ∈ D, G.graph.Adj x y → c x ≠ c y) → (∀ e ∈ J, e.1 < e.2) → (∀ i j, K.Adj i j ↔ (i,j) ∈ J ∨ (j,i) ∈ J) → (∀ i j k, K.Adj i j → K.Adj j k → ¬ K.Adj k i) → J.card ≤ 6 → (∀ e ∈ J, Within G.graph (fun x => x ∈ D ∧ (c x = e.1 ∨ c x = e.2)) (s e.1) (s e.2)) → ∃ N : C21.Model K G.graph, (∀ i, N.bag i (s i)) ∧ (∀ i x, N.bag i x → x ∈ D)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G A B T t ht hT hAB hOutside hInd E hE R M hMr hMs owns hs hd hl hKM
  change ∀ i j, (i,j) ∈ c12Edges ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) at hE
  have hAT : Disjoint A T := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx hxT
    obtain ⟨i,hi⟩ := (hT x).1 hxT
    exact (hOutside i).1 (by rwa [hi])
  obtain ⟨f,hf⟩ := c12_single_zero_three G A T t ht hT hAT hE hs hd hl
  have h03 : (0 : Fin 7) < 3 := by decide
  have hsingle := (c12_owns_exact G A T t ht hT {(0,3)}
    (by simpa using h03) f).1 hf
  rw [Finset.image_singleton] at hsingle
  let a : Fin 5 → Fin 7 := ![1,2,4,5,6]
  let b : Fin 7 → Fin 5 := ![0,0,1,0,2,3,4]
  let s : Fin 5 → Fin G.n := fun i => t (a i)
  let J : Finset (Fin 5 × Fin 5) := {(0,1),(0,2),(1,3),(2,4),(3,4)}
  let D := (A ∪ T).filter (fun x => f x ≠ f (t 0))
  have hba : ∀ i : Fin 5, b (a i) = i := by
    dsimp only [a,b]
    decide
  have ha : Function.Injective a := by
    intro i j hij
    exact (hba i).symm.trans ((congrArg b hij).trans (hba j))
  have hsInj : Function.Injective s := by
    intro i j h
    exact ha (ht h)
  have hab : ∀ i : Fin 7, i = 3 ∨ i = 0 ∨ a (b i) = i := by
    dsimp only [a,b]
    decide
  have haOutside : ∀ j : Fin 5, a j ≠ 3 ∧ a j ≠ 0 := by
    dsimp only [a]
    decide
  have hsT : ∀ x, x ∈ (T.erase (t 0)).erase (t 3) ↔ ∃ j, s j = x := by
    intro x
    simp only [Finset.mem_erase]
    constructor
    · rintro ⟨hx3,hx0,hxT⟩
      obtain ⟨i,hi⟩ := (hT x).1 hxT
      rw [← hi] at hx3 hx0
      have h := ((hab i).resolve_left (fun e => hx3 (congrArg t e))).resolve_left
        (fun e => hx0 (congrArg t e))
      exact ⟨b i,(congrArg t h).trans hi⟩
    · rintro ⟨j,hj⟩
      change t (a j) = x at hj
      rw [← hj]
      exact ⟨fun h => (haOutside j).1 (ht h), fun h => (haOutside j).2 (ht h),
        (hT _).2 ⟨_,rfl⟩⟩
  have hJE : ∀ e ∈ J, (a e.1,a e.2) ∈ c12Edges := by
    intro e he
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he | he | he <;> subst e <;>
      dsimp only [a,c12Edges] <;> decide
  have hJord : ∀ e ∈ J, e.1 < e.2 := by
    intro e he
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he | he | he <;> subst e <;> decide
  have hmate : ∀ e ∈ J,
      ∃ p ∈ c12Edges, [(0 : Fin 7),3,a e.1,a e.2,p.1,p.2].Nodup := by
    intro e he
    simp only [J, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with he | he | he | he | he <;> subst e
    · exact ⟨(4,6),by decide,by dsimp only [a]; decide⟩
    · exact ⟨(2,5),by decide,by dsimp only [a]; decide⟩
    · exact ⟨(1,4),by decide,by dsimp only [a]; decide⟩
    · exact ⟨(1,2),by decide,by dsimp only [a]; decide⟩
    · exact ⟨(1,2),by decide,by dsimp only [a]; decide⟩
  have hforbid : ∀ e ∈ J, ¬ ∃ g, c12Exact G A T {{t 0,t 3},{s e.1,s e.2}} g := by
    intro e he
    rintro ⟨g,hg⟩
    let k := (a e.1,a e.2)
    have hk : k ∈ c12Edges := hJE e he
    have hord : k.1 < k.2 := ((hE k.1 k.2).1 hk).1
    obtain ⟨p,hp,hn⟩ := hmate e he
    have hq : ((0,3) : Fin 7 × Fin 7) ∈ c12Edges := by decide
    apply hd (0,3) hq k hk p hp hn
    refine ⟨g,(c12_owns_exact G A T t ht hT {(0,3),k} ?_ g).2 ?_⟩
    · intro l h
      simp only [Finset.mem_insert, Finset.mem_singleton] at h
      rcases h with h | h
      · rw [h]; exact h03
      · rw [h]; exact hord
    · rw [Finset.image_insert, Finset.image_singleton]
      exact hg
  obtain ⟨c,hcs,hcp,hpath,hJcard⟩ :=
    PaperFour.CompletionFivePaletteInput.completion_five_palette_input
      G A T (t 0) (t 3) s J f hAT ((hT _).2 ⟨0,rfl⟩) ((hT _).2 ⟨3,rfl⟩)
      (fun h => h03.ne (ht h)) hsInj hsT
      (fun e he => ⟨hJord e he, ((hE _ _).1 (hJE e he)).2⟩)
      hInd hsingle hforbid
  let rel (i j : Fin 5) : Prop := (i,j) ∈ J ∨ (j,i) ∈ J
  have hSym (i j : Fin 5) (h : rel i j) : rel j i := Or.symm h
  have hLoop (i : Fin 5) : ¬ rel i i := by
    rintro (h | h) <;> exact (lt_irrefl i) (hJord (i,i) h)
  let K : SimpleGraph (Fin 5) :=
    { Adj := rel
      symm := by
        first | exact @hSym | exact ⟨@hSym⟩
      loopless := by
        first | exact hLoop | exact ⟨hLoop⟩ }
  have htriFree : ∀ i j k : Fin 5, ¬ (rel i j ∧ rel j k ∧ rel k i) := by
    dsimp only [rel,J]
    first
    | decide
    | have hCases : ∀ i : Fin 5, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
        decide
      intro i j k
      rcases hCases i with hi | hi | hi | hi | hi <;> subst i <;>
        rcases hCases j with hj | hj | hj | hj | hj <;> subst j <;>
        rcases hCases k with hk | hk | hk | hk | hk <;> decide
  have htri : ∀ i j k, K.Adj i j → K.Adj j k → ¬ K.Adj k i := by
    intro i j k hij hjk hki
    exact htriFree i j k ⟨hij,hjk,hki⟩
  obtain ⟨N,hNr,hNs⟩ := hKM D s c J K hcs hcp hJord (fun _ _ => Iff.rfl)
    htri hJcard hpath
  let L : List (Fin 7) := [1,2,4,5,6]
  let Q : List (Fin 7) := [0,2,3,6]
  have hRQ : Q.toFinset = R := by
    dsimp only [Q,R]
    decide
  have hcover : ∀ e ∈ c12Edges,
      e.1 ∈ L ∧ e.2 ∈ L ∨ e.1 ∈ Q ∧ e.2 ∈ Q := by
    intro e he
    simp only [c12Edges, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with he | he | he | he | he | he | he | he <;> subst e <;>
      dsimp only [L,Q] <;> decide
  have hmem : ∀ i j : Fin 7,
      (c12Edges.contains (i,j) || c12Edges.contains (j,i)) = true ↔
        (i,j) ∈ c12Edges ∨ (j,i) ∈ c12Edges := by
    intro i j
    simp
  have hmiss : ∀ i j, i ≠ j →
      ((c12Edges.contains (i,j) || c12Edges.contains (j,i)) = true ↔
        ¬ G.graph.Adj (t i) (t j)) := by
    intro i j hij
    rw [hmem i j, hE i j, hE j i]
    constructor
    · rintro (⟨_,h⟩ | ⟨_,h⟩)
      · exact h
      · exact fun hadj => h hadj.symm
    · intro h
      rcases lt_or_gt_of_ne hij with hij | hij
      · exact Or.inl ⟨hij,h⟩
      · exact Or.inr ⟨hij,fun hadj => h hadj.symm⟩
  have hoff : ∀ i j : Fin 5,
      (c12Edges.contains (a i,a j) || c12Edges.contains (a j,a i)) = true ↔
        (i,j) ∈ J ∨ (j,i) ∈ J := by
    dsimp only [a,J,c12Edges]
    decide
  have hLIn : ∀ i : Fin 7, i = 3 ∨ i = 0 ∨ i ∈ L.toFinset := by
    dsimp only [L]
    decide
  have hLOut : ∀ i : Fin 7, i ∉ L.toFinset ∨ (i ≠ 3 ∧ i ≠ 0) := by
    dsimp only [L]
    decide
  have hrA (i : ↥L.toFinset) : a (b i.val) = i.val := by
    have hn := (hLOut i.val).resolve_left (fun h => h i.property)
    exact ((hab i.val).resolve_left hn.1).resolve_left hn.2
  let r : ↥L.toFinset → Fin 5 := fun i => b i.val
  have hr : Function.Injective r := by
    intro i j h
    apply Subtype.ext
    exact (hrA i).symm.trans ((congrArg a h).trans (hrA j))
  have hcontact : ∀ i j : ↥L.toFinset, i ≠ j →
      ∃ x, N.bag (r i) x ∧ ∃ y, N.bag (r j) y ∧ G.graph.Adj x y := by
    intro i j hij
    by_cases hk : K.Adj (r i) (r j)
    · exact c12_model_contact N _ _ hk
    · refine ⟨s (r i),hNr _,s (r j),hNr _,?_⟩
      by_contra hn
      have hne : a (r i) ≠ a (r j) := fun h => hij (hr (ha h))
      have he := (hmiss (a (r i)) (a (r j)) hne).2 hn
      exact hk ((hoff (r i) (r j)).1 he)
  obtain ⟨NA,hNA⟩ := c12_complete_reindex N r hr hcontact
  have hD : D ⊆ A ∪ image t L.toFinset := by
    intro x hx
    change x ∈ (A ∪ T).filter (fun y => f y ≠ f (t 0)) at hx
    obtain ⟨hxU,hxF⟩ := Finset.mem_filter.mp hx
    rcases Finset.mem_union.mp hxU with hA | hTx
    · exact Finset.mem_union_left _ hA
    · obtain ⟨i,hi⟩ := (hT x).1 hTx
      have hf03 : f (t 0) = f (t 3) := (hf.2 0 3 h03).2 (by simp)
      have hi0 : i ≠ 0 := by
        intro h
        exact hxF (by rw [← hi,h])
      have hi3 : i ≠ 3 := by
        intro h
        exact hxF (by rw [← hi,h,hf03])
      have hiL := ((hLIn i).resolve_left hi3).resolve_left hi0
      exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hiL,hi⟩)
  have hBroot : ∃ MB : C21.Model (⊤ : SimpleGraph (↥R)) G.graph,
      (∀ i : ↥R, MB.bag i (t i.val)) ∧
      (∀ (i : ↥R) x, MB.bag i x → x ∈ B ∪ image t R) := by
    refine ⟨M,hMr,?_⟩
    intro i x hx
    rcases Finset.mem_insert.mp (hMs i x hx) with h | h
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i.val,i.property,h.symm⟩)
    · exact Finset.mem_union_left _ h
  apply PaperFour.RootBothMinor.root_both_minor G t A B ht hAB hOutside
    c12Edges L Q hmiss hcover
  · refine ⟨NA,?_,?_⟩
    · intro i
      rw [hNA]
      have h := hNr (r i)
      change N.bag (r i) (t (a (b i.val))) at h
      rwa [hrA i] at h
    · intro i x hx
      rw [hNA] at hx
      exact hD (hNs (r i) x hx)
  · rw [hRQ]
    exact hBroot

end PaperFour.CTwelveFinishFromSingleAndSameFourRoots

#print axioms PaperFour.CTwelveFinishFromSingleAndSameFourRoots.ctwelve_finish_from_single_and_same_four_roots
