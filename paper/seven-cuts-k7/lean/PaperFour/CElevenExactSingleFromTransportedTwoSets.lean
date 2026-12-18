import PaperFour.RetainedColourFromOwnedCutPartition
import PaperFour.CutColourMatching
import PaperFour.CompletionC11

namespace PaperFour.CElevenExactSingleFromTransportedTwoSets
open C21 C21.Graph Finset
open scoped Classical
theorem celeven_exact_single_from_transported_two_sets : ∀ (G : Graph) (A B T H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (P : Fin 7 → Finset (Fin G.n)), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ z, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z, z ∈ T ↔ ∃ i, t i = z) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,1),(0,4),(1,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B) → (∀ i j, i ≠ j → Disjoint (P i) (P j)) → (∀ i, ∀ x ∈ P i, ∀ y ∈ P i, Within G.graph (fun z => z ∈ P i) x y) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ i, Disjoint (P i) H ∧ Disjoint (P i) L) → (∀ U ∈ [H,L], ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z => z ∈ U) x y) → let touch := fun (R S : Finset (Fin G.n)) => ∃ x ∈ R, ∃ y ∈ S, G.graph.Adj x y; touch H L → touch H (P 5) → (∀ i ∈ ([0,1,3] : List (Fin 7)), touch H (P i) ∧ touch L (P i)) → (∀ i, touch H (P i) ∨ touch L (P i)) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ i j, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f, owns {q,e} f) → ∃ q ∈ E, ∃ f, owns {q} f := by
  intro G A B T H L t P hcrit hsep hT hinj ht hind
  intro E hE hP hPP hPc hHB hLB hHL hPH hconn
  intro touch _hHL hH5 hcommon hall
  intro owns hban
  classical
  have tm (i : Fin 7) : t i ∈ T := (ht _).2 ⟨i, rfl⟩
  have hBA : Disjoint B (A ∪ T) := by
    apply Finset.disjoint_left.mpr
    intro x hx hy
    rcases Finset.mem_union.mp hy with ha | ht'
    · exact (Finset.disjoint_left.mp hsep.1) ha hx
    · exact ((hT x).mp ht').2 hx
  have hAT : Disjoint A T :=
    Finset.disjoint_left.mpr fun _ hx hy => ((hT _).mp hy).1 hx
  have hBn : B.Nonempty := by
    obtain ⟨x, hx, _⟩ := hH5
    exact ⟨x, hHB hx⟩
  let idx (x : Fin G.n) : Fin 7 :=
    if hx : x ∈ T then Classical.choose ((ht x).mp hx) else 0
  have tidx (x : Fin G.n) (hx : x ∈ T) : t (idx x) = x := by
    simpa only [idx, dif_pos hx] using Classical.choose_spec ((ht x).mp hx)
  have idxt (i : Fin 7) : idx (t i) = i := hinj (tidx _ (tm i))
  let proper := fun (f : Fin G.n → Fin 6) =>
    ∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v
  have colour (a b : Fin 7) (ha : touch H (P a)) (hb : touch L (P b)) :
      ∃ f : Fin G.n → Fin 6, proper f ∧
        (∀ i, a ≠ i → touch H (P i) → f (t a) ≠ f (t i)) ∧
        (∀ i, b ≠ i → touch L (P i) → f (t b) ≠ f (t i)) := by
    let Q (i : Fin 7) := P i ∪ H.filter (fun _ => i = a) ∪ L.filter (fun _ => i = b)
    have qm (i : Fin 7) (z : Fin G.n) :
        z ∈ Q i ↔ z ∈ P i ∨ (z ∈ H ∧ i = a) ∨ (z ∈ L ∧ i = b) := by
      simp only [Q, Finset.mem_union, Finset.mem_filter, or_assoc]
    have pq (i : Fin 7) {z : Fin G.n} (hz : z ∈ P i) : z ∈ Q i :=
      (qm i z).2 (Or.inl hz)
    have hq {i : Fin 7} {z : Fin G.n} (hz : z ∈ H) (hi : i = a) : z ∈ Q i :=
      (qm i z).2 (Or.inr (Or.inl ⟨hz, hi⟩))
    have lq {i : Fin 7} {z : Fin G.n} (hz : z ∈ L) (hi : i = b) : z ∈ Q i :=
      (qm i z).2 (Or.inr (Or.inr ⟨hz, hi⟩))
    have qloc (i : Fin 7) {z : Fin G.n} (hz : z ∈ Q i) : z = t i ∨ z ∈ B := by
      rcases (qm i z).1 hz with hp | ⟨hh, _⟩ | ⟨hl, _⟩
      · exact Finset.mem_insert.mp ((hP i).2 hp)
      · exact Or.inr (hHB hh)
      · exact Or.inr (hLB hl)
    have qcut (i : Fin 7) (z : Fin G.n) (hz : z ∈ T) : z ∈ Q i ↔ z = t i := by
      constructor
      · intro h
        exact (qloc i h).resolve_right ((hT z).mp hz).2
      · intro h
        rw [h]
        exact pq i (hP i).1
    have qdisj (i j : Fin 7) (hne : i ≠ j) : Disjoint (Q i) (Q j) := by
      apply Finset.disjoint_left.mpr
      intro z hi hj
      rcases (qm i z).1 hi with hp | ⟨hh, hi'⟩ | ⟨hl, hi'⟩ <;>
        rcases (qm j z).1 hj with hp' | ⟨hh', hj'⟩ | ⟨hl', hj'⟩
      · exact (Finset.disjoint_left.mp (hPP i j hne)) hp hp'
      · exact (Finset.disjoint_left.mp (hPH i).1) hp hh'
      · exact (Finset.disjoint_left.mp (hPH i).2) hp hl'
      · exact (Finset.disjoint_left.mp (hPH j).1) hp' hh
      · exact hne (hi'.trans hj'.symm)
      · exact (Finset.disjoint_left.mp hHL) hh hl'
      · exact (Finset.disjoint_left.mp (hPH j).2) hp' hl
      · exact (Finset.disjoint_left.mp hHL) hh' hl
      · exact hne (hi'.trans hj'.symm)
    have root (i : Fin 7) (z : Fin G.n) (hz : z ∈ Q i) :
        Within G.graph (fun v => v ∈ Q i) z (t i) := by
      have fromP (y : Fin G.n) (hy : y ∈ P i) :
          Within G.graph (fun v => v ∈ Q i) y (t i) :=
        Within.mono (fun _ hv => pq i hv) (hPc i y hy (t i) (hP i).1)
      rcases (qm i z).1 hz with hp | ⟨hh, hi⟩ | ⟨hl, hi⟩
      · exact fromP z hp
      · obtain ⟨x, hx, y, hy, hxy⟩ := ha
        have hy' : y ∈ P i := by simpa only [hi] using hy
        have path : Within G.graph (fun v => v ∈ Q i) z x :=
          Within.mono (fun _ hv => hq hv hi) (hconn H (by simp) z hh x hx)
        exact (path.step hxy (pq i hy')).trans (fromP y hy')
      · obtain ⟨x, hx, y, hy, hxy⟩ := hb
        have hy' : y ∈ P i := by simpa only [hi] using hy
        have path : Within G.graph (fun v => v ∈ Q i) z x :=
          Within.mono (fun _ hv => lq hv hi) (hconn L (by simp) z hl x hx)
        exact (path.step hxy (pq i hy')).trans (fromP y hy')
    have bags (u : Fin G.n) (hu : u ∈ T) :
        Q (idx u) ⊆ B ∪ T ∧
        (∀ x ∈ T, x ∈ Q (idx u) ↔ x = u) ∧
        (∀ x ∈ Q (idx u), ∀ y ∈ Q (idx u),
          Within G.graph (fun z => z ∈ Q (idx u)) x y) ∧
        G.graph.IsIndepSet (↑(Q (idx u) ∩ T) : Set (Fin G.n)) := by
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro z hz
        rcases qloc (idx u) hz with he | hB
        · exact Finset.mem_union_right B (he.symm ▸ tm (idx u))
        · exact Finset.mem_union_left T hB
      · intro x hx
        simpa only [tidx u hu] using qcut (idx u) x hx
      · intro x hx y hy
        exact (root _ x hx).trans (root _ y hy).reverse
      · intro x hx y hy hne
        change x ∈ Q (idx u) ∩ T at hx
        change y ∈ Q (idx u) ∩ T at hy
        obtain ⟨hxQ, hxT⟩ := Finset.mem_inter.mp hx
        obtain ⟨hyQ, hyT⟩ := Finset.mem_inter.mp hy
        exact (hne (((qcut _ x hxT).mp hxQ).trans ((qcut _ y hyT).mp hyQ).symm)).elim
    have bagdisj (u : Fin G.n) (hu : u ∈ T) (v : Fin G.n) (hv : v ∈ T)
        (hne : u ≠ v) : Disjoint (Q (idx u)) (Q (idx v)) := by
      apply qdisj
      intro he
      exact hne ((tidx u hu).symm.trans ((congrArg t he).trans (tidx v hv)))
    obtain ⟨f, hf, _, hcontact⟩ :=
      RetainedColourFromOwnedCutPartition.retained_colour_from_owned_cut_partition
        G B A T T (fun x => x) (fun x => Q (idx x)) hcrit hBA hAT hBn
        (fun _ h => h) (fun _ h => h) (fun _ _ => rfl) bags bagdisj
    refine ⟨f, hf, ?_, ?_⟩
    · intro i hne hi
      apply hcontact (t a) (tm a) (t i) (tm i) (fun h => hne (hinj h))
      change touch (Q (idx (t a))) (Q (idx (t i)))
      simp only [idxt]
      obtain ⟨x, hx, y, hy, hxy⟩ := hi
      exact ⟨x, hq hx rfl, y, pq i hy, hxy⟩
    · intro i hne hi
      apply hcontact (t b) (tm b) (t i) (tm i) (fun h => hne (hinj h))
      change touch (Q (idx (t b))) (Q (idx (t i)))
      simp only [idxt]
      obtain ⟨x, hx, y, hy, hxy⟩ := hi
      exact ⟨x, lq hx rfl, y, pq i hy, hxy⟩
  let apart := fun (q e : Fin 7 × Fin 7) =>
    e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2
  let exceptional := ([(1,5),(4,6)] : List (Fin 7 × Fin 7))
  have complete : ∀ q ∈ E, ∀ e ∈ E, apart q e →
      ((¬ ∃ p ∈ E, apart q p ∧ apart e p) ↔ q ∈ exceptional ∧ e ∈ exceptional) := by
    first
    | exact CompletionC11.completion_c11.2
    | intro q hq e he
      simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hq he
      rcases hq with hq | hq | hq | hq | hq | hq | hq | hq | hq <;>
        rcases he with he | he | he | he | he | he | he | he | he <;>
        rw [hq, he] <;> dsimp only [E, apart, exceptional] <;> decide
  have finish (f : Fin G.n → Fin 6) (hf : proper f) (c d : Fin 7)
      (hcover : ∀ e ∈ E, f (t e.1) = f (t e.2) →
        c ∈ ({e.1,e.2} : Finset (Fin 7)) ∨ d ∈ ({e.1,e.2} : Finset (Fin 7)))
      (hforbid : f (t 1) ≠ f (t 5) ∨ f (t 4) ≠ f (t 6)) :
      ∃ q ∈ E, ∃ g, owns {q} g := by
    let m := E.toFinset.filter (fun e => f (t e.1) = f (t e.2))
    have mf (e : Fin 7 × Fin 7) (he : e ∈ m) : f (t e.1) = f (t e.2) :=
      (Finset.mem_filter.mp he).2
    have me (e : Fin 7 × Fin 7) (he : e ∈ m) : e ∈ E :=
      List.mem_toFinset.mp (Finset.mem_filter.mp he).1
    have hft : ∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → f x ≠ f y :=
      fun x hx y hy => hf x (Finset.mem_union_right A hx) y (Finset.mem_union_right A hy)
    obtain ⟨hpos, _, hd, hc⟩ :=
      CutColourMatching.cut_colour_matching G T t E.toFinset f hinj ht
        (fun i j => by simpa only [List.mem_toFinset] using hE i j) hind hft
    have makeOwn (s : Finset (Fin 7 × Fin 7)) (hs : m = s) : owns s f := by
      refine ⟨hf, ?_⟩
      intro i j hij
      rw [← hs]
      constructor
      · intro heq
        rcases (hc i j (ne_of_lt hij)).mp heq with hm | hm
        · exact hm
        · exact (not_lt_of_ge (le_of_lt hij) ((hE j i).mp (me (j,i) hm)).1).elim
      · exact mf (i,j)
    have collision (q e : Fin 7 × Fin 7) (hq : q ∈ m) (he : e ∈ m)
        (hne : q ≠ e) (v : Fin 7) (hvq : v ∈ ({q.1,q.2} : Finset (Fin 7)))
        (hve : v ∈ ({e.1,e.2} : Finset (Fin 7))) : False :=
      (Finset.disjoint_left.mp (hd q hq e he hne)) hvq hve
    have noThree (q e p : Fin 7 × Fin 7) (hq : q ∈ m) (he : e ∈ m) (hp : p ∈ m)
        (hqe : q ≠ e) (hqp : q ≠ p) (hep : e ≠ p) : False := by
      rcases hcover q (me _ hq) (mf _ hq) with hqc | hqd <;>
        rcases hcover e (me _ he) (mf _ he) with hec | hed <;>
        rcases hcover p (me _ hp) (mf _ hp) with hpc | hpd <;>
        first
        | exact collision q e hq he hqe c hqc hec
        | exact collision q e hq he hqe d hqd hed
        | exact collision q p hq hp hqp c hqc hpc
        | exact collision q p hq hp hqp d hqd hpd
        | exact collision e p he hp hep c hec hpc
        | exact collision e p he hp hep d hed hpd
    have hmpos : 0 < m.card := by
      change 1 ≤ m.card at hpos
      omega
    obtain ⟨q, hq⟩ := Finset.card_pos.mp hmpos
    by_cases hs : m = {q}
    · exact ⟨q, me q hq, f, makeOwn _ hs⟩
    have extra : ∃ e ∈ m, e ≠ q := by
      by_contra hn
      apply hs
      ext e
      simp only [Finset.mem_singleton]
      exact ⟨fun he => by_contra fun hne => hn ⟨e, he, hne⟩, fun h => h.symm ▸ hq⟩
    obtain ⟨e, he, hne⟩ := extra
    have hmDouble : m = {q,e} := by
      ext p
      simp only [Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hp
        by_cases hq' : p = q
        · exact Or.inl hq'
        by_cases he' : p = e
        · exact Or.inr he'
        exact (noThree q e p hq he hp hne.symm
          (fun h => hq' h.symm) (fun h => he' h.symm)).elim
      · rintro (h | h)
        · exact h.symm ▸ hq
        · exact h.symm ▸ he
    have hqe : apart q e := by
      have neq (u v : Fin 7) (hu : u ∈ ({q.1,q.2} : Finset (Fin 7)))
          (hv : v ∈ ({e.1,e.2} : Finset (Fin 7))) : v ≠ u := by
        intro h
        exact collision q e hq he hne.symm u hu (h ▸ hv)
      exact ⟨neq _ _ (by simp) (by simp), neq _ _ (by simp) (by simp),
        neq _ _ (by simp) (by simp), neq _ _ (by simp) (by simp)⟩
    have notBoth : ¬ (q ∈ exceptional ∧ e ∈ exceptional) := by
      rintro ⟨hq', he'⟩
      have hq'' : q = (1,5) ∨ q = (4,6) := by simpa [exceptional] using hq'
      have he'' : e = (1,5) ∨ e = (4,6) := by simpa [exceptional] using he'
      rcases hq'' with hq' | hq' <;> rcases he'' with he' | he'
      · exact hne (he'.trans hq'.symm)
      · rcases hforbid with h | h
        · exact h (mf (1,5) (hq' ▸ hq))
        · exact h (mf (4,6) (he' ▸ he))
      · rcases hforbid with h | h
        · exact h (mf (1,5) (he' ▸ he))
        · exact h (mf (4,6) (hq' ▸ hq))
      · exact hne (he'.trans hq'.symm)
    have hpExists : ∃ p ∈ E, apart q p ∧ apart e p := by
      by_contra h
      exact notBoth ((complete q (me q hq) e (me e he) hqe).mp h)
    obtain ⟨p, hp, hqp, hep⟩ := hpExists
    obtain ⟨h31, h32, h41, h42⟩ := hqe
    obtain ⟨h51, h52, h61, h62⟩ := hqp
    obtain ⟨h53, h54, h63, h64⟩ := hep
    have qne : q.1 ≠ q.2 := ne_of_lt ((hE _ _).mp (me q hq)).1
    have ene : e.1 ≠ e.2 := ne_of_lt ((hE _ _).mp (me e he)).1
    have pne : p.1 ≠ p.2 := ne_of_lt ((hE _ _).mp hp).1
    have hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup := by
      simp [List.nodup_cons, qne, ene, pne, h31.symm, h32.symm, h41.symm, h42.symm,
        h51.symm, h52.symm, h61.symm, h62.symm, h53.symm, h54.symm, h63.symm, h64.symm]
    exact (hban q (me q hq) e (me e he) p hp hn ⟨f, makeOwn _ hmDouble⟩).elim
  let covers := fun (c d : Fin 7) (e : Fin 7 × Fin 7) =>
    c ∈ ({e.1,e.2} : Finset (Fin 7)) ∨ d ∈ ({e.1,e.2} : Finset (Fin 7))
  have coverOne : ∀ e ∈ E, e ≠ (0,1) → e ≠ (1,3) → e ≠ (1,5) → e ≠ (3,6) →
      covers 4 5 e := by
    intro e he
    simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h | h | h <;>
      rw [h] <;> dsimp only [covers] <;> decide
  have coverTwo : ∀ e ∈ E, e ≠ (0,1) → e ≠ (1,3) → e ≠ (3,6) → e ≠ (4,6) →
      e ≠ (5,6) → covers 4 5 e := by
    intro e he
    simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h | h | h <;>
      rw [h] <;> dsimp only [covers] <;> decide
  have coverThree : ∀ e ∈ E, e ≠ (0,1) → e ≠ (0,4) → e ≠ (1,3) → e ≠ (1,5) →
      covers 2 6 e := by
    intro e he
    simp only [E, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with h | h | h | h | h | h | h | h | h <;>
      rw [h] <;> dsimp only [covers] <;> decide
  have avoid (f : Fin G.n → Fin 6) (e : Fin 7 × Fin 7)
      (he : f (t e.1) = f (t e.2)) (i j : Fin 7) (h : f (t i) ≠ f (t j)) :
      e ≠ (i,j) := by
    intro he'
    exact h (by simpa only [he'] using he)
  have h0 := hcommon 0 (by simp)
  have h1 := hcommon 1 (by simp)
  have h3 := hcommon 3 (by simp)
  by_cases h6L : touch L (P 6)
  · obtain ⟨f, hf, hH, hL⟩ := colour 1 3 h1.1 h3.2
    have n01 := (hH 0 (by decide) h0.1).symm
    have n13 := hH 3 (by decide) h3.1
    have n15 := hH 5 (by decide) hH5
    have n36 := hL 6 (by decide) h6L
    refine finish f hf 4 5 (fun e he h => coverOne e he ?_ ?_ ?_ ?_) (Or.inl n15)
    · exact avoid f e h 0 1 n01
    · exact avoid f e h 1 3 n13
    · exact avoid f e h 1 5 n15
    · exact avoid f e h 3 6 n36
  · have h6H := (hall 6).resolve_right h6L
    by_cases h4H : touch H (P 4)
    · obtain ⟨f, hf, hH, hL⟩ := colour 6 1 h6H h1.2
      have n01 := (hL 0 (by decide) h0.2).symm
      have n13 := hL 3 (by decide) h3.2
      have n36 := (hH 3 (by decide) h3.1).symm
      have n46 := (hH 4 (by decide) h4H).symm
      have n56 := (hH 5 (by decide) hH5).symm
      refine finish f hf 4 5 (fun e he h => coverTwo e he ?_ ?_ ?_ ?_ ?_) (Or.inr n46)
      · exact avoid f e h 0 1 n01
      · exact avoid f e h 1 3 n13
      · exact avoid f e h 3 6 n36
      · exact avoid f e h 4 6 n46
      · exact avoid f e h 5 6 n56
    · have h4L := (hall 4).resolve_left h4H
      obtain ⟨f, hf, hH, hL⟩ := colour 1 0 h1.1 h0.2
      have n01 := (hH 0 (by decide) h0.1).symm
      have n04 := hL 4 (by decide) h4L
      have n13 := hH 3 (by decide) h3.1
      have n15 := hH 5 (by decide) hH5
      refine finish f hf 2 6 (fun e he h => coverThree e he ?_ ?_ ?_ ?_) (Or.inl n15)
      · exact avoid f e h 0 1 n01
      · exact avoid f e h 0 4 n04
      · exact avoid f e h 1 3 n13
      · exact avoid f e h 1 5 n15

end PaperFour.CElevenExactSingleFromTransportedTwoSets

#print axioms PaperFour.CElevenExactSingleFromTransportedTwoSets.celeven_exact_single_from_transported_two_sets
