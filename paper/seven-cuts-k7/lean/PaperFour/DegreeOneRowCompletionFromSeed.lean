import PaperFour.CompletionSinglePropagation
import PaperFour.FixedSingleMatePath
import PaperFour.FiveRootForestPacking

namespace PaperFour.DegreeOneRowCompletionFromSeed
open C21 C21.Graph Finset
open scoped Classical
theorem degree_one_row_seed_transport
    (G : Graph) (T A : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (J : Finset (Fin 7)) (ε : Bool) (i : Fin 7) (f₀ : Fin G.n → Fin 6)
    (htinj : Function.Injective t) (ht : ∀ x, x ∈ T ↔ ∃ a, t a = x)
    (hdisj : Disjoint A T) :
    let I : Finset (Fin 7) := {4, 5, 6}
    J ⊆ I → 2 ≤ J.card → i ∈ I →
    (∀ a b, a < b → (¬ G.graph.Adj (t a) (t b) ↔
      (a = 2 ∧ b = 3) ∨ (a = 0 ∧ (b ∈ I ∨ (b = 3 ∧ ε = true))) ∨
      (a = 1 ∧ (b = 3 ∨ b ∈ J)))) →
    let exactOn := fun (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) =>
      (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (g x = g y ↔ ({x, y} : Finset (Fin G.n)) ∈ m))
    exactOn {{t 0, t i}} f₀ →
    Within G.graph
      (fun x => x ∈ A ∪ T ∧ (f₀ x = f₀ (t 1) ∨ f₀ x = f₀ (t 3))) (t 1) (t 3) →
    (∀ a b c d e h : Fin 7, [a, b, c, d, e, h].Nodup →
      ¬ G.graph.Adj (t a) (t b) → ¬ G.graph.Adj (t c) (t d) →
      ¬ G.graph.Adj (t e) (t h) →
      ¬ ∃ g : Fin G.n → Fin 6, exactOn {{t a, t b}, {t c, t d}} g) →
    (∀ j k : Fin 7, j ∈ I → k ∈ J → j ≠ k →
      ¬ ∃ X Y Z : Finset (Fin G.n),
        X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧
        Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
        X ∩ T = {t 0, t j} ∧ Y ∩ T = {t 1, t k} ∧ Z ∩ T = {t 2, t 3} ∧
        (∀ W ∈ [X, Y, Z], ∀ x ∈ W, ∀ y ∈ W,
          Within G.graph (fun z => z ∈ W) x y)) →
    ∀ j ∈ I, ∃ f : Fin G.n → Fin 6,
      exactOn {{t 0, t j}} f ∧
      Within G.graph
        (fun x => x ∈ A ∪ T ∧ (f x = f (t 1) ∨ f x = f (t 3))) (t 1) (t 3) := by
  classical
  intro I hJI hJ hi hnon exactOn hf₀ hp₀ hforbid hlinks
  have cols (a : Fin 7) : a ∈ I ↔ a = 4 ∨ a = 5 ∨ a = 6 := by
    simp [I]
  have low (a : Fin 7) (ha : a ∈ I) : 4 ≤ a.val := by
    rcases (cols a).1 ha with he | he | he <;> omega
  have cover (p q r : Fin 7) (hp : p ∈ I) (hq : q ∈ I) (hr : r ∈ I)
      (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r) (v : Fin 7) :
      v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = p ∨ v = q ∨ v = r := by
    have hp' := low p hp
    have hq' := low q hq
    have hr' := low r hr
    omega
  have hteq (a b : Fin 7) : t a = t b ↔ a = b :=
    ⟨fun h => htinj h, congrArg t⟩
  have htmem (a : Fin 7) : t a ∈ T := (ht _).2 ⟨a, rfl⟩
  have h23 : ¬ G.graph.Adj (t 2) (t 3) :=
    (hnon 2 3 (by decide)).2 (Or.inl ⟨rfl, rfl⟩)
  have hswitch (p q r : Fin 7) (hp : p ∈ I) (hq : q ∈ I) (hrJ : r ∈ J)
      (hpq : p ≠ q) (hpr : p ≠ r) (hqr : q ≠ r)
      (f : Fin G.n → Fin 6) (hf : exactOn {{t 0, t p}} f)
      (hpath : Within G.graph
        (fun x => x ∈ A ∪ T ∧ (f x = f (t 1) ∨ f x = f (t 3))) (t 1) (t 3)) :
      ∃ g : Fin G.n → Fin 6, exactOn {{t 0, t q}} g ∧
        Within G.graph
          (fun x => x ∈ A ∪ T ∧ (g x = g (t 1) ∨ g x = g (t 3))) (t 1) (t 3) := by
    have hr := hJI hrJ
    have hp' := low p hp
    have hq' := low q hq
    have hr' := low r hr
    have hn : [0, p, 1, r, 2, 3].Nodup ∧ [0, p, 2, 3, 1, r].Nodup ∧
        [t 1, t r, t 2, t 3, t 0, t p, t q].Nodup := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, and_true, true_and, hteq]
      repeat' constructor
      all_goals first | omega | simp
    have htlist : ({t 1, t r, t 2, t 3, t 0, t p, t q} : Finset (Fin G.n)) = T := by
      ext v
      simp only [Finset.mem_insert, Finset.mem_singleton, ht]
      constructor
      · rintro (he | he | he | he | he | he | he)
        all_goals exact ⟨_, he.symm⟩
      · rintro ⟨s, hs⟩
        rw [← hs]
        rcases cover p q r hp hq hr hpq hpr hqr s with he | he | he | he | he | he | he <;>
          simp [he]
    have h0p : ¬ G.graph.Adj (t 0) (t p) :=
      (hnon 0 p (by omega)).2 (Or.inr (Or.inl ⟨rfl, Or.inl hp⟩))
    have h0q : ¬ G.graph.Adj (t 0) (t q) :=
      (hnon 0 q (by omega)).2 (Or.inr (Or.inl ⟨rfl, Or.inl hq⟩))
    have h1r : ¬ G.graph.Adj (t 1) (t r) :=
      (hnon 1 r (by omega)).2 (Or.inr (Or.inr ⟨rfl, Or.inr hrJ⟩))
    have hlink (w : Fin 7) (hw : w ∈ I) (hwr : w ≠ r) :
        ¬ ∃ X Y Z : Finset (Fin G.n),
          X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧
          Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
          X ∩ T = {t 1, t r} ∧ Y ∩ T = {t 2, t 3} ∧ Z ∩ T = {t 0, t w} ∧
          ∀ S : Finset (Fin G.n), S = X ∨ S = Y ∨ S = Z →
            ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun z => z ∈ S) u v := by
      rintro ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ, hXT, hYT, hZT, hconn⟩
      apply hlinks w r hw hrJ hwr
      refine ⟨Z, X, Y, hZ, hX, hY, hXZ.symm, hYZ.symm, hXY, hZT, hXT, hYT, ?_⟩
      intro W hW
      apply hconn W
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hW
      rcases hW with he | he | he
      · exact Or.inr (Or.inr he)
      · exact Or.inl he
      · exact Or.inr (Or.inl he)
    obtain ⟨g, hg, hkeep⟩ :=
      PaperFour.CompletionSinglePropagation.completion_single_propagation
        G A T (t 1) (t r) (t 2) (t 3) (t 0) (t p) (t q) f
        hdisj hn.2.2 htlist h1r h23 h0p h0q hf
        (hforbid 0 p 1 r 2 3 hn.1 h0p h1r h23)
        (hforbid 0 p 2 3 1 r hn.2.1 h0p h23 h1r)
        (hlink p hp hpr) (hlink q hq hqr)
    have hsep (a b : Fin 7) (hab : a ≠ b) (ha0 : a ≠ 0) (hap : a ≠ p) :
        f (t a) ≠ f (t b) := by
      intro he
      have hm := (hf.2 _ (htmem a) _ (htmem b) (fun h => hab (htinj h))).1 he
      have hpair : ({t a, t b} : Finset (Fin G.n)) = {t 0, t p} :=
        Finset.mem_singleton.mp hm
      have ha : t a ∈ ({t 0, t p} : Finset (Fin G.n)) := by
        rw [← hpair]
        exact Finset.mem_insert_self _ _
      simp only [Finset.mem_insert, Finset.mem_singleton, hteq] at ha
      exact ha.elim ha0 hap
    have hkeepPath (v : Fin G.n) (hv : f v = f (t 1) ∨ f v = f (t 3)) : g v = f v := by
      have hd (b : Fin 7) (h1 : (1 : Fin 7) ≠ b) (h3 : (3 : Fin 7) ≠ b) :
          f v ≠ f (t b) := by
        rcases hv with he | he
        · rw [he]
          exact hsep 1 b h1 (by decide) (by omega)
        · rw [he]
          exact hsep 3 b h3 (by decide) (by omega)
      exact hkeep v (hd 0 (by decide) (by decide)) (hd q (by omega) (by omega))
    refine ⟨g, hg, C21.Within.mono ?_ hpath⟩
    intro v hv
    refine ⟨hv.1, ?_⟩
    simpa only [hkeepPath v hv.2, hkeepPath (t 1) (Or.inl rfl),
      hkeepPath (t 3) (Or.inr rfl)] using hv.2
  intro j hj
  by_cases hij : i = j
  · subst j
    exact ⟨f₀, hf₀, hp₀⟩
  have hthird : ∃ k ∈ I, i ≠ k ∧ j ≠ k := by
    by_contra h
    have bad (k : Fin 7) (hk : k ∈ I) : i = k ∨ j = k := by
      by_contra hb
      exact h ⟨k, hk, fun he => hb (Or.inl he), fun he => hb (Or.inr he)⟩
    have h4 := bad 4 ((cols 4).2 (Or.inl rfl))
    have h5 := bad 5 ((cols 5).2 (Or.inr (Or.inl rfl)))
    have h6 := bad 6 ((cols 6).2 (Or.inr (Or.inr rfl)))
    omega
  obtain ⟨k, hk, hik, hjk⟩ := hthird
  by_cases hkJ : k ∈ J
  · exact hswitch i j k hi hj hkJ hij hik hjk f₀ hf₀ hp₀
  · have hsub : J ⊆ ({i, j} : Finset (Fin 7)) := by
      intro a ha
      have ha' := low a (hJI ha)
      rcases cover i j k hi hj hk hij hik hjk a with he | he | he | he | he | he | he
      · omega
      · omega
      · omega
      · omega
      · simp [he]
      · simp [he]
      · rw [he] at ha
        exact (hkJ ha).elim
    have hpair : J = ({i, j} : Finset (Fin 7)) := by
      apply Finset.eq_of_subset_of_card_le hsub
      calc
        ({i, j} : Finset (Fin 7)).card = 2 := Finset.card_pair hij
        _ ≤ J.card := hJ
    have hiJ : i ∈ J := by simp [hpair]
    have hjJ : j ∈ J := by simp [hpair]
    obtain ⟨g, hg, hpg⟩ := hswitch i k j hi hk hjJ hik hij (Ne.symm hjk) f₀ hf₀ hp₀
    exact hswitch k j i hk hj hiJ (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij) g hg hpg
theorem degree_one_row_forest_packing
    (G : Graph) (T A : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (J : Finset (Fin 7)) (ε : Bool) (j : Fin 7) (f : Fin G.n → Fin 6)
    (htinj : Function.Injective t) (ht : ∀ x, x ∈ T ↔ ∃ a, t a = x)
    (hdisj : Disjoint A T) :
    let I : Finset (Fin 7) := {4, 5, 6}
    J ⊆ I → 2 ≤ J.card → j ∈ I →
    (∀ a b, a < b → (¬ G.graph.Adj (t a) (t b) ↔
      (a = 2 ∧ b = 3) ∨ (a = 0 ∧ (b ∈ I ∨ (b = 3 ∧ ε = true))) ∨
      (a = 1 ∧ (b = 3 ∨ b ∈ J)))) →
    let exactOn := fun (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) =>
      (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
      (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (g x = g y ↔ ({x, y} : Finset (Fin G.n)) ∈ m))
    exactOn {{t 0, t j}} f →
    Within G.graph
      (fun x => x ∈ A ∪ T ∧ (f x = f (t 1) ∨ f x = f (t 3))) (t 1) (t 3) →
    (∀ a b c d e h : Fin 7, [a, b, c, d, e, h].Nodup →
      ¬ G.graph.Adj (t a) (t b) → ¬ G.graph.Adj (t c) (t d) →
      ¬ G.graph.Adj (t e) (t h) →
      ¬ ∃ g : Fin G.n → Fin 6, exactOn {{t a, t b}, {t c, t d}} g) →
    let Q := T \ ({t 0, t j} : Finset (Fin G.n))
    ∃ u : Fin 5 → Fin G.n, Function.Injective u ∧
      (∀ x, x ∈ Q ↔ ∃ a, u a = x) ∧
      ∃ M : C21.Model (⊤ : SimpleGraph (Fin 5)) G.graph,
        (∀ a, M.bag a (u a)) ∧ (∀ a x, M.bag a x → x ∈ A ∪ Q) := by
  classical
  intro I hJI hJ hj hnon exactOn hf hpath hforbid Q
  have cols (a : Fin 7) : a ∈ I ↔ a = 4 ∨ a = 5 ∨ a = 6 := by simp [I]
  have low (a : Fin 7) (ha : a ∈ I) : 4 ≤ a.val := by
    rcases (cols a).1 ha with he | he | he <;> omega
  have hj' := low j hj
  obtain ⟨k, l, hk, hl, hjk, hjl, hkl⟩ :
      ∃ k l : Fin 7, k ∈ I ∧ l ∈ I ∧ j ≠ k ∧ j ≠ l ∧ k ≠ l := by
    rcases (cols j).1 hj with he | he | he
    · exact ⟨5, 6, by simp [I], by simp [I], by omega, by omega, by decide⟩
    · exact ⟨4, 6, by simp [I], by simp [I], by omega, by omega, by decide⟩
    · exact ⟨4, 5, by simp [I], by simp [I], by omega, by omega, by decide⟩
  have hk' := low k hk
  have hl' := low l hl
  let s : Fin 5 → Fin 7 := fun a =>
    if a = 0 then 1 else if a = 1 then 3 else if a = 2 then 2 else if a = 3 then k else l
  let u : Fin 5 → Fin G.n := fun a => t (s a)
  have fin5 (a : Fin 5) : a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 := by omega
  have hsinj : Function.Injective s := by
    intro a b he
    rcases fin5 a with ha | ha | ha | ha | ha <;>
      rcases fin5 b with hb | hb | hb | hb | hb <;>
      subst a <;> subst b <;> simp [s] at he ⊢ <;> omega
  have hs (a : Fin 5) : 0 < s a ∧ s a ≠ j := by
    rcases fin5 a with ha | ha | ha | ha | ha <;>
      subst a <;> simp [s] <;> omega
  have huinj : Function.Injective u := htinj.comp hsinj
  have hteq (a b : Fin 7) : t a = t b ↔ a = b :=
    ⟨fun he => htinj he, congrArg t⟩
  have htmem (a : Fin 7) : t a ∈ T := (ht _).2 ⟨a, rfl⟩
  have huQ (a : Fin 5) : u a ∈ Q := by
    refine Finset.mem_sdiff.mpr ⟨htmem (s a), ?_⟩
    have h0 : s a ≠ 0 := ne_of_gt (hs a).1
    simp [u, hteq, h0, (hs a).2]
  have hQ (x : Fin G.n) : x ∈ Q ↔ ∃ a, u a = x := by
    constructor
    · intro hx
      obtain ⟨v, hv⟩ := (ht x).1 (Finset.mem_sdiff.mp hx).1
      have hn := (Finset.mem_sdiff.mp hx).2
      have hv0 : v ≠ 0 := by
        intro he
        exact hn (by simp [← hv, he])
      have hvj : v ≠ j := by
        intro he
        exact hn (by simp [← hv, he])
      have hv' : v = 1 ∨ v = 3 ∨ v = 2 ∨ v = k ∨ v = l := by omega
      rcases hv' with he | he | he | he | he
      · exact ⟨0, (congrArg t he).symm.trans hv⟩
      · exact ⟨1, (congrArg t he).symm.trans hv⟩
      · exact ⟨2, (congrArg t he).symm.trans hv⟩
      · exact ⟨3, (congrArg t he).symm.trans hv⟩
      · exact ⟨4, (congrArg t he).symm.trans hv⟩
    · rintro ⟨a, ha⟩
      rw [← ha]
      exact huQ a
  have hsep (a : Fin 5) (b : Fin 7) (hab : s a ≠ b) : f (u a) ≠ f (t b) := by
    intro he
    have hm := (hf.2 _ (htmem (s a)) _ (htmem b) (fun h => hab (htinj h))).1 he
    have hpair : ({t (s a), t b} : Finset (Fin G.n)) = {t 0, t j} :=
      Finset.mem_singleton.mp hm
    have ha : t (s a) ∈ ({t 0, t j} : Finset (Fin G.n)) := by
      rw [← hpair]
      exact Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton, hteq] at ha
    exact ha.elim (ne_of_gt (hs a).1) (hs a).2
  have restrictPath (a b : Fin 5)
      (P : Within G.graph
        (fun x => x ∈ A ∪ T ∧ (f x = f (u a) ∨ f x = f (u b))) (u a) (u b)) :
      Within G.graph
        (fun x => x ∈ A ∪ Q ∧ (f x = f (u a) ∨ f x = f (u b))) (u a) (u b) := by
    refine C21.Within.mono ?_ P
    intro x hx
    refine ⟨Finset.mem_union.mpr ?_, hx.2⟩
    rcases Finset.mem_union.mp hx.1 with hxA | hxT
    · exact Or.inl hxA
    · refine Or.inr (Finset.mem_sdiff.mpr ⟨hxT, ?_⟩)
      intro hxpair
      have hd (c : Fin 7) (hc : c = 0 ∨ c = j) : f x ≠ f (t c) := by
        have hn (d : Fin 5) : s d ≠ c := by
          rcases hc with he | he
          · rw [he]
            exact ne_of_gt (hs d).1
          · rw [he]
            exact (hs d).2
        rcases hx.2 with he | he
        · rw [he]
          exact hsep a c (hn a)
        · rw [he]
          exact hsep b c (hn b)
      simp only [Finset.mem_insert, Finset.mem_singleton] at hxpair
      exact hxpair.elim (fun he => hd 0 (Or.inl rfl) (congrArg f he))
        (fun he => hd j (Or.inr rfl) (congrArg f he))
  have h0j : ¬ G.graph.Adj (t 0) (t j) :=
    (hnon 0 j (by omega)).2 (Or.inr (Or.inl ⟨rfl, Or.inl hj⟩))
  have h23 : ¬ G.graph.Adj (t 2) (t 3) :=
    (hnon 2 3 (by decide)).2 (Or.inl ⟨rfl, rfl⟩)
  have h1col (a : Fin 7) (ha : a ∈ J) : ¬ G.graph.Adj (t 1) (t a) := by
    have ha' := low a (hJI ha)
    exact (hnon 1 a (by omega)).2 (Or.inr (Or.inr ⟨rfl, Or.inr ha⟩))
  have pairPath (a b c d : Fin 7) (hn : [0, j, a, b, c, d].Nodup)
      (hab : ¬ G.graph.Adj (t a) (t b)) (hcd : ¬ G.graph.Adj (t c) (t d)) :
      Within G.graph
        (fun x => x ∈ A ∪ T ∧ (f x = f (t a) ∨ f x = f (t b))) (t a) (t b) := by
    have hn₄ : [t 0, t j, t a, t b].Nodup := by
      simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
        or_false, not_or, and_true, true_and, hteq] at hn ⊢
      tauto
    have hsub : ({t 0, t j, t a, t b} : Finset (Fin G.n)) ⊆ T := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with he | he | he | he <;> rw [he] <;> apply htmem
    exact PaperFour.FixedSingleMatePath.fixed_single_mate_path G T A
      (t 0) (t j) (t a) (t b) f hn₄ hsub hdisj hf
      (hforbid 0 j a b c d hn h0j hab hcd)
  have hcolPath (a : Fin 7) (ha : a ∈ J) (haj : a ≠ j) :
      Within G.graph
        (fun x => x ∈ A ∪ T ∧ (f x = f (t 1) ∨ f x = f (t a))) (t 1) (t a) := by
    have ha' := low a (hJI ha)
    apply pairPath 1 a 2 3 ?_ (h1col a ha) h23
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_true, true_and]
    repeat' constructor
    all_goals first | omega | simp
  have h32Path :
      Within G.graph
        (fun x => x ∈ A ∪ T ∧ (f x = f (t 3) ∨ f x = f (t 2))) (t 3) (t 2) := by
    have hex : ∃ r ∈ J, r ≠ j := by
      by_contra hn
      have hsub : J ⊆ ({j} : Finset (Fin 7)) := by
        intro r hr
        apply Finset.mem_singleton.mpr
        by_contra he
        exact hn ⟨r, hr, he⟩
      have hc := Finset.card_le_card hsub
      simp at hc
      omega
    obtain ⟨r, hr, hrj⟩ := hex
    have hr' := low r (hJI hr)
    apply pairPath 3 2 1 r ?_ (fun he => h23 he.symm) (h1col r hr)
    simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
      or_false, not_or, and_true, true_and]
    repeat' constructor
    all_goals first | omega | simp
  let p : Fin 5 → Option (Fin 5) := fun b =>
    if b = 1 then some 0 else if b = 2 then some 1 else
      if b = 3 then (if k ∈ J then some 0 else none) else
        if b = 4 then (if l ∈ J then some 0 else none) else none
  have hparents (a b : Fin 5) (he : p b = some a) :
      (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 2) ∨
      (a = 0 ∧ b = 3 ∧ k ∈ J) ∨ (a = 0 ∧ b = 4 ∧ l ∈ J) := by
    rcases fin5 b with hb | hb | hb | hb | hb <;> subst b
    · simp [p] at he
    · exact Or.inl ⟨by simpa [p, eq_comm] using he, rfl⟩
    · exact Or.inr (Or.inl ⟨by simpa [p, eq_comm] using he, rfl⟩)
    · by_cases hm : k ∈ J
      · exact Or.inr (Or.inr (Or.inl ⟨by simpa [p, hm, eq_comm] using he, rfl, hm⟩))
      · simp [p, hm] at he
    · by_cases hm : l ∈ J
      · exact Or.inr (Or.inr (Or.inr ⟨by simpa [p, hm, eq_comm] using he, rfl, hm⟩))
      · simp [p, hm] at he
  have hnonpos (v w : Fin 7) (hv : 0 < v) (hw : 0 < w) (hne : v ≠ w)
      (hn : ¬ G.graph.Adj (t v) (t w)) :
      (v = 2 ∧ w = 3) ∨ (v = 3 ∧ w = 2) ∨
      (v = 1 ∧ (w = 3 ∨ w ∈ J)) ∨ (w = 1 ∧ (v = 3 ∨ v ∈ J)) := by
    rcases lt_or_gt_of_ne hne with hvw | hwv
    · rcases (hnon v w hvw).1 hn with he | ⟨he, _⟩ | he
      · exact Or.inl he
      · omega
      · exact Or.inr (Or.inr (Or.inl he))
    · rcases (hnon w v hwv).1 (fun he => hn he.symm) with ⟨he, hf'⟩ | ⟨he, _⟩ | he
      · exact Or.inr (Or.inl ⟨hf', he⟩)
      · omega
      · exact Or.inr (Or.inr (Or.inr he))
  have hdem (a b : Fin 5) (hab : a < b) (hn : ¬ G.graph.Adj (u a) (u b)) :
      p b = some a := by
    have hne : s a ≠ s b := fun he => (ne_of_lt hab) (hsinj he)
    rcases hnonpos (s a) (s b) (hs a).1 (hs b).1 hne hn with
      ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨hb, _⟩
    · have ha' : a = 2 := hsinj ha
      have hb' : b = 1 := hsinj hb
      omega
    · have ha' : a = 1 := hsinj ha
      have hb' : b = 2 := hsinj hb
      simp [p, ha', hb']
    · have ha' : a = 0 := hsinj ha
      rcases hb with hb | hb
      · have hb' : b = 1 := hsinj hb
        simp [p, ha', hb']
      · have hb' := low (s b) (hJI hb)
        rcases fin5 b with he | he | he | he | he <;> subst b
        · simp [s] at hb'
        · simp [s] at hb'
        · simp [s] at hb'
        · have hm : k ∈ J := hb
          simp [p, ha', hm]
        · have hm : l ∈ J := hb
          simp [p, ha', hm]
    · have hb' : b = 0 := hsinj hb
      omega
  refine ⟨u, huinj, hQ, ?_⟩
  apply PaperFour.FiveRootForestPacking.five_root_forest_packing G (A ∪ Q) u f p
    huinj (fun a => Finset.mem_union.mpr (Or.inr (huQ a)))
  · intro a b he
    by_contra hab
    exact hsep a (s b) (fun h => hab (hsinj h)) he
  · intro a b he
    rcases hparents a b he with h | h | h | h <;> omega
  · exact hdem
  · intro a b he
    rcases hparents a b he with ⟨ha, hb⟩ | ⟨ha, hb⟩ | ⟨ha, hb, hm⟩ | ⟨ha, hb, hm⟩ <;>
      subst a <;> subst b
    · exact restrictPath 0 1 hpath
    · exact restrictPath 1 2 h32Path
    · exact restrictPath 0 3 (hcolPath k hm (Ne.symm hjk))
    · exact restrictPath 0 4 (hcolPath l hm (Ne.symm hjl))
theorem degree_one_row_completion_from_seed : ∀ (G : Graph) (T A : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (J : Finset (Fin 7)) (ε : Bool) (i : Fin 7) (f₀ : Fin G.n → Fin 6), Function.Injective t → (∀ x, x ∈ T ↔ ∃ a, t a = x) → Disjoint A T → let I : Finset (Fin 7) := {4,5,6}; J ⊆ I → 2 ≤ J.card → i ∈ I → (∀ a b, a < b → (¬ G.graph.Adj (t a) (t b) ↔ (a = 2 ∧ b = 3) ∨ (a = 0 ∧ (b ∈ I ∨ (b = 3 ∧ ε = true))) ∨ (a = 1 ∧ (b = 3 ∨ b ∈ J)))) → let exactOn := fun (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧ (∀ x ∈ T, ∀ y ∈ T, x ≠ y → (g x = g y ↔ ({x,y} : Finset (Fin G.n)) ∈ m)); exactOn {{t 0,t i}} f₀ → Within G.graph (fun x => x ∈ A ∪ T ∧ (f₀ x = f₀ (t 1) ∨ f₀ x = f₀ (t 3))) (t 1) (t 3) → (∀ a b c d e h : Fin 7, [a,b,c,d,e,h].Nodup → ¬ G.graph.Adj (t a) (t b) → ¬ G.graph.Adj (t c) (t d) → ¬ G.graph.Adj (t e) (t h) → ¬ ∃ g : Fin G.n → Fin 6, exactOn {{t a,t b},{t c,t d}} g) → (∀ j k : Fin 7, j ∈ I → k ∈ J → j ≠ k → ¬ ∃ X Y Z : Finset (Fin G.n), X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧ Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧ X ∩ T = {t 0,t j} ∧ Y ∩ T = {t 1,t k} ∧ Z ∩ T = {t 2,t 3} ∧ (∀ W ∈ [X,Y,Z], ∀ x ∈ W, ∀ y ∈ W, Within G.graph (fun z => z ∈ W) x y)) → ∀ j ∈ I, let Q := T \ ({t 0,t j} : Finset (Fin G.n)); ∃ M : C21.Model (⊤ : SimpleGraph (↥Q)) G.graph, (∀ a, M.bag a a.val) ∧ (∀ a x, M.bag a x → x ∈ A ∪ Q) := by
  classical
  intro G T A t J ε i f₀ htinj ht hdisj I hJI hJ hi hnon exactOn hf₀ hp₀ hforbid hlinks j hj Q
  obtain ⟨f, hf, hp⟩ :=
    degree_one_row_seed_transport G T A t J ε i f₀ htinj ht hdisj
      hJI hJ hi hnon hf₀ hp₀ hforbid hlinks j hj
  obtain ⟨u, _, hQ, M, hroot, hstay⟩ :=
    degree_one_row_forest_packing G T A t J ε j f htinj ht hdisj
      hJI hJ hj hnon hf hp hforbid
  let e (a : ↥Q) : Fin 5 := Classical.choose ((hQ a.val).1 a.property)
  have he (a : ↥Q) : u (e a) = a.val :=
    Classical.choose_spec ((hQ a.val).1 a.property)
  have heinj : Function.Injective e := by
    intro a b h
    exact Subtype.ext ((he a).symm.trans ((congrArg u h).trans (he b)))
  have heNe {a b : ↥Q} (h : a ≠ b) : e a ≠ e b := fun heq => h (heinj heq)
  have heAdj {a b : ↥Q} (h : (⊤ : SimpleGraph (↥Q)).Adj a b) :
      (⊤ : SimpleGraph (Fin 5)).Adj (e a) (e b) := by
    change a ≠ b at h
    change e a ≠ e b
    exact heNe h
  refine ⟨?_, ?_, ?_⟩
  · first
    | apply C21.Model.mk (fun a x => M.bag (e a) x)
    | constructor
      case bag => exact fun a x => M.bag (e a) x
    all_goals
      cases M
      first
      | solve_by_elim
      | intro a
        solve_by_elim
      | intro a b
        solve_by_elim
      | intro a b hab
        solve_by_elim
      | intros
        solve_by_elim
      | intros
        apply heinj
        solve_by_elim
  · intro a
    change M.bag (e a) a.val
    simpa only [he a] using hroot (e a)
  · intro a x hx
    change M.bag (e a) x at hx
    exact hstay (e a) x hx

end PaperFour.DegreeOneRowCompletionFromSeed

#print axioms PaperFour.DegreeOneRowCompletionFromSeed.degree_one_row_completion_from_seed
