import PaperFour.CompletionC10
import PaperFour.CompletionSinglePropagation
import PaperFour.FixedSingleMatePath

namespace PaperFour.CTenFixedPalettesForThreeCompletions
open C21 C21.Graph Finset
open scoped Classical
theorem cten_fixed_palettes_for_three_completions : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (i : Fin 7) (f : Fin G.n → Fin 6), Function.Injective t → (∀ z, z ∈ T ↔ ∃ k, t k = z) → Disjoint A T → i ∈ ({2,3,4} : Finset (Fin 7)) → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); (∀ a b, (a,b) ∈ E ↔ a < b ∧ ¬ G.graph.Adj (t a) (t b)) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ a b, a < b → (g (t a) = g (t b) ↔ (a,b) ∈ m)); let linked := fun (m : Finset (Fin 7 × Fin 7)) => ∃ Q : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, Q e ⊆ A ∪ T ∧ Q e ∩ T = {t e.1,t e.2} ∧ ∀ u ∈ Q e, ∀ v ∈ Q e, Within G.graph (fun z => z ∈ Q e) u v) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (Q e) (Q p)); owns {(0,i)} f → (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ g, owns {q,e} g) ∧ ¬ linked {q,e,p}) → ∀ j ∈ ({2,3,4} : Finset (Fin 7)), ∃ g : Fin G.n → Fin 6, owns {(0,j)} g ∧ ∀ e ∈ E, [0,j,e.1,e.2].Nodup → Within G.graph (fun z => z ∈ A ∪ T ∧ (g z = g (t e.1) ∨ g z = g (t e.2))) (t e.1) (t e.2) := by
  intro G A T t i f ht hT hAT hi E hE owns linked hf hforbid
  have tT (k : Fin 7) : t k ∈ T := (hT (t k)).2 ⟨k, rfl⟩
  have casesCol (k : Fin 7) (hk : k ∈ ({2,3,4} : Finset (Fin 7))) :
      k = 2 ∨ k = 3 ∨ k = 4 := by
    simpa only [Finset.mem_insert, Finset.mem_singleton] using hk
  have rowZero (k : Fin 7) (hk : k ∈ ({2,3,4} : Finset (Fin 7))) :
      (0,k) ∈ E := by
    rcases casesCol k hk with h | h | h <;> subst k <;> dsimp only [E] <;> decide
  have ordered (e : Fin 7 × Fin 7) (he : e ∈ E) : e.1 < e.2 :=
    ((hE e.1 e.2).1 he).1
  have nonedge (e : Fin 7 × Fin 7) (he : e ∈ E) :
      ¬ G.graph.Adj (t e.1) (t e.2) :=
    ((hE e.1 e.2).1 he).2
  have mapN (L : List (Fin 7)) (h : L.Nodup) : (L.map t).Nodup := by
    first
    | exact List.Nodup.map ht h
    | exact h.map ht
    | exact (List.nodup_map_iff ht).2 h
  let pair (e : Fin 7 × Fin 7) : Finset (Fin G.n) := {t e.1,t e.2}
  let exactOn (m : Finset (Finset (Fin G.n))) (g : Fin G.n → Fin 6) : Prop :=
    (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (g u = g v ↔ {u,v} ∈ m)
  have pairInj (a b c d : Fin 7) (hab : a < b) (hcd : c < d)
      (h : pair (a,b) = pair (c,d)) : (a,b) = (c,d) := by
    have ha : t a ∈ pair (c,d) := by rw [← h]; simp [pair]
    have hb : t b ∈ pair (c,d) := by rw [← h]; simp [pair]
    simp only [pair, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with hac | had <;> rcases hb with hbc | hbd
    · exact ((ne_of_lt hab) ((ht hac).trans (ht hbc).symm)).elim
    · rw [ht hac, ht hbd]
    · have hdc : d < c := by simpa only [ht had, ht hbc] using hab
      exact (lt_asymm hcd hdc).elim
    · exact ((ne_of_lt hab) ((ht had).trans (ht hbd).symm)).elim
  have convert (m : Finset (Fin 7 × Fin 7)) (hm : ∀ e ∈ m, e ∈ E)
      (g : Fin G.n → Fin 6) : owns m g ↔ exactOn (m.image pair) g := by
    have memPair (a b : Fin 7) (hab : a < b) :
        pair (a,b) ∈ m.image pair ↔ (a,b) ∈ m := by
      constructor
      · intro h
        obtain ⟨⟨c,d⟩, hcd, hp⟩ := Finset.mem_image.mp h
        have heq := pairInj c d a b (ordered (c,d) (hm (c,d) hcd)) hab hp
        simpa only [heq] using hcd
      · intro h
        exact Finset.mem_image.mpr ⟨(a,b), h, rfl⟩
    constructor
    · rintro ⟨hproper, hcol⟩
      refine ⟨hproper, ?_⟩
      intro u hu v hv huv
      obtain ⟨a, ha⟩ := (hT u).1 hu
      obtain ⟨b, hb⟩ := (hT v).1 hv
      rw [← ha, ← hb] at huv ⊢
      have hne : a ≠ b := fun h => huv (congrArg t h)
      rcases lt_or_gt_of_ne hne with hab | hba
      · exact (hcol a b hab).trans (memPair a b hab).symm
      · have hswap : ({t a,t b} : Finset (Fin G.n)) = {t b,t a} := by
          ext z
          simp only [Finset.mem_insert, Finset.mem_singleton, or_comm]
        rw [hswap]
        have hs := (hcol b a hba).trans (memPair b a hba).symm
        exact ⟨fun h => hs.mp h.symm, fun h => (hs.mpr h).symm⟩
    · rintro ⟨hproper, hcol⟩
      exact ⟨hproper, fun a b hab =>
        (hcol (t a) (tT a) (t b) (tT b) (fun h => (ne_of_lt hab) (ht h))).trans
          (memPair a b hab)⟩
  have single (q : Fin 7 × Fin 7) (hq : q ∈ E) (g : Fin G.n → Fin 6) :
      owns {q} g ↔ exactOn {pair q} g := by
    have hm : ∀ e ∈ ({q} : Finset (Fin 7 × Fin 7)), e ∈ E := by
      intro e he
      rw [Finset.mem_singleton.mp he]
      exact hq
    simpa only [Finset.image_singleton] using convert {q} hm g
  have noDouble (q e p : Fin 7 × Fin 7) (hq : q ∈ E) (he : e ∈ E)
      (hp : p ∈ E) (hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) :
      ¬ ∃ g, exactOn {pair q,pair e} g := by
    rintro ⟨g, hg⟩
    apply (hforbid q hq e he p hp hn).1
    have hm : ∀ r ∈ ({q,e} : Finset (Fin 7 × Fin 7)), r ∈ E := by
      intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h
      · simpa only [h] using hq
      · simpa only [h] using he
    refine ⟨g, (convert {q,e} hm g).2 ?_⟩
    simpa only [Finset.image_insert, Finset.image_singleton] using hg
  have noLink (q e p : Fin 7 × Fin 7) (hq : q ∈ E) (he : e ∈ E)
      (hp : p ∈ E) (hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) :
      ¬ ∃ X Y Z : Finset (Fin G.n),
        X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧
        Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
        X ∩ T = pair e ∧ Y ∩ T = pair p ∧ Z ∩ T = pair q ∧
        ∀ S : Finset (Fin G.n), S = X ∨ S = Y ∨ S = Z →
          ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun z => z ∈ S) u v := by
    rintro ⟨X,Y,Z,hX,hY,hZ,hXY,hXZ,hYZ,hXT,hYT,hZT,hconn⟩
    have hqe : q ≠ e := by
      intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
    have hqp : q ≠ p := by
      intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
    have hep : e ≠ p := by
      intro h
      rw [h] at hn
      simp [List.nodup_cons] at hn
    let Q (r : Fin 7 × Fin 7) := if r = e then X else if r = p then Y else Z
    have Qe : Q e = X := by simp [Q]
    have Qp : Q p = Y := by simp [Q, Ne.symm hep]
    have Qq : Q q = Z := by simp [Q, hqe, hqp]
    apply (hforbid q hq e he p hp hn).2
    refine ⟨Q, ?_, ?_⟩
    · intro r hr
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr
      rcases hr with h | h | h
      · rw [h, Qq]
        exact ⟨hZ, hZT, hconn Z (Or.inr (Or.inr rfl))⟩
      · rw [h, Qe]
        exact ⟨hX, hXT, hconn X (Or.inl rfl)⟩
      · rw [h, Qp]
        exact ⟨hY, hYT, hconn Y (Or.inr (Or.inl rfl))⟩
    · intro r hr s hs hrs
      simp only [Finset.mem_insert, Finset.mem_singleton] at hr hs
      rcases hr with hr | hr | hr <;> rcases hs with hs | hs | hs <;>
        rw [hr, hs] at hrs ⊢ <;> try exact (hrs rfl).elim
      all_goals
        simp only [Qq, Qe, Qp]
        first | exact hXY | exact hXY.symm | exact hXZ | exact hXZ.symm |
          exact hYZ | exact hYZ.symm
  have choosePairs (k l : Fin 7)
      (hk : k ∈ ({2,3,4} : Finset (Fin 7)))
      (hl : l ∈ ({2,3,4} : Finset (Fin 7))) (hkl : k ≠ l) :
      ∃ e p : Fin 7 × Fin 7, e ∈ E ∧ p ∈ E ∧
        [0,k,e.1,e.2,p.1,p.2].Nodup ∧ [0,k,p.1,p.2,e.1,e.2].Nodup ∧
        [0,l,e.1,e.2,p.1,p.2].Nodup ∧ [e.1,e.2,p.1,p.2,0,k,l].Nodup ∧
        ∀ r : Fin 7, r ∈ ({e.1,e.2,p.1,p.2,0,k,l} : Finset (Fin 7)) := by
    rcases casesCol k hk with h | h | h <;> subst k
    all_goals rcases casesCol l hl with h | h | h <;> subst l
    all_goals
      first
      | exact (hkl rfl).elim
      | refine ⟨(1,5), (4,6), ?_⟩
        dsimp only [E]
        decide
      | refine ⟨(3,5), (1,6), ?_⟩
        dsimp only [E]
        decide
      | refine ⟨(1,5), (2,6), ?_⟩
        dsimp only [E]
        decide
  have extendPair (k : Fin 7) (hk : k ∈ ({2,3,4} : Finset (Fin 7)))
      (e : Fin 7 × Fin 7) (he : e ∈ E) (hn : [0,k,e.1,e.2].Nodup) :
      ∃ p ∈ E, [0,k,e.1,e.2,p.1,p.2].Nodup := by
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, List.nodup_nil, and_true] at hn
    have hsep : e.1 ≠ 0 ∧ e.1 ≠ k ∧ e.2 ≠ 0 ∧ e.2 ≠ k := by
      simp only [ne_eq, eq_comm] at hn ⊢
      tauto
    obtain ⟨p, hp, hdis⟩ :=
      PaperFour.CompletionC10.completion_c10.2 (0,k) (rowZero k hk) e he hsep
    change p ∈ E at hp
    change (p.1 ≠ 0 ∧ p.1 ≠ k ∧ p.2 ≠ 0 ∧ p.2 ≠ k) ∧
      p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2 at hdis
    have hpne : p.1 ≠ p.2 := ne_of_lt (ordered p hp)
    refine ⟨p, hp, ?_⟩
    simp only [List.nodup_cons, List.mem_cons, List.mem_nil_iff, or_false,
      not_or, List.nodup_nil, and_true]
    simp only [ne_eq, eq_comm] at hn hdis hpne ⊢
    tauto
  intro j hj
  obtain ⟨g, hg⟩ : ∃ g, owns {(0,j)} g := by
    by_cases hij : i = j
    · exact ⟨f, by simpa only [← hij] using hf⟩
    obtain ⟨e,p,he,hp,hOld,hOld',hNew,hAll,hCover⟩ := choosePairs i j hi hj hij
    have hset : {t e.1,t e.2,t p.1,t p.2,t 0,t i,t j} = T := by
      ext z
      constructor
      · intro hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with h | h | h | h | h | h | h <;> rw [h] <;> exact tT _
      · intro hz
        obtain ⟨r, hr⟩ := (hT z).1 hz
        rw [← hr]
        have hc := hCover r
        simp only [Finset.mem_insert, Finset.mem_singleton] at hc ⊢
        rcases hc with h | h | h | h | h | h | h <;> rw [h] <;> simp
    have hqi := rowZero i hi
    have hqj := rowZero j hj
    obtain ⟨g, hg, _⟩ :=
      PaperFour.CompletionSinglePropagation.completion_single_propagation
        G A T (t e.1) (t e.2) (t p.1) (t p.2) (t 0) (t i) (t j) f
        hAT (mapN _ hAll) hset
        (nonedge e he) (nonedge p hp) (nonedge (0,i) hqi) (nonedge (0,j) hqj)
        ((single (0,i) hqi f).1 hf)
        (noDouble (0,i) e p hqi he hp hOld)
        (noDouble (0,i) p e hqi hp he hOld')
        (noLink (0,i) e p hqi he hp hOld)
        (noLink (0,j) e p hqj he hp hNew)
    exact ⟨g, (single (0,j) hqj g).2 hg⟩
  refine ⟨g, hg, ?_⟩
  intro e he hn
  obtain ⟨p, hp, hnp⟩ := extendPair j hj e he hn
  have hsubset : {t 0,t j,t e.1,t e.2} ⊆ T := by
    intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with h | h | h | h <;> rw [h] <;> exact tT _
  exact PaperFour.FixedSingleMatePath.fixed_single_mate_path
    G T A (t 0) (t j) (t e.1) (t e.2) g
    (mapN _ hn) hsubset hAT ((single (0,j) (rowZero j hj) g).1 hg)
    (noDouble (0,j) e p (rowZero j hj) he hp hnp)

end PaperFour.CTenFixedPalettesForThreeCompletions

#print axioms PaperFour.CTenFixedPalettesForThreeCompletions.cten_fixed_palettes_for_three_completions
