import PaperFour.DegreeOneProtectedSeedFromCompulsoryDoubleLink
import PaperFour.CompletionSinglePropagation
import PaperFour.CEightFinishFromProtectedSingle
import PaperFour.CriticalSixNoSevenAtCut

namespace PaperFour.CEightExcludedFromOrientedExchange
open C21 C21.Graph Finset
open scoped Classical
private theorem ordered_ownership_iff
    {V : Type} [DecidableEq V] (T : Finset V) (t : Fin 7 → V)
    (ht : Function.Injective t) (henum : ∀ z, z ∈ T ↔ ∃ k, t k = z)
    (m : Finset (Fin 7 × Fin 7)) (hm : ∀ k ∈ m, k.1 < k.2)
    (f : V → Fin 6) :
    (∀ a b, a < b → (f (t a) = f (t b) ↔ (a,b) ∈ m)) ↔
      (∀ u ∈ T, ∀ v ∈ T, u ≠ v →
        (f u = f v ↔ {u,v} ∈ m.image (fun k => ({t k.1,t k.2} : Finset V)))) := by
  have hteq (a b : Fin 7) : t a = t b ↔ a = b :=
    ⟨fun h => ht h, congrArg t⟩
  have hpair (a b : Fin 7) (hab : a < b) :
      ({t a,t b} : Finset V) ∈ m.image (fun k => ({t k.1,t k.2} : Finset V)) ↔
        (a,b) ∈ m := by
    constructor
    · intro h
      obtain ⟨k, hk, he⟩ := Finset.mem_image.mp h
      have ha : t a ∈ ({t k.1,t k.2} : Finset V) := by rw [he] <;> simp
      have hb : t b ∈ ({t k.1,t k.2} : Finset V) := by rw [he] <;> simp
      simp only [Finset.mem_insert, Finset.mem_singleton, hteq] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · exact ((ne_of_lt hab) (ha.trans hb.symm)).elim
      · have h : (a,b) = k := Prod.ext ha hb
        rwa [h]
      · have hba : b < a := by simpa only [ha, hb] using hm k hk
        exact (lt_asymm hab hba).elim
      · exact ((ne_of_lt hab) (ha.trans hb.symm)).elim
    · intro h
      exact Finset.mem_image.mpr ⟨(a,b), h, rfl⟩
  constructor
  · intro h u hu v hv huv
    obtain ⟨a, ha⟩ := (henum u).mp hu
    obtain ⟨b, hb⟩ := (henum v).mp hv
    rw [← ha, ← hb] at huv ⊢
    rcases lt_or_gt_of_ne (fun he => huv (congrArg t he)) with hab | hba
    · exact (h a b hab).trans (hpair a b hab).symm
    · have he : ({t a,t b} : Finset V) = {t b,t a} := by
        ext z
        simp [or_comm]
      rw [he]
      exact eq_comm.trans ((h b a hba).trans (hpair b a hba).symm)
  · intro h a b hab
    have ha := (henum (t a)).mpr ⟨a, rfl⟩
    have hb := (henum (t b)).mpr ⟨b, rfl⟩
    exact (h (t a) ha (t b) hb (fun he => (ne_of_lt hab) (ht he))).trans
      (hpair a b hab)

private theorem exclude_three_carriers
    (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (q e p : Fin 7 × Fin 7) (hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup)
    (hban : ¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
      (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)),
        L k ⊆ A ∪ T ∧ L k ∩ T = {t k.1,t k.2} ∧
        (∀ u ∈ L k, ∀ v ∈ L k, Within G.graph (fun z => z ∈ L k) u v)) ∧
      (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)),
        ∀ l ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), k ≠ l → Disjoint (L k) (L l))) :
    ¬ ∃ X Y Z : Finset (Fin G.n),
      X ⊆ A ∪ T ∧ Y ⊆ A ∪ T ∧ Z ⊆ A ∪ T ∧
      Disjoint X Y ∧ Disjoint X Z ∧ Disjoint Y Z ∧
      X ∩ T = {t e.1,t e.2} ∧ Y ∩ T = {t p.1,t p.2} ∧
      Z ∩ T = {t q.2,t q.1} ∧
      (∀ S : Finset (Fin G.n), S = X ∨ S = Y ∨ S = Z →
        ∀ u ∈ S, ∀ v ∈ S, Within G.graph (fun z => z ∈ S) u v) := by
  classical
  rintro ⟨X, Y, Z, hX, hY, hZ, hXY, hXZ, hYZ, hXT, hYT, hZT, hconn⟩
  have hqe : q ≠ e := by
    intro h
    have he : q.1 = e.1 := congrArg Prod.fst h
    simp [List.nodup_cons, he] at hn
  have hqp : q ≠ p := by
    intro h
    have he : q.1 = p.1 := congrArg Prod.fst h
    simp [List.nodup_cons, he] at hn
  have hpe : p ≠ e := by
    intro h
    have he : p.1 = e.1 := congrArg Prod.fst h
    simp [List.nodup_cons, he] at hn
  let L := fun k : Fin 7 × Fin 7 => if k = e then X else if k = p then Y else Z
  have hLe : L e = X := by simp [L]
  have hLp : L p = Y := by simp [L, hpe]
  have hLq : L q = Z := by simp [L, hqe, hqp]
  have cases_mem (k : Fin 7 × Fin 7) (hk : k ∈ ({q,e,p} : Finset _)) :
      k = q ∨ k = e ∨ k = p := by simpa using hk
  apply hban
  refine ⟨L, ?_, ?_⟩
  · intro k hk
    rcases cases_mem k hk with h | h | h
    · subst k
      rw [hLq]
      refine ⟨hZ, ?_, hconn Z (Or.inr (Or.inr rfl))⟩
      rw [hZT]
      ext v
      simp [or_comm]
    · subst k
      rw [hLe]
      exact ⟨hX, hXT, hconn X (Or.inl rfl)⟩
    · subst k
      rw [hLp]
      exact ⟨hY, hYT, hconn Y (Or.inr (Or.inl rfl))⟩
  · intro k hk l hl hkl
    rcases cases_mem k hk with ek | ek | ek <;>
      rcases cases_mem l hl with el | el | el
    all_goals
      subst k
      subst l
      first
      | exact (hkl rfl).elim
      | simpa only [hLe, hLp, hLq] using hXY
      | simpa only [hLe, hLp, hLq] using hXY.symm
      | simpa only [hLe, hLp, hLq] using hXZ
      | simpa only [hLe, hLp, hLq] using hXZ.symm
      | simpa only [hLe, hLp, hLq] using hYZ
      | simpa only [hLe, hLp, hLq] using hYZ.symm

theorem ceight_excluded_from_oriented_exchange : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → T.card = 7 → PaperFour.Cut G T → G.Separated A B → (∀ z, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z, z ∈ T ↔ ∃ k, t k = z) → (∀ u ∈ B, ∀ v ∈ B, Within G.graph (fun z => z ∈ B) u v) → (∀ i, ∃ b ∈ B, G.graph.Adj (t i) b) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)] : List (Fin 7 × Fin 7)); (∀ a b, (a,b) ∈ E ↔ a < b ∧ ¬ G.graph.Adj (t a) (t b)) → let linked := fun (U : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ X Y : Finset (Fin G.n), X ⊆ U ∪ T ∧ Y ⊆ U ∪ T ∧ Disjoint X Y ∧ X ∩ T = {t a,t b} ∧ Y ∩ T = {t c,t d} ∧ (∀ Z ∈ [X,Y], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v); let owns := fun (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ a b, a < b → (f (t a) = f (t b) ↔ (a,b) ∈ m)); (∃ i ∈ ({2,3,4} : Finset (Fin 7)), linked A 6 i 1 5) → (∀ i ∈ ({2,3,4} : Finset (Fin 7)), linked B 6 i 0 5) → (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f, owns {q,e} f) → (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), L k ⊆ A ∪ T ∧ L k ∩ T = {t k.1,t k.2} ∧ (∀ u ∈ L k, ∀ v ∈ L k, Within G.graph (fun z => z ∈ L k) u v)) ∧ (∀ k ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), ∀ l ∈ ({q,e,p} : Finset (Fin 7 × Fin 7)), k ≠ l → Disjoint (L k) (L l))) → False := by
  classical
  intro G A B T t hcrit hcard hcut hsep hT ht henum hBconn hBt hind
  dsimp only
  intro hmissing hA hB hno hban
  let E : List (Fin 7 × Fin 7) := [(0,5),(2,6),(3,6),(4,6),(5,6),(1,3),(1,4),(1,5)]
  let Own := fun (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) =>
    (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
    ∀ a b, a < b → (f (t a) = f (t b) ↔ (a,b) ∈ m)
  let Pair := fun k : Fin 7 × Fin 7 => ({t k.1,t k.2} : Finset (Fin G.n))
  let Exact := fun (m : Finset (Finset (Fin G.n))) (f : Fin G.n → Fin 6) =>
    (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
    ∀ u ∈ T, ∀ v ∈ T, u ≠ v → (f u = f v ↔ {u,v} ∈ m)
  let Protected := fun f : Fin G.n → Fin 6 =>
    Within G.graph (fun z => z ∈ A ∪ T ∧ (f z = f (t 1) ∨ f z = f (t 5)))
      (t 1) (t 5)
  have transfer (m : Finset (Fin 7 × Fin 7)) (hm : ∀ k ∈ m, k.1 < k.2)
      (f : Fin G.n → Fin 6) : Own m f ↔ Exact (m.image Pair) f := by
    have h := ordered_ownership_iff T t ht henum m hm f
    exact ⟨fun hf => ⟨hf.1, h.mp hf.2⟩, fun hf => ⟨hf.1, h.mpr hf.2⟩⟩
  have single (q : Fin 7 × Fin 7) (hq : q.1 < q.2) (f : Fin G.n → Fin 6) :
      Own {q} f ↔ Exact {Pair q} f := by
    have hm : ∀ k ∈ ({q} : Finset _), k.1 < k.2 := by
      intro k hk
      simpa only [Finset.mem_singleton.mp hk] using hq
    simpa only [Finset.image_singleton] using transfer {q} hm f
  have double (q e : Fin 7 × Fin 7) (hq : q.1 < q.2) (he : e.1 < e.2)
      (f : Fin G.n → Fin 6) : Own {q,e} f ↔ Exact {Pair q,Pair e} f := by
    have hm : ∀ k ∈ ({q,e} : Finset _), k.1 < k.2 := by
      intro k hk
      have h : k = q ∨ k = e := by simpa using hk
      rcases h with h | h
      · simpa only [h] using hq
      · simpa only [h] using he
    simpa only [Finset.image_insert, Finset.image_singleton] using transfer {q,e} hm f
  have hPair (s : Fin 7) : Pair (s,6) = {t 6,t s} := by
    ext z
    simp [Pair, or_comm]
  have hdAT : Disjoint A T := by
    refine Finset.disjoint_left.mpr ?_
    intro v hv hvT
    exact ((hT v).mp hvT).1 hv
  have h05 : ((0,5) : Fin 7 × Fin 7) ∈ E := by dsimp only [E]; decide
  have h26 : ((2,6) : Fin 7 × Fin 7) ∈ E := by dsimp only [E]; decide
  have hOrd (k : Fin 7 × Fin 7) (hk : k ∈ E) :
      k.1 < k.2 ∧ ¬ G.graph.Adj (t k.1) (t k.2) :=
    (hmissing k.1 k.2).mp hk
  have propagate (j d : Fin 7) (hj : j = 3 ∨ j = 4)
      (hfull : ([0,5,1,d,6,j,2] : List (Fin 7)).Nodup)
      (hcover : ∀ k : Fin 7, k = 0 ∨ k = 5 ∨ k = 1 ∨ k = d ∨
        k = 6 ∨ k = j ∨ k = 2)
      (hq : (j,6) ∈ E) (hp : (1,d) ∈ E)
      (hnj : ([j,6,0,5,1,d] : List (Fin 7)).Nodup)
      (hnj' : ([j,6,1,d,0,5] : List (Fin 7)).Nodup)
      (hn2 : ([2,6,0,5,1,d] : List (Fin 7)).Nodup)
      (f : Fin G.n → Fin 6) (hf : Own {(j,6)} f) (hpath : Protected f) :
      ∃ g, Own {(2,6)} g ∧ Protected g := by
    have hteq (a b : Fin 7) : t a = t b ↔ a = b :=
      ⟨fun h => ht h, congrArg t⟩
    have hn : [t 0,t 5,t 1,t d,t 6,t j,t 2].Nodup := by
      have hn₁ : ([] : List (Fin 7)).Nodup := by simp
      have hn₂ : ([] : List (Fin G.n)).Nodup := by simp
      simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, hteq, hn₁, hn₂]
        using hfull
    have hset : ({t 0,t 5,t 1,t d,t 6,t j,t 2} : Finset (Fin G.n)) = T := by
      ext v
      constructor
      · intro hv
        apply (henum v).mpr
        simp only [Finset.mem_insert, Finset.mem_singleton] at hv
        rcases hv with h | h | h | h | h | h | h <;> exact ⟨_, h.symm⟩
      · intro hv
        obtain ⟨k, hk⟩ := (henum v).mp hv
        rw [← hk]
        rcases hcover k with h | h | h | h | h | h | h <;> simp [h]
    have hf' : Exact {{t 6,t j}} f := by
      rw [← hPair j]
      exact (single (j,6) (hOrd _ hq).1 f).mp hf
    have hno₀ : ¬ ∃ g, Exact {{t 6,t j},{t 0,t 5}} g := by
      rintro ⟨g, hg⟩
      apply hno (j,6) hq (0,5) h05 (1,d) hp hnj
      refine ⟨g, (double (j,6) (0,5) (hOrd _ hq).1 (hOrd _ h05).1 g).mpr ?_⟩
      rw [hPair j]
      exact hg
    have hno₁ : ¬ ∃ g, Exact {{t 6,t j},{t 1,t d}} g := by
      rintro ⟨g, hg⟩
      apply hno (j,6) hq (1,d) hp (0,5) h05 hnj'
      refine ⟨g, (double (j,6) (1,d) (hOrd _ hq).1 (hOrd _ hp).1 g).mpr ?_⟩
      rw [hPair j]
      exact hg
    have htripJ := exclude_three_carriers G A T t (j,6) (0,5) (1,d) hnj
      (hban (j,6) hq (0,5) h05 (1,d) hp hnj)
    have htrip₂ := exclude_three_carriers G A T t (2,6) (0,5) (1,d) hn2
      (hban (2,6) h26 (0,5) h05 (1,d) hp hn2)
    have hnonJ : ¬ G.graph.Adj (t 6) (t j) :=
      fun h => (hOrd _ hq).2 h.symm
    have hnon₂ : ¬ G.graph.Adj (t 6) (t 2) :=
      fun h => (hOrd _ h26).2 h.symm
    obtain ⟨g, hg, hkeep⟩ :=
      PaperFour.CompletionSinglePropagation.completion_single_propagation
        G A T (t 0) (t 5) (t 1) (t d) (t 6) (t j) (t 2) f hdAT hn hset
        (hOrd _ h05).2 (hOrd _ hp).2 hnonJ hnon₂ hf' hno₀ hno₁ htripJ htrip₂
    have separate (a b : Fin 7) (hab : a < b) (hne : (a,b) ≠ (j,6)) :
        f (t a) ≠ f (t b) := by
      intro he
      exact hne (Finset.mem_singleton.mp ((hf.2 a b hab).mp he))
    have stable (s : Fin 7) (hs : s = 1 ∨ s = 5) :
        f (t s) ≠ f (t 6) ∧ f (t s) ≠ f (t 2) := by
      rcases hs with hs | hs
      · subst s
        refine ⟨separate 1 6 (by decide) ?_, separate 1 2 (by decide) ?_⟩
        all_goals rcases hj with he | he <;> rw [he] <;> decide
      · subst s
        refine ⟨separate 5 6 (by decide) ?_, fun he => separate 2 5 (by decide) ?_ he.symm⟩
        all_goals rcases hj with he | he <;> rw [he] <;> decide
    have carry (s : Fin 7) (hs : s = 1 ∨ s = 5) (v : Fin G.n)
        (hv : f v = f (t s)) : g v = g (t s) := by
      obtain ⟨h₆, h₂⟩ := stable s hs
      have hv' := hkeep v (fun he => h₆ (hv.symm.trans he))
        (fun he => h₂ (hv.symm.trans he))
      exact hv'.trans (hv.trans (hkeep (t s) h₆ h₂).symm)
    refine ⟨g, (single (2,6) (hOrd _ h26).1 g).mpr ?_, ?_⟩
    · rw [hPair 2]
      exact hg
    · exact Within.mono (fun v hv =>
        ⟨hv.1, hv.2.imp (carry 1 (Or.inl rfl) v) (carry 5 (Or.inr rfl) v)⟩) hpath
  obtain ⟨i, hi, hAi⟩ := hA
  have hi' : i = 2 ∨ i = 3 ∨ i = 4 := by simpa using hi
  have hq : (i,6) ∈ E := by
    rcases hi' with he | he | he <;> subst i <;> dsimp only [E] <;> decide
  have hlt : ¬ (6 : Fin 7) < i := not_lt_of_ge (le_of_lt (hOrd _ hq).1)
  have hseed :=
    PaperFour.DegreeOneProtectedSeedFromCompulsoryDoubleLink.degree_one_protected_seed_from_compulsory_double_link
      G A B T t E 6 1 i hcrit hsep hT ht henum hind (Or.inr ⟨rfl, rfl, rfl⟩)
      hi hmissing hAi (hB i hi)
  dsimp only at hseed
  simp only [if_neg hlt] at hseed
  obtain ⟨f, hf, hpath⟩ := hseed (hno (i,6) hq)
  have hprotected : ∃ g, Own {(2,6)} g ∧ Protected g := by
    rcases hi' with he | he | he
    · subst i
      exact ⟨f, hf, hpath⟩
    · subst i
      exact propagate 3 4 (Or.inl rfl) (by decide)
        (by intro k; fin_cases k <;> decide) hq (by dsimp only [E]; decide)
        (by decide) (by decide) (by decide) f hf hpath
    · subst i
      exact propagate 4 3 (Or.inr rfl) (by decide)
        (by intro k; fin_cases k <;> decide) hq (by dsimp only [E]; decide)
        (by decide) (by decide) (by decide) f hf hpath
  obtain ⟨g, hg, hpathg⟩ := hprotected
  exact (PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T
    hcrit hcard hcut)
    (PaperFour.CEightFinishFromProtectedSingle.ceight_finish_from_protected_single
      G A B T t g hsep hT ht henum hBconn hBt hmissing hg hpathg (hno (2,6) h26))

end PaperFour.CEightExcludedFromOrientedExchange

#print axioms PaperFour.CEightExcludedFromOrientedExchange.ceight_excluded_from_oriented_exchange
