import PaperFour.DegreeOneProtectedSeedFromCompulsoryDoubleLink

namespace PaperFour.CSevenSwappedRowProtectedSeed
open C21 C21.Graph Finset
open scoped Classical
theorem cseven_swapped_row_protected_seed : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (j : Fin 7), SevenColour.CriticalAt 6 G → G.Separated A B → (∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ k : Fin 7, t k = z) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i k : Fin 7, (i,k) ∈ E ↔ i < k ∧ ¬ G.graph.Adj (t i) (t k)) → j ∈ ({2,3,4} : Finset (Fin 7)) → let pair := fun (S : Finset (Fin G.n)) (a b c d : Fin 7) => ∃ U V : Finset (Fin G.n), U ⊆ S ∪ T ∧ V ⊆ S ∪ T ∧ Disjoint U V ∧ U ∩ T = {t a,t b} ∧ V ∩ T = {t c,t d} ∧ (∀ Z ∈ [U,V], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v); let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ i k : Fin 7, i < k → (g (t i) = g (t k) ↔ (i,k) ∈ m)); pair A 6 j 1 5 → pair B 6 j 0 5 → (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ g : Fin G.n → Fin 6, owns {q,e} g) → ∃ g : Fin G.n → Fin 6, owns {(j,6)} g ∧ Within G.graph (fun z => z ∈ A ∪ T ∧ (g z = g (t 1) ∨ g z = g (t 5))) (t 1) (t 5) := by
  intro G A B T t j hcrit hsep hpart ht hrange hind E hE hj pair owns hA hB hno
  let s : Fin 7 → Fin 7 := fun i => if i = 1 then 6 else if i = 6 then 1 else i
  let f : Fin 7 × Fin 7 → Fin 7 × Fin 7 := fun x =>
    if s x.1 < s x.2 then (s x.1, s x.2) else (s x.2, s x.1)
  have hss : ∀ i, s (s i) = i := by
    dsimp only [s]
    decide
  have hsinj : Function.Injective s := by
    intro i k h
    simpa only [hss] using congrArg s h
  have hseq (i k : Fin 7) : s i = s k ↔ i = k :=
    ⟨fun h => hsinj h, congrArg s⟩
  have hs0 : s 0 = 0 := rfl
  have hs1 : s 1 = 6 := rfl
  have hs5 : s 5 = 5 := rfl
  have hs6 : s 6 = 1 := rfl
  have hsj : s j = j := by
    have h : ∀ k : Fin 7, k ∈ ({2,3,4} : Finset (Fin 7)) → s k = k := by
      dsimp only [s]
      decide
    exact h j hj
  have hfE : ∀ x : Fin 7 × Fin 7, x.1 < x.2 → (x ∈ E ↔ f x ∈ E) := by
    dsimp only [E, f, s]
    decide
  have hff : ∀ x : Fin 7 × Fin 7, x.1 < x.2 → f (f x) = x := by
    dsimp only [f, s]
    decide
  have hflt (x : Fin 7 × Fin 7) (hx : x.1 < x.2) : (f x).1 < (f x).2 := by
    by_cases h : s x.1 < s x.2
    · simpa only [f, ite_eq_left h] using h
    · have h' : s x.2 < s x.1 :=
        lt_of_le_of_ne (le_of_not_gt h) (fun he => hx.ne (hsinj he.symm))
      simpa only [f, ite_eq_right h] using h'
  have hflip (x y : Fin 7 × Fin 7) (hx : x.1 < x.2) (hy : y.1 < y.2) :
      f x = y ↔ x = f y := by
    constructor
    · intro h
      rw [← h, hff x hx]
    · intro h
      rw [h, hff y hy]
  have hsort (R : Fin 7 → Fin 7 → Prop) (hR : ∀ i k, R i k ↔ R k i)
      (i k : Fin 7) : R (s i) (s k) ↔ R (f (i,k)).1 (f (i,k)).2 := by
    by_cases h : s i < s k
    · simp only [f, ite_eq_left h]
    · simpa only [f, ite_eq_right h] using hR (s i) (s k)
  have hperm (x : Fin 7 × Fin 7) :
      List.Perm [(f x).1, (f x).2] [s x.1, s x.2] := by
    by_cases h : s x.1 < s x.2
    · simpa only [f, ite_eq_left h] using List.Perm.refl [s x.1, s x.2]
    · simp only [f, ite_eq_right h]
      first
      | exact List.Perm.swap _ _ _
      | exact (List.Perm.swap _ _ _).symm
  have hnodup (q e p : Fin 7 × Fin 7)
      (hn : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) :
      [(f q).1,(f q).2,(f e).1,(f e).2,(f p).1,(f p).2].Nodup := by
    have hm : ([q.1,q.2,e.1,e.2,p.1,p.2].map s).Nodup := by
      first
      | exact hn.map hsinj
      | exact List.Nodup.map hsinj hn
      | simpa only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_cons,
          List.not_mem_nil, hseq] using hn
    have h := ((hperm q).append (hperm e)).append (hperm p)
    exact h.nodup_iff.mpr hm
  let t' : Fin 7 → Fin G.n := fun i => t (s i)
  have ht' : Function.Injective t' := fun _ _ h => hsinj (ht h)
  have hrange' : ∀ z : Fin G.n, z ∈ T ↔ ∃ k : Fin 7, t' k = z := by
    intro z
    rw [hrange z]
    constructor
    · rintro ⟨k, hk⟩
      exact ⟨s k, by simpa only [t', hss] using hk⟩
    · rintro ⟨k, hk⟩
      exact ⟨s k, hk⟩
  have hE' : ∀ i k : Fin 7, (i,k) ∈ E ↔ i < k ∧ ¬ G.graph.Adj (t' i) (t' k) := by
    intro i k
    by_cases hik : i < k
    · have hsym (a b : Fin 7) :
          (¬ G.graph.Adj (t a) (t b)) ↔ (¬ G.graph.Adj (t b) (t a)) :=
        ⟨fun h hba => h hba.symm, fun h hab => h hab.symm⟩
      have he := hE (f (i,k)).1 (f (i,k)).2
      calc
        (i,k) ∈ E ↔ f (i,k) ∈ E := hfE (i,k) hik
        _ ↔ ¬ G.graph.Adj (t (f (i,k)).1) (t (f (i,k)).2) :=
          he.trans (and_iff_right (hflt (i,k) hik))
        _ ↔ ¬ G.graph.Adj (t' i) (t' k) :=
          (hsort (fun a b => ¬ G.graph.Adj (t a) (t b)) hsym i k).symm
        _ ↔ i < k ∧ ¬ G.graph.Adj (t' i) (t' k) := (and_iff_right hik).symm
    · have hn : (i,k) ∉ E := fun h => hik ((hE i k).mp h).1
      simp [hik, hn]
  let pair' := fun (S : Finset (Fin G.n)) (a b c d : Fin 7) =>
    ∃ U V : Finset (Fin G.n), U ⊆ S ∪ T ∧ V ⊆ S ∪ T ∧ Disjoint U V ∧
      U ∩ T = {t' a,t' b} ∧ V ∩ T = {t' c,t' d} ∧
      (∀ Z ∈ [U,V], ∀ u ∈ Z, ∀ v ∈ Z, Within G.graph (fun z => z ∈ Z) u v)
  have hA' : pair' A 1 j 6 5 := by
    simpa only [pair', pair, t', hs1, hsj, hs6, hs5] using hA
  have hB' : pair' B 1 j 0 5 := by
    simpa only [pair', pair, t', hs1, hsj, hs0, hs5] using hB
  let owns' := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) =>
    (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧
    (∀ i k : Fin 7, i < k → (g (t' i) = g (t' k) ↔ (i,k) ∈ m))
  have htransport (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6)
      (hg : owns' m g) (i k : Fin 7) (hik : i < k) :
      g (t i) = g (t k) ↔ f (i,k) ∈ m := by
    have h := hsort (fun a b => g (t' a) = g (t' b))
      (fun _ _ => ⟨Eq.symm, Eq.symm⟩) i k
    simpa only [t', hss] using h.trans (hg.2 _ _ (hflt (i,k) hik))
  have hno' : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
      ¬ ∃ g : Fin G.n → Fin 6, owns' {q,e} g := by
    intro q hq e he p hp hn
    rintro ⟨g, hg⟩
    have hqL := ((hE q.1 q.2).mp hq).1
    have heL := ((hE e.1 e.2).mp he).1
    have hpL := ((hE p.1 p.2).mp hp).1
    refine hno (f q) ((hfE q hqL).mp hq) (f e) ((hfE e heL).mp he)
      (f p) ((hfE p hpL).mp hp) (hnodup q e p hn) ⟨g, hg.1, ?_⟩
    intro i k hik
    refine (htransport {q,e} g hg i k hik).trans ?_
    simp only [Finset.mem_insert, Finset.mem_singleton,
      hflip (i,k) q hik hqL, hflip (i,k) e hik heL]
  have hjL : (1 : Fin 7) < j := by
    have h : ∀ k : Fin 7, k ∈ ({2,3,4} : Finset (Fin 7)) → (1 : Fin 7) < k := by
      decide
    exact h j hj
  let q : Fin 7 × Fin 7 := if (1 : Fin 7) < j then (1,j) else (j,1)
  have hqeq : q = (1,j) := by
    simp only [q, ite_eq_left hjL]
  have hqmem : q ∈ E := by
    have h : ∀ k : Fin 7, k ∈ ({2,3,4} : Finset (Fin 7)) → (1,k) ∈ E := by
      dsimp only [E]
      decide
    rw [hqeq]
    exact h j hj
  have hnoRow : ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
      ¬ ∃ g : Fin G.n → Fin 6, owns' {q,e} g :=
    hno' q hqmem
  have hseed : ∃ g : Fin G.n → Fin 6, owns' {(1,j)} g ∧
      Within G.graph (fun z => z ∈ A ∪ T ∧ (g z = g (t' 6) ∨ g z = g (t' 5)))
        (t' 6) (t' 5) := by
    have hf :=
      PaperFour.DegreeOneProtectedSeedFromCompulsoryDoubleLink.degree_one_protected_seed_from_compulsory_double_link
        G A B T t' E 1 6 j hcrit hsep hpart ht' hrange' hind
        (Or.inl ⟨rfl, rfl, rfl⟩) hj hE' hA' hB' hnoRow
    change (∃ g : Fin G.n → Fin 6, owns' {q} g ∧
      Within G.graph (fun z => z ∈ A ∪ T ∧ (g z = g (t' 6) ∨ g z = g (t' 5)))
        (t' 6) (t' 5)) at hf
    rwa [hqeq] at hf
  have hjf : f (1,j) = (j,6) := by
    have h : ∀ k : Fin 7, k ∈ ({2,3,4} : Finset (Fin 7)) → f (1,k) = (k,6) := by
      dsimp only [f, s]
      decide
    exact h j hj
  obtain ⟨g, hg, hw⟩ := hseed
  refine ⟨g, ⟨hg.1, ?_⟩, ?_⟩
  · intro i k hik
    refine (htransport {(1,j)} g hg i k hik).trans ?_
    simp only [Finset.mem_singleton, hflip (i,k) (1,j) hik hjL, hjf]
  · simpa only [t', hs6, hs5] using hw

end PaperFour.CSevenSwappedRowProtectedSeed

#print axioms PaperFour.CSevenSwappedRowProtectedSeed.cseven_swapped_row_protected_seed
