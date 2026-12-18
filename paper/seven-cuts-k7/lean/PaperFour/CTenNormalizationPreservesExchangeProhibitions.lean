import PaperFour.RelabelCut
import PaperFour.CutExchangeDecode

namespace PaperFour.CTenNormalizationPreservesExchangeProhibitions
open C21 C21.Graph Finset
open scoped Classical
private def ctenImage (π : Equiv.Perm (Fin 7)) (e : Fin 7 × Fin 7) :
    Fin 7 × Fin 7 :=
  if π e.1 < π e.2 then (π e.1, π e.2) else (π e.2, π e.1)

private theorem ctenImage_cases (π : Equiv.Perm (Fin 7)) (e : Fin 7 × Fin 7) :
    ((ctenImage π e).1 = π e.1 ∧ (ctenImage π e).2 = π e.2) ∨
    ((ctenImage π e).1 = π e.2 ∧ (ctenImage π e).2 = π e.1) := by
  by_cases h : π e.1 < π e.2
  · left
    simp [ctenImage, h]
  · right
    simp [ctenImage, h]

private theorem ctenImage_lt (π : Equiv.Perm (Fin 7)) (e : Fin 7 × Fin 7)
    (he : e.1 < e.2) : (ctenImage π e).1 < (ctenImage π e).2 := by
  by_cases h : π e.1 < π e.2
  · simpa [ctenImage, h] using h
  · have h' : π e.2 < π e.1 :=
      lt_of_le_of_ne (le_of_not_gt h) (fun heq => (ne_of_lt he) (π.injective heq.symm))
    simpa [ctenImage, h] using h'

private theorem ctenImage_inj (π : Equiv.Perm (Fin 7)) {e f : Fin 7 × Fin 7}
    (he : e.1 < e.2) (hf : f.1 < f.2) (h : ctenImage π e = ctenImage π f) :
    e = f := by
  have hi := congrArg Prod.fst h
  have hj := congrArg Prod.snd h
  rcases ctenImage_cases π e with se | se <;>
    rcases ctenImage_cases π f with sf | sf <;>
    rw [se.1, sf.1] at hi <;> rw [se.2, sf.2] at hj
  all_goals
    have h₁ := π.injective hi
    have h₂ := π.injective hj
  · exact Prod.ext h₁ h₂
  · rw [h₁, h₂] at he
    exact ((not_lt_of_ge (le_of_lt hf)) he).elim
  · rw [h₁, h₂] at he
    exact ((not_lt_of_ge (le_of_lt hf)) he).elim
  · exact Prod.ext h₂ h₁

private theorem ctenImage_inv (π : Equiv.Perm (Fin 7)) (e : Fin 7 × Fin 7)
    (he : e.1 < e.2) : ctenImage π.symm (ctenImage π e) = e := by
  change (if π.symm (ctenImage π e).1 < π.symm (ctenImage π e).2 then
      (π.symm (ctenImage π e).1, π.symm (ctenImage π e).2)
    else (π.symm (ctenImage π e).2, π.symm (ctenImage π e).1)) = e
  rcases ctenImage_cases π e with hs | hs
  · rw [hs.1, hs.2]
    simp [he]
  · rw [hs.1, hs.2]
    simp [not_lt_of_ge (le_of_lt he)]

private theorem ctenImage_nodup (π : Equiv.Perm (Fin 7)) (q e p : Fin 7 × Fin 7)
    (h : [q.1,q.2,e.1,e.2,p.1,p.2].Nodup) :
    [(ctenImage π q).1,(ctenImage π q).2,(ctenImage π e).1,(ctenImage π e).2,
      (ctenImage π p).1,(ctenImage π p).2].Nodup := by
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.not_mem_nil,
    or_false, not_false_eq_true, and_true, not_or, eq_comm] at h
  rcases ctenImage_cases π q with hq | hq <;>
    rcases ctenImage_cases π e with he | he <;>
    rcases ctenImage_cases π p with hp | hp <;>
    simp only [hq.1, hq.2, he.1, he.2, hp.1, hp.2, List.nodup_cons, List.nodup_nil,
      List.mem_cons, List.not_mem_nil, or_false, not_false_eq_true, and_true,
      not_or, π.injective.eq_iff, eq_comm] <;> tauto

theorem cten_normalization_preserves_exchange_prohibitions : ∀ (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (π : Equiv.Perm (Fin 7)), Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, t i = z) → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ i j : Fin 7, ((i,j) ∈ E ∨ (j,i) ∈ E) ↔ ((π i,π j) ∈ E ∨ (π j,π i) ∈ E)) → let owns := fun (r : Fin 7 → Fin G.n) (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧ (∀ i j : Fin 7, i < j → (g (r i) = g (r j) ↔ (i,j) ∈ m)); let linked := fun (r : Fin 7 → Fin G.n) (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ A ∪ T ∧ L e ∩ T = {r e.1,r e.2} ∧ (∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ g : Fin G.n → Fin 6, owns t {q,e} g) ∧ ¬ linked t {q,e,p}) → let r := t ∘ π; Function.Injective r ∧ (∀ z : Fin G.n, z ∈ T ↔ ∃ i : Fin 7, r i = z) ∧ (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (r i) (r j)) ∧ (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ g : Fin G.n → Fin 6, owns r {q,e} g) ∧ ¬ linked r {q,e,p}) := by
  classical
  intro G A T t π ht hT E hE hπ owns linked hprohib r
  let F := ctenImage π
  let I := ctenImage π.symm
  have hsym (i j : Fin 7) (hne : i ≠ j) :
      ((i,j) ∈ E ∨ (j,i) ∈ E) ↔ ¬ G.graph.Adj (t i) (t j) := by
    rw [hE i j, hE j i]
    rcases lt_or_gt_of_ne hne with hij | hji
    · simp [hij, not_lt_of_ge (le_of_lt hij)]
    · simp only [not_lt_of_ge (le_of_lt hji), false_and, hji, true_and, false_or]
      exact ⟨fun h ha => h ha.symm, fun h ha => h ha.symm⟩
  have hrE (i j : Fin 7) : (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (r i) (r j) := by
    constructor
    · intro h
      have hij := ((hE i j).mp h).1
      have hne : π i ≠ π j := fun heq => (ne_of_lt hij) (π.injective heq)
      exact ⟨hij, (hsym (π i) (π j) hne).mp ((hπ i j).mp (Or.inl h))⟩
    · rintro ⟨hij, ha⟩
      have hne : π i ≠ π j := fun heq => (ne_of_lt hij) (π.injective heq)
      rcases (hπ i j).mpr ((hsym (π i) (π j) hne).mpr ha) with h | h
      · exact h
      · exact ((not_lt_of_ge (le_of_lt hij)) ((hE j i).mp h).1).elim
  have hord (e : Fin 7 × Fin 7) (he : e ∈ E) : e.1 < e.2 :=
    ((hE e.1 e.2).mp he).1
  have hmap (e : Fin 7 × Fin 7) (he : e ∈ E) : F e ∈ E := by
    have h := (hrE e.1 e.2).mp he
    apply (hE (F e).1 (F e).2).mpr
    refine ⟨ctenImage_lt π e h.1, ?_⟩
    change ¬ G.graph.Adj (t (ctenImage π e).1) (t (ctenImage π e).2)
    rcases ctenImage_cases π e with hs | hs
    · rw [hs.1, hs.2]
      exact h.2
    · rw [hs.1, hs.2]
      exact fun ha => h.2 ha.symm
  have hends (f : Fin 7 × Fin 7) :
      ({r f.1,r f.2} : Finset (Fin G.n)) = {t (F f).1,t (F f).2} := by
    change ({t (π f.1),t (π f.2)} : Finset (Fin G.n)) =
      {t (ctenImage π f).1,t (ctenImage π f).2}
    rcases ctenImage_cases π f with hs | hs
    · rw [hs.1, hs.2]
    · rw [hs.1, hs.2]
      ext z
      simp only [Finset.mem_insert, Finset.mem_singleton]
      tauto
  refine ⟨ht.comp π.injective, ?_, hrE, ?_⟩
  · intro z
    constructor
    · intro hz
      obtain ⟨i, hi⟩ := (hT z).mp hz
      refine ⟨π.symm i, ?_⟩
      change t (π (π.symm i)) = z
      simpa using hi
    · rintro ⟨i, hi⟩
      exact (hT z).mpr ⟨π i, hi⟩
  · intro q hq e he p hp hn
    have hban := hprohib (F q) (hmap q hq) (F e) (hmap e he) (F p) (hmap p hp)
      (ctenImage_nodup π q e p hn)
    constructor
    · rintro ⟨g, hg⟩
      apply hban.1
      refine ⟨g, hg.1, ?_⟩
      intro i j hij
      let f := I (i,j)
      have hf : f.1 < f.2 := ctenImage_lt π.symm (i,j) hij
      have hff : F f = (i,j) := by
        simpa only [Equiv.symm_symm] using ctenImage_inv π.symm (i,j) hij
      have hcol : (g (t (F f).1) = g (t (F f).2)) ↔
          g (r f.1) = g (r f.2) := by
        change (g (t (ctenImage π f).1) = g (t (ctenImage π f).2)) ↔
          g (t (π f.1)) = g (t (π f.2))
        rcases ctenImage_cases π f with hs | hs
        · rw [hs.1, hs.2]
        · rw [hs.1, hs.2]
          exact ⟨Eq.symm, Eq.symm⟩
      have hmem : F f ∈ ({F q,F e} : Finset _) ↔ f ∈ ({q,e} : Finset _) := by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (h | h)
          · exact Or.inl (ctenImage_inj π hf (hord q hq) h)
          · exact Or.inr (ctenImage_inj π hf (hord e he) h)
        · rintro (h | h)
          · exact Or.inl (congrArg F h)
          · exact Or.inr (congrArg F h)
      have hfown : (g (r f.1) = g (r f.2)) ↔ f ∈ ({q,e} : Finset _) :=
        hg.2 f.1 f.2 hf
      have hh := hcol.trans (hfown.trans hmem.symm)
      rw [hff] at hh
      exact hh
    · intro hlink
      apply hban.2
      obtain ⟨L, hL, hD⟩ := hlink
      have hIq : I (F q) = q := ctenImage_inv π q (hord q hq)
      have hIe : I (F e) = e := ctenImage_inv π e (hord e he)
      have hIp : I (F p) = p := ctenImage_inv π p (hord p hp)
      have hback (f : Fin 7 × Fin 7) (hf : f ∈ ({F q,F e,F p} : Finset _)) :
          I f ∈ ({q,e,p} : Finset _) ∧ F (I f) = f := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hf
        rcases hf with h | h | h <;> rw [h] <;> simp [hIq, hIe, hIp]
      refine ⟨fun f => L (I f), ?_, ?_⟩
      · intro f hf
        obtain ⟨hi, hfi⟩ := hback f hf
        obtain ⟨hsub, hcap, hconn⟩ := hL (I f) hi
        have hend := hends (I f)
        rw [hfi] at hend
        exact ⟨hsub, hcap.trans hend, hconn⟩
      · intro f hf d hd hne
        obtain ⟨hi, hfi⟩ := hback f hf
        obtain ⟨hj, hdj⟩ := hback d hd
        apply hD (I f) hi (I d) hj
        intro h
        exact hne (hfi.symm.trans ((congrArg F h).trans hdj))

end PaperFour.CTenNormalizationPreservesExchangeProhibitions

#print axioms PaperFour.CTenNormalizationPreservesExchangeProhibitions.cten_normalization_preserves_exchange_prohibitions
