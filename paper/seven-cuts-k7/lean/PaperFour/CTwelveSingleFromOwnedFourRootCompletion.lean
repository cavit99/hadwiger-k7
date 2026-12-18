import PaperFour.CriticalSixRootCompletionRetainedColour
import PaperFour.CutColourMatching
import PaperFour.CompletionC12

namespace PaperFour.CTwelveSingleFromOwnedFourRootCompletion
open C21 C21.Graph Finset
open scoped Classical
private abbrev ctwelveApart (q e : Fin 7 × Fin 7) : Prop :=
  q.1 ≠ e.1 ∧ q.1 ≠ e.2 ∧ q.2 ≠ e.1 ∧ q.2 ≠ e.2

private theorem ctwelve_apart_of_disjoint (q e : Fin 7 × Fin 7)
    (h : Disjoint ({q.1, q.2} : Finset (Fin 7)) {e.1, e.2}) :
    ctwelveApart q e := by
  have hn (a b : Fin 7) (ha : a ∈ ({q.1, q.2} : Finset (Fin 7)))
      (hb : b ∈ ({e.1, e.2} : Finset (Fin 7))) : a ≠ b := by
    intro hab
    rw [hab] at ha
    exact Finset.disjoint_left.mp h ha hb
  exact ⟨hn _ _ (by simp) (by simp), hn _ _ (by simp) (by simp),
    hn _ _ (by simp) (by simp), hn _ _ (by simp) (by simp)⟩

private theorem ctwelve_nodup_of_apart (q e p : Fin 7 × Fin 7)
    (hq : q.1 ≠ q.2) (he : e.1 ≠ e.2) (hp : p.1 ≠ p.2)
    (hqe : ctwelveApart q e) (hpq : ctwelveApart p q) (hpe : ctwelveApart p e) :
    [q.1, q.2, e.1, e.2, p.1, p.2].Nodup := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hqe
  obtain ⟨h₅, h₆, h₇, h₈⟩ := hpq
  obtain ⟨h₉, h₁₀, h₁₁, h₁₂⟩ := hpe
  simp [hq, he, hp, h₁, h₂, h₃, h₄, Ne.symm h₅, Ne.symm h₆, Ne.symm h₇,
    Ne.symm h₈, Ne.symm h₉, Ne.symm h₁₀, Ne.symm h₁₁, Ne.symm h₁₂]

private theorem ctwelve_no_surviving_triple :
    let S := ([(1, 2), (1, 4), (2, 5), (4, 6), (5, 6)] : List (Fin 7 × Fin 7))
    ∀ q ∈ S, ∀ e ∈ S, ∀ p ∈ S, ¬ [q.1, q.2, e.1, e.2, p.1, p.2].Nodup := by
  intro S q hq e he p hp
  simp only [S, List.mem_cons, List.not_mem_nil, or_false] at hq he hp
  rcases hq with rfl | rfl | rfl | rfl | rfl <;>
    rcases he with rfl | rfl | rfl | rfl | rfl <;>
    rcases hp with rfl | rfl | rfl | rfl | rfl <;>
    simp only [List.nodup_cons, List.mem_cons, eq_self, true_or, or_true,
      not_true_eq_false, false_and, and_false, not_false_eq_true]
theorem ctwelve_single_from_owned_four_root_completion : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → Disjoint B (A ∪ T) → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E := ([(0,2),(0,3),(1,2),(1,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)); (∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → let R : Finset (Fin 7) := {0,2,3,6}; ∀ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph, (∀ i : ↥R, M.bag i (t i.val)) → (∀ (i : ↥R) x, M.bag i x → x ∈ insert (t i.val) B) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (f : Fin G.n → Fin 6) => (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ (∀ i j, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ ∃ f, owns {q,e} f) → ∃ q ∈ E, ∃ f, owns {q} f := by
  classical
  intro G A B T t hcrit ht hT hdis hind E hE R M hroot hbag owns hexchange
  have h02E : ((0, 2) : Fin 7 × Fin 7) ∈ E := by simp [E]
  have hmissing : ∃ i ∈ R, ∃ j ∈ R, i ≠ j ∧ ¬ G.graph.Adj (t i) (t j) :=
    ⟨0, by simp [R], 2, by simp [R], by decide, ((hE 0 2).mp h02E).2⟩
  obtain ⟨f, hf, hR⟩ :=
    PaperFour.CriticalSixRootCompletionRetainedColour.critical_six_root_completion_retained_colour
      G A B T t R M hcrit ht hT hdis hroot hbag hmissing
  have hEt (i j : Fin 7) :
      (i, j) ∈ E.toFinset ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) := by
    simpa only [List.mem_toFinset] using hE i j
  have hfT (x : Fin G.n) (hx : x ∈ T) (y : Fin G.n) (hy : y ∈ T)
      (hxy : G.graph.Adj x y) : f x ≠ f y :=
    hf x (Finset.mem_union.mpr (Or.inr hx)) y (Finset.mem_union.mpr (Or.inr hy)) hxy
  let m : Finset (Fin 7 × Fin 7) :=
    E.toFinset.filter (fun e => f (t e.1) = f (t e.2))
  obtain ⟨hmpos, _, hmatching, hiff⟩ :=
    PaperFour.CutColourMatching.cut_colour_matching G T t E.toFinset f ht hT hEt hind hfT
  have hmemE {q : Fin 7 × Fin 7} (hq : q ∈ m) : q ∈ E :=
    List.mem_toFinset.mp (Finset.mem_filter.mp hq).1
  have hends {q : Fin 7 × Fin 7} (hq : q ∈ E) : q.1 ≠ q.2 :=
    ne_of_lt ((hE q.1 q.2).mp hq).1
  have hforbid (i j : Fin 7) (hi : i ∈ R) (hj : j ∈ R) (hij : i ≠ j)
      {q : Fin 7 × Fin 7} (hq : q ∈ m) : q ≠ (i, j) := by
    intro h
    rw [h] at hq
    exact hR i hi j hj hij (Finset.mem_filter.mp hq).2
  have h02 {q : Fin 7 × Fin 7} (hq : q ∈ m) : q ≠ (0, 2) :=
    hforbid 0 2 (by simp [R]) (by simp [R]) (by decide) hq
  have h03 {q : Fin 7 × Fin 7} (hq : q ∈ m) : q ≠ (0, 3) :=
    hforbid 0 3 (by simp [R]) (by simp [R]) (by decide) hq
  have h36 {q : Fin 7 × Fin 7} (hq : q ∈ m) : q ≠ (3, 6) :=
    hforbid 3 6 (by simp [R]) (by simp [R]) (by decide) hq
  have hsurv {q : Fin 7 × Fin 7} (hq : q ∈ m) :
      q ∈ ([(1, 2), (1, 4), (2, 5), (4, 6), (5, 6)] : List (Fin 7 × Fin 7)) := by
    simpa [E, h02 hq, h03 hq, h36 hq] using hmemE hq
  have howns (s : Finset (Fin 7 × Fin 7)) (hs : m = s) : owns s f := by
    refine ⟨hf, ?_⟩
    intro i j hij
    have hji : (j, i) ∉ m := by
      intro hp
      exact (not_lt_of_ge hij.le) ((hE j i).mp (hmemE hp)).1
    have hcol : f (t i) = f (t j) ↔ (i, j) ∈ m ∨ (j, i) ∈ m :=
      hiff i j (ne_of_lt hij)
    rw [← hs]
    exact ⟨fun h => (hcol.mp h).resolve_right hji, fun h => hcol.mpr (Or.inl h)⟩
  obtain ⟨q, hq⟩ := (Finset.card_pos.mp hmpos : m.Nonempty)
  have hsingle (e : Fin 7 × Fin 7) (he : e ∈ m) : e = q := by
    by_contra hne
    have hqe := ctwelve_apart_of_disjoint q e (hmatching q hq e he (Ne.symm hne))
    have heq : ctwelveApart e q :=
      ⟨Ne.symm hqe.1, Ne.symm hqe.2.2.1, Ne.symm hqe.2.1, Ne.symm hqe.2.2.2⟩
    have hdouble : m = {q, e} := by
      ext p
      constructor
      · intro hp
        by_cases hpq : p = q
        · simp [hpq]
        by_cases hpe : p = e
        · simp [hpe]
        have hpq' := ctwelve_apart_of_disjoint p q (hmatching p hp q hq hpq)
        have hpe' := ctwelve_apart_of_disjoint p e (hmatching p hp e he hpe)
        have hn := ctwelve_nodup_of_apart q e p
          (hends (hmemE hq)) (hends (hmemE he)) (hends (hmemE hp)) hqe hpq' hpe'
        exact (ctwelve_no_surviving_triple q (hsurv hq) e (hsurv he) p (hsurv hp) hn).elim
      · intro hp
        rcases Finset.mem_insert.mp hp with hpq | hpe
        · simpa only [hpq] using hq
        · have hpe' := Finset.mem_singleton.mp hpe
          simpa only [hpe'] using he
    have hqE := hmemE hq
    have heE := hmemE he
    have hext : ∃ p ∈ E, ctwelveApart p q ∧ ctwelveApart p e := by
      by_contra hn
      rcases ((PaperFour.CompletionC12.completion_c12).2 q hqE e heE heq).mp hn with h | h
      · have hq' : q = (4, 6) := by simpa [h02 hq] using h.1
        have he' : e = (4, 6) := by simpa [h02 he] using h.2
        exact hne (he'.trans hq'.symm)
      · have hq' : q = (1, 2) := by simpa [h36 hq] using h.1
        have he' : e = (1, 2) := by simpa [h36 he] using h.2
        exact hne (he'.trans hq'.symm)
    obtain ⟨p, hpE, hpq, hpe⟩ := hext
    have hn := ctwelve_nodup_of_apart q e p (hends hqE) (hends heE) (hends hpE) hqe hpq hpe
    exact hexchange q hqE e heE p hpE hn ⟨f, howns {q, e} hdouble⟩
  have hm : m = {q} := by
    ext e
    constructor
    · intro he
      exact Finset.mem_singleton.mpr (hsingle e he)
    · intro he
      have heq := Finset.mem_singleton.mp he
      simpa only [heq] using hq
  exact ⟨q, hmemE hq, f, howns {q} hm⟩

end PaperFour.CTwelveSingleFromOwnedFourRootCompletion

#print axioms PaperFour.CTwelveSingleFromOwnedFourRootCompletion.ctwelve_single_from_owned_four_root_completion
