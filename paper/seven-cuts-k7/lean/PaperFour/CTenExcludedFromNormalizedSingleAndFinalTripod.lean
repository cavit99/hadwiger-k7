import PaperFour.CTenNormalizationPreservesExchangeProhibitions
import PaperFour.CTenFixedPalettesForThreeCompletions
import PaperFour.CTenFourCompletionFromForestPaths
import PaperFour.CTenTwoThreeCompletionsFromCycleLeafMinor
import PaperFour.CTenFinalMinorFromSelectedTripod
import PaperFour.CriticalSixNoSevenAtCut

namespace PaperFour.CTenExcludedFromNormalizedSingleAndFinalTripod
open C21 C21.Graph Finset
open scoped Classical
theorem cten_excluded_from_normalized_single_and_final_tripod : ∀ (G : Graph) (A B T S : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (π : Equiv.Perm (Fin 7)) (i : Fin 7) (f : Fin G.n → Fin 6), SevenColour.CriticalAt 6 G → KConnected 7 G → T.card = 7 → PaperFour.Cut G T → G.Separated A B → G.boundary B = T → (∀ z : Fin G.n, z ∈ T ↔ z ∉ A ∧ z ∉ B) → Function.Injective t → (∀ z : Fin G.n, z ∈ T ↔ ∃ k : Fin 7, t k = z) → let E := ([(0,2),(0,3),(0,4),(1,5),(3,5),(4,5),(1,6),(2,6),(4,6)] : List (Fin 7 × Fin 7)); (∀ a b : Fin 7, (a,b) ∈ E ↔ a < b ∧ ¬ G.graph.Adj (t a) (t b)) → (∀ a b : Fin 7, ((a,b) ∈ E ∨ (b,a) ∈ E) ↔ ((π a,π b) ∈ E ∨ (π b,π a) ∈ E)) → i ∈ ({2,3,4} : Finset (Fin 7)) → (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) → (∀ a b : Fin 7, a < b → (f (t (π a)) = f (t (π b)) ↔ a = 0 ∧ b = i)) → let owns := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) => (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → g u ≠ g v) ∧ (∀ a b : Fin 7, a < b → (g (t a) = g (t b) ↔ (a,b) ∈ m)); let linked := fun (m : Finset (Fin 7 × Fin 7)) => ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n), (∀ e ∈ m, L e ⊆ A ∪ T ∧ L e ∩ T = {t e.1,t e.2} ∧ (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v)) ∧ (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)); (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → (¬ ∃ g : Fin G.n → Fin 6, owns {q,e} g) ∧ ¬ linked {q,e,p}) → let W := T \ ({0,2,3} : Finset (Fin 7)).image (t ∘ π); S ⊆ B → 3 ≤ S.card → (G.boundary S).card = 7 → W ⊆ G.boundary S → (∀ x ∈ S, ∀ y ∈ S, Within G.graph (fun z => z ∈ S) x y) → (∃ H L : Finset (Fin G.n), H ⊆ S ∧ L ⊆ S ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧ (∀ x ∈ H, ∀ y ∈ H, Within G.graph (fun z => z ∈ H) x y) ∧ (∀ x ∈ L, ∀ y ∈ L, Within G.graph (fun z => z ∈ L) x y) ∧ (∀ d ∈ G.boundary S \ W, (∃ x ∈ H, G.graph.Adj d x) ∧ (∃ y ∈ L, G.graph.Adj d y))) → let F : Finset (Fin 5 × Fin 5) := {(0,2),(0,3),(1,2),(1,3),(2,4)}; (∀ (D : Finset (Fin G.n)) (r : Fin 5 → Fin G.n) (c : Fin G.n → Fin 5) (K : SimpleGraph (Fin 5)), (∀ a b : Fin 5, K.Adj a b ↔ (a,b) ∈ F ∨ (b,a) ∈ F) → (∀ a : Fin 5, r a ∈ D ∧ c (r a) = a) → (∀ u ∈ D, ∀ v ∈ D, G.graph.Adj u v → c u ≠ c v) → (∀ e ∈ F, Within G.graph (fun z => z ∈ D ∧ (c z = e.1 ∨ c z = e.2)) (r e.1) (r e.2)) → ∃ N : C21.Model K G.graph, (∀ a : Fin 5, N.bag a (r a)) ∧ (∀ (a : Fin 5) (z : Fin G.n), N.bag a z → z ∈ D)) → False := by
  intro G A B T S t π i f hcrit hconn hcard hcut hsep hBT hpart ht hT E hE hπ
    hi hf hsingle owns linked hforbid W hSB hsize hbd hW hS htrip F hcycle
  classical
  let u : Fin 7 → Fin G.n := t ∘ π
  have hu : Function.Injective u := ht.comp π.injective
  have hTu (z : Fin G.n) : z ∈ T ↔ ∃ k : Fin 7, u k = z := by
    constructor
    · intro hz
      obtain ⟨a, ha⟩ := (hT z).1 hz
      exact ⟨π.symm a, by simpa only [u, Function.comp_apply, π.apply_symm_apply] using ha⟩
    · rintro ⟨a, ha⟩
      exact (hT z).2 ⟨π a, ha⟩
  have huout (a : Fin 7) : u a ∉ A ∧ u a ∉ B :=
    (hpart _).1 ((hTu _).2 ⟨a, rfl⟩)
  have hAT : Disjoint A T := by
    apply Finset.disjoint_left.mpr
    intro z hzA hzT
    exact ((hpart z).1 hzT).1 hzA
  have hsymm (a b : Fin 7) (hab : a ≠ b) :
      ((a,b) ∈ E ∨ (b,a) ∈ E) ↔ ¬ G.graph.Adj (t a) (t b) := by
    constructor
    · rintro (he | he) hadj
      · exact ((hE a b).1 he).2 hadj
      · exact ((hE b a).1 he).2 hadj.symm
    · intro hn
      rcases lt_or_gt_of_ne hab with hlt | hlt
      · exact Or.inl ((hE a b).2 ⟨hlt, hn⟩)
      · exact Or.inr ((hE b a).2 ⟨hlt, fun ha => hn ha.symm⟩)
  have hEu (a b : Fin 7) : (a,b) ∈ E ↔ a < b ∧ ¬ G.graph.Adj (u a) (u b) := by
    constructor
    · intro he
      have hab := ((hE a b).1 he).1
      have hn : π a ≠ π b := fun hh => (ne_of_lt hab) (π.injective hh)
      exact ⟨hab, (hsymm _ _ hn).1 ((hπ a b).1 (Or.inl he))⟩
    · rintro ⟨hab, hn⟩
      have hne : π a ≠ π b := fun hh => (ne_of_lt hab) (π.injective hh)
      rcases (hπ a b).2 ((hsymm _ _ hne).2 hn) with he | he
      · exact he
      · exact (not_lt_of_ge hab.le ((hE b a).1 he).1).elim
  let ownsU := fun (m : Finset (Fin 7 × Fin 7)) (g : Fin G.n → Fin 6) =>
    (∀ x ∈ A ∪ T, ∀ y ∈ A ∪ T, G.graph.Adj x y → g x ≠ g y) ∧
    (∀ a b : Fin 7, a < b → (g (u a) = g (u b) ↔ (a,b) ∈ m))
  let linkedU := fun (m : Finset (Fin 7 × Fin 7)) =>
    ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
      (∀ e ∈ m, L e ⊆ A ∪ T ∧ L e ∩ T = {u e.1,u e.2} ∧
        (∀ x ∈ L e, ∀ y ∈ L e, Within G.graph (fun z => z ∈ L e) x y)) ∧
      (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p))
  have hforbidU :
      ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup →
        (¬ ∃ g : Fin G.n → Fin 6, ownsU {q,e} g) ∧ ¬ linkedU {q,e,p} := by
    first
    | apply PaperFour.CTenNormalizationPreservesExchangeProhibitions.cten_normalization_preserves_exchange_prohibitions <;>
        assumption
    | let P : Fin 7 × Fin 7 → Fin 7 × Fin 7 := fun d =>
        if π d.1 < π d.2 then (π d.1, π d.2) else (π d.2, π d.1)
      have hPedge (d : Fin 7 × Fin 7) (hd : d ∈ E) : P d ∈ E := by
        rcases (hπ d.1 d.2).1 (Or.inl hd) with he | he
        · have hlt := ((hE _ _).1 he).1
          simpa only [P, ite_eq_left hlt] using he
        · have hlt := ((hE _ _).1 he).1
          simpa only [P, ite_eq_right (not_lt_of_ge hlt.le)] using he
      have hEnds (d : Fin 7 × Fin 7) :
          ({t (P d).1, t (P d).2} : Finset (Fin G.n)) = {u d.1,u d.2} := by
        by_cases hd : π d.1 < π d.2
        · simp [P, hd, u]
        · ext z
          simp [P, hd, u, or_comm]
      have hOwn (m : Finset (Fin 7 × Fin 7)) (hm : ∀ d ∈ m, d ∈ E)
          (g : Fin G.n → Fin 6) (hg : ownsU m g) : owns (m.image P) g := by
        refine ⟨hg.1, ?_⟩
        intro a b hab
        constructor
        · intro hc
          let x := π.symm a
          let y := π.symm b
          have hx : π x = a := π.apply_symm_apply a
          have hy : π y = b := π.apply_symm_apply b
          have hxy : x ≠ y := fun h =>
            (ne_of_lt hab) (hx.symm.trans ((congrArg (fun j => π j) h).trans hy))
          have hcol : g (u x) = g (u y) := by
            simpa only [u, Function.comp_apply, hx, hy] using hc
          rcases lt_or_gt_of_ne hxy with hlt | hlt
          · refine Finset.mem_image.mpr ⟨(x,y), (hg.2 x y hlt).1 hcol, ?_⟩
            change (if π x < π y then (π x,π y) else (π y,π x)) = (a,b)
            rw [hx, hy, ite_eq_left hab]
          · refine Finset.mem_image.mpr ⟨(y,x), (hg.2 y x hlt).1 hcol.symm, ?_⟩
            change (if π y < π x then (π y,π x) else (π x,π y)) = (a,b)
            rw [hx, hy, ite_eq_right (not_lt_of_ge hab.le)]
        · intro hmem
          obtain ⟨d, hd, hdP⟩ := Finset.mem_image.mp hmem
          have hc := (hg.2 d.1 d.2 ((hE _ _).1 (hm d hd)).1).2 hd
          suffices he : g (t (P d).1) = g (t (P d).2) by
            simpa only [hdP] using he
          by_cases hlt : π d.1 < π d.2
          · simpa only [P, ite_eq_left hlt, u, Function.comp_apply] using hc
          · simpa only [P, ite_eq_right hlt, u, Function.comp_apply] using hc.symm
      have hLink (m : Finset (Fin 7 × Fin 7)) (h : linkedU m) :
          linked (m.image P) := by
        obtain ⟨L, hL, hdis⟩ := h
        let pre (d : Fin 7 × Fin 7) (hd : d ∈ m.image P) :=
          Classical.choose (Finset.mem_image.mp hd)
        have hpre (d : Fin 7 × Fin 7) (hd : d ∈ m.image P) :
            pre d hd ∈ m ∧ P (pre d hd) = d :=
          Classical.choose_spec (Finset.mem_image.mp hd)
        let L' (d : Fin 7 × Fin 7) := if hd : d ∈ m.image P then L (pre d hd) else ∅
        refine ⟨L', ?_, ?_⟩
        · intro d hd
          simp only [L', dite_eq_left hd]
          obtain ⟨hsub, hend, hconnL⟩ := hL _ (hpre d hd).1
          refine ⟨hsub, ?_, hconnL⟩
          calc
            L (pre d hd) ∩ T = {u (pre d hd).1,u (pre d hd).2} := hend
            _ = {t (P (pre d hd)).1,t (P (pre d hd)).2} := (hEnds _).symm
            _ = {t d.1,t d.2} := by rw [(hpre d hd).2]
        · intro d hd d' hd' hne
          simp only [L', dite_eq_left hd, dite_eq_left hd']
          apply hdis _ (hpre d hd).1 _ (hpre d' hd').1
          intro he
          exact hne ((hpre d hd).2.symm.trans ((congrArg P he).trans (hpre d' hd').2))
      intro q hq e he p hp hn
      have hnπ : [π q.1,π q.2,π e.1,π e.2,π p.1,π p.2].Nodup :=
        hn.map π.injective
      have hnP : [(P q).1,(P q).2,(P e).1,(P e).2,(P p).1,(P p).2].Nodup := by
        by_cases hq' : π q.1 < π q.2 <;>
          by_cases he' : π e.1 < π e.2 <;>
          by_cases hp' : π p.1 < π p.2 <;>
          simp [P, hq', he', hp', List.nodup_cons, eq_comm] at hnπ ⊢ <;>
          tauto
      have hbad := hforbid (P q) (hPedge q hq) (P e) (hPedge e he) (P p) (hPedge p hp) hnP
      constructor
      · rintro ⟨g, hg⟩
        apply hbad.1
        refine ⟨g, ?_⟩
        have hm : ∀ d ∈ ({q,e} : Finset (Fin 7 × Fin 7)), d ∈ E := by
          intro d hd
          simp only [Finset.mem_insert, Finset.mem_singleton] at hd
          rcases hd with hd | hd
          · simpa only [hd] using hq
          · simpa only [hd] using he
        simpa only [Finset.image_insert, Finset.image_singleton] using hOwn {q,e} hm g hg
      · intro hl
        apply hbad.2
        simpa only [Finset.image_insert, Finset.image_singleton] using hLink {q,e,p} hl
  have hfU : ownsU {(0,i)} f := by
    refine ⟨hf, ?_⟩
    intro a b hab
    simpa only [u, Function.comp_apply, Finset.mem_singleton, Prod.mk.injEq] using
      hsingle a b hab
  have hpalettes :=
    PaperFour.CTenFixedPalettesForThreeCompletions.cten_fixed_palettes_for_three_completions
      G A T u i f hu hTu hAT hi hEu hfU hforbidU
  apply PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T hcrit hcard hcut
  apply PaperFour.CTenFinalMinorFromSelectedTripod.cten_final_minor_from_selected_tripod
    G A B T S u hconn hu hTu hsep.1 huout hBT hEu hSB hsize hbd hW hS htrip
  intro k hk
  obtain ⟨g, hg, hpaths⟩ := hpalettes k hk
  have hsame (a b : Fin 7) (hab : a < b) :
      g (u a) = g (u b) ↔ a = 0 ∧ b = k := by
    simpa only [Finset.mem_singleton, Prod.mk.injEq] using hg.2 a b hab
  by_cases hk4 : k = 4
  · subst k
    exact PaperFour.CTenFourCompletionFromForestPaths.cten_four_completion_from_forest_paths
      G A T u g hu hTu hAT hEu hsame hpaths
  · have hk23 : k ∈ ({2,3} : Finset (Fin 7)) := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hk ⊢
      exact hk.elim Or.inl (fun h => h.elim Or.inr (fun h' => (hk4 h').elim))
    exact PaperFour.CTenTwoThreeCompletionsFromCycleLeafMinor.cten_two_three_completions_from_cycle_leaf_minor
      G A T u k g hu hTu hAT hk23 hEu hg.1 hsame hpaths hcycle

end PaperFour.CTenExcludedFromNormalizedSingleAndFinalTripod

#print axioms PaperFour.CTenExcludedFromNormalizedSingleAndFinalTripod.cten_excluded_from_normalized_single_and_final_tripod
