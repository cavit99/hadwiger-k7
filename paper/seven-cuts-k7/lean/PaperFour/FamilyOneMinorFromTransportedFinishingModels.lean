import PaperFour.TransportedFinishWithIndependentAbsorptionLabels
import PaperFour.FinishC1
import PaperFour.FinishC2
import PaperFour.FinishC3
import PaperFour.FinishC4
import PaperFour.FinishC6
import PaperFour.CoverageC1
import PaperFour.CoverageC2
import PaperFour.CoverageC3
import PaperFour.CoverageC4
import PaperFour.CoverageC6

namespace PaperFour.FamilyOneMinorFromTransportedFinishingModels
open C21 C21.Graph Finset
open scoped Classical
private def familyFinishingEdges {ι : Type} (E : List (ι × ι)) (q : ι × ι)
    (u v : ι) (U V : List ι) : Prop :=
  ∀ e ∈ E,
    ¬ (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) →
      (e.1 = u ∧ e.2 ∈ U ∨ e.2 = u ∧ e.1 ∈ U) ∨
      (e.1 = v ∧ e.2 ∈ V ∨ e.2 = v ∧ e.1 ∈ V) ∨
      e.1 = u ∧ e.2 ∈ [v] ∨ e.2 = u ∧ e.1 ∈ [v]

private theorem familyFinishingEdges_of_val
    {E : List (Fin 7 × Fin 7)} {q : Fin 7 × Fin 7}
    {u v : Fin 7} {U V : List (Fin 7)}
    (h : familyFinishingEdges (E.map fun p => (p.1.val, p.2.val))
      (q.1.val, q.2.val) u.val v.val (U.map Fin.val) (V.map Fin.val)) :
    familyFinishingEdges E q u v U V := by
  have hv (a b : Fin 7) : a.val = b.val ↔ a = b :=
    ⟨fun he => Fin.ext he, fun he => congrArg Fin.val he⟩
  have hm (a : Fin 7) (W : List (Fin 7)) :
      a.val ∈ W.map Fin.val ↔ a ∈ W := by
    constructor
    · intro ha
      obtain ⟨b, hb, hba⟩ := List.mem_map.mp ha
      rw [← (hv b a).mp hba]
      exact hb
    · intro ha
      exact List.mem_map.mpr ⟨a, ha, rfl⟩
  intro e he
  have hh := h (e.1.val, e.2.val) (List.mem_map.mpr ⟨e, he, rfl⟩)
  dsimp only at hh
  simpa only [ne_eq, hv, hm, List.mem_singleton] using hh
private def familyFinishingCertificate (E : List (Fin 7 × Fin 7)) (D : Finset (Fin 7))
    (Q : List (Fin 7 × Fin 7)) (f : Fin 7 → Bool) : Prop :=
  ∃ q ∈ Q, ∃ (u v : Fin 7) (c : Bool) (U V : List (Fin 7)),
    u ∈ U ∧ v ∈ V ∧ u ≠ v ∧
    (∀ i ∈ U, i ∈ D ∨ f i = c) ∧
    (∀ i ∈ V, i ∈ D ∨ f i ≠ c) ∧
    familyFinishingEdges E q u v U V

private theorem familyFinishingCertificate_of_tests
    {E Q : List (Fin 7 × Fin 7)} {D : Finset (Fin 7)} {f : Fin 7 → Bool}
    (q : Fin 7 × Fin 7) (u v : Fin 7) (c : Bool) (U V R S : List (Fin 7))
    (hR : ∀ i ∈ R, f i = c) (hS : ∀ i ∈ S, f i ≠ c)
    (hatoms : q ∈ Q ∧ u ∈ U ∧ v ∈ V ∧ u ≠ v)
    (hU : ∀ i, i ∈ U → i ∈ D ∨ i ∈ R)
    (hV : ∀ i, i ∈ V → i ∈ D ∨ i ∈ S)
    (hedges : familyFinishingEdges E q u v U V) :
    familyFinishingCertificate E D Q f := by
  obtain ⟨hq, hu, hv, huv⟩ := hatoms
  exact ⟨q, hq, u, v, c, U, V, hu, hv, huv,
    fun i hi => (hU i hi).elim Or.inl (fun h => Or.inr (hR i h)),
    fun i hi => (hV i hi).elim Or.inl (fun h => Or.inr (hS i h)), hedges⟩

private theorem familyFinishingCertificate_of_row
    (E : List (Fin 7 × Fin 7)) (D : Finset (Fin 7)) (Q : List (Fin 7 × Fin 7))
    (f : Fin 7 → Bool)
    (hrow : (E, D, Q) ∈
      ([ ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
           {1,2,4}, [(2,6),(3,6),(1,3),(1,2)]),
         ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
           {0,4,5}, [(0,2),(1,3),(1,4),(0,4)]),
         ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
           {2,3,6}, [(2,6)]),
         ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
           {1,3,5}, [(1,4),(1,3)]),
         ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)],
           {2,3,4}, [(4,6),(5,6)]) ] :
        List (List (Fin 7 × Fin 7) × Finset (Fin 7) × List (Fin 7 × Fin 7)))) :
    familyFinishingCertificate E D Q f := by
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hrow
  rcases hrow with h | h | h | h | h
  all_goals
    have he := congrArg Prod.fst h
    have hd := congrArg Prod.fst (congrArg Prod.snd h)
    have hq := congrArg Prod.snd (congrArg Prod.snd h)
    dsimp only at he hd hq
    subst E
    subst D
    subst Q
  · rcases (CoverageC1.coverage_c1.2.2 f).2 with h | h | h | h
    all_goals obtain ⟨c, hR, hS⟩ := h
    · refine familyFinishingCertificate_of_tests (2,6) 1 6 c
        [1,2,4] [1,2,4,3,5,6] [] [3,5,6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC1.finish_c1.1.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
    · refine familyFinishingCertificate_of_tests (3,6) 3 6 c
        [1,2,4,3] [1,2,4,5,6] [3] [5,6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC1.finish_c1.2.1.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
    · refine familyFinishingCertificate_of_tests (1,3) 1 3 c
        [1,2,4,5] [1,2,4,3,6] [5] [3,6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC1.finish_c1.2.2.1.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
    · refine familyFinishingCertificate_of_tests (1,2) 1 2 c
        [1,2,4,3,5] [1,2,4,6] [3,5] [6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC1.finish_c1.2.2.2.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
  · rcases (CoverageC2.coverage_c2.2.2 f).2 with h | h | h | h
    all_goals obtain ⟨c, hR, hS⟩ := h
    · refine familyFinishingCertificate_of_tests (0,2) 0 2 c
        [0,4,5] [0,4,5,2,6] [] [2,6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC2.finish_c2.1.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
    · refine familyFinishingCertificate_of_tests (1,3) 1 3 c
        [0,4,5,1] [0,4,5,3,6] [1] [3,6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC2.finish_c2.2.1.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
    · refine familyFinishingCertificate_of_tests (1,4) 1 4 c
        [0,4,5,1,3] [0,4,5,6] [1,3] [6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC2.finish_c2.2.2.1.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
    · refine familyFinishingCertificate_of_tests (0,4) 0 4 c
        [0,4,5,2] [0,4,5,1,6] [2] [1,6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC2.finish_c2.2.2.2.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
  · rcases (CoverageC3.coverage_c3.2.2 f).2 with h | h
    all_goals obtain ⟨c, hR, hS⟩ := h
    · refine familyFinishingCertificate_of_tests (2,6) 2 6 c
        [2,3,6] [2,3,6,4,5] [] [4,5] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC3.finish_c3.1.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
    · refine familyFinishingCertificate_of_tests (2,6) 4 6 c
        [2,3,6,4] [2,3,6,5] [4] [5] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC3.finish_c3.2.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
  · rcases (CoverageC4.coverage_c4.2.2 f).2 with h | h
    all_goals obtain ⟨c, hR, hS⟩ := h
    · refine familyFinishingCertificate_of_tests (1,4) 1 4 c
        [1,3,5] [1,3,5,4,6] [] [4,6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC4.finish_c4_q14_edges
      first | exact he | exact familyFinishingEdges_of_val he
    · refine familyFinishingCertificate_of_tests (1,3) 1 3 c
        [1,3,5,4] [1,3,5,6] [4] [6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC4.finish_c4_q13_edges
      first | exact he | exact familyFinishingEdges_of_val he
  · rcases (CoverageC6.coverage_c6.2.2 f).2 with h | h
    all_goals obtain ⟨c, hR, hS⟩ := h
    · refine familyFinishingCertificate_of_tests (4,6) 2 6 c
        [2,3,4] [2,3,4,5,6] [] [5,6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC6.finish_c6.1.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
    · refine familyFinishingCertificate_of_tests (5,6) 5 6 c
        [2,3,4,5] [2,3,4,6] [5] [6] hR hS
        (by decide) (by decide) (by decide) ?_
      have he := FinishC6.finish_c6.2.2.2.2.2
      first | exact he | exact familyFinishingEdges_of_val he
private def familyTouch (G : Graph) (W Z : Finset (Fin G.n)) : Prop :=
  ∃ x ∈ W, ∃ y ∈ Z, G.graph.Adj x y

private theorem familyTouch_symm {G : Graph} {W Z : Finset (Fin G.n)}
    (h : familyTouch G W Z) : familyTouch G Z W := by
  obtain ⟨x, hx, y, hy, hxy⟩ := h
  exact ⟨y, hy, x, hx, hxy.symm⟩

private theorem familyMinor_of_finishingCertificates
    (G : Graph) (A B H L : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n))
    (E : List (Fin 7 × Fin 7)) (D : Finset (Fin 7)) (Q : List (Fin 7 × Fin 7))
    (ht : Function.Injective t) (hAB : Disjoint A B)
    (htAB : ∀ i, t i ∉ A ∧ t i ∉ B)
    (hE : ∀ i j, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j))
    (hcert : ∀ f, familyFinishingCertificate E D Q f)
    (hHB : H ⊆ B) (hLB : L ⊆ B) (hHL : Disjoint H L)
    (hconn : ∀ W ∈ [H,L], ∀ x ∈ W, ∀ y ∈ W,
      Within G.graph (fun z => z ∈ W) x y)
    (hTouch : familyTouch G H L)
    (hM : ∀ i, t i ∈ M i ∧ M i ⊆ insert (t i) B ∧
      Disjoint (M i) H ∧ Disjoint (M i) L ∧
      ∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z => z ∈ M i) x y)
    (hMd : ∀ i j, i ≠ j → Disjoint (M i) (M j))
    (hBoth : ∀ i ∈ D, familyTouch G H (M i) ∧ familyTouch G L (M i))
    (hEither : ∀ i ∉ D, familyTouch G H (M i) ∨ familyTouch G L (M i))
    (hComplete : ∀ q ∈ Q, ∃ X : Fin 7 → Finset (Fin G.n),
      (∀ i, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧
      (∀ i j, i ≠ j → i ∉ ({q.1,q.2} : Finset (Fin 7)) →
        j ∉ ({q.1,q.2} : Finset (Fin 7)) → familyTouch G (X i) (X j))) :
    C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  classical
  let f : Fin 7 → Bool := fun i => if familyTouch G H (M i) then true else false
  have hfH (i : Fin 7) (hi : f i = true) : familyTouch G H (M i) := by
    by_contra hn
    simp [f, hn] at hi
  have hfL (i : Fin 7) (hi : f i = false) : familyTouch G L (M i) := by
    have hn : ¬ familyTouch G H (M i) := by
      intro hh
      simp [f, hh] at hi
    by_cases hd : i ∈ D
    · exact (hBoth i hd).2
    · exact (hEither i hd).resolve_left hn
  obtain ⟨q, hq, u, v, c, U, V, hu, hv, huv, hU, hV, hedge⟩ := hcert f
  obtain ⟨X, hX, hXd, hXc, hXt⟩ := hComplete q hq
  let s : Finset (Fin 7) := {q.1,q.2}
  have finish (K J : Finset (Fin G.n)) (hKB : K ⊆ B) (hJB : J ⊆ B)
      (hKJ : Disjoint K J) (hMdis : ∀ i, Disjoint (M i) K ∧ Disjoint (M i) J)
      (hKJconn : ∀ W ∈ [K,J], ∀ x ∈ W, ∀ y ∈ W,
        Within G.graph (fun z => z ∈ W) x y)
      (hKJtouch : familyTouch G K J)
      (hKU : ∀ i ∈ U, familyTouch G K (M i))
      (hJV : ∀ i ∈ V, familyTouch G J (M i)) :
      C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    let R : Fin 7 → Fin 7 → Prop := fun i j =>
      i = u ∧ familyTouch G K (M j) ∨ j = u ∧ familyTouch G K (M i) ∨
      i = v ∧ familyTouch G J (M j) ∨ j = v ∧ familyTouch G J (M i) ∨
      i = u ∧ j = v ∨ i = v ∧ j = u
    have hordered (i j : Fin 7) (hij : i < j) (hs : i ∈ s ∨ j ∈ s)
        (hn : ¬ G.graph.Adj (t i) (t j)) : R i j := by
      have hhit : ¬ (i ≠ q.1 ∧ i ≠ q.2 ∧ j ≠ q.1 ∧ j ≠ q.2) := by
        rintro ⟨hi₁, hi₂, hj₁, hj₂⟩
        rcases hs with hi | hj
        · simpa [s, hi₁, hi₂] using hi
        · simpa [s, hj₁, hj₂] using hj
      have he := hedge (i,j) ((hE i j).2 ⟨hij, hn⟩) hhit
      dsimp only at he
      simp only [List.mem_singleton] at he
      dsimp only [R]
      rcases he with (⟨hi, hj⟩ | ⟨hj, hi⟩) | (⟨hi, hj⟩ | ⟨hj, hi⟩) | he | he
      · exact .inl ⟨hi, hKU j hj⟩
      · exact .inr (.inl ⟨hj, hKU i hi⟩)
      · exact .inr (.inr (.inl ⟨hi, hJV j hj⟩))
      · exact .inr (.inr (.inr (.inl ⟨hj, hJV i hi⟩)))
      · exact .inr (.inr (.inr (.inr (.inl he))))
      · exact .inr (.inr (.inr (.inr (.inr ⟨he.2, he.1⟩))))
    have hrev (i j : Fin 7) (hr : R j i) : R i j := by
      dsimp only [R] at hr ⊢
      rcases hr with hr | hr | hr | hr | hr | hr
      · exact .inr (.inl hr)
      · exact .inl hr
      · exact .inr (.inr (.inr (.inl hr)))
      · exact .inr (.inr (.inl hr))
      · exact .inr (.inr (.inr (.inr (.inr ⟨hr.2, hr.1⟩))))
      · exact .inr (.inr (.inr (.inr (.inl ⟨hr.2, hr.1⟩))))
    refine TransportedFinishWithIndependentAbsorptionLabels.transported_finish_with_independent_absorption_labels
      G A B K J t s u v X M ht hAB htAB huv
      (fun i => ⟨(hX i).1, (hX i).2, (hM i).1, (hM i).2.1⟩)
      (fun i j hij => ⟨hXd i j hij, hMd i j hij⟩)
      (fun i => ⟨hXc i, (hM i).2.2.2.2⟩)
      hKB hJB hKJ hMdis hKJconn
      (familyTouch_symm (hKU u hu)) (familyTouch_symm (hJV v hv)) hKJtouch
      (fun i j hij hi hj _ => hXt i j hij hi hj) ?_
    intro i j hij hs hn
    change R i j
    rcases lt_or_gt_of_ne hij with hlt | hlt
    · exact hordered i j hlt hs hn
    · exact hrev i j (hordered j i hlt (hs.elim Or.inr Or.inl) (fun h => hn h.symm))
  cases c with
  | false =>
    refine finish L H hLB hHB hHL.symm
      (fun i => ⟨(hM i).2.2.2.1, (hM i).2.2.1⟩)
      ?_ (familyTouch_symm hTouch) ?_ ?_
    · intro W hW
      apply hconn W
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hW ⊢
      exact hW.elim Or.inr Or.inl
    · intro i hi
      exact (hU i hi).elim (fun hd => (hBoth i hd).2) (hfL i)
    · intro i hi
      rcases hV i hi with hd | hn
      · exact (hBoth i hd).1
      · apply hfH i
        cases hfi : f i with
        | false => exact (hn hfi).elim
        | true => rfl
  | true =>
    refine finish H L hHB hLB hHL (fun i => ⟨(hM i).2.2.1, (hM i).2.2.2.1⟩)
      hconn hTouch ?_ ?_
    · intro i hi
      exact (hU i hi).elim (fun hd => (hBoth i hd).1) (hfH i)
    · intro i hi
      rcases hV i hi with hd | hn
      · exact (hBoth i hd).2
      · apply hfL i
        cases hfi : f i with
        | false => rfl
        | true => exact (hn hfi).elim
private theorem familyCompletionBags
    (G : Graph) (A : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (S : Finset (Fin 7)) (N : C21.Model (⊤ : SimpleGraph (↥S)) G.graph)
    (ht : Function.Injective t) (htA : ∀ i, t i ∉ A)
    (hroot : ∀ i : ↥S, N.bag i (t i.val))
    (hsupp : ∀ (i : ↥S) (x : Fin G.n), N.bag i x → x ∈ insert (t i.val) A) :
    ∃ X : Fin 7 → Finset (Fin G.n),
      (∀ i, t i ∈ X i ∧ X i ⊆ insert (t i) A) ∧
      (∀ i j, i ≠ j → Disjoint (X i) (X j)) ∧
      (∀ i, ∀ x ∈ X i, ∀ y ∈ X i, Within G.graph (fun z => z ∈ X i) x y) ∧
      (∀ i j, i ≠ j → i ∈ S → j ∈ S → familyTouch G (X i) (X j)) := by
  classical
  have hdis (i j : ↥S) (hij : i ≠ j) (x : Fin G.n)
      (hx : N.bag i x) (hy : N.bag j x) : False := by
    first
    | cases N
      solve_by_elim
    | apply hij
      cases N
      solve_by_elim
    | have hd : Disjoint ({z | N.bag i z} : Set (Fin G.n)) {z | N.bag j z} := by
        cases N
        first | solve_by_elim | exact?
      exact Set.disjoint_left.mp hd hx hy
    | cases N
      first | exact? | aesop
  have hwithin (i : ↥S) (x y : Fin G.n) (hx : N.bag i x) (hy : N.bag i y) :
      Within G.graph (N.bag i) x y := by
    cases N
    first | solve_by_elim | exact? | aesop
  have htouch (i j : ↥S) (hij : i ≠ j) :
      ∃ x, N.bag i x ∧ ∃ y, N.bag j y ∧ G.graph.Adj x y := by
    have ha : (⊤ : SimpleGraph (↥S)).Adj i j := by simpa using hij
    first
    | cases N
      solve_by_elim
    | have he : ∃ x y, N.bag i x ∧ N.bag j y ∧ G.graph.Adj x y := by
        cases N
        first | solve_by_elim | exact?
      obtain ⟨x, y, hx, hy, hxy⟩ := he
      exact ⟨x, hx, y, hy, hxy⟩
    | cases N
      first | exact? | aesop
  let X (i : Fin 7) : Finset (Fin G.n) :=
    if hi : i ∈ S then Finset.univ.filter (N.bag ⟨i, hi⟩) else {t i}
  have hin {i : Fin 7} (hi : i ∈ S) {x : Fin G.n} :
      x ∈ X i ↔ N.bag ⟨i, hi⟩ x := by simp [X, hi]
  have hout {i : Fin 7} (hi : i ∉ S) {x : Fin G.n} :
      x ∈ X i ↔ x = t i := by simp [X, hi]
  have hX (i : Fin 7) : t i ∈ X i ∧ X i ⊆ insert (t i) A := by
    by_cases hi : i ∈ S
    · exact ⟨(hin hi).2 (hroot ⟨i, hi⟩), fun x hx => hsupp ⟨i, hi⟩ x ((hin hi).1 hx)⟩
    · refine ⟨(hout hi).2 rfl, ?_⟩
      intro x hx
      rw [(hout hi).1 hx]
      exact Finset.mem_insert_self _ _
  have hlabel (i j : Fin 7) (hx : t j ∈ X i) : i = j := by
    rcases Finset.mem_insert.mp ((hX i).2 hx) with he | ha
    · exact (ht he).symm
    · exact (htA j ha).elim
  refine ⟨X, hX, ?_, ?_, ?_⟩
  · intro i j hij
    refine Finset.disjoint_left.mpr ?_
    intro x hx hy
    by_cases hi : i ∈ S
    · by_cases hj : j ∈ S
      · exact hdis ⟨i, hi⟩ ⟨j, hj⟩ (fun he => hij (congrArg Subtype.val he))
          x ((hin hi).1 hx) ((hin hj).1 hy)
      · rw [(hout hj).1 hy] at hx
        exact hij (hlabel i j hx)
    · rw [(hout hi).1 hx] at hy
      exact hij (hlabel j i hy).symm
  · intro i x hx y hy
    by_cases hi : i ∈ S
    · exact (hwithin ⟨i, hi⟩ x y ((hin hi).1 hx) ((hin hi).1 hy)).mono
        (fun _ hz => (hin hi).2 hz)
    · rw [(hout hi).1 hx, (hout hi).1 hy]
      exact Within.refl ((hout hi).2 rfl)
  · intro i j hij hi hj
    obtain ⟨x, hx, y, hy, hxy⟩ :=
      htouch ⟨i, hi⟩ ⟨j, hj⟩ (fun he => hij (congrArg Subtype.val he))
    exact ⟨x, (hin hi).2 hx, y, (hin hj).2 hy, hxy⟩

theorem family_one_minor_from_transported_finishing_models : ∀ (G : Graph) (A B T H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (M : Fin 7 → Finset (Fin G.n)) (E : List (Fin 7 × Fin 7)) (D : Finset (Fin 7)) (Q : List (Fin 7 × Fin 7)), Disjoint A B → Disjoint A T → Disjoint B T → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (E,D,Q) ∈ ([([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],{1,2,4},[(2,6),(3,6),(1,3),(1,2)]), ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],{0,4,5},[(0,2),(1,3),(1,4),(0,4)]), ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],{2,3,6},[(2,6)]), ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],{1,3,5},[(1,4),(1,3)]), ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)],{2,3,4},[(4,6),(5,6)])] : List (List (Fin 7 × Fin 7) × Finset (Fin 7) × List (Fin 7 × Fin 7))) → H ⊆ B → L ⊆ B → Disjoint H L → (∀ U ∈ ([H,L] : List (Finset (Fin G.n))), ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z : Fin G.n => z ∈ U) x y) → (∃ h ∈ H, ∃ l ∈ L, G.graph.Adj h l) → (∀ i : Fin 7, t i ∈ M i ∧ M i ⊆ insert (t i) B ∧ Disjoint (M i) H ∧ Disjoint (M i) L ∧ (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z : Fin G.n => z ∈ M i) x y)) → (∀ i j : Fin 7, i ≠ j → Disjoint (M i) (M j)) → let sees := fun (U : Finset (Fin G.n)) (i : Fin 7) => ∃ u ∈ U, ∃ v ∈ M i, G.graph.Adj u v; (∀ i ∈ D, sees H i ∧ sees L i) → (∀ i ∉ D, sees H i ∨ sees L i) → (∀ q ∈ Q, let S := (univ : Finset (Fin 7)) \ {q.1,q.2}; ∃ N : C21.Model (⊤ : SimpleGraph (↥S)) G.graph, (∀ i : ↥S, N.bag i (t i.val)) ∧ (∀ (i : ↥S) (x : Fin G.n), N.bag i x → x ∈ insert (t i.val) A)) → C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
  intro G A B T H L t M E D Q hAB hAT hBT ht hT hE hrow hHB hLB hHL hconn hTouch hM hMd
  dsimp only
  intro hBoth hEither hN
  have htAB (i : Fin 7) : t i ∉ A ∧ t i ∉ B := by
    have hi : t i ∈ T := (hT (t i)).2 ⟨i, rfl⟩
    exact ⟨fun ha => Finset.disjoint_left.mp hAT ha hi,
      fun hb => Finset.disjoint_left.mp hBT hb hi⟩
  refine familyMinor_of_finishingCertificates G A B H L t M E D Q ht hAB htAB hE
    (fun f => familyFinishingCertificate_of_row E D Q f hrow)
    hHB hLB hHL hconn hTouch hM hMd hBoth hEither ?_
  intro q hq
  let S := (univ : Finset (Fin 7)) \ {q.1,q.2}
  obtain ⟨N, hroot, hsupp⟩ := hN q hq
  obtain ⟨X, hX, hd, hc, he⟩ :=
    familyCompletionBags G A t S N ht (fun i => (htAB i).1) hroot hsupp
  refine ⟨X, hX, hd, hc, ?_⟩
  intro i j hij hi hj
  exact he i j hij (by simpa [S] using hi) (by simpa [S] using hj)

end PaperFour.FamilyOneMinorFromTransportedFinishingModels

#print axioms PaperFour.FamilyOneMinorFromTransportedFinishingModels.family_one_minor_from_transported_finishing_models
