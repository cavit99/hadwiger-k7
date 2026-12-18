import PaperFour.CompletionForcingTestThroughTransportedTwoSets
import PaperFour.ForceC1
import PaperFour.ForceC2
import PaperFour.ForceC3
import PaperFour.ForceC4
import PaperFour.ForceC6
import PaperFour.CoverageC1
import PaperFour.CoverageC2
import PaperFour.CoverageC3
import PaperFour.CoverageC4
import PaperFour.CoverageC6

namespace PaperFour.FamilyOneForcedRowsFromTransportedTwoSets
open C21 C21.Graph Finset
open scoped Classical
private def rowApart (e p : Fin 7 × Fin 7) : Prop :=
  e.1 ≠ p.1 ∧ e.1 ≠ p.2 ∧ e.2 ≠ p.1 ∧ e.2 ≠ p.2

private def rowBlocked (w : Fin 7) (S : Finset (Fin 7)) (e : Fin 7 × Fin 7) : Prop :=
  (e.1 = w ∧ e.2 ∈ S) ∨ (e.2 = w ∧ e.1 ∈ S)

private theorem rowApart_of_nodup {e p : Fin 7 × Fin 7}
    (h : [p.1, p.2, e.1, e.2].Nodup) : rowApart e p := by
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false,
    not_or, List.nodup_nil, and_true] at h
  have hc : p.1 ≠ e.1 ∧ p.2 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.2 := by
    tauto
  exact ⟨Ne.symm hc.1, Ne.symm hc.2.1, Ne.symm hc.2.2.1, Ne.symm hc.2.2.2⟩

private theorem force_row_from_certificate
    (G : Graph) (A B T H L : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (M : Fin 7 → Finset (Fin G.n)) (E : List (Fin 7 × Fin 7))
    (q : Fin 7 × Fin 7) (w : Fin 7) (D J : Finset (Fin 7))
    (hcrit : SevenColour.CriticalAt 6 G)
    (hB : Disjoint B (A ∪ T))
    (ht : Function.Injective t)
    (hT : ∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (hInd : ∀ I : Finset (Fin G.n), I ⊆ T →
      G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j))
    (hq : q ∈ E) (hq₁w : q.1 ≠ w) (hq₂w : q.2 ≠ w)
    (hM : ∀ i : Fin 7, t i ∈ M i ∧ M i ⊆ insert (t i) B ∧
      Disjoint (M i) H ∧ Disjoint (M i) L ∧
      (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z => z ∈ M i) x y))
    (hMdisj : ∀ i j : Fin 7, i ≠ j → Disjoint (M i) (M j))
    (hHB : H ⊆ B) (hLB : L ⊆ B) (hHL : Disjoint H L)
    (hconn : ∀ U ∈ ([H, L] : List (Finset (Fin G.n))), ∀ x ∈ U, ∀ y ∈ U,
      Within G.graph (fun z => z ∈ U) x y)
    (hcert : ∀ e ∈ E, rowApart e q ∧ ¬ rowBlocked w (D ∪ J) e →
      (∃ p ∈ E, rowApart p q ∧ rowApart p e) ∧
      ∀ p ∈ E, rowApart p q ∧ ¬ rowBlocked w (D ∪ J) p → ¬ rowApart p e) :
    let sees := fun (U : Finset (Fin G.n)) (i : Fin 7) =>
      ∃ u ∈ U, ∃ v ∈ M i, G.graph.Adj u v
    let owns := fun (m : Finset (Fin 7 × Fin 7)) =>
      ∃ f : Fin G.n → Fin 6,
        (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
        (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i, j) ∈ m))
    sees H q.1 → sees H q.2 → sees L w → (∀ i ∈ D ∪ J, sees L i) →
    (∀ r ∈ E, ∀ e ∈ E, ∀ p ∈ E, [r.1, r.2, e.1, e.2, p.1, p.2].Nodup →
      ¬ owns {r, e}) →
    owns {q} := by
  dsimp only
  intro hHa hHb hLw hLtouch hforbid
  have hne (e : Fin 7 × Fin 7) (he : e ∈ E) : e.1 ≠ e.2 :=
    ne_of_lt ((hE e.1 e.2).mp he).1
  have hqw : [q.1, q.2, w].Nodup := by
    simp [List.nodup_cons, hne q hq, hq₁w, hq₂w]
  refine
    PaperFour.CompletionForcingTestThroughTransportedTwoSets.completion_forcing_test_through_transported_two_sets
      G A B T H L t M E q w D J hcrit hB ht hT hInd hE hq hqw
      hM hMdisj hHB hLB hHL hconn hHa hHb hLw hLtouch ?_ ?_ (hforbid q hq)
  · intro e he
    obtain ⟨heE, heN, heW⟩ := he
    have heq := rowApart_of_nodup (e := e) (p := q) heN
    obtain ⟨p, hpE, hpq, hpe⟩ := (hcert e heE ⟨heq, heW⟩).1
    obtain ⟨he₁q₁, he₁q₂, he₂q₁, he₂q₂⟩ := heq
    obtain ⟨hp₁q₁, hp₁q₂, hp₂q₁, hp₂q₂⟩ := hpq
    obtain ⟨hp₁e₁, hp₁e₂, hp₂e₁, hp₂e₂⟩ := hpe
    refine ⟨p, hpE, ?_⟩
    simp [List.nodup_cons, hne q hq, hne e heE, hne p hpE,
      Ne.symm he₁q₁, Ne.symm he₁q₂, Ne.symm he₂q₁, Ne.symm he₂q₂,
      Ne.symm hp₁q₁, Ne.symm hp₁q₂, Ne.symm hp₂q₁, Ne.symm hp₂q₂,
      Ne.symm hp₁e₁, Ne.symm hp₁e₂, Ne.symm hp₂e₁, Ne.symm hp₂e₂]
  · intro e p he hp hep
    obtain ⟨heE, heN, heW⟩ := he
    obtain ⟨hpE, hpN, hpW⟩ := hp
    have heq := rowApart_of_nodup (e := e) (p := q) heN
    have hpq := rowApart_of_nodup (e := p) (p := q) hpN
    exact (hcert e heE ⟨heq, heW⟩).2 p hpE ⟨hpq, hpW⟩
      (rowApart_of_nodup (e := p) (p := e) hep)
private def rowSees (G : Graph) (M : Fin 7 → Finset (Fin G.n))
    (U : Finset (Fin G.n)) (i : Fin 7) : Prop :=
  ∃ u ∈ U, ∃ v ∈ M i, G.graph.Adj u v

private def rowOwns (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (m : Finset (Fin 7 × Fin 7)) : Prop :=
  ∃ f : Fin G.n → Fin 6,
    (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
    ∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i, j) ∈ m)

private def rowTransport (G : Graph) (B : Finset (Fin G.n))
    (t : Fin 7 → Fin G.n) (D : Finset (Fin 7)) : Prop :=
  ∃ (M : Fin 7 → Finset (Fin G.n)) (H L : Finset (Fin G.n)),
    H ⊆ B ∧ L ⊆ B ∧ Disjoint H L ∧
    (∀ U ∈ ([H, L] : List (Finset (Fin G.n))), ∀ x ∈ U, ∀ y ∈ U,
      Within G.graph (fun z => z ∈ U) x y) ∧
    (∀ i : Fin 7, t i ∈ M i ∧ M i ⊆ insert (t i) B ∧
      Disjoint (M i) H ∧ Disjoint (M i) L ∧
      (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z => z ∈ M i) x y)) ∧
    (∀ i j : Fin 7, i ≠ j → Disjoint (M i) (M j)) ∧
    (∀ i ∈ D, rowSees G M H i ∧ rowSees G M L i) ∧
    (∀ i ∉ D, rowSees G M H i ∨ rowSees G M L i)

private def rowCertificate (E : List (Fin 7 × Fin 7)) (q : Fin 7 × Fin 7)
    (w : Fin 7) (S : Finset (Fin 7)) : Prop :=
  ∀ e ∈ E, rowApart e q ∧ ¬ rowBlocked w S e →
    (∃ p ∈ E, rowApart p q ∧ rowApart p e) ∧
    ∀ p ∈ E, rowApart p q ∧ ¬ rowBlocked w S p → ¬ rowApart p e

private def rowChoice (E : List (Fin 7 × Fin 7)) (D : Finset (Fin 7))
    (a : Fin 7) (f : Fin 7 → Bool) : Prop :=
  ∃ q ∈ E, ∃ (w : Fin 7) (X Y : Finset (Fin 7)) (c : Bool),
    a ∈ ({q.1, q.2} : Finset (Fin 7)) ∧ q.1 ≠ w ∧ q.2 ≠ w ∧
    q.1 ∈ D ∪ X ∧ q.2 ∈ D ∪ X ∧ w ∈ D ∪ Y ∧
    (∀ i ∈ X, f i = c) ∧ (∀ i ∈ Y, f i ≠ c) ∧
    rowCertificate E q w (D ∪ Y)

private theorem rowBool_other {b c : Bool} (h : b ≠ c) : b = !c := by
  cases b <;> cases c <;> simp_all

private theorem force_row_from_coverage
    (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (E : List (Fin 7 × Fin 7)) (D : Finset (Fin 7)) (a : Fin 7)
    (hcrit : SevenColour.CriticalAt 6 G)
    (hB : Disjoint B (A ∪ T))
    (ht : Function.Injective t)
    (hT : ∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (hInd : ∀ I : Finset (Fin G.n), I ⊆ T →
      G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j))
    (hforbid : ∀ r ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [r.1, r.2, e.1, e.2, p.1, p.2].Nodup → ¬ rowOwns G A T t {r, e})
    (htransport : rowTransport G B t D)
    (hcoverage : ∀ f : Fin 7 → Bool, rowChoice E D a f) :
    ∃ q ∈ E, a ∈ ({q.1, q.2} : Finset (Fin 7)) ∧ rowOwns G A T t {q} := by
  classical
  obtain ⟨M, H, L, hHB, hLB, hHL, hconn, hM, hMdisj, hboth, hone⟩ := htransport
  let f : Fin 7 → Bool := fun i => if rowSees G M H i then true else false
  have htrue (i : Fin 7) (hi : f i = true) : rowSees G M H i := by
    by_contra hn
    simp [f, hn] at hi
  have hfalse (i : Fin 7) (hi : f i = false) : rowSees G M L i := by
    by_cases hd : i ∈ D
    · exact (hboth i hd).2
    · rcases hone i hd with hh | hl
      · simp [f, hh] at hi
      · exact hl
  have hcover {U : Finset (Fin G.n)} {S : Finset (Fin 7)}
      (hD : ∀ i ∈ D, rowSees G M U i) (hS : ∀ i ∈ S, rowSees G M U i) :
      ∀ i ∈ D ∪ S, rowSees G M U i := by
    intro i hi
    rcases Finset.mem_union.mp hi with hd | hs
    · exact hD i hd
    · exact hS i hs
  obtain ⟨q, hq, w, X, Y, c, ha, hq₁w, hq₂w, hq₁, hq₂, hw, hX, hY, hcert⟩ :=
    hcoverage f
  refine ⟨q, hq, ha, ?_⟩
  cases c with
  | false =>
    have hLX : ∀ i ∈ D ∪ X, rowSees G M L i :=
      hcover (fun i hi => (hboth i hi).2) (fun i hi => hfalse i (hX i hi))
    have hHY : ∀ i ∈ D ∪ Y, rowSees G M H i :=
      hcover (fun i hi => (hboth i hi).1)
        (fun i hi => htrue i (rowBool_other (hY i hi)))
    have hconn' : ∀ U ∈ ([L, H] : List (Finset (Fin G.n))), ∀ x ∈ U, ∀ y ∈ U,
        Within G.graph (fun z => z ∈ U) x y := by
      intro U hU
      apply hconn U
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hU ⊢
      exact hU.elim Or.inr Or.inl
    exact force_row_from_certificate G A B T L H t M E q w D Y hcrit hB ht hT hInd hE
      hq hq₁w hq₂w
      (fun i => ⟨(hM i).1, (hM i).2.1, (hM i).2.2.2.1,
        (hM i).2.2.1, (hM i).2.2.2.2⟩)
      hMdisj hLB hHB hHL.symm hconn' hcert
      (hLX q.1 hq₁) (hLX q.2 hq₂) (hHY w hw) hHY hforbid
  | true =>
    have hHX : ∀ i ∈ D ∪ X, rowSees G M H i :=
      hcover (fun i hi => (hboth i hi).1) (fun i hi => htrue i (hX i hi))
    have hLY : ∀ i ∈ D ∪ Y, rowSees G M L i :=
      hcover (fun i hi => (hboth i hi).2)
        (fun i hi => hfalse i (rowBool_other (hY i hi)))
    exact force_row_from_certificate G A B T H L t M E q w D Y hcrit hB ht hT hInd hE
      hq hq₁w hq₂w hM hMdisj hHB hLB hHL hconn hcert
      (hHX q.1 hq₁) (hHX q.2 hq₂) (hLY w hw) hLY hforbid
private def rowMap (s : Equiv.Perm (Fin 7)) (e : Fin 7 × Fin 7) : Fin 7 × Fin 7 :=
  if s e.1 < s e.2 then (s e.1, s e.2) else (s e.2, s e.1)

private theorem rowMap_inj_ordered (s : Equiv.Perm (Fin 7))
    {e p : Fin 7 × Fin 7} (he : e.1 < e.2) (hp : p.1 < p.2)
    (h : rowMap s e = rowMap s p) : e = p := by
  unfold rowMap at h
  split_ifs at h <;> simp only [Prod.mk.injEq, s.injective.eq_iff] at h
  all_goals
    obtain ⟨h₁, h₂⟩ := h
    first
    | exact Prod.ext h₁ h₂
    | exact Prod.ext h₂ h₁
    | exfalso; omega

private theorem rowMap_endpoint (s : Equiv.Perm (Fin 7))
    {a : Fin 7} {e : Fin 7 × Fin 7} (ha : a ∈ ({e.1, e.2} : Finset (Fin 7))) :
    s a ∈ ({(rowMap s e).1, (rowMap s e).2} : Finset (Fin 7)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha
  unfold rowMap
  split_ifs <;> rcases ha with ha | ha <;> simp [ha]

private theorem rowMap_nodup (s : Equiv.Perm (Fin 7)) {r e p : Fin 7 × Fin 7}
    (h : [r.1, r.2, e.1, e.2, p.1, p.2].Nodup) :
    [(rowMap s r).1, (rowMap s r).2, (rowMap s e).1, (rowMap s e).2,
      (rowMap s p).1, (rowMap s p).2].Nodup := by
  unfold rowMap
  split_ifs <;>
    (simp only [Prod.fst, Prod.snd, List.nodup_cons, List.mem_cons, List.not_mem_nil,
      or_false, not_or, List.nodup_nil, and_true, s.injective.eq_iff, eq_comm] at h ⊢
     tauto)

private theorem rowOwns_relabel
    (G : Graph) (A T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (s : Equiv.Perm (Fin 7)) (m : Finset (Fin 7 × Fin 7))
    (hm : ∀ e ∈ m, e.1 < e.2)
    (h : rowOwns G A T (t ∘ s) m) :
    rowOwns G A T t (m.image (rowMap s)) := by
  obtain ⟨f, hf, hcolour⟩ := h
  have hrel (x y : Fin 7) (hxy : x < y) :
      f (t (s x)) = f (t (s y)) ↔ rowMap s (x, y) ∈ m.image (rowMap s) := by
    refine (hcolour x y hxy).trans ⟨?_, ?_⟩
    · intro hmem
      exact Finset.mem_image.mpr ⟨(x, y), hmem, rfl⟩
    · intro hmem
      obtain ⟨e, he, heq⟩ := Finset.mem_image.mp hmem
      have h : e = (x, y) := rowMap_inj_ordered s (hm e he) hxy heq
      simpa only [h] using he
  refine ⟨f, hf, ?_⟩
  intro i j hij
  let x := s.symm i
  let y := s.symm j
  have hx : s x = i := s.apply_symm_apply i
  have hy : s y = j := s.apply_symm_apply j
  have hne : x ≠ y := by
    intro hxy
    exact (ne_of_lt hij) (hx.symm.trans ((congrArg s hxy).trans hy))
  rcases lt_or_gt_of_ne hne with hxy | hyx
  · simpa [rowMap, hx, hy, hij] using hrel x y hxy
  · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
    have hrev : f (t j) = f (t i) ↔ (i, j) ∈ m.image (rowMap s) := by
      simpa [rowMap, hx, hy, hji] using hrel y x hyx
    exact ⟨fun he => hrev.mp he.symm, fun he => (hrev.mpr he).symm⟩

private theorem rowTransport_relabel
    (G : Graph) (B : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (s : Equiv.Perm (Fin 7)) (D D' : Finset (Fin 7))
    (hD : ∀ i, i ∈ D ↔ s i ∈ D')
    (h : rowTransport G B t D') :
    rowTransport G B (t ∘ s) D := by
  obtain ⟨M, H, L, hHB, hLB, hHL, hconn, hM, hMdisj, hboth, hone⟩ := h
  refine ⟨M ∘ s, H, L, hHB, hLB, hHL, hconn, fun i => hM (s i), ?_, ?_, ?_⟩
  · intro i j hij
    exact hMdisj (s i) (s j) (fun he => hij (s.injective he))
  · intro i hi
    exact hboth (s i) ((hD i).mp hi)
  · intro i hi
    exact hone (s i) (fun he => hi ((hD i).mpr he))
private theorem force_row_from_relabelled_coverage
    (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n)
    (E : List (Fin 7 × Fin 7)) (D D' : Finset (Fin 7)) (a : Fin 7)
    (s : Equiv.Perm (Fin 7))
    (hcrit : SevenColour.CriticalAt 6 G)
    (hB : Disjoint B (A ∪ T))
    (ht : Function.Injective t)
    (hT : ∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x)
    (hInd : ∀ I : Finset (Fin G.n), I ⊆ T →
      G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2)
    (hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j))
    (hforbid : ∀ r ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [r.1, r.2, e.1, e.2, p.1, p.2].Nodup → ¬ rowOwns G A T t {r, e})
    (hs : ∀ i j : Fin 7, i < j → ((i, j) ∈ E ↔ rowMap s (i, j) ∈ E))
    (hD : ∀ i, i ∈ D ↔ s i ∈ D')
    (htransport : rowTransport G B t D')
    (hcoverage : ∀ f : Fin 7 → Bool, rowChoice E D a f) :
    ∃ q ∈ E, s a ∈ ({q.1, q.2} : Finset (Fin 7)) ∧ rowOwns G A T t {q} := by
  have hord (e : Fin 7 × Fin 7) (he : e ∈ E) : e.1 < e.2 :=
    ((hE e.1 e.2).mp he).1
  have hmap (e : Fin 7 × Fin 7) (he : e ∈ E) : rowMap s e ∈ E :=
    (hs e.1 e.2 (hord e he)).mp he
  have hT' (x : Fin G.n) : x ∈ T ↔ ∃ i : Fin 7, (t ∘ s) i = x := by
    constructor
    · intro hx
      obtain ⟨i, hi⟩ := (hT x).mp hx
      exact ⟨s.symm i, by simpa only [Function.comp_apply, s.apply_symm_apply] using hi⟩
    · rintro ⟨i, hi⟩
      exact (hT x).mpr ⟨s i, hi⟩
  have hE' (i j : Fin 7) :
      (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj ((t ∘ s) i) ((t ∘ s) j) := by
    by_cases hij : i < j
    · rw [hs i j hij]
      by_cases h : s i < s j
      · simpa [rowMap, h, hij, Function.comp_apply] using hE (s i) (s j)
      · have hji : s j < s i :=
          lt_of_le_of_ne (le_of_not_gt h) (fun he => ne_of_lt hij (s.injective he.symm))
        have hrev : rowMap s (i, j) = (s j, s i) := by simp [rowMap, h]
        rw [hrev, hE (s j) (s i)]
        exact ⟨fun he => ⟨hij, fun ha => he.2 ha.symm⟩,
          fun he => ⟨hji, fun ha => he.2 ha.symm⟩⟩
    · have hn : (i, j) ∉ E := fun he => hij (hord (i, j) he)
      simp [hn, hij]
  have hforbid' : ∀ r ∈ E, ∀ e ∈ E, ∀ p ∈ E,
      [r.1, r.2, e.1, e.2, p.1, p.2].Nodup → ¬ rowOwns G A T (t ∘ s) {r, e} := by
    intro r hr e he p hp hn hown
    have hm : ∀ u ∈ ({r, e} : Finset (Fin 7 × Fin 7)), u.1 < u.2 := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_singleton] at hu
      rcases hu with hur | hue
      · simpa only [hur] using hord r hr
      · simpa only [hue] using hord e he
    have hown' := rowOwns_relabel G A T t s {r, e} hm hown
    apply hforbid (rowMap s r) (hmap r hr) (rowMap s e) (hmap e he)
      (rowMap s p) (hmap p hp) (rowMap_nodup s (r := r) (e := e) (p := p) hn)
    simpa only [Finset.image_insert, Finset.image_singleton] using hown'
  obtain ⟨q, hq, ha, hown⟩ :=
    force_row_from_coverage G A B T (t ∘ s) E D a hcrit hB
      (ht.comp s.injective) hT' hInd hE' hforbid'
      (rowTransport_relabel G B t s D D' hD htransport) hcoverage
  refine ⟨rowMap s q, hmap q hq, rowMap_endpoint s (e := q) ha, ?_⟩
  have hm : ∀ e ∈ ({q} : Finset (Fin 7 × Fin 7)), e.1 < e.2 := by
    intro e he
    have heq : e = q := Finset.mem_singleton.mp he
    simpa only [heq] using hord q hq
  simpa only [Finset.image_singleton] using rowOwns_relabel G A T t s {q} hm hown

private theorem row_complement_of_pairs
    (D : Finset (Fin 7)) (hD : D.card = 3) (e p : Fin 7 × Fin 7)
    (he : e.1 ≠ e.2) (hp : p.1 ≠ p.2) (hpe : rowApart p e)
    (he₁ : e.1 ∉ D) (he₂ : e.2 ∉ D) (hp₁ : p.1 ∉ D) (hp₂ : p.2 ∉ D) :
    [e.1, e.2, p.1, p.2].Nodup ∧
      ({e.1, e.2, p.1, p.2} : Finset (Fin 7)) = univ \ D := by
  obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := hpe
  have he₁p₁ := Ne.symm h₁₁
  have he₂p₁ := Ne.symm h₁₂
  have he₁p₂ := Ne.symm h₂₁
  have he₂p₂ := Ne.symm h₂₂
  constructor
  · simp [List.nodup_cons, he, hp, he₁p₁, he₂p₁, he₁p₂, he₂p₂]
  · have hcard : ({e.1, e.2, p.1, p.2} : Finset (Fin 7)).card = 4 := by
      have h₁ : e.1 ∉ ({e.2, p.1, p.2} : Finset (Fin 7)) := by
        simp [he, he₁p₁, he₁p₂]
      have h₂ : e.2 ∉ ({p.1, p.2} : Finset (Fin 7)) := by simp [he₂p₁, he₂p₂]
      have h₃ : p.1 ∉ ({p.2} : Finset (Fin 7)) := by simp [hp]
      rw [Finset.card_insert_of_notMem h₁, Finset.card_insert_of_notMem h₂,
        Finset.card_insert_of_notMem h₃, Finset.card_singleton]
    apply Finset.eq_of_subset_of_card_le
    · intro i hi
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      refine Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ?_⟩
      rcases hi with hi | hi | hi | hi
      · simpa only [hi] using he₁
      · simpa only [hi] using he₂
      · simpa only [hi] using hp₁
      · simpa only [hi] using hp₂
    · rw [hcard]
      first
      | rw [Finset.card_sdiff (Finset.subset_univ D)]
      | rw [Finset.card_sdiff_of_subset (Finset.subset_univ D)]
      simp [hD]
private def rowE1 : List (Fin 7 × Fin 7) :=
  [(0, 4), (0, 5), (1, 2), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)]

private def rowE2 : List (Fin 7 × Fin 7) :=
  [(0, 2), (0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)]

private def rowE3 : List (Fin 7 × Fin 7) :=
  [(0, 4), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)]

private def rowE4 : List (Fin 7 × Fin 7) :=
  [(0, 2), (0, 5), (1, 3), (1, 4), (1, 5), (2, 6), (3, 6), (4, 6), (5, 6)]

private def rowE6 : List (Fin 7 × Fin 7) :=
  [(0, 1), (1, 3), (0, 2), (2, 4), (2, 5), (3, 6), (4, 6), (5, 6)]

private theorem rowChoice_of_lists
    {E : List (Fin 7 × Fin 7)} {D : Finset (Fin 7)} {a : Fin 7} {f : Fin 7 → Bool}
    (q : Fin 7 × Fin 7) (w : Fin 7) (X Y : List (Fin 7)) (c : Bool)
    (hq : q ∈ E) (ha : a ∈ ({q.1, q.2} : Finset (Fin 7)))
    (h₁w : q.1 ≠ w) (h₂w : q.2 ≠ w)
    (h₁ : q.1 ∈ D ∪ X.toFinset) (h₂ : q.2 ∈ D ∪ X.toFinset)
    (hw : w ∈ D ∪ Y.toFinset)
    (hX : ∀ i ∈ X, f i = c) (hY : ∀ i ∈ Y, f i ≠ c)
    (hc : rowCertificate E q w (D ∪ Y.toFinset)) :
    rowChoice E D a f :=
  ⟨q, hq, w, X.toFinset, Y.toFinset, c, ha, h₁w, h₂w, h₁, h₂, hw,
    fun i hi => hX i (List.mem_toFinset.mp hi),
    fun i hi => hY i (List.mem_toFinset.mp hi), hc⟩

private theorem row_four_patterns (b : Fin 7) (f : Fin 7 → Bool) :
    (∃ c, (∀ i ∈ ([] : List (Fin 7)), f i = c) ∧ ∀ i ∈ [b, 5, 6], f i ≠ c) ∨
    (∃ c, (∀ i ∈ [b], f i = c) ∧ ∀ i ∈ [5, 6], f i ≠ c) ∨
    (∃ c, (∀ i ∈ ([] : List (Fin 7)), f i = c) ∧ ∀ i ∈ [0, 5], f i ≠ c) ∨
    (∃ c, (∀ i ∈ [5], f i = c) ∧ ∀ i ∈ [0, 6], f i ≠ c) := by
  let s : Fin 7 → Fin 7 := fun i => if i = 3 then b else i
  have hm {P : Bool → Prop} {l : List (Fin 7)}
      (h : ∀ i ∈ l, P (f (s i))) : ∀ j ∈ l.map s, P (f j) := by
    intro j hj
    obtain ⟨i, hi, hij⟩ := List.mem_map.mp hj
    rw [← hij]
    exact h i hi
  rcases (PaperFour.CoverageC1.coverage_c1.2.2 (f ∘ s)).1 with
    ⟨c, hX, hY⟩ | ⟨c, hX, hY⟩ | ⟨c, hX, hY⟩ | ⟨c, hX, hY⟩
  · exact Or.inl ⟨c, hm (P := fun z => z = c) hX, hm (P := fun z => z ≠ c) hY⟩
  · exact Or.inr (Or.inl ⟨c, hm (P := fun z => z = c) hX, hm (P := fun z => z ≠ c) hY⟩)
  · exact Or.inr (Or.inr (Or.inl
      ⟨c, hm (P := fun z => z = c) hX, hm (P := fun z => z ≠ c) hY⟩))
  · exact Or.inr (Or.inr (Or.inr
      ⟨c, hm (P := fun z => z = c) hX, hm (P := fun z => z ≠ c) hY⟩))

private theorem row_coverage_c1 (f : Fin 7 → Bool) :
    rowChoice rowE1 {1, 2, 4} 1 f := by
  obtain ⟨⟨_, _, _, _, _, _, h₁⟩, ⟨_, _, _, _, _, _, h₂⟩,
    ⟨_, _, _, _, _, _, h₃⟩, ⟨_, _, _, _, _, _, h₄⟩⟩ := PaperFour.ForceC1.force_c1
  rcases row_four_patterns 3 f with
    ⟨c, hX, hY⟩ | ⟨c, hX, hY⟩ | ⟨c, hX, hY⟩ | ⟨c, hX, hY⟩
  · refine rowChoice_of_lists (1, 2) 6 [] [3, 5, 6] c
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX hY ?_
    have hS : ∀ i : Fin 7,
        i ∈ ({1, 2, 4} ∪ ([3, 5, 6] : List (Fin 7)).toFinset) ↔
          i ∈ ([1, 2, 4, 3, 5, 6] : List (Fin 7)) := by decide
    first
    | simpa only [rowCertificate, rowApart, rowBlocked, rowE1, hS] using h₁
    | unfold rowCertificate rowApart rowBlocked
      decide +kernel
  · refine rowChoice_of_lists (1, 3) 6 [3] [5, 6] c
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX hY ?_
    have hS : ∀ i : Fin 7,
        i ∈ ({1, 2, 4} ∪ ([5, 6] : List (Fin 7)).toFinset) ↔
          i ∈ ([1, 2, 4, 5, 6] : List (Fin 7)) := by decide
    first
    | simpa only [rowCertificate, rowApart, rowBlocked, rowE1, hS] using h₂
    | unfold rowCertificate rowApart rowBlocked
      decide +kernel
  · refine rowChoice_of_lists (1, 2) 0 [] [0, 5] c
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX hY ?_
    have hS : ∀ i : Fin 7,
        i ∈ ({1, 2, 4} ∪ ([0, 5] : List (Fin 7)).toFinset) ↔
          i ∈ ([1, 2, 4, 0, 5] : List (Fin 7)) := by decide
    first
    | simpa only [rowCertificate, rowApart, rowBlocked, rowE1, hS] using h₃
    | unfold rowCertificate rowApart rowBlocked
      decide +kernel
  · refine rowChoice_of_lists (1, 5) 4 [5] [0, 6] c
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX hY ?_
    have hS : ∀ i : Fin 7,
        i ∈ ({1, 2, 4} ∪ ([0, 6] : List (Fin 7)).toFinset) ↔
          i ∈ ([1, 2, 4, 0, 6] : List (Fin 7)) := by decide
    first
    | simpa only [rowCertificate, rowApart, rowBlocked, rowE1, hS] using h₄
    | unfold rowCertificate rowApart rowBlocked
      decide +kernel
private theorem row_coverage_c2 (f : Fin 7 → Bool) :
    rowChoice rowE2 {0, 3, 4} 0 f := by
  obtain ⟨⟨_, _, _, _, _, _, h₁⟩, ⟨_, _, _, _, _, _, h₂⟩⟩ := PaperFour.ForceC2.force_c2
  by_cases h : f 1 = f 5
  · refine rowChoice_of_lists (0, 4) 1 [] [1, 5] (!(f 1))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro i hi
      simp at hi
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi
      · simpa only [hi] using PaperFour.CoverageC2.coverage_c2_ne_not (f 1)
      · simpa only [hi, ← h] using PaperFour.CoverageC2.coverage_c2_ne_not (f 1)
    · have hS : ∀ i : Fin 7,
          i ∈ ({0, 3, 4} ∪ ([1, 5] : List (Fin 7)).toFinset) ↔
            i ∈ ([0, 3, 4, 1, 5] : List (Fin 7)) := by decide
      first
      | simpa only [rowCertificate, rowApart, rowBlocked, rowE2, hS] using h₂
      | unfold rowCertificate rowApart rowBlocked
        decide +kernel
  · refine rowChoice_of_lists (0, 5) 1 [5] [1] (f 5)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro i hi
      rw [List.mem_singleton.mp hi]
    · intro i hi
      simpa only [List.mem_singleton.mp hi] using h
    · have hS : ∀ i : Fin 7,
          i ∈ ({0, 3, 4} ∪ ([1] : List (Fin 7)).toFinset) ↔
            i ∈ ([0, 3, 4, 1] : List (Fin 7)) := by decide
      first
      | simpa only [rowCertificate, rowApart, rowBlocked, rowE2, hS] using h₁
      | unfold rowCertificate rowApart rowBlocked
        decide +kernel

private theorem row_coverage_c3 (f : Fin 7 → Bool) :
    rowChoice rowE3 {1, 3, 4} 6 f := by
  obtain ⟨⟨_, _, _, _, _, _, h₁⟩, ⟨_, _, _, _, _, _, h₂⟩⟩ := PaperFour.ForceC3.force_c3
  by_cases h : f 5 = f 6
  · refine rowChoice_of_lists (5, 6) 1 [5, 6] [] (f 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi
      · simpa only [hi] using h
      · rw [hi]
    · intro i hi
      simp at hi
    · have hS : ∀ i : Fin 7,
          i ∈ ({1, 3, 4} ∪ ([] : List (Fin 7)).toFinset) ↔
            i ∈ ([1, 3, 4] : List (Fin 7)) := by decide
      first
      | simpa only [rowCertificate, rowApart, rowBlocked, rowE3, hS] using h₁
      | unfold rowCertificate rowApart rowBlocked
        decide +kernel
  · refine rowChoice_of_lists (4, 6) 1 [6] [5] (f 6)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro i hi
      rw [List.mem_singleton.mp hi]
    · intro i hi
      simpa only [List.mem_singleton.mp hi] using h
    · have hS : ∀ i : Fin 7,
          i ∈ ({1, 3, 4} ∪ ([5] : List (Fin 7)).toFinset) ↔
            i ∈ ([1, 3, 4, 5] : List (Fin 7)) := by decide
      first
      | simpa only [rowCertificate, rowApart, rowBlocked, rowE3, hS] using h₂
      | unfold rowCertificate rowApart rowBlocked
        decide +kernel

private theorem row_coverage_c4 (f : Fin 7 → Bool) :
    rowChoice rowE4 {1, 2, 3} 1 f := by
  obtain ⟨⟨_, _, _, _, _, _, h₁⟩, ⟨_, _, _, _, _, _, h₂⟩,
    ⟨_, _, _, _, _, _, h₃⟩, ⟨_, _, _, _, _, _, h₄⟩⟩ := PaperFour.ForceC4.force_c4
  rcases row_four_patterns 4 f with
    ⟨c, hX, hY⟩ | ⟨c, hX, hY⟩ | ⟨c, hX, hY⟩ | ⟨c, hX, hY⟩
  · refine rowChoice_of_lists (1, 3) 6 [] [4, 5, 6] c
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX hY ?_
    have hS : ∀ i : Fin 7,
        i ∈ ({1, 2, 3} ∪ ([4, 5, 6] : List (Fin 7)).toFinset) ↔
          i ∈ ([1, 2, 3, 4, 5, 6] : List (Fin 7)) := by decide
    first
    | simpa only [rowCertificate, rowApart, rowBlocked, rowE4, hS] using h₁
    | unfold rowCertificate rowApart rowBlocked
      decide +kernel
  · refine rowChoice_of_lists (1, 4) 6 [4] [5, 6] c
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX hY ?_
    have hS : ∀ i : Fin 7,
        i ∈ ({1, 2, 3} ∪ ([5, 6] : List (Fin 7)).toFinset) ↔
          i ∈ ([1, 2, 3, 5, 6] : List (Fin 7)) := by decide
    first
    | simpa only [rowCertificate, rowApart, rowBlocked, rowE4, hS] using h₂
    | unfold rowCertificate rowApart rowBlocked
      decide +kernel
  · refine rowChoice_of_lists (1, 3) 0 [] [0, 5] c
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX hY ?_
    have hS : ∀ i : Fin 7,
        i ∈ ({1, 2, 3} ∪ ([0, 5] : List (Fin 7)).toFinset) ↔
          i ∈ ([1, 2, 3, 0, 5] : List (Fin 7)) := by decide
    first
    | simpa only [rowCertificate, rowApart, rowBlocked, rowE4, hS] using h₃
    | unfold rowCertificate rowApart rowBlocked
      decide +kernel
  · refine rowChoice_of_lists (1, 5) 2 [5] [0, 6] c
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hX hY ?_
    have hS : ∀ i : Fin 7,
        i ∈ ({1, 2, 3} ∪ ([0, 6] : List (Fin 7)).toFinset) ↔
          i ∈ ([1, 2, 3, 0, 6] : List (Fin 7)) := by decide
    first
    | simpa only [rowCertificate, rowApart, rowBlocked, rowE4, hS] using h₄
    | unfold rowCertificate rowApart rowBlocked
      decide +kernel

private theorem row_coverage_c6 (f : Fin 7 → Bool) :
    rowChoice rowE6 {0, 4, 6} 6 f := by
  have certificate (q p : Fin 7 × Fin 7) (w k : Fin 7) (S : Finset (Fin 7))
      (hp : p ∈ rowE6)
      (hext : ∀ e ∈ rowE6, rowApart e q ∧ ¬ rowBlocked w S e →
        rowApart p q ∧ rowApart p e)
      (hshared : ∀ e ∈ rowE6, rowApart e q ∧ ¬ rowBlocked w S e →
        e.1 = k ∨ e.2 = k) :
      rowCertificate rowE6 q w S := by
    intro e he hs
    have hpe := hext e he hs
    refine ⟨⟨p, hp, hpe.1, hpe.2⟩, ?_⟩
    intro r hr hrs hne
    obtain ⟨h₁₁, h₁₂, h₂₁, h₂₂⟩ := hne
    rcases hshared e he hs with he₁ | he₂ <;>
      rcases hshared r hr hrs with hr₁ | hr₂
    · exact h₁₁ (hr₁.trans he₁.symm)
    · exact h₂₁ (hr₂.trans he₁.symm)
    · exact h₁₂ (hr₁.trans he₂.symm)
    · exact h₂₂ (hr₂.trans he₂.symm)
  have check (P : Fin 7 × Fin 7 → Prop)
      (h01 : P (0, 1)) (h13 : P (1, 3)) (h02 : P (0, 2)) (h24 : P (2, 4))
      (h25 : P (2, 5)) (h36 : P (3, 6)) (h46 : P (4, 6)) (h56 : P (5, 6)) :
      ∀ e ∈ rowE6, P e := by
    intro e he
    simp only [rowE6, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals assumption
  by_cases h : f 1 = f 3
  · refine rowChoice_of_lists (4, 6) 1 [] [1, 3] (!(f 1))
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
    · intro i hi
      simp at hi
    · intro i hi
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
      rcases hi with hi | hi
      · simpa only [hi] using PaperFour.CoverageC4.bool_ne_bnot (f 1)
      · simpa only [hi, ← h] using PaperFour.CoverageC4.bool_ne_bnot (f 1)
    · refine certificate (4, 6) (1, 3) 1 2 _ (by decide) ?_ ?_ <;>
        apply check <;> unfold rowApart rowBlocked <;> decide +kernel
  · by_cases h' : f 2 = f 5
    · refine rowChoice_of_lists (4, 6) 2 [] [2, 5] (!(f 2))
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
      · intro i hi
        simp at hi
      · intro i hi
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
        rcases hi with hi | hi
        · simpa only [hi] using PaperFour.CoverageC4.bool_ne_bnot (f 2)
        · simpa only [hi, ← h'] using PaperFour.CoverageC4.bool_ne_bnot (f 2)
      · refine certificate (4, 6) (2, 5) 2 1 _ (by decide) ?_ ?_ <;>
          apply check <;> unfold rowApart rowBlocked <;> decide +kernel
    · refine rowChoice_of_lists (5, 6) 2 [5] [2] (f 5)
        (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_
      · intro i hi
        rw [List.mem_singleton.mp hi]
      · intro i hi
        simpa only [List.mem_singleton.mp hi] using h'
      · refine certificate (5, 6) (2, 4) 2 1 _ (by decide) ?_ ?_ <;>
          apply check <;> unfold rowApart rowBlocked <;> decide +kernel
theorem family_one_forced_rows_from_transported_two_sets : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n) (E : List (Fin 7 × Fin 7)) (R : Finset (Fin 7)), SevenColour.CriticalAt 6 G → Disjoint B (A ∪ T) → Function.Injective t → (∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, t i = x) → (∀ I : Finset (Fin G.n), I ⊆ T → G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (E,R) ∈ ([([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],{1,6}), ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],{0,1}), ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],{6}), ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],{1}), ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)],{6})] : List (List (Fin 7 × Fin 7) × Finset (Fin 7))) → let owns := fun (m : Finset (Fin 7 × Fin 7)) => ∃ f : Fin G.n → Fin 6, (∀ u ∈ A ∪ T, ∀ v ∈ A ∪ T, G.graph.Adj u v → f u ≠ f v) ∧ (∀ i j : Fin 7, i < j → (f (t i) = f (t j) ↔ (i,j) ∈ m)); (∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1,q.2,e.1,e.2,p.1,p.2].Nodup → ¬ owns {q,e}) → (∀ D : Finset (Fin 7), D.card = 3 → (∃ e ∈ E, ∃ p ∈ E, [e.1,e.2,p.1,p.2].Nodup ∧ ({e.1,e.2,p.1,p.2} : Finset (Fin 7)) = univ \ D) → ∃ (M : Fin 7 → Finset (Fin G.n)) (H L : Finset (Fin G.n)), H ⊆ B ∧ L ⊆ B ∧ Disjoint H L ∧ (∀ U ∈ ([H,L] : List (Finset (Fin G.n))), ∀ x ∈ U, ∀ y ∈ U, Within G.graph (fun z : Fin G.n => z ∈ U) x y) ∧ (∀ i : Fin 7, t i ∈ M i ∧ M i ⊆ insert (t i) B ∧ Disjoint (M i) H ∧ Disjoint (M i) L ∧ (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z : Fin G.n => z ∈ M i) x y)) ∧ (∀ i j : Fin 7, i ≠ j → Disjoint (M i) (M j)) ∧ (let sees := fun (U : Finset (Fin G.n)) (i : Fin 7) => ∃ u ∈ U, ∃ v ∈ M i, G.graph.Adj u v; (∀ i ∈ D, sees H i ∧ sees L i) ∧ (∀ i ∉ D, sees H i ∨ sees L i))) → ∀ a ∈ R, ∃ q ∈ E, a ∈ ({q.1,q.2} : Finset (Fin 7)) ∧ owns {q} := by
  intro G A B T t E R hcrit hB ht hT hInd hE hcases
  dsimp only
  intro hforbid hrequest a ha
  change ∃ q ∈ E, a ∈ ({q.1, q.2} : Finset (Fin 7)) ∧ rowOwns G A T t {q}
  change (E, R) ∈ [(rowE1, {1, 6}), (rowE2, {0, 1}), (rowE3, {6}),
    (rowE4, {1}), (rowE6, {6})] at hcases
  have hget (D : Finset (Fin 7)) (hD : D.card = 3) (e p : Fin 7 × Fin 7)
      (he : e ∈ E) (hp : p ∈ E)
      (hdata : rowApart p e ∧ e.1 ∉ D ∧ e.2 ∉ D ∧ p.1 ∉ D ∧ p.2 ∉ D) :
      rowTransport G B t D := by
    obtain ⟨hpe, he₁, he₂, hp₁, hp₂⟩ := hdata
    have hne₁ : e.1 ≠ e.2 := ne_of_lt ((hE e.1 e.2).mp he).1
    have hne₂ : p.1 ≠ p.2 := ne_of_lt ((hE p.1 p.2).mp hp).1
    exact hrequest D hD
      ⟨e, he, p, hp, row_complement_of_pairs D hD e p hne₁ hne₂ hpe he₁ he₂ hp₁ hp₂⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hcases
  rcases hcases with hc | hc | hc | hc | hc
  all_goals
    simp only [Prod.mk.injEq] at hc
    obtain ⟨hEE, hRR⟩ := hc
    subst E
    subst R
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · subst a
      exact force_row_from_coverage G A B T t rowE1 {1, 2, 4} 1 hcrit hB ht hT
        hInd hE hforbid
        (hget {1, 2, 4} (by decide) (0, 5) (3, 6) (by decide) (by decide)
          (by unfold rowApart; decide)) row_coverage_c1
    · subst a
      let s : Equiv.Perm (Fin 7) := Equiv.swap 1 6
      have hs : ∀ i j : Fin 7, i < j →
          ((i, j) ∈ rowE1 ↔ rowMap s (i, j) ∈ rowE1) := by
        dsimp only [s]
        first
        | decide +kernel
        | intro i j
          fin_cases i <;> fin_cases j <;> decide +kernel
      have hD : ∀ i : Fin 7, i ∈ ({1, 2, 4} : Finset (Fin 7)) ↔
          s i ∈ ({6, 2, 4} : Finset (Fin 7)) := by
        dsimp only [s]
        decide
      have hsa : s 1 = 6 := by
        dsimp only [s]
        decide
      simpa only [hsa] using
        force_row_from_relabelled_coverage G A B T t rowE1 {1, 2, 4} {6, 2, 4} 1 s
          hcrit hB ht hT hInd hE hforbid hs hD
          (hget {6, 2, 4} (by decide) (0, 5) (1, 3) (by decide) (by decide)
            (by unfold rowApart; decide)) row_coverage_c1
  · simp only [Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ha | ha
    · subst a
      exact force_row_from_coverage G A B T t rowE2 {0, 3, 4} 0 hcrit hB ht hT
        hInd hE hforbid
        (hget {0, 3, 4} (by decide) (1, 5) (2, 6) (by decide) (by decide)
          (by unfold rowApart; decide)) row_coverage_c2
    · subst a
      let s : Equiv.Perm (Fin 7) := (Equiv.swap 0 1).trans (Equiv.swap 2 3)
      have hs : ∀ i j : Fin 7, i < j →
          ((i, j) ∈ rowE2 ↔ rowMap s (i, j) ∈ rowE2) := by
        dsimp only [s]
        first
        | decide +kernel
        | intro i j
          fin_cases i <;> fin_cases j <;> decide +kernel
      have hD : ∀ i : Fin 7, i ∈ ({0, 3, 4} : Finset (Fin 7)) ↔
          s i ∈ ({1, 2, 4} : Finset (Fin 7)) := by
        dsimp only [s]
        decide
      have hsa : s 0 = 1 := by
        dsimp only [s]
        decide
      simpa only [hsa] using
        force_row_from_relabelled_coverage G A B T t rowE2 {0, 3, 4} {1, 2, 4} 0 s
          hcrit hB ht hT hInd hE hforbid hs hD
          (hget {1, 2, 4} (by decide) (0, 5) (3, 6) (by decide) (by decide)
            (by unfold rowApart; decide)) row_coverage_c2
  · have ha' : a = 6 := Finset.mem_singleton.mp ha
    subst a
    exact force_row_from_coverage G A B T t rowE3 {1, 3, 4} 6 hcrit hB ht hT
      hInd hE hforbid
      (hget {1, 3, 4} (by decide) (0, 5) (2, 6) (by decide) (by decide)
        (by unfold rowApart; decide)) row_coverage_c3
  · have ha' : a = 1 := Finset.mem_singleton.mp ha
    subst a
    exact force_row_from_coverage G A B T t rowE4 {1, 2, 3} 1 hcrit hB ht hT
      hInd hE hforbid
      (hget {1, 2, 3} (by decide) (0, 5) (4, 6) (by decide) (by decide)
        (by unfold rowApart; decide)) row_coverage_c4
  · have ha' : a = 6 := Finset.mem_singleton.mp ha
    subst a
    exact force_row_from_coverage G A B T t rowE6 {0, 4, 6} 6 hcrit hB ht hT
      hInd hE hforbid
      (hget {0, 4, 6} (by decide) (1, 3) (2, 5) (by decide) (by decide)
        (by unfold rowApart; decide)) row_coverage_c6

end PaperFour.FamilyOneForcedRowsFromTransportedTwoSets

#print axioms PaperFour.FamilyOneForcedRowsFromTransportedTwoSets.family_one_forced_rows_from_transported_two_sets
