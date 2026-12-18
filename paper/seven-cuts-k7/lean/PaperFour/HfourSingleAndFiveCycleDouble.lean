import PaperFour.RetainedColourThroughOwnedRootBags
import PaperFour.CutColourMatching
import PaperFour.HfourExchangeWalkAndOmissions

namespace PaperFour.HfourSingleAndFiveCycleDouble
open C21 C21.Graph Finset
open scoped Classical
theorem hfour_single_and_five_cycle_double : ∀ (G : Graph) (A B T : Finset (Fin G.n)) (t : Fin 7 → Fin G.n), SevenColour.CriticalAt 6 G → Function.Injective t → (∀ x, x ∈ T ↔ ∃ i, t i = x) → Disjoint B (A ∪ T) → B.Nonempty → (∀ I ⊆ T, G.graph.IsIndepSet (↑I : Set (Fin G.n)) → I.card ≤ 2) → let E : List (Fin 7 × Fin 7) := [(0,1),(0,3),(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)]; let R : Finset (Fin 7) := {2,4,5,6}; let owns := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) => ∃ f : Fin G.n → Fin 6, (∀ x ∈ U ∪ T, ∀ y ∈ U ∪ T, G.graph.Adj x y → f x ≠ f y) ∧ E.toFinset.filter (fun e => f (t e.1) = f (t e.2)) = m; (∀ i j : Fin 7, (i,j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j)) → (∀ p ∈ E, ∀ q ∈ E, [p.1,p.2,q.1,q.2].Nodup → owns B {p,q} ∧ ¬ owns A {p,q}) → (∃ M : C21.Model (⊤ : SimpleGraph (↥R)) G.graph, (∀ i, M.bag i (t i.val)) ∧ (∀ i x, M.bag i x → x ∈ B ∪ R.image t)) → ∃ p q : Fin 7 × Fin 7, p ∈ ([(2,4),(2,5),(4,6),(5,6)] : List (Fin 7 × Fin 7)) ∧ q ∈ E ∧ [p.1,p.2,q.1,q.2].Nodup ∧ owns A {q} ∧ owns B {p,q} ∧ ∃ s : Fin 5 → Fin 7, Function.Injective s ∧ (∀ i, i ≠ p.1 ∧ i ≠ p.2 ↔ ∃ j, s j = i) ∧ (∀ i j, G.graph.Adj (t (s i)) (t (s j)) ↔ i + 1 = j ∨ j + 1 = i) := by
  intro G A B T t hcrit ht hT hd hB hIndep E R owns hE hDouble hModel
  rcases hModel with ⟨M, hMt, hMB⟩
  let P : Fin 7 → Finset (Fin G.n) := fun i =>
    if hi : i ∈ R then Finset.univ.filter (fun x => M.bag ⟨i, hi⟩ x) else {t i}
  have hP : ∀ i, t i ∈ P i ∧ P i ⊆ insert (t i) B := by
    intro i
    by_cases hi : i ∈ R
    · simp only [P, hi, dite_true]
      refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hMt ⟨i, hi⟩⟩, ?_⟩
      intro x hx
      have hbag : M.bag ⟨i, hi⟩ x := (Finset.mem_filter.mp hx).2
      rcases Finset.mem_union.mp (hMB ⟨i, hi⟩ x hbag) with hxB | hxR
      · exact Finset.mem_insert_of_mem hxB
      · rcases Finset.mem_image.mp hxR with ⟨j, hj, rfl⟩
        have heq : (⟨i, hi⟩ : ↥R) = ⟨j, hj⟩ := M.exclusive hbag (hMt ⟨j, hj⟩)
        have hij : i = j := congrArg Subtype.val heq
        subst hij
        exact Finset.mem_insert_self _ _
    · simp only [P, hi, dite_false]
      exact ⟨Finset.mem_singleton_self _, Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _)⟩
  have hdis : ∀ i j, i ≠ j → Disjoint (P i) (P j) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    by_cases hi : i ∈ R <;> by_cases hj : j ∈ R
    · simp only [P, hi, dite_true, Finset.mem_filter] at hxi
      simp only [P, hj, dite_true, Finset.mem_filter] at hxj
      have heq : (⟨i, hi⟩ : ↥R) = ⟨j, hj⟩ := M.exclusive hxi.2 hxj.2
      exact hij (congrArg Subtype.val heq)
    · simp only [P, hi, dite_true, Finset.mem_filter] at hxi
      simp only [P, hj, dite_false, Finset.mem_singleton] at hxj
      subst hxj
      rcases Finset.mem_union.mp (hMB ⟨i, hi⟩ (t j) hxi.2) with hB_tj | hR_tj
      · exact Finset.disjoint_left.mp hd hB_tj (Finset.mem_union_right _ ((hT (t j)).mpr ⟨j, rfl⟩))
      · rcases Finset.mem_image.mp hR_tj with ⟨k, hk, htk⟩
        have hjk : k = j := ht htk
        subst hjk
        exact hj hk
    · simp only [P, hi, dite_false, Finset.mem_singleton] at hxi
      simp only [P, hj, dite_true, Finset.mem_filter] at hxj
      subst hxi
      rcases Finset.mem_union.mp (hMB ⟨j, hj⟩ (t i) hxj.2) with hB_ti | hR_ti
      · exact Finset.disjoint_left.mp hd hB_ti (Finset.mem_union_right _ ((hT (t i)).mpr ⟨i, rfl⟩))
      · rcases Finset.mem_image.mp hR_ti with ⟨k, hk, htk⟩
        have hik : k = i := ht htk
        subst hik
        exact hi hk
    · simp only [P, hi, dite_false, Finset.mem_singleton] at hxi
      simp only [P, hj, dite_false, Finset.mem_singleton] at hxj
      exact hij (ht (hxi.symm.trans hxj))
  have hconn : ∀ i, ∀ x ∈ P i, ∀ y ∈ P i, C21.Within G.graph (fun z => z ∈ P i) x y := by
    intro i x hx y hy
    by_cases hi : i ∈ R
    · have hPeq : (fun z => z ∈ P i) = M.bag ⟨i, hi⟩ := by
        funext z
        simp [P, hi]
      rw [hPeq]
      simp only [P, hi, dite_true, Finset.mem_filter] at hx hy
      exact M.connected hx.2 hy.2
    · simp only [P, hi, dite_false, Finset.mem_singleton] at hx hy
      subst hx; subst hy
      exact C21.Within.refl (by simp [P, hi])
  obtain ⟨f, hfAT, hfP⟩ :=
    PaperFour.RetainedColourThroughOwnedRootBags.retained_colour_through_owned_root_bags
      G A B T t P hcrit ht hT hd hB hP hdis hconn
  have hfR : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → f (t i) ≠ f (t j) := by
    intro i hi j hj hij
    apply hfP i j hij
    have hadj : (⊤ : SimpleGraph (↥R)).Adj ⟨i, hi⟩ ⟨j, hj⟩ := by
      intro h
      exact hij (congrArg Subtype.val h)
    rcases M.contact hadj with ⟨x, y, hx, hy, hxy⟩
    exact ⟨x, by simp [P, hi, hx], y, by simp [P, hj, hy], hxy⟩
  have hT_adj : ∀ x ∈ T, ∀ y ∈ T, G.graph.Adj x y → f x ≠ f y :=
    fun x hx y hy => hfAT x (Finset.mem_union_right _ hx) y (Finset.mem_union_right _ hy)
  have hE_fs : ∀ i j : Fin 7, (i, j) ∈ E.toFinset ↔ i < j ∧ ¬ G.graph.Adj (t i) (t j) := by
    intro i j
    rw [List.mem_toFinset]
    exact hE i j
  obtain ⟨hm1, hm3, hmdis, _⟩ :=
    PaperFour.CutColourMatching.cut_colour_matching
      G T t E.toFinset f ht hT hE_fs hIndep hT_adj
  let m := E.toFinset.filter (fun e => f (t e.1) = f (t e.2))
  have hm_ownsA : owns A m := ⟨f, hfAT, rfl⟩
  have hm_notRR : ∀ e ∈ m, ¬ (e.1 ∈ R ∧ e.2 ∈ R) := by
    intro e he ⟨h1, h2⟩
    have he_mem := Finset.mem_filter.mp he
    have heE : e ∈ E := List.mem_toFinset.mp he_mem.1
    have hlt : e.1 < e.2 := ((hE e.1 e.2).mp heE).1
    exact hfR e.1 h1 e.2 h2 (Fin.ne_of_lt hlt) he_mem.2
  have hm_card1 : m.card = 1 := by
    have hcases : m.card = 1 ∨ m.card = 2 ∨ m.card = 3 := by dsimp [m]; omega
    rcases hcases with h1 | h2 | h3
    · exact h1
    · exfalso
      rcases Finset.card_eq_two.mp h2 with ⟨p, q, hpq, hm_eq⟩
      have hp_m : p ∈ m := hm_eq ▸ Finset.mem_insert_self p {q}
      have hq_m : q ∈ m := hm_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q)
      have hpE : p ∈ E := List.mem_toFinset.mp (Finset.mem_filter.mp hp_m).1
      have hqE : q ∈ E := List.mem_toFinset.mp (Finset.mem_filter.mp hq_m).1
      have hp_lt : p.1 < p.2 := ((hE p.1 p.2).mp hpE).1
      have hq_lt : q.1 < q.2 := ((hE q.1 q.2).mp hqE).1
      have hdis_pq := hmdis p hp_m q hq_m hpq
      have hnodup : [p.1, p.2, q.1, q.2].Nodup := by
        rw [Finset.disjoint_left] at hdis_pq
        simp only [List.nodup_cons, List.mem_cons, not_or, List.not_mem_nil,
          not_false_eq_true, List.nodup_nil, and_true]
        refine ⟨⟨Fin.ne_of_lt hp_lt, ?_, ?_⟩, ⟨?_, ?_⟩, Fin.ne_of_lt hq_lt⟩
        · intro h; exact hdis_pq (Finset.mem_insert_self p.1 {p.2}) (by simp [h])
        · intro h; exact hdis_pq (Finset.mem_insert_self p.1 {p.2}) (by simp [h])
        · intro h; exact hdis_pq (Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)) (by simp [h])
        · intro h; exact hdis_pq (Finset.mem_insert_of_mem (Finset.mem_singleton_self p.2)) (by simp [h])
      have hnoA := (hDouble p hpE q hqE hnodup).2
      rw [hm_eq] at hm_ownsA
      exact hnoA hm_ownsA
    · exfalso
      rcases Finset.card_eq_three.mp h3 with ⟨e1, e2, e3, h12, h13, h23, hm_eq⟩
      have he1_m : e1 ∈ m := by rw [hm_eq]; simp
      have he2_m : e2 ∈ m := by rw [hm_eq]; simp
      have he3_m : e3 ∈ m := by rw [hm_eq]; simp
      have he1E : e1 ∈ E := List.mem_toFinset.mp (Finset.mem_filter.mp he1_m).1
      have he2E : e2 ∈ E := List.mem_toFinset.mp (Finset.mem_filter.mp he2_m).1
      have he3E : e3 ∈ E := List.mem_toFinset.mp (Finset.mem_filter.mp he3_m).1
      have hdis12 := hmdis e1 he1_m e2 he2_m h12
      have hdis13 := hmdis e1 he1_m e3 he3_m h13
      have hdis23 := hmdis e2 he2_m e3 he3_m h23
      have hn1 := hm_notRR e1 he1_m
      have hn2 := hm_notRR e2 he2_m
      have hn3 := hm_notRR e3 he3_m
      have hcert : (E.all fun a => E.all fun b => E.all fun c =>
          !(!decide (a.1 ∈ R ∧ a.2 ∈ R) && !decide (b.1 ∈ R ∧ b.2 ∈ R) && !decide (c.1 ∈ R ∧ c.2 ∈ R) &&
            decide (Disjoint ({a.1, a.2} : Finset (Fin 7)) {b.1, b.2}) &&
            decide (Disjoint ({a.1, a.2} : Finset (Fin 7)) {c.1, c.2}) &&
            decide (Disjoint ({b.1, b.2} : Finset (Fin 7)) {c.1, c.2}))) = true := by
        decide
      have h1 := List.all_eq_true.mp hcert e1 he1E
      have h2 := List.all_eq_true.mp h1 e2 he2E
      have h3' := List.all_eq_true.mp h2 e3 he3E
      simp [hn1, hn2, hn3, hdis12, hdis13, hdis23] at h3'
  rcases Finset.card_eq_one.mp hm_card1 with ⟨q, hm_eq⟩
  have hq_m : q ∈ m := hm_eq ▸ Finset.mem_singleton_self q
  have hqE : q ∈ E := List.mem_toFinset.mp (Finset.mem_filter.mp hq_m).1
  have hqnRR : ¬ (q.1 ∈ R ∧ q.2 ∈ R) := hm_notRR q hq_m
  have hq_ownsA : owns A {q} := hm_eq ▸ hm_ownsA
  have h_adj_iff : ∀ a b : Fin 7, G.graph.Adj (t a) (t b) ↔ a ≠ b ∧ (a, b) ∉ E ∧ (b, a) ∉ E := by
    intro a b
    constructor
    · intro hab
      refine ⟨fun h => G.graph.ne_of_adj hab (congrArg t h), ?_, ?_⟩
      · intro haE; exact ((hE a b).mp haE).2 hab
      · intro hbE; exact ((hE b a).mp hbE).2 hab.symm
    · rintro ⟨hab, haE, hbE⟩
      rcases lt_or_gt_of_ne hab with hlt | hgt
      · by_contra hna
        exact haE ((hE a b).mpr ⟨hlt, hna⟩)
      · by_contra hna
        exact hbE ((hE b a).mpr ⟨hgt, fun h => hna h.symm⟩)
  have hcyc_24 : ∃ s : Fin 5 → Fin 7, Function.Injective s ∧
      (∀ i, i ≠ 2 ∧ i ≠ 4 ↔ ∃ j, s j = i) ∧
      (∀ i j, (s i ≠ s j ∧ (s i, s j) ∉ E ∧ (s j, s i) ∉ E) ↔ i + 1 = j ∨ j + 1 = i) := by
    refine ⟨![0, 6, 1, 3, 5], ?_, ?_, ?_⟩
    · decide
    · intro i; fin_cases i <;>
        first | exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨2, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨3, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨4, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun h => False.elim (by revert h; decide), by rintro ⟨j, hj⟩; fin_cases j <;> simp at hj⟩
    · dsimp [E]; decide
  have hcyc_25 : ∃ s : Fin 5 → Fin 7, Function.Injective s ∧
      (∀ i, i ≠ 2 ∧ i ≠ 5 ↔ ∃ j, s j = i) ∧
      (∀ i j, (s i ≠ s j ∧ (s i, s j) ∉ E ∧ (s j, s i) ∉ E) ↔ i + 1 = j ∨ j + 1 = i) := by
    refine ⟨![0, 6, 1, 3, 4], ?_, ?_, ?_⟩
    · decide
    · intro i; fin_cases i <;>
        first | exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨2, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨3, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨4, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun h => False.elim (by revert h; decide), by rintro ⟨j, hj⟩; fin_cases j <;> simp at hj⟩
    · dsimp [E]; decide
  have hcyc_46 : ∃ s : Fin 5 → Fin 7, Function.Injective s ∧
      (∀ i, i ≠ 4 ∧ i ≠ 6 ↔ ∃ j, s j = i) ∧
      (∀ i j, (s i ≠ s j ∧ (s i, s j) ∉ E ∧ (s j, s i) ∉ E) ↔ i + 1 = j ∨ j + 1 = i) := by
    refine ⟨![0, 2, 1, 3, 5], ?_, ?_, ?_⟩
    · decide
    · intro i; fin_cases i <;>
        first | exact ⟨fun _ => ⟨0, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨1, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨2, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨3, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun _ => ⟨4, rfl⟩, fun _ => by decide⟩
              | exact ⟨fun h => False.elim (by revert h; decide), by rintro ⟨j, hj⟩; fin_cases j <;> simp at hj⟩
    · dsimp [E]; decide
  have h_find_p : ∃ p ∈ ([(2,4),(2,5),(4,6),(5,6)] : List (Fin 7 × Fin 7)),
      p ∈ E ∧ [p.1, p.2, q.1, q.2].Nodup ∧
      ∃ s : Fin 5 → Fin 7, Function.Injective s ∧
        (∀ i, i ≠ p.1 ∧ i ≠ p.2 ↔ ∃ j, s j = i) ∧
        (∀ i j, (s i ≠ s j ∧ (s i, s j) ∉ E ∧ (s j, s i) ∉ E) ↔ i + 1 = j ∨ j + 1 = i) := by
    have hqE' := hqE
    simp only [E, List.mem_cons, List.not_mem_nil, or_false] at hqE'
    rcases hqE' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact ⟨(2,4), by simp, by simp [E], by decide, hcyc_24⟩
    · exact ⟨(2,4), by simp, by simp [E], by decide, hcyc_24⟩
    · exact ⟨(2,5), by simp, by simp [E], by decide, hcyc_25⟩
    · exact ⟨(2,4), by simp, by simp [E], by decide, hcyc_24⟩
    · exact ⟨(4,6), by simp, by simp [E], by decide, hcyc_46⟩
    · exfalso; exact hqnRR (by simp [R])
    · exfalso; exact hqnRR (by simp [R])
    · exact ⟨(2,4), by simp, by simp [E], by decide, hcyc_24⟩
    · exfalso; exact hqnRR (by simp [R])
    · exfalso; exact hqnRR (by simp [R])
  rcases h_find_p with ⟨p, hpL, hpE, hnodup, s, hs_inj, hs_ran, hs_adj⟩
  refine ⟨p, q, hpL, hqE, hnodup, hq_ownsA, (hDouble p hpE q hqE hnodup).1, s, hs_inj, hs_ran, ?_⟩
  intro i j
  rw [h_adj_iff (s i) (s j)]
  exact hs_adj i j

end PaperFour.HfourSingleAndFiveCycleDouble

#print axioms PaperFour.HfourSingleAndFiveCycleDouble.hfour_single_and_five_cycle_double
