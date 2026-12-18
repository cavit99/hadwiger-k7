import PaperFour.DenseLiterature
import PaperFour.CFiveExcludedByRetainedMateAndWholeSide
import PaperFour.CriticalSixRoutedTwoSetsFromLiterature
import PaperFour.FamilyOneOrientedExchangeFromOmittedTriple
import PaperFour.FamilyOneForcedRowsFromTransportedTwoSets
import PaperFour.BipartiteSinglePropagatesAlongCertifiedWalk
import PaperFour.FiveRootCompletionFromPublishedKempePacking
import PaperFour.FamilyOneMinorFromTransportedFinishingModels
import PaperFour.CriticalSixNoSevenAtCut
import PaperFour.WalkCompleteC1
import PaperFour.WalkCompleteC2
import PaperFour.WalkCompleteC3
import PaperFour.WalkCompleteC4
import PaperFour.WalkCompleteC6
import PaperFour.CompletionC1
import PaperFour.CompletionC2
import PaperFour.CompletionC3
import PaperFour.CompletionC4
import PaperFour.CompletionC6

namespace PaperFour.DenseCloseFamilyOne
open C21 C21.Graph Finset
open scoped Classical

private theorem nodup6_of_disj {q e p : Fin 7 × Fin 7}
    (hq : q.1 < q.2) (he : e.1 < e.2) (hp : p.1 < p.2)
    (heq : e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2)
    (hpe : p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2)
    (hpq : p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    [q.1, q.2, e.1, e.2, p.1, p.2].Nodup := by
  rcases heq with ⟨heq1, heq2, heq3, heq4⟩
  rcases hpe with ⟨hpe1, hpe2, hpe3, hpe4⟩
  rcases hpq with ⟨hpq1, hpq2, hpq3, hpq4⟩
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, and_true]
  refine ⟨⟨hq.ne, heq1.symm, heq3.symm, hpq1.symm, hpq3.symm⟩,
    ⟨heq2.symm, heq4.symm, hpq2.symm, hpq4.symm⟩,
    ⟨he.ne, hpe1.symm, hpe3.symm⟩,
    ⟨hpe2.symm, hpe4.symm⟩, hp.ne⟩

private theorem nodup6_swap23 {a b c d e f : Fin 7}
    (h : [a, b, c, d, e, f].Nodup) : [a, b, e, f, c, d].Nodup := by
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, and_true] at h ⊢
  rcases h with ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩
  exact ⟨⟨hab, hae, haf, hac, had⟩, ⟨hbe, hbf, hbc, hbd⟩,
    ⟨hef, Ne.symm hce, Ne.symm hde⟩, ⟨Ne.symm hcf, Ne.symm hdf⟩, hcd⟩

private theorem nodup6_rot1 {a b c d e f : Fin 7}
    (h : [a, b, c, d, e, f].Nodup) : [c, d, e, f, a, b].Nodup := by
  simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.mem_nil_iff,
    or_false, not_or, not_false_eq_true, and_true] at h ⊢
  rcases h with ⟨⟨hab, hac, had, hae, haf⟩, ⟨hbc, hbd, hbe, hbf⟩, ⟨hcd, hce, hcf⟩, ⟨hde, hdf⟩, hef⟩
  exact ⟨⟨hcd, hce, hcf, Ne.symm hac, Ne.symm hbc⟩, ⟨hde, hdf, Ne.symm had, Ne.symm hbd⟩,
    ⟨hef, Ne.symm hae, Ne.symm hbe⟩, ⟨Ne.symm haf, Ne.symm hbf⟩, hab⟩

private theorem dense_sides {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B) :
    ∀ U ∈ ([A, B] : List (Finset (Fin G.n))),
      (∀ u ∈ U, ∀ v ∈ U, Within G.graph (fun z : Fin G.n => z ∈ U) u v) ∧
      (∀ x ∈ T, ∃ u ∈ U, G.graph.Adj x u) := by
  intro U hU
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
  rcases hU with rfl | rfl
  · refine ⟨h.connA, fun x hx => ?_⟩
    obtain ⟨u, hu, hux⟩ := h.hitA x hx
    exact ⟨u, hu, hux.symm⟩
  · refine ⟨h.connB, fun x hx => ?_⟩
    obtain ⟨u, hu, hux⟩ := h.hitB x hx
    exact ⟨u, hu, hux.symm⟩

private theorem dense_omitted_linked {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x) :
    let linked := fun (U : Finset (Fin G.n)) (m : Finset (Fin 7 × Fin 7)) =>
      ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ e ∈ m, L e ⊆ U ∪ T ∧ L e ∩ T = {s e.1, s e.2} ∧
          (∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z : Fin G.n => z ∈ L e) u v)) ∧
        (∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p))
    ∀ U ∈ ([A, B] : List (Finset (Fin G.n))), ∀ a b c d i j k : Fin 7,
      [a, b, c, d, i, j, k].Nodup → ¬ linked U {(a, b), (c, d)} →
      ¬ G.graph.Adj (s i) (s j) →
      ∀ w ∈ ([a, b, c, d] : List (Fin 7)), G.graph.Adj (s k) (s w) := by
  have homit := PaperFour.DenseLiterature.dense_omitted_pair_rule h lit.route s hs hrange
  dsimp only at homit ⊢
  intro U hU a b c d i j k hnd hnot hnij
  have hUT : Disjoint U T := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact h.disjointA
    · exact h.disjointB
  have hsT (x : Fin 7) : s x ∈ T := (hrange (s x)).mpr ⟨x, rfl⟩
  have hac : a ≠ c := by
    intro hac
    rw [hac] at hnd
    simp [List.nodup_cons] at hnd
  have hpne : (a, b) ≠ (c, d) := fun hp => hac (congrArg Prod.fst hp)
  refine (homit U hU a b c d i j k hnd ?_ hnij).1
  rintro ⟨X, Y, hdis, haX, hbX, hcY, hdY, hXsub, hYsub, hXc, hYc⟩
  have hXcar := (PaperFour.DenseLiterature.carrier_iff_insert hUT (hsT a) (hsT b)).mpr ⟨haX, hbX, hXsub⟩
  have hYcar := (PaperFour.DenseLiterature.carrier_iff_insert hUT (hsT c) (hsT d)).mpr ⟨hcY, hdY, hYsub⟩
  apply hnot
  let L : (Fin 7 × Fin 7) → Finset (Fin G.n) := fun e => if e = (a, b) then X else Y
  refine ⟨L, ?_, ?_⟩
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl
    · simp only [L, ↓reduceIte]
      exact ⟨hXcar.1, hXcar.2, hXc⟩
    · simp only [L, hpne.symm, ↓reduceIte]
      exact ⟨hYcar.1, hYcar.2, hYc⟩
  · intro e he p hp hep
    simp only [Finset.mem_insert, Finset.mem_singleton] at he hp
    rcases he with rfl | rfl <;> rcases hp with rfl | rfl
    · exact (hep rfl).elim
    · simpa [L, hpne.symm] using hdis
    · simpa [L, hpne.symm] using hdis.symm
    · exact (hep rfl).elim

private theorem transported_two_sets {G : Graph} {T Y X : Finset (Fin G.n)}
    (hYX : PaperFour.DenseLiterature.DenseCut G T Y X)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (E : List (Fin 7 × Fin 7))
    (hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j))
    (D : Finset (Fin 7)) (hD : D.card = 3)
    (hmatch : ∃ e ∈ E, ∃ p ∈ E, [e.1, e.2, p.1, p.2].Nodup ∧
      ({e.1, e.2, p.1, p.2} : Finset (Fin 7)) = univ \ D) :
    ∃ (M : Fin 7 → Finset (Fin G.n)) (H L : Finset (Fin G.n)),
      H ⊆ Y ∧ L ⊆ Y ∧ Disjoint H L ∧
      (∀ U ∈ ([H, L] : List (Finset (Fin G.n))), ∀ x ∈ U, ∀ y ∈ U,
        Within G.graph (fun z : Fin G.n => z ∈ U) x y) ∧
      (∃ h ∈ H, ∃ l ∈ L, G.graph.Adj h l) ∧
      (∀ i : Fin 7, s i ∈ M i ∧ M i ⊆ insert (s i) Y ∧
        Disjoint (M i) H ∧ Disjoint (M i) L ∧
        (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z : Fin G.n => z ∈ M i) x y)) ∧
      (∀ i j : Fin 7, i ≠ j → Disjoint (M i) (M j)) ∧
      (let sees := fun (U : Finset (Fin G.n)) (i : Fin 7) =>
        ∃ u ∈ U, ∃ v ∈ M i, G.graph.Adj u v
       (∀ i ∈ D, sees H i ∧ sees L i) ∧ (∀ i ∉ D, sees H i ∨ sees L i)) := by
  obtain ⟨e, heE, p, hpE, hnd, hcov⟩ := hmatch
  have he_non : ¬ G.graph.Adj (s e.1) (s e.2) := ((hE e.1 e.2).mp heE).2
  have hp_non : ¬ G.graph.Adj (s p.1) (s p.2) := ((hE p.1 p.2).mp hpE).2
  let Q : Finset (Fin G.n) := D.image s
  have hQT : Q ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (hrange _).mpr ⟨i, rfl⟩
  have hQcard : Q.card = 3 := by
    rw [Finset.card_image_of_injective D hs, hD]
  let bip : Fin G.n → Bool := fun x => decide (x = s e.1 ∨ x = s e.2)
  have hbip : ∀ x ∈ T \ Q, ∀ y ∈ T \ Q, G.graph.Adj x y → bip x ≠ bip y := by
    intro x hx y hy hxy heq
    obtain ⟨hxT, hxQ⟩ := Finset.mem_sdiff.mp hx
    obtain ⟨hyT, hyQ⟩ := Finset.mem_sdiff.mp hy
    obtain ⟨i, rfl⟩ := (hrange x).mp hxT
    obtain ⟨j, rfl⟩ := (hrange y).mp hyT
    have hiD : i ∉ D := fun hi => hxQ (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    have hjD : j ∉ D := fun hj => hyQ (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
    have hi4 : i ∈ ({e.1, e.2, p.1, p.2} : Finset (Fin 7)) := by
      rw [hcov]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hiD⟩
    have hj4 : j ∈ ({e.1, e.2, p.1, p.2} : Finset (Fin 7)) := by
      rw [hcov]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hjD⟩
    have hij : i ≠ j := fun h => hxy.ne (congrArg s h)
    cases hbi : bip (s i) with
    | true =>
      have hbj : bip (s j) = true := heq.symm.trans hbi
      simp only [bip, decide_eq_true_eq, hs.eq_iff] at hbi hbj
      rcases hbi with rfl | rfl <;> rcases hbj with rfl | rfl
      · exact hij rfl
      · exact he_non hxy
      · exact he_non hxy.symm
      · exact hij rfl
    | false =>
      have hbj : bip (s j) = false := heq.symm.trans hbi
      simp only [bip, decide_eq_false_iff_not, not_or, hs.eq_iff] at hbi hbj
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi4 hj4
      have hip : i = p.1 ∨ i = p.2 := by tauto
      have hjp : j = p.1 ∨ j = p.2 := by tauto
      rcases hip with rfl | rfl <;> rcases hjp with rfl | rfl
      · exact hij rfl
      · exact hp_non hxy
      · exact hp_non hxy.symm
      · exact hij rfl
  obtain ⟨H, L, Mv, hHY, hLY, _, _, hHL, hcH, hcL, hHLedge, hbags, hpairs, hboth, heither⟩ :=
    PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
      G T Y X Q bip hYX.crit hYX.conn hYX.card hYX.sep (le_trans (by decide) hYX.cardA)
      hYX.nonemptyB hYX.part hQT hQcard hbip
      lit.route.web lit.route.euler lit.route.four lit.route.rst
  have hconn : ∀ U ∈ ([H, L] : List (Finset (Fin G.n))), ∀ x ∈ U, ∀ y ∈ U,
      Within G.graph (fun z : Fin G.n => z ∈ U) x y := by
    intro U hU
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact hcH
    · exact hcL
  refine ⟨fun i => Mv (s i), H, L, hHY, hLY, hHL, hconn, hHLedge, ?_, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hroot, hsub, _, hcon, hdisH, hdisL⟩ := hbags (s i) ((hrange _).mpr ⟨i, rfl⟩)
    exact ⟨hroot, hsub, hdisH, hdisL, hcon⟩
  · intro i j hij
    exact hpairs (s i) ((hrange _).mpr ⟨i, rfl⟩) (s j) ((hrange _).mpr ⟨j, rfl⟩)
      (fun h => hij (hs h))
  · intro i hiD
    have hsiQ : s i ∈ Q := Finset.mem_image.mpr ⟨i, hiD, rfl⟩
    obtain ⟨⟨a, ha, b, hb, hab⟩, ⟨c, hc, d, hd, hcd⟩⟩ := hboth (s i) hsiQ
    exact ⟨⟨b, hb, a, ha, hab.symm⟩, ⟨d, hd, c, hc, hcd.symm⟩⟩
  · intro i hiD
    have hsi : s i ∈ T \ Q := Finset.mem_sdiff.mpr ⟨(hrange _).mpr ⟨i, rfl⟩, fun hQ => by
      rcases Finset.mem_image.mp hQ with ⟨j, hjD, hji⟩
      exact hiD (hs hji ▸ hjD)⟩
    rcases heither (s i) hsi with ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
    · exact Or.inl ⟨b, hb, a, ha, hab.symm⟩
    · exact Or.inr ⟨b, hb, a, ha, hab.symm⟩

private theorem prop_owns
    (G : C21.Graph) (X T : Finset (Fin G.n)) (s : Fin 7 → Fin G.n)
    (hXT : Disjoint X T) (hs : Function.Injective s)
    (hrange : ∀ x : Fin G.n, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (R R' : Finset (Fin 7)) (E : List (Fin 7 × Fin 7)) (w : List (List (Fin 7 × Fin 7)))
    (hE : ∀ i j : Fin 7, (i, j) ∈ E ↔ i < j ∧ ¬ G.graph.Adj (s i) (s j))
    (hR'_card : R'.card = 3) (hR_sub : R ⊆ R')
    (hBip : ∀ e ∈ E, e.1 ∈ R' ↔ e.2 ∉ R')
    (hw_ne : w ≠ [])
    (hw_step : ((w.zip w.tail).all fun p : List (Fin 7 × Fin 7) × List (Fin 7 × Fin 7) =>
      (p.1.filter (fun e => p.2.contains e)).length == 2) = true)
    (hw_good : (w.all fun x : List (Fin 7 × Fin 7) =>
      decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1, e.2])).Nodup) &&
        x.all (fun e => E.contains e)) = true)
    (hw_comp : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup →
      {q, e, p} ∈ (w.map List.toFinset).toFinset)
    (hE_triple : ∀ q ∈ E, ∃ e ∈ E, ∃ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup)
    (hX_props : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup →
      (¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ x ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
          L x ⊆ X ∪ T ∧ L x ∩ T = {s x.1, s x.2} ∧
          ∀ u ∈ L x, ∀ v ∈ L x, Within G.graph (fun z => z ∈ L x) u v) ∧
        ∀ x ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
          ∀ y ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
          x ≠ y → Disjoint (L x) (L y)) ∧
      (¬ ∃ f : Fin G.n → Fin 6,
        (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
        ∀ i j : Fin 7, i < j → (f (s i) = f (s j) ↔ (i, j) ∈ ({q, e} : Finset (Fin 7 × Fin 7)))))
    (hforced : ∀ a ∈ R, ∃ q₀ ∈ E, a ∈ ({q₀.1, q₀.2} : Finset (Fin 7)) ∧
      ∃ f : Fin G.n → Fin 6,
        (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
        ∀ i j : Fin 7, i < j → (f (s i) = f (s j) ↔ (i, j) ∈ ({q₀} : Finset (Fin 7 × Fin 7))))
    (q : Fin 7 × Fin 7) (hqE : q ∈ E) (ha : ∃ a ∈ R, a ∈ ({q.1, q.2} : Finset (Fin 7))) :
    ∃ f : Fin G.n → Fin 6,
      (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
      ∀ i j : Fin 7, i < j → (f (s i) = f (s j) ↔ (i, j) ∈ ({q} : Finset (Fin 7 × Fin 7))) := by
  rcases ha with ⟨a, haR, haq⟩
  rcases hforced a haR with ⟨q₀, hq₀E, haq₀, hown₀⟩
  have hw_all : (E.all fun q => E.all fun e => E.all fun p =>
      !decide [q.1, q.2, e.1, e.2, p.1, p.2].Nodup ||
        w.any fun m => m.contains q && m.contains e && m.contains p) = true := by
    rw [List.all_eq_true]; intro x hx
    rw [List.all_eq_true]; intro y hy
    rw [List.all_eq_true]; intro z hz
    by_cases hnd : [x.1, x.2, y.1, y.2, z.1, z.2].Nodup
    · have hmem := hw_comp x hx y hy z hz hnd
      simp only [List.mem_toFinset, List.mem_map] at hmem
      rcases hmem with ⟨m, hm_w, hm_eq⟩
      have hxm : x ∈ m := List.mem_toFinset.1 (hm_eq ▸ Finset.mem_insert_self _ _)
      have hym : y ∈ m :=
        List.mem_toFinset.1 (hm_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      have hzm : z ∈ m := List.mem_toFinset.1
        (hm_eq ▸ Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
      simp only [Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not,
        List.any_eq_true, Bool.and_eq_true, List.contains_eq_mem, decide_eq_true_eq]
      exact Or.inr ⟨m, hm_w, ⟨hxm, hym⟩, hzm⟩
    · simp [hnd]
  have hS_props : ∀ m ∈ (w.map List.toFinset).toFinset,
      (¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ e ∈ m, L e ⊆ X ∪ T ∧ L e ∩ T = {s e.1, s e.2} ∧
          ∀ u ∈ L e, ∀ v ∈ L e, Within G.graph (fun z => z ∈ L e) u v) ∧
        ∀ e ∈ m, ∀ p ∈ m, e ≠ p → Disjoint (L e) (L p)) ∧
      (∀ d ⊆ m, d.card = 2 → ¬ ∃ f : Fin G.n → Fin 6,
        (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
        ∀ i j : Fin 7, i < j → (f (s i) = f (s j) ↔ (i, j) ∈ d)) := by
    intro m hm
    simp only [List.mem_toFinset, List.mem_map] at hm
    rcases hm with ⟨xs, hxs_w, rfl⟩
    rw [List.all_eq_true] at hw_good
    have hxs_good := hw_good xs hxs_w
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.contains_eq_mem] at hxs_good
    rcases hxs_good with ⟨⟨hlen, hflat⟩, hxsE⟩
    match xs, hlen with
    | [x, y, z], _ =>
      have hxE : x ∈ E := hxsE x (by simp)
      have hyE : y ∈ E := hxsE y (by simp)
      have hzE : z ∈ E := hxsE z (by simp)
      have hnd : [x.1, x.2, y.1, y.2, z.1, z.2].Nodup := by simpa [List.flatMap] using hflat
      have hset : ({x, y, z} : Finset (Fin 7 × Fin 7)) = [x, y, z].toFinset := by ext; simp
      refine ⟨?_, ?_⟩
      · rw [← hset]; exact (hX_props x hxE y hyE z hzE hnd).1
      · intro d hd hcard
        rw [← hset] at hd
        rcases Finset.card_eq_two.1 hcard with ⟨u, v, huv, rfl⟩
        have hu : u = x ∨ u = y ∨ u = z := by simpa using hd (Finset.mem_insert_self _ _)
        have hv : v = x ∨ v = y ∨ v = z := by
          simpa using hd (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))
        rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
        · exact absurd rfl huv
        · exact (hX_props u hxE v hyE z hzE hnd).2
        · exact (hX_props u hxE v hzE y hyE (nodup6_swap23 hnd)).2
        · rw [Finset.pair_comm]
          exact (hX_props v hxE u hyE z hzE hnd).2
        · exact absurd rfl huv
        · exact (hX_props u hyE v hzE x hxE (nodup6_rot1 hnd)).2
        · rw [Finset.pair_comm]
          exact (hX_props v hxE u hzE y hyE (nodup6_swap23 hnd)).2
        · rw [Finset.pair_comm]
          exact (hX_props v hyE u hzE x hxE (nodup6_rot1 hnd)).2
        · exact absurd rfl huv
  have hmem_S : ∀ x ∈ E, ∃ m ∈ (w.map List.toFinset).toFinset, x ∈ m := by
    intro x hx
    rcases hE_triple x hx with ⟨y, hy, z, hz, hnd⟩
    exact ⟨{x, y, z}, hw_comp x hx y hy z hz hnd, Finset.mem_insert_self _ _⟩
  exact PaperFour.BipartiteSinglePropagatesAlongCertifiedWalk.bipartite_single_propagates_along_certified_walk
    G X T s R' E w hXT hs hrange hR'_card hE hBip hw_ne hw_step hw_good hw_all hS_props
    a q₀ q (hR_sub haR) haq₀ haq (hmem_S q₀ hq₀E) (hmem_S q hqE) hown₀

private theorem close_transported_family_one
    {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (E : List (Fin 7 × Fin 7)) (hEord : ∀ e ∈ E, e.1 < e.2)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((E.contains (i, j) || E.contains (j, i)) = true ↔ ¬ G.graph.Adj (s i) (s j)))
    (hE_fam : E ∈
      ([[(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
        [(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)]] :
        List (List (Fin 7 × Fin 7))))
    (R R' : Finset (Fin 7))
    (hER : (E, R) ∈
      ([([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], {1,6}),
        ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], {0,1}),
        ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], {6}),
        ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)], {1}),
        ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)], {6})] :
        List (List (Fin 7 × Fin 7) × Finset (Fin 7))))
    (hR'_card : R'.card = 3) (hR_sub : R ⊆ R')
    (hBip : ∀ e ∈ E, e.1 ∈ R' ↔ e.2 ∉ R')
    (w : List (List (Fin 7 × Fin 7))) (hw_ne : w ≠ [])
    (hw_step : ((w.zip w.tail).all fun p : List (Fin 7 × Fin 7) × List (Fin 7 × Fin 7) =>
      (p.1.filter (fun e => p.2.contains e)).length == 2) = true)
    (hw_good : (w.all fun x : List (Fin 7 × Fin 7) =>
      decide (x.length = 3 ∧ (x.flatMap (fun e => [e.1, e.2])).Nodup) &&
        x.all (fun e => E.contains e)) = true)
    (hw_comp : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup →
      {q, e, p} ∈ (w.map List.toFinset).toFinset)
    (hE_triple : ∀ q ∈ E, ∃ e ∈ E, ∃ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup)
    (D : Finset (Fin 7)) (Q : List (Fin 7 × Fin 7))
    (hEDQ : (E, D, Q) ∈
      ([([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
          {1,2,4}, [(2,6),(3,6),(1,3),(1,2)]),
        ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
          {0,4,5}, [(0,2),(1,3),(1,4),(0,4)]),
        ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
          {2,3,6}, [(2,6)]),
        ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)],
          {1,3,5}, [(1,4),(1,3)]),
        ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)],
          {2,3,4}, [(4,6),(5,6)])] :
        List (List (Fin 7 × Fin 7) × Finset (Fin 7) × List (Fin 7 × Fin 7))))
    (hD_card : D.card = 3)
    (hD_match : ∃ e ∈ E, ∃ p ∈ E, [e.1, e.2, p.1, p.2].Nodup ∧
      ({e.1, e.2, p.1, p.2} : Finset (Fin 7)) = univ \ D)
    (hQ_E : ∀ q ∈ Q, q ∈ E)
    (hQ_R : ∀ q ∈ Q, ∃ a ∈ R, a ∈ ({q.1, q.2} : Finset (Fin 7)))
    (hQ_comp : ∀ q ∈ Q, ∀ e ∈ E, (e.1 ≠ q.1 ∧ e.1 ≠ q.2 ∧ e.2 ≠ q.1 ∧ e.2 ≠ q.2) →
      ∃ p ∈ E, (p.1 ≠ e.1 ∧ p.1 ≠ e.2 ∧ p.2 ≠ e.1 ∧ p.2 ≠ e.2) ∧
        (p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2)) :
    False := by
  have hE := PaperFour.DenseLiterature.edge_list_ordered_iff E hEord hM
  have homit := dense_omitted_linked h lit s hs hrange
  obtain ⟨X, Y, hXY_cases, hX_props⟩ :=
    PaperFour.FamilyOneOrientedExchangeFromOmittedTriple.family_one_oriented_exchange_from_omitted_triple
      G A B T s E h.crit h.sep h.card h.part hs hrange (dense_sides h) h.ind hE hE_fam homit
  have hYX : PaperFour.DenseLiterature.DenseCut G T Y X := by
    rcases hXY_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact h.swap
    · exact h
  have hXY_disj : Disjoint X Y := hYX.sep.1.symm
  have hXT : Disjoint X T := hYX.disjointB
  have hYT : Disjoint Y T := hYX.disjointA
  have hY_disj_XT : Disjoint Y (X ∪ T) := Finset.disjoint_union_right.mpr ⟨hXY_disj.symm, hYT⟩
  have hX_no_two : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup →
      ¬ ∃ f : Fin G.n → Fin 6,
        (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
        ∀ i j : Fin 7, i < j → (f (s i) = f (s j) ↔ (i, j) ∈ ({q, e} : Finset (Fin 7 × Fin 7))) :=
    fun q hq e he p hp hnd => (hX_props q hq e he p hp hnd).2.2.2.2.2
  have hX_walk_props : ∀ q ∈ E, ∀ e ∈ E, ∀ p ∈ E, [q.1, q.2, e.1, e.2, p.1, p.2].Nodup →
      (¬ ∃ L : (Fin 7 × Fin 7) → Finset (Fin G.n),
        (∀ x ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
          L x ⊆ X ∪ T ∧ L x ∩ T = {s x.1, s x.2} ∧
          ∀ u ∈ L x, ∀ v ∈ L x, Within G.graph (fun z => z ∈ L x) u v) ∧
        ∀ x ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
          ∀ y ∈ ({q, e, p} : Finset (Fin 7 × Fin 7)),
          x ≠ y → Disjoint (L x) (L y)) ∧
      (¬ ∃ f : Fin G.n → Fin 6,
        (∀ u ∈ X ∪ T, ∀ v ∈ X ∪ T, G.graph.Adj u v → f u ≠ f v) ∧
        ∀ i j : Fin 7, i < j → (f (s i) = f (s j) ↔ (i, j) ∈ ({q, e} : Finset (Fin 7 × Fin 7)))) :=
    fun q hq e he p hp hnd =>
      ⟨(hX_props q hq e he p hp hnd).2.1, (hX_props q hq e he p hp hnd).2.2.2.2.2⟩
  have hreq : ∀ D₀ : Finset (Fin 7), D₀.card = 3 →
      (∃ e ∈ E, ∃ p ∈ E, [e.1, e.2, p.1, p.2].Nodup ∧
        ({e.1, e.2, p.1, p.2} : Finset (Fin 7)) = univ \ D₀) →
      ∃ (M : Fin 7 → Finset (Fin G.n)) (H L : Finset (Fin G.n)),
        H ⊆ Y ∧ L ⊆ Y ∧ Disjoint H L ∧
        (∀ U ∈ ([H, L] : List (Finset (Fin G.n))), ∀ x ∈ U, ∀ y ∈ U,
          Within G.graph (fun z : Fin G.n => z ∈ U) x y) ∧
        (∀ i : Fin 7, s i ∈ M i ∧ M i ⊆ insert (s i) Y ∧
          Disjoint (M i) H ∧ Disjoint (M i) L ∧
          (∀ x ∈ M i, ∀ y ∈ M i, Within G.graph (fun z : Fin G.n => z ∈ M i) x y)) ∧
        (∀ i j : Fin 7, i ≠ j → Disjoint (M i) (M j)) ∧
        (let sees := fun (U : Finset (Fin G.n)) (i : Fin 7) =>
          ∃ u ∈ U, ∃ v ∈ M i, G.graph.Adj u v
         (∀ i ∈ D₀, sees H i ∧ sees L i) ∧ (∀ i ∉ D₀, sees H i ∨ sees L i)) := by
    intro D₀ hD₀ hmatch₀
    obtain ⟨M, H, L, hHY, hLY, hHL, hconn, _, hM, hMd, hboth, heither⟩ :=
      transported_two_sets hYX lit s hs hrange E hE D₀ hD₀ hmatch₀
    exact ⟨M, H, L, hHY, hLY, hHL, hconn, hM, hMd, hboth, heither⟩
  have hforced :=
    PaperFour.FamilyOneForcedRowsFromTransportedTwoSets.family_one_forced_rows_from_transported_two_sets
      G X Y T s E R h.crit hY_disj_XT hs hrange h.ind hE hER hX_no_two hreq
  have hmodels : ∀ q ∈ Q,
      let S := (univ : Finset (Fin 7)) \ {q.1, q.2}
      ∃ N : C21.Model (⊤ : SimpleGraph (↥S)) G.graph,
        (∀ i : ↥S, N.bag i (s i.val)) ∧
        (∀ (i : ↥S) (x : Fin G.n), N.bag i x → x ∈ insert (s i.val) X) := by
    intro q hqQ
    have hqE : q ∈ E := hQ_E q hqQ
    obtain ⟨f, hf1, hf2⟩ := prop_owns G X T s hXT hs hrange R R' E w hE
      hR'_card hR_sub hBip hw_ne hw_step hw_good hw_comp hE_triple hX_walk_props hforced
      q hqE (hQ_R q hqQ)
    have hno_mate : ∀ i j : Fin 7, i < j → [q.1, q.2, i, j].Nodup → ¬ G.graph.Adj (s i) (s j) →
        ¬ ∃ g : Fin G.n → Fin 6,
          (∀ a ∈ X ∪ T, ∀ b ∈ X ∪ T, G.graph.Adj a b → g a ≠ g b) ∧
          ∀ a b : Fin 7, a < b →
            (g (s a) = g (s b) ↔ (a, b) ∈ ({q, (i, j)} : Finset (Fin 7 × Fin 7))) := by
      intro i j hij hnd hnon
      have hijE : (i, j) ∈ E := (hE i j).mpr ⟨hij, hnon⟩
      have hdisj : i ≠ q.1 ∧ i ≠ q.2 ∧ j ≠ q.1 ∧ j ≠ q.2 := by
        simp only [List.nodup_cons, List.nodup_nil, List.mem_cons, List.mem_nil_iff,
          or_false, not_or, not_false_eq_true, and_true] at hnd
        rcases hnd with ⟨⟨_, hq1i, hq1j⟩, ⟨hq2i, hq2j⟩, _⟩
        exact ⟨Ne.symm hq1i, Ne.symm hq2i, Ne.symm hq1j, Ne.symm hq2j⟩
      obtain ⟨p, hpE, hpe, hpq⟩ := hQ_comp q hqQ (i, j) hijE hdisj
      exact hX_no_two q hqE (i, j) hijE p hpE
        (nodup6_of_disj (hEord q hqE) hij (hEord p hpE) hdisj hpe hpq)
    obtain ⟨N, hNroot, hNbag⟩ :=
      PaperFour.FiveRootCompletionFromPublishedKempePacking.five_root_completion_from_published_kempe_packing
        G X T s q f lit.kriesell_mohr hs hrange hXT (hEord q hqE) h.ind ⟨hf1, hf2⟩ hno_mate
    exact ⟨N, hNroot, fun i x hx => (hNbag i x hx).1⟩
  obtain ⟨M, H, L, hHY, hLY, hHL, hconn, hHLedge, hMb, hMd, hboth, heither⟩ :=
    transported_two_sets hYX lit s hs hrange E hE D hD_card hD_match
  have hminor : C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph :=
    PaperFour.FamilyOneMinorFromTransportedFinishingModels.family_one_minor_from_transported_finishing_models
      G X Y T H L s M E D Q hXY_disj hXT hYT hs hrange hE hEDQ
      hHY hLY hHL hconn hHLedge hMb hMd hboth heither hmodels
  exact PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut
    G T h.crit h.card h.cut hminor

theorem close_c1 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let w : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,2),(3,6)],[(0,4),(1,2),(5,6)],[(0,4),(1,3),(5,6)],[(0,4),(1,3),(2,6)],
     [(0,4),(1,5),(2,6)],[(0,4),(1,5),(3,6)],[(0,4),(1,5),(2,6)],[(0,4),(1,3),(2,6)],
     [(0,5),(1,3),(2,6)],[(0,5),(1,3),(4,6)],[(0,5),(1,2),(4,6)],[(0,5),(1,2),(3,6)],
     [(0,5),(1,4),(3,6)],[(0,5),(1,4),(2,6)]]
  exact close_transported_family_one h lit s hs hrange
    [(0,4),(0,5),(1,2),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] (by decide) hM (by decide)
    {1,6} {0,1,6} (by decide) (by decide) (by decide) (by decide)
    w (by decide) (by decide) (by decide) (PaperFour.WalkCompleteC1.walk_complete_c1 w rfl)
    (by decide) {1,2,4} [(2,6),(3,6),(1,3),(1,2)] (by decide) (by decide)
    ⟨(0,5), by decide, (3,6), by decide, by decide⟩
    (by decide) (by decide)
    (fun q hq => (PaperFour.CompletionC1.completion_c1 q (by revert q hq; decide)).2)

theorem close_c2 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let w : List (List (Fin 7 × Fin 7)) :=
    [[(0,2),(1,3),(4,6)],[(0,2),(1,3),(5,6)],[(0,2),(1,4),(5,6)],[(0,2),(1,4),(3,6)],
     [(0,2),(1,5),(3,6)],[(0,2),(1,5),(4,6)],[(0,2),(1,5),(3,6)],[(0,4),(1,5),(3,6)],
     [(0,4),(1,5),(2,6)],[(0,4),(1,3),(2,6)],[(0,4),(1,3),(5,6)],[(0,4),(1,3),(2,6)],
     [(0,5),(1,3),(2,6)],[(0,5),(1,3),(4,6)],[(0,5),(1,3),(2,6)],[(0,5),(1,4),(2,6)],
     [(0,5),(1,4),(3,6)]]
  exact close_transported_family_one h lit s hs hrange
    [(0,2),(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] (by decide) hM (by decide)
    {0,1} {0,1,6} (by decide) (by decide) (by decide) (by decide)
    w (by decide) (by decide) (by decide) (PaperFour.WalkCompleteC2.walk_complete_c2 w rfl)
    (by decide) {0,4,5} [(0,2),(1,3),(1,4),(0,4)] (by decide) (by decide)
    ⟨(1,3), by decide, (2,6), by decide, by decide⟩
    (by decide) (by decide)
    (fun q hq => (PaperFour.CompletionC2.completion_c2 q (by revert q hq; decide)).2)

theorem close_c3 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let w : List (List (Fin 7 × Fin 7)) :=
    [[(0,4),(1,3),(2,6)],[(0,4),(1,3),(5,6)],[(0,4),(1,3),(2,6)],[(0,4),(1,5),(2,6)],
     [(0,4),(1,5),(3,6)],[(0,4),(1,5),(2,6)],[(0,4),(1,3),(2,6)],[(0,5),(1,3),(2,6)],
     [(0,5),(1,3),(4,6)],[(0,5),(1,3),(2,6)],[(0,5),(1,4),(2,6)],[(0,5),(1,4),(3,6)]]
  exact close_transported_family_one h lit s hs hrange
    [(0,4),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] (by decide) hM (by decide)
    {6} {0,1,6} (by decide) (by decide) (by decide) (by decide)
    w (by decide) (by decide) (by decide) (PaperFour.WalkCompleteC3.walk_complete_c3 w rfl)
    (by decide) {2,3,6} [(2,6)] (by decide) (by decide)
    ⟨(0,4), by decide, (1,5), by decide, by decide⟩
    (by decide) (by decide)
    (fun q hq => (PaperFour.CompletionC3.completion_c3 q hq).2)

theorem close_c4 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let w : List (List (Fin 7 × Fin 7)) :=
    [[(0,2),(1,3),(4,6)],[(0,2),(1,3),(5,6)],[(0,2),(1,4),(5,6)],[(0,2),(1,4),(3,6)],
     [(0,2),(1,5),(3,6)],[(0,2),(1,5),(4,6)],[(0,2),(1,5),(3,6)],[(0,2),(1,4),(3,6)],
     [(0,5),(1,4),(3,6)],[(0,5),(1,4),(2,6)],[(0,5),(1,3),(2,6)],[(0,5),(1,3),(4,6)]]
  exact close_transported_family_one h lit s hs hrange
    [(0,2),(0,5),(1,3),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] (by decide) hM (by decide)
    {1} {0,1,6} (by decide) (by decide) (by decide) (by decide)
    w (by decide) (by decide) (by decide) (PaperFour.WalkCompleteC4.walk_complete_c4 w rfl)
    (by decide) {1,3,5} [(1,4),(1,3)] (by decide) (by decide)
    ⟨(0,2), by decide, (4,6), by decide, by decide⟩
    (by decide) (by decide)
    (fun q hq => (PaperFour.CompletionC4.completion_c4 q (by revert q hq; decide)).2)

theorem close_c5 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  have hE := PaperFour.DenseLiterature.edge_list_ordered_iff
    [(0,3),(0,5),(1,4),(1,5),(2,6),(3,6),(4,6),(5,6)] (by decide) hM
  exact PaperFour.CFiveExcludedByRetainedMateAndWholeSide.cfive_excluded_by_retained_mate_and_whole_side
    G A B T s h.crit h.card h.cut h.sep h.part hs hrange (dense_sides h) h.ind hE
    (dense_omitted_linked h lit s hs hrange)

theorem close_c6 {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let w : List (List (Fin 7 × Fin 7)) :=
    [[(0,1),(2,4),(3,6)],[(0,1),(2,4),(5,6)],[(1,3),(2,4),(5,6)],[(0,2),(1,3),(5,6)],
     [(0,2),(1,3),(4,6)],[(1,3),(2,5),(4,6)],[(0,1),(2,5),(4,6)],[(0,1),(2,5),(3,6)]]
  exact close_transported_family_one h lit s hs hrange
    [(0,1),(1,3),(0,2),(2,4),(2,5),(3,6),(4,6),(5,6)] (by decide) hM (by decide)
    {6} {1,2,6} (by decide) (by decide) (by decide) (by decide)
    w (by decide) (by decide) (by decide) (PaperFour.WalkCompleteC6.walk_complete_c6 w rfl)
    (by decide) {2,3,4} [(4,6),(5,6)] (by decide) (by decide)
    ⟨(0,1), by decide, (5,6), by decide, by decide⟩
    (by decide) (by decide)
    (fun q hq => (PaperFour.CompletionC6.completion_c6 q hq).2)

#print axioms close_c1
#print axioms close_c2
#print axioms close_c3
#print axioms close_c4
#print axioms close_c5
#print axioms close_c6

end PaperFour.DenseCloseFamilyOne
