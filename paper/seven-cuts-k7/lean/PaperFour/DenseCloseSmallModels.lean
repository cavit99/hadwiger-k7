import PaperFour.DenseLiterature
import PaperFour.HeptTransportCase
import PaperFour.CriticalSixRoutedTwoSetsFromLiterature
import PaperFour.CriticalSixNoSevenAtCut
import PaperFour.FourRootApply
import PaperFour.CoverTA
import PaperFour.CoverTB
import PaperFour.CoverTC
import PaperFour.CoverTD
import PaperFour.AssembleTA
import PaperFour.AssembleTB
import PaperFour.AssembleTC
import PaperFour.AssembleTD
import PaperFour.CriterionTA
import PaperFour.CriterionTB
import PaperFour.CriterionTBPrime
import PaperFour.CriterionTC
import PaperFour.CriterionTD
import PaperFour.CriterionTDPrime

namespace PaperFour.DenseCloseSmallModels
open C21 C21.Graph Finset

private theorem routed_one_side_for_hept {G : Graph} {T X Y : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T X Y)
    (lit : PaperFour.RouteLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (U : Finset (Fin G.n)) (hUT : U ⊆ T) (hUcard : U.card = 4)
    (p : Fin G.n → Bool)
    (hp : ∀ x ∈ U, ∀ y ∈ U, G.graph.Adj x y → p x ≠ p y) :
    ∃ (M : Fin 7 → Finset (Fin G.n)) (H L : Finset (Fin G.n)),
      (∀ i, s i ∈ M i ∧ M i ⊆ insert (s i) X ∧ (s i ∈ U → M i = {s i})) ∧
      (∀ i j, i ≠ j → Disjoint (M i) (M j)) ∧
      (∀ i, ∀ u ∈ M i, ∀ v ∈ M i, Within G.graph (fun z => z ∈ M i) u v) ∧
      H ⊆ X ∧ L ⊆ X ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧
      (∀ u ∈ H, ∀ v ∈ H, Within G.graph (fun z => z ∈ H) u v) ∧
      (∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v) ∧
      (∃ a ∈ H, ∃ b ∈ L, G.graph.Adj a b) ∧
      (∀ i, Disjoint (M i) H ∧ Disjoint (M i) L) ∧
      (∀ i, (∃ a ∈ M i, ∃ b ∈ H, G.graph.Adj a b) ∨ (∃ a ∈ M i, ∃ b ∈ L, G.graph.Adj a b)) ∧
      (∀ i, s i ∉ U → (∃ a ∈ M i, ∃ b ∈ H, G.graph.Adj a b) ∧
        (∃ a ∈ M i, ∃ b ∈ L, G.graph.Adj a b)) := by
  let Q : Finset (Fin G.n) := T \ U
  have hQT : Q ⊆ T := Finset.sdiff_subset
  have hQcard : Q.card = 3 := by
    rw [Finset.card_sdiff_of_subset hUT, h.card, hUcard]
  have hTQ : T \ Q = U := Finset.sdiff_sdiff_eq_self hUT
  have hp' : ∀ x ∈ T \ Q, ∀ y ∈ T \ Q, G.graph.Adj x y → p x ≠ p y := by
    simpa [hTQ] using hp
  obtain ⟨H, L, M, hHX, hLX, hHne, hLne, hHLdisj, hHconn, hLconn, hHLtouch,
      hMbag, hMdisj, hMboth, hMeither⟩ :=
    PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
      G T X Y Q p h.crit h.conn h.card h.sep (le_trans (by decide) h.cardA) h.nonemptyB h.part
      hQT hQcard hp' lit.web lit.euler lit.four lit.rst
  have hsT (i : Fin 7) : s i ∈ T := (hrange (s i)).mpr ⟨i, rfl⟩
  refine ⟨fun i => M (s i), H, L, ?_, ?_, ?_, hHX, hLX, hHne, hLne, hHLdisj, hHconn, hLconn,
    hHLtouch, ?_, ?_, ?_⟩
  · intro i
    obtain ⟨hmem, hsub, hfix, _, _, _⟩ := hMbag (s i) (hsT i)
    exact ⟨hmem, hsub, fun hiU => hfix (hTQ.symm ▸ hiU)⟩
  · intro i j hij
    exact hMdisj (s i) (hsT i) (s j) (hsT j) (hs.ne hij)
  · intro i
    exact (hMbag (s i) (hsT i)).2.2.2.1
  · intro i
    obtain ⟨_, _, _, _, hdisH, hdisL⟩ := hMbag (s i) (hsT i)
    exact ⟨hdisH, hdisL⟩
  · intro i
    classical
    by_cases hiU : s i ∈ U
    · exact hMeither (s i) (hTQ.symm ▸ hiU)
    · exact Or.inl (hMboth (s i) (Finset.mem_sdiff.mpr ⟨hsT i, hiU⟩)).1
  · intro i hiU
    exact hMboth (s i) (Finset.mem_sdiff.mpr ⟨hsT i, hiU⟩)

theorem close_c7_cycle {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hC7 : ∀ i j : Fin 7, G.graphᶜ.Adj (s i) (s j) ↔ i + 1 = j ∨ j + 1 = i) :
    False := by
  have hminor : C21.IsMinor (⊤ : SimpleGraph (Fin 7)) G.graph := by
    refine PaperFour.HeptTransportCase.hept_transport_case G T s A B
      ⟨h.sep, h.cardA, h.cardB, h.part, h.connA, h.connB, h.hitA, h.hitB⟩
      hs hrange hC7 ?_
    rintro U hUT hUcard ⟨p, hp⟩
    exact ⟨routed_one_side_for_hept h lit.route s hs hrange U hUT hUcard p hp,
      routed_one_side_for_hept h.swap lit.route s hs hrange U hUT hUcard p hp⟩
  exact PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut
    G T h.crit h.card h.cut hminor

/-! ### Shared 9-bag builder and contact checker for `TA, TB, TB', TC, TD, TD'` -/

private def containsSym (E : List (Fin 7 × Fin 7)) (i j : Fin 7) : Bool :=
  E.contains (i, j) || E.contains (j, i)

private def validEdge (E : List (Fin 7 × Fin 7)) (D W I R : List (Fin 7))
    (e : Fin 9 × Fin 9) : Bool :=
  if h1 : e.1.val < 7 then
    let i : Fin 7 := ⟨e.1.val, h1⟩
    if h2 : e.2.val < 7 then
      let j : Fin 7 := ⟨e.2.val, h2⟩
      decide (i ≠ j) && (!containsSym E i j || (R.contains i && R.contains j))
    else if e.2.val = 7 then
      D.contains i || (W.contains i && I.contains i)
    else
      D.contains i || (W.contains i && !I.contains i)
  else if e.1.val = 7 && e.2.val = 8 then
    true
  else if e.1.val = 8 && e.2.val = 7 then
    true
  else
    false

private theorem within_union_of_mem_inter {G : Graph} {P Q : Finset (Fin G.n)} {r : Fin G.n}
    (hrP : r ∈ P) (hrQ : r ∈ Q)
    (hP : ∀ x ∈ P, ∀ y ∈ P, Within G.graph (fun z => z ∈ P) x y)
    (hQ : ∀ x ∈ Q, ∀ y ∈ Q, Within G.graph (fun z => z ∈ Q) x y) :
    ∀ x ∈ P ∪ Q, ∀ y ∈ P ∪ Q, Within G.graph (fun z => z ∈ P ∪ Q) x y := by
  have toRoot : ∀ x ∈ P ∪ Q, Within G.graph (fun z => z ∈ P ∪ Q) x r := by
    intro x hx
    rcases Finset.mem_union.mp hx with hxP | hxQ
    · exact (hP x hxP r hrP).mono (fun _ hz => Finset.mem_union_left _ hz)
    · exact (hQ x hxQ r hrQ).mono (fun _ hz => Finset.mem_union_right _ hz)
  intro x hx y hy
  exact (toRoot x hx).trans (toRoot y hy).reverse

private theorem routed_two_sets_for_D {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.RouteLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (D W col : List (Fin 7))
    (hDcard : D.toFinset.card = 3)
    (hDW : ∀ i : Fin 7, i ∈ W ↔ i ∉ D)
    (hNonEdge : ∀ i ∈ W, ∀ j ∈ W, i ≠ j → col.contains i = col.contains j →
      ¬ G.graph.Adj (s i) (s j)) :
    let Q := D.toFinset.image s
    ∃ (H L : Finset (Fin G.n)) (M : Fin G.n → Finset (Fin G.n)),
      H ⊆ A ∧ L ⊆ A ∧ H.Nonempty ∧ L.Nonempty ∧ Disjoint H L ∧
      (∀ u ∈ H, ∀ v ∈ H, Within G.graph (fun z => z ∈ H) u v) ∧
      (∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v) ∧
      (∃ a ∈ H, ∃ b ∈ L, G.graph.Adj a b) ∧
      (∀ w ∈ T, w ∈ M w ∧ M w ⊆ insert w A ∧ (w ∈ T \ Q → M w = {w}) ∧
        (∀ u ∈ M w, ∀ v ∈ M w, Within G.graph (fun z => z ∈ M w) u v) ∧
        Disjoint (M w) H ∧ Disjoint (M w) L) ∧
      (∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → Disjoint (M w) (M w')) ∧
      (∀ w ∈ Q, (∃ a ∈ M w, ∃ b ∈ H, G.graph.Adj a b) ∧ (∃ a ∈ M w, ∃ b ∈ L, G.graph.Adj a b)) ∧
      (∀ w ∈ T \ Q, (∃ a ∈ M w, ∃ b ∈ H, G.graph.Adj a b) ∨
        (∃ a ∈ M w, ∃ b ∈ L, G.graph.Adj a b)) := by
  let Q : Finset (Fin G.n) := D.toFinset.image s
  let p : Fin G.n → Bool := fun x =>
    @decide (∃ k : Fin 7, col.contains k = true ∧ s k = x) (Classical.propDecidable _)
  have hQT : Q ⊆ T := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (hrange _).mpr ⟨i, rfl⟩
  have hQcard : Q.card = 3 := by
    rw [Finset.card_image_of_injective _ hs, hDcard]
  have hp_eval (i : Fin 7) : p (s i) = col.contains i := by
    apply Bool.eq_iff_iff.mpr
    simp only [p, decide_eq_true_eq]
    constructor
    · rintro ⟨k, hk, hki⟩
      rw [← hs hki]
      exact hk
    · intro hi
      exact ⟨i, hi, rfl⟩
  have hp : ∀ x ∈ T \ Q, ∀ y ∈ T \ Q, G.graph.Adj x y → p x ≠ p y := by
    intro x hx y hy hxy hpeq
    rcases Finset.mem_sdiff.mp hx with ⟨hxT, hxQ⟩
    rcases Finset.mem_sdiff.mp hy with ⟨hyT, hyQ⟩
    obtain ⟨i, rfl⟩ := (hrange x).mp hxT
    obtain ⟨j, rfl⟩ := (hrange y).mp hyT
    have hiD : i ∉ D := fun hi => hxQ (Finset.mem_image.mpr ⟨i, List.mem_toFinset.mpr hi, rfl⟩)
    have hjD : j ∉ D := fun hj => hyQ (Finset.mem_image.mpr ⟨j, List.mem_toFinset.mpr hj, rfl⟩)
    have hiW : i ∈ W := (hDW i).mpr hiD
    have hjW : j ∈ W := (hDW j).mpr hjD
    have hij : i ≠ j := fun hEq => G.graph.ne_of_adj hxy (congrArg s hEq)
    rw [hp_eval i, hp_eval j] at hpeq
    exact hNonEdge i hiW j hjW hij hpeq hxy
  exact PaperFour.CriticalSixRoutedTwoSetsFromLiterature.critical_six_routed_two_sets_from_literature
    G T A B Q p h.crit h.conn h.card h.sep (le_trans (by decide) h.cardA) h.nonemptyB h.part
    hQT hQcard hp lit.web lit.euler lit.four lit.rst

private theorem build_bags_and_edges {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (E : List (Fin 7 × Fin 7))
    (hEdge : ∀ i j : Fin 7, i ≠ j → containsSym E i j = false → G.graph.Adj (s i) (s j))
    (D W I R : List (Fin 7))
    (hWD : ∀ x ∈ W, x ∉ D)
    {H L : Finset (Fin G.n)} {M : Fin G.n → Finset (Fin G.n)}
    (hHA : H ⊆ A) (hLA : L ⊆ A) (hHne : H.Nonempty) (hLne : L.Nonempty) (hHLdisj : Disjoint H L)
    (hHconn : ∀ u ∈ H, ∀ v ∈ H, Within G.graph (fun z => z ∈ H) u v)
    (hLconn : ∀ u ∈ L, ∀ v ∈ L, Within G.graph (fun z => z ∈ L) u v)
    (hHLtouch : ∃ a ∈ H, ∃ b ∈ L, G.graph.Adj a b)
    (hMbag : ∀ w ∈ T, w ∈ M w ∧ M w ⊆ insert w A ∧
      (w ∈ T \ D.toFinset.image s → M w = {w}) ∧
      (∀ u ∈ M w, ∀ v ∈ M w, Within G.graph (fun z => z ∈ M w) u v) ∧
      Disjoint (M w) H ∧ Disjoint (M w) L)
    (hMdisj : ∀ w ∈ T, ∀ w' ∈ T, w ≠ w' → Disjoint (M w) (M w'))
    (hMboth : ∀ w ∈ D.toFinset.image s,
      (∃ a ∈ M w, ∃ b ∈ H, G.graph.Adj a b) ∧ (∃ a ∈ M w, ∃ b ∈ L, G.graph.Adj a b))
    (hMeither : ∀ w ∈ T \ D.toFinset.image s,
      (∃ a ∈ M w, ∃ b ∈ H, G.graph.Adj a b) ∨ (∃ a ∈ M w, ∃ b ∈ L, G.graph.Adj a b))
    (f : Fin 7 → Bool)
    (hf : ∀ x : Fin 7, f x = true ↔ ∃ a ∈ M (s x), ∃ b ∈ H, G.graph.Adj a b)
    (c : Bool)
    (hI : ∀ x ∈ W, f x = c ↔ x ∈ I)
    (hR : ∃ N : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph,
      (∀ i : ↥R.toFinset, N.bag i (s i.val)) ∧
      (∀ (i : ↥R.toFinset) (x : Fin G.n), N.bag i x → x ∈ B ∪ R.toFinset.image s)) :
    ∃ Bags : Fin 9 → Finset (Fin G.n),
      (∀ i, (Bags i).Nonempty) ∧
      (∀ i, ∀ x ∈ Bags i, ∀ y ∈ Bags i, Within G.graph (fun v => v ∈ Bags i) x y) ∧
      (∀ i j, i ≠ j → Disjoint (Bags i) (Bags j)) ∧
      (∀ e : Fin 9 × Fin 9, validEdge E D W I R e = true →
        ∃ a ∈ Bags e.1, ∃ b ∈ Bags e.2, G.graph.Adj a b) := by
  classical
  obtain ⟨N, hNroot, hNsub⟩ := hR
  have hsT (k : Fin 7) : s k ∈ T := (hrange (s k)).mpr ⟨k, rfl⟩
  have hAT := h.disjointA
  have hBT := h.disjointB
  have hAB := h.sep.1
  let bagN : ↥R.toFinset → Finset (Fin G.n) := fun i => Finset.univ.filter (fun x => N.bag i x)
  have hbagN_mem (i : ↥R.toFinset) (x : Fin G.n) : x ∈ bagN i ↔ N.bag i x := by
    simp [bagN]
  have hbagN_root (i : ↥R.toFinset) : s i.val ∈ bagN i := (hbagN_mem i _).mpr (hNroot i)
  have hbagN_sub (i : ↥R.toFinset) : bagN i ⊆ insert (s i.val) B := by
    intro x hx
    have hNx : N.bag i x := (hbagN_mem i x).mp hx
    rcases Finset.mem_union.mp (hNsub i x hNx) with hxB | hxImg
    · exact Finset.mem_insert_of_mem hxB
    · rcases Finset.mem_image.mp hxImg with ⟨j, hjR, rfl⟩
      have heq : i = ⟨j, hjR⟩ := N.exclusive hNx (hNroot ⟨j, hjR⟩)
      rw [heq]
      exact Finset.mem_insert_self _ _
  have hbagN_conn (i : ↥R.toFinset) :
      ∀ x ∈ bagN i, ∀ y ∈ bagN i, Within G.graph (fun z => z ∈ bagN i) x y := by
    intro x hx y hy
    exact (N.connected ((hbagN_mem i x).mp hx) ((hbagN_mem i y).mp hy)).mono
      (fun _ hz => (hbagN_mem i _).mpr hz)
  have hbagN_disj (i j : ↥R.toFinset) (hij : i ≠ j) : Disjoint (bagN i) (bagN j) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxi hxj
    exact hij (N.exclusive ((hbagN_mem i x).mp hxi) ((hbagN_mem j x).mp hxj))
  let Qbag : Fin 7 → Finset (Fin G.n) := fun k =>
    if hk : k ∈ R.toFinset then bagN ⟨k, hk⟩ else {s k}
  have hQbag_root (k : Fin 7) : s k ∈ Qbag k := by
    dsimp only [Qbag]
    split_ifs with hk
    · exact hbagN_root ⟨k, hk⟩
    · exact Finset.mem_singleton_self _
  have hQbag_sub (k : Fin 7) : Qbag k ⊆ insert (s k) B := by
    dsimp only [Qbag]
    split_ifs with hk
    · exact hbagN_sub ⟨k, hk⟩
    · intro x hx
      rw [Finset.mem_singleton.mp hx]
      exact Finset.mem_insert_self _ _
  have hQbag_conn (k : Fin 7) :
      ∀ x ∈ Qbag k, ∀ y ∈ Qbag k, Within G.graph (fun z => z ∈ Qbag k) x y := by
    dsimp only [Qbag]
    split_ifs with hk
    · exact hbagN_conn ⟨k, hk⟩
    · intro x hx y hy
      rw [Finset.mem_singleton.mp hx, Finset.mem_singleton.mp hy]
      exact .refl (Finset.mem_singleton_self _)
  have hQbag_disj (k1 k2 : Fin 7) (hne : k1 ≠ k2) : Disjoint (Qbag k1) (Qbag k2) := by
    dsimp only [Qbag]
    by_cases h1 : k1 ∈ R.toFinset
    · by_cases h2 : k2 ∈ R.toFinset
      · simp only [h1, h2, ↓reduceDIte]
        exact hbagN_disj ⟨k1, h1⟩ ⟨k2, h2⟩ (fun hEq => hne (congrArg Subtype.val hEq))
      · simp only [h1, h2, ↓reduceDIte]
        refine Finset.disjoint_right.mpr ?_
        intro x hx2 hx1
        rw [Finset.mem_singleton.mp hx2] at hx1
        rcases Finset.mem_insert.mp (hbagN_sub ⟨k1, h1⟩ hx1) with hEq | hxB
        · exact hne (hs hEq.symm)
        · exact Finset.disjoint_left.mp hBT hxB (hsT k2)
    · by_cases h2 : k2 ∈ R.toFinset
      · simp only [h1, h2, ↓reduceDIte]
        refine Finset.disjoint_left.mpr ?_
        intro x hx1 hx2
        rw [Finset.mem_singleton.mp hx1] at hx2
        rcases Finset.mem_insert.mp (hbagN_sub ⟨k2, h2⟩ hx2) with hEq | hxB
        · exact hne (hs hEq)
        · exact Finset.disjoint_left.mp hBT hxB (hsT k1)
      · simp only [h1, h2, ↓reduceDIte]
        exact Finset.disjoint_singleton.mpr (hs.ne hne)
  have hMQ_disj (k1 k2 : Fin 7) (hne : k1 ≠ k2) : Disjoint (M (s k1)) (Qbag k2) := by
    refine Finset.disjoint_left.mpr ?_
    intro x hx1 hx2
    have hxA := (hMbag (s k1) (hsT k1)).2.1 hx1
    have hxB := hQbag_sub k2 hx2
    rcases Finset.mem_insert.mp hxA with rfl | hxA'
    · rcases Finset.mem_insert.mp hxB with hEq | hxB'
      · exact hne (hs hEq)
      · exact Finset.disjoint_left.mp hBT hxB' (hsT k1)
    · rcases Finset.mem_insert.mp hxB with rfl | hxB'
      · exact Finset.disjoint_left.mp hAT hxA' (hsT k2)
      · exact Finset.disjoint_left.mp hAB hxA' hxB'
  have hQA_disj (k : Fin 7) {Z : Finset (Fin G.n)} (hZA : Z ⊆ A) : Disjoint (Qbag k) Z := by
    refine Finset.disjoint_left.mpr ?_
    intro x hxQ hxZ
    have hxA : x ∈ A := hZA hxZ
    rcases Finset.mem_insert.mp (hQbag_sub k hxQ) with rfl | hxB
    · exact Finset.disjoint_left.mp hAT hxA (hsT k)
    · exact Finset.disjoint_left.mp hAB hxA hxB
  let Bags : Fin 9 → Finset (Fin G.n) := fun i =>
    if hi : i.val < 7 then
      let k : Fin 7 := ⟨i.val, hi⟩
      M (s k) ∪ Qbag k
    else if i.val = 7 then
      if c then H else L
    else
      if c then L else H
  have hBags_lt {i : Fin 9} (hi : i.val < 7) :
      Bags i = M (s ⟨i.val, hi⟩) ∪ Qbag ⟨i.val, hi⟩ := by
    simp [Bags, hi]
  have hBags_7 {i : Fin 9} (hi : i.val = 7) : Bags i = if c then H else L := by
    simp [Bags, hi]
  have hBags_8 {i : Fin 9} (hi : i.val = 8) : Bags i = if c then L else H := by
    have hnot : ¬ i.val < 7 := by omega
    have hne7 : i.val ≠ 7 := by omega
    simp [Bags, hnot, hne7]
  have hBags_sub_A_78 {i : Fin 9} (hi : ¬ i.val < 7) : Bags i ⊆ A := by
    by_cases h7 : i.val = 7
    · rw [hBags_7 h7]; cases c
      · exact hLA
      · exact hHA
    · have h8 : i.val = 8 := by omega
      rw [hBags_8 h8]; cases c
      · exact hHA
      · exact hLA
  refine ⟨Bags, ?_, ?_, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < 7
    · rw [hBags_lt hi]
      exact ⟨s ⟨i.val, hi⟩, Finset.mem_union_left _ (hMbag _ (hsT _)).1⟩
    · by_cases h7 : i.val = 7
      · rw [hBags_7 h7]; cases c
        · exact hLne
        · exact hHne
      · have h8 : i.val = 8 := by omega
        rw [hBags_8 h8]; cases c
        · exact hHne
        · exact hLne
  · intro i
    by_cases hi : i.val < 7
    · rw [hBags_lt hi]
      let k : Fin 7 := ⟨i.val, hi⟩
      exact within_union_of_mem_inter (hMbag (s k) (hsT k)).1 (hQbag_root k)
        (hMbag (s k) (hsT k)).2.2.2.1 (hQbag_conn k)
    · by_cases h7 : i.val = 7
      · rw [hBags_7 h7]; cases c
        · exact hLconn
        · exact hHconn
      · have h8 : i.val = 8 := by omega
        rw [hBags_8 h8]; cases c
        · exact hHconn
        · exact hLconn
  · intro i j hij
    by_cases hi : i.val < 7
    · by_cases hj : j.val < 7
      · rw [hBags_lt hi, hBags_lt hj]
        let ki : Fin 7 := ⟨i.val, hi⟩
        let kj : Fin 7 := ⟨j.val, hj⟩
        have hne : ki ≠ kj := fun hEq => hij (Fin.ext (by simpa [ki, kj] using congrArg Fin.val hEq))
        refine Finset.disjoint_union_left.mpr ⟨?_, ?_⟩
        · exact Finset.disjoint_union_right.mpr
            ⟨hMdisj (s ki) (hsT ki) (s kj) (hsT kj) (hs.ne hne), hMQ_disj ki kj hne⟩
        · exact Finset.disjoint_union_right.mpr
            ⟨(hMQ_disj kj ki hne.symm).symm, hQbag_disj ki kj hne⟩
      · rw [hBags_lt hi]
        let ki : Fin 7 := ⟨i.val, hi⟩
        refine Finset.disjoint_union_left.mpr ⟨?_, hQA_disj ki (hBags_sub_A_78 hj)⟩
        by_cases h7 : j.val = 7
        · rw [hBags_7 h7]; cases c
          · exact (hMbag (s ki) (hsT ki)).2.2.2.2.2
          · exact (hMbag (s ki) (hsT ki)).2.2.2.2.1
        · have h8 : j.val = 8 := by omega
          rw [hBags_8 h8]; cases c
          · exact (hMbag (s ki) (hsT ki)).2.2.2.2.1
          · exact (hMbag (s ki) (hsT ki)).2.2.2.2.2
    · by_cases hj : j.val < 7
      · rw [hBags_lt hj]
        let kj : Fin 7 := ⟨j.val, hj⟩
        refine Finset.disjoint_union_right.mpr ⟨?_, (hQA_disj kj (hBags_sub_A_78 hi)).symm⟩
        by_cases h7 : i.val = 7
        · rw [hBags_7 h7]; cases c
          · exact (hMbag (s kj) (hsT kj)).2.2.2.2.2.symm
          · exact (hMbag (s kj) (hsT kj)).2.2.2.2.1.symm
        · have h8 : i.val = 8 := by omega
          rw [hBags_8 h8]; cases c
          · exact (hMbag (s kj) (hsT kj)).2.2.2.2.1.symm
          · exact (hMbag (s kj) (hsT kj)).2.2.2.2.2.symm
      · by_cases hi7 : i.val = 7
        · have hj8 : j.val = 8 := by
            have : i.val ≠ j.val := fun hEq => hij (Fin.ext hEq)
            omega
          rw [hBags_7 hi7, hBags_8 hj8]; cases c
          · exact hHLdisj.symm
          · exact hHLdisj
        · have hi8 : i.val = 8 := by omega
          have hj7 : j.val = 7 := by
            have : i.val ≠ j.val := fun hEq => hij (Fin.ext hEq)
            omega
          rw [hBags_8 hi8, hBags_7 hj7]; cases c
          · exact hHLdisj
          · exact hHLdisj.symm
  · intro e hv
    have touchBags7 {k : Fin 7} (hcond : D.contains k = true ∨ (W.contains k = true ∧ I.contains k = true)) :
        ∃ a ∈ M (s k), ∃ b ∈ (if c then H else L), G.graph.Adj a b := by
      rcases hcond with hkD | ⟨hkW, hkI⟩
      · have hmemQ : s k ∈ D.toFinset.image s :=
          Finset.mem_image.mpr ⟨k, List.mem_toFinset.mpr (List.contains_iff_mem.mp hkD), rfl⟩
        obtain ⟨hH, hL⟩ := hMboth (s k) hmemQ
        cases c <;> simpa using (by assumption)
      · have hkW' : k ∈ W := List.contains_iff_mem.mp hkW
        have hkI' : k ∈ I := List.contains_iff_mem.mp hkI
        have hfc : f k = c := (hI k hkW').mpr hkI'
        cases hc : c with
        | true =>
          rw [hc] at hfc
          simpa using ((hf k).mp hfc)
        | false =>
          rw [hc] at hfc
          have hnoH : ¬ (∃ a ∈ M (s k), ∃ b ∈ H, G.graph.Adj a b) := by
            intro hH
            have ht := (hf k).mpr hH
            rw [hfc] at ht
            cases ht
          have hnotQ : s k ∈ T \ D.toFinset.image s := by
            refine Finset.mem_sdiff.mpr ⟨hsT k, ?_⟩
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨k', hk', hEq⟩
            have hkk' : k' = k := hs hEq
            rw [hkk'] at hk'
            exact hWD k hkW' (List.mem_toFinset.mp hk')
          rcases hMeither (s k) hnotQ with hH | hL
          · exact (hnoH hH).elim
          · simpa using hL
    have touchBags8 {k : Fin 7} (hcond : D.contains k = true ∨ (W.contains k = true ∧ (!I.contains k) = true)) :
        ∃ a ∈ M (s k), ∃ b ∈ (if c then L else H), G.graph.Adj a b := by
      rcases hcond with hkD | ⟨hkW, hkI⟩
      · have hmemQ : s k ∈ D.toFinset.image s :=
          Finset.mem_image.mpr ⟨k, List.mem_toFinset.mpr (List.contains_iff_mem.mp hkD), rfl⟩
        obtain ⟨hH, hL⟩ := hMboth (s k) hmemQ
        cases c <;> simpa using (by assumption)
      · have hkW' : k ∈ W := List.contains_iff_mem.mp hkW
        have hkI' : k ∉ I := by
          intro hmem
          have hct : I.contains k = true := List.contains_iff_mem.mpr hmem
          rw [hct] at hkI
          cases hkI
        have hfc : f k ≠ c := fun hEq => hkI' ((hI k hkW').mp hEq)
        cases hc : c with
        | true =>
          rw [hc] at hfc
          have hnoH : ¬ (∃ a ∈ M (s k), ∃ b ∈ H, G.graph.Adj a b) := fun hH => hfc ((hf k).mpr hH)
          have hnotQ : s k ∈ T \ D.toFinset.image s := by
            refine Finset.mem_sdiff.mpr ⟨hsT k, ?_⟩
            intro hmem
            rcases Finset.mem_image.mp hmem with ⟨k', hk', hEq⟩
            have hkk' : k' = k := hs hEq
            rw [hkk'] at hk'
            exact hWD k hkW' (List.mem_toFinset.mp hk')
          rcases hMeither (s k) hnotQ with hH | hL
          · exact (hnoH hH).elim
          · simpa using hL
        | false =>
          rw [hc] at hfc
          have hft : f k = true := by
            cases hfk : f k with
            | true => rfl
            | false => exact (hfc hfk).elim
          simpa using ((hf k).mp hft)
    unfold validEdge at hv
    split_ifs at hv with h1 h2 h2eq7 h78 h87
    · rw [hBags_lt h1, hBags_lt h2]
      let k1 : Fin 7 := ⟨e.1.val, h1⟩
      let k2 : Fin 7 := ⟨e.2.val, h2⟩
      simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hv
      rcases hv with ⟨hne, hnoE | ⟨hk1R, hk2R⟩⟩
      · exact ⟨s k1, Finset.mem_union_left _ (hMbag _ (hsT k1)).1,
          s k2, Finset.mem_union_left _ (hMbag _ (hsT k2)).1, hEdge k1 k2 hne hnoE⟩
      · have hk1 : k1 ∈ R.toFinset := List.mem_toFinset.mpr (List.contains_iff_mem.mp hk1R)
        have hk2 : k2 ∈ R.toFinset := List.mem_toFinset.mpr (List.contains_iff_mem.mp hk2R)
        have hsub_ne : (⟨k1, hk1⟩ : ↥R.toFinset) ≠ ⟨k2, hk2⟩ :=
          fun hEq => hne (congrArg Subtype.val hEq)
        obtain ⟨a, b, ha, hb, hab⟩ := N.contact (i := ⟨k1, hk1⟩) (j := ⟨k2, hk2⟩) hsub_ne
        refine ⟨a, Finset.mem_union_right _ ?_, b, Finset.mem_union_right _ ?_, hab⟩
        · change a ∈ Qbag k1; simp only [Qbag, hk1, ↓reduceDIte, hbagN_mem]; exact ha
        · change b ∈ Qbag k2; simp only [Qbag, hk2, ↓reduceDIte, hbagN_mem]; exact hb
    · rw [hBags_lt h1, hBags_7 h2eq7]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hv
      obtain ⟨a, ha, b, hb, hab⟩ := touchBags7 (k := ⟨e.1.val, h1⟩) hv
      exact ⟨a, Finset.mem_union_left _ ha, b, hb, hab⟩
    · have h2eq8 : e.2.val = 8 := by omega
      rw [hBags_lt h1, hBags_8 h2eq8]
      simp only [Bool.or_eq_true, Bool.and_eq_true] at hv
      obtain ⟨a, ha, b, hb, hab⟩ := touchBags8 (k := ⟨e.1.val, h1⟩) hv
      exact ⟨a, Finset.mem_union_left _ ha, b, hb, hab⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h78
      rw [hBags_7 h78.1, hBags_8 h78.2]
      obtain ⟨a, ha, b, hb, hab⟩ := hHLtouch
      cases c
      · exact ⟨b, hb, a, ha, hab.symm⟩
      · exact ⟨a, ha, b, hb, hab⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at h87
      rw [hBags_8 h87.1, hBags_7 h87.2]
      obtain ⟨a, ha, b, hb, hab⟩ := hHLtouch
      cases c
      · exact ⟨a, ha, b, hb, hab⟩
      · exact ⟨b, hb, a, ha, hab.symm⟩

private def rootedB (G : Graph) (s : Fin 7 → Fin G.n) (B : Finset (Fin G.n)) (R : List (Fin 7)) : Prop :=
  ∃ N : C21.Model (⊤ : SimpleGraph (↥R.toFinset)) G.graph,
    (∀ i : ↥R.toFinset, N.bag i (s i.val)) ∧
    (∀ (i : ↥R.toFinset) (x : Fin G.n), N.bag i x → x ∈ B ∪ R.toFinset.image s)

private theorem rooted_criterion_B {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.RouteLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (f : Fin 7 → Fin 7 → Bool)
    (hf : ∀ i j : Fin 7, i ≠ j → (f i j = true ↔ ¬ G.graph.Adj (s i) (s j))) :
    ∀ a b c d i j k : Fin 7, let R := [a,b,c,d];
      [a,b,c,d,i,j,k].Nodup →
      ((f a b = false ∧ f c d = false) ∨ (f a c = false ∧ f b d = false) ∨ (f a d = false ∧ f b c = false)) →
      ((f a b = true → f c d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a c = true ∨ f a d = true ∨ f b c = true ∨ f b d = true))) ∧
       (f a c = true → f b d = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a d = true ∨ f c b = true ∨ f c d = true))) ∧
       (f a d = true → f b c = true → (f i j = true ∧ R.any (f k) = true) ∨ (f i k = true ∧ R.any (f j) = true) ∨ (f j k = true ∧ R.any (f i) = true) ∨ ((f i j = true ∨ f i k = true ∨ f j k = true) ∧ (f a b = true ∨ f a c = true ∨ f d b = true ∨ f d c = true)))) →
      rootedB G s B R := by
  have hgood := PaperFour.DenseLiterature.dense_root_table_good_one_side h.swap lit s f hs hrange hf
  exact PaperFour.FourRootApply.four_root_apply G s B hs
    (fun i hi => Finset.disjoint_left.mp h.disjointB hi ((hrange (s i)).mpr ⟨i, rfl⟩))
    h.connB
    (fun i => by
      obtain ⟨y, hyB, hyadj⟩ := h.hitB (s i) ((hrange (s i)).mpr ⟨i, rfl⟩)
      exact ⟨y, hyB, hyadj.symm⟩)
    f hf hgood.1 hgood.2

private theorem edge_of_hM {G : Graph} {s : Fin 7 → Fin G.n} {E : List (Fin 7 × Fin 7)}
    (hM : ∀ i j : Fin 7, i ≠ j → (containsSym E i j = true ↔ ¬ G.graph.Adj (s i) (s j))) :
    ∀ i j : Fin 7, i ≠ j → containsSym E i j = false → G.graph.Adj (s i) (s j) := by
  intro i j hij hfalse
  by_contra hna
  have ht := (hM i j hij).mpr hna
  rw [hfalse] at ht
  cases ht

private def swap12 (i : Fin 7) : Fin 7 :=
  if i = 1 then 2 else if i = 2 then 1 else i

private theorem swap12_invol (i : Fin 7) : swap12 (swap12 i) = i := by
  fin_cases i <;> rfl

private theorem swap12_inj : Function.Injective swap12 :=
  Function.Involutive.injective swap12_invol

/-! ### Explicit models `TA`, `TB`, `TB'`, `TC`, `TD`, `TD'` -/

theorem close_ta {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(1,4),(1,5),(2,3),(2,4),(2,5),(3,6),(4,6),(5,6)]
  have hM' : ∀ i j : Fin 7, i ≠ j → (containsSym E i j = true ↔ ¬ G.graph.Adj (s i) (s j)) := hM
  have hEdge := edge_of_hM hM'
  have hcrit := rooted_criterion_B h lit.route s hs hrange (containsSym E) hM'
  obtain ⟨c1, c2, c3, c4⟩ := PaperFour.CriterionTA.criterion_ta
  have hR1 : rootedB G s B [1,4,5,6] :=
    hcrit 1 4 5 6 0 2 3 (by decide) (Or.inr (Or.inr ⟨c1.1, c1.2.1⟩)) c1.2.2
  have hR2 : rootedB G s B [1,3,5,6] :=
    hcrit 1 3 5 6 0 2 4 (by decide) (Or.inr (Or.inr ⟨c2.1, c2.2.1⟩)) c2.2.2
  have hR3 : rootedB G s B [2,3,4,6] :=
    hcrit 2 3 4 6 0 1 5 (by decide) (Or.inr (Or.inr ⟨c3.1, c3.2.1⟩)) c3.2.2
  have hR4 : rootedB G s B [2,3,5,6] :=
    hcrit 2 3 5 6 0 1 4 (by decide) (Or.inr (Or.inr ⟨c4.1, c4.2.1⟩)) c4.2.2
  obtain ⟨H, L, M, hHA, hLA, hHne, hLne, hHLdisj, hHconn, hLconn, hHLtouch,
      hMbag, hMdisj, hMboth, hMeither⟩ :=
    routed_two_sets_for_D h lit.route s hs hrange [0,1,4] [2,3,5,6] [2,5]
      (by decide) (by decide)
      (fun i hi j hj hij hcol => (hM' i j hij).mp (by
        have hcheck : ∀ a ∈ ([2,3,5,6] : List (Fin 7)), ∀ b ∈ ([2,3,5,6] : List (Fin 7)),
            a ≠ b → ([2,5] : List (Fin 7)).contains a = ([2,5] : List (Fin 7)).contains b →
            containsSym E a b = true := by decide
        exact hcheck i hi j hj hij hcol))
  let f : Fin 7 → Bool := fun x =>
    @decide (∃ a ∈ M (s x), ∃ b ∈ H, G.graph.Adj a b) (Classical.propDecidable _)
  have hf : ∀ x : Fin 7, f x = true ↔ ∃ a ∈ M (s x), ∃ b ∈ H, G.graph.Adj a b := fun x => by
    simp [f]
  obtain ⟨c, hcov⟩ := PaperFour.CoverTA.cover_ta f
  have hno := PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T h.crit h.card h.cut
  have hbuild := fun (I R : List (Fin 7)) (hI : ∀ x ∈ ([2,3,5,6] : List (Fin 7)), f x = c ↔ x ∈ I)
      (hR : rootedB G s B R) =>
    build_bags_and_edges h s hs hrange E hEdge [0,1,4] [2,3,5,6] I R (by decide)
      hHA hLA hHne hLne hHLdisj hHconn hLconn hHLtouch hMbag hMdisj hMboth hMeither f hf c hI hR
  rcases hcov with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h1 hR1
    exact hno (PaperFour.AssembleTA.assemble_ta G Bags hne hconn hdisj f c
      (Or.inl ⟨h1, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h2 hR1
    exact hno (PaperFour.AssembleTA.assemble_ta G Bags hne hconn hdisj f c
      (Or.inr (Or.inl ⟨h2, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h3 hR2
    exact hno (PaperFour.AssembleTA.assemble_ta G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inl ⟨h3, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h4 hR2
    exact hno (PaperFour.AssembleTA.assemble_ta G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h5 hR3
    exact hno (PaperFour.AssembleTA.assemble_ta G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h6 hR3
    exact hno (PaperFour.AssembleTA.assemble_ta G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h7 hR3
    exact hno (PaperFour.AssembleTA.assemble_ta G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h8 hR4
    exact hno (PaperFour.AssembleTA.assemble_ta G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h9 hR4
    exact hno (PaperFour.AssembleTA.assemble_ta G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h9, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))))

private theorem close_tb_core {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.RouteLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hEdge : ∀ i j : Fin 7, i ≠ j →
      containsSym [(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] i j = false →
      G.graph.Adj (s i) (s j))
    (hNonEdge03 : ¬ G.graph.Adj (s 0) (s 3))
    (hNonEdge15 : ¬ G.graph.Adj (s 1) (s 5))
    (hR1 : rootedB G s B [0,2,4,6])
    (hR2 : rootedB G s B [2,3,5,6])
    (hR3 : rootedB G s B [2,4,5,6]) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  obtain ⟨H, L, M, hHA, hLA, hHne, hLne, hHLdisj, hHconn, hLconn, hHLtouch,
      hMbag, hMdisj, hMboth, hMeither⟩ :=
    routed_two_sets_for_D h lit s hs hrange [2,4,6] [0,1,3,5] [0,3]
      (by decide) (by decide)
      (fun i hi j hj hij hcol => by
        have hcase : (i = 0 ∧ j = 3) ∨ (i = 3 ∧ j = 0) ∨ (i = 1 ∧ j = 5) ∨ (i = 5 ∧ j = 1) := by
          revert i j hi hj hij hcol; decide
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hNonEdge03
        · exact fun hadj => hNonEdge03 hadj.symm
        · exact hNonEdge15
        · exact fun hadj => hNonEdge15 hadj.symm)
  let f : Fin 7 → Bool := fun x =>
    @decide (∃ a ∈ M (s x), ∃ b ∈ H, G.graph.Adj a b) (Classical.propDecidable _)
  have hf : ∀ x : Fin 7, f x = true ↔ ∃ a ∈ M (s x), ∃ b ∈ H, G.graph.Adj a b := fun x => by
    simp [f]
  obtain ⟨c, hcov⟩ := PaperFour.CoverTB.cover_tb f
  have hno := PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T h.crit h.card h.cut
  have hbuild := fun (I R : List (Fin 7)) (hI : ∀ x ∈ ([0,1,3,5] : List (Fin 7)), f x = c ↔ x ∈ I)
      (hR : rootedB G s B R) =>
    build_bags_and_edges h s hs hrange E hEdge [2,4,6] [0,1,3,5] I R (by decide)
      hHA hLA hHne hLne hHLdisj hHconn hLconn hHLtouch hMbag hMdisj hMboth hMeither f hf c hI hR
  rcases hcov with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h1 hR1
    exact hno (PaperFour.AssembleTB.assemble_tb G Bags hne hconn hdisj f c
      (Or.inl ⟨h1, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h2 hR1
    exact hno (PaperFour.AssembleTB.assemble_tb G Bags hne hconn hdisj f c
      (Or.inr (Or.inl ⟨h2, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h3 hR1
    exact hno (PaperFour.AssembleTB.assemble_tb G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inl ⟨h3, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h4 hR2
    exact hno (PaperFour.AssembleTB.assemble_tb G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h5 hR2
    exact hno (PaperFour.AssembleTB.assemble_tb G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h6 hR2
    exact hno (PaperFour.AssembleTB.assemble_tb G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h7 hR3
    exact hno (PaperFour.AssembleTB.assemble_tb G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h8 hR3
    exact hno (PaperFour.AssembleTB.assemble_tb G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h9 hR3
    exact hno (PaperFour.AssembleTB.assemble_tb G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h9, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))))

theorem close_tb {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  have hM' : ∀ i j : Fin 7, i ≠ j → (containsSym E i j = true ↔ ¬ G.graph.Adj (s i) (s j)) := hM
  have hcrit := rooted_criterion_B h lit.route s hs hrange (containsSym E) hM'
  obtain ⟨c1, c2, c3⟩ := PaperFour.CriterionTB.criterion_tb
  exact close_tb_core h lit.route s hs hrange (edge_of_hM hM')
    ((hM' 0 3 (by decide)).mp (by decide))
    ((hM' 1 5 (by decide)).mp (by decide))
    (hcrit 0 2 4 6 1 3 5 (by decide) (Or.inr (Or.inl ⟨c1.1, c1.2.1⟩)) c1.2.2)
    (hcrit 2 3 5 6 0 1 4 (by decide) (Or.inr (Or.inr ⟨c2.1, c2.2.1⟩)) c2.2.2)
    (hcrit 2 4 5 6 0 1 3 (by decide) (Or.inr (Or.inr ⟨c3.1, c3.2.1⟩)) c3.2.2)

theorem close_tb_prime {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let s' : Fin 7 → Fin G.n := fun i => s (swap12 i)
  have hs' : Function.Injective s' := hs.comp swap12_inj
  have hrange' : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s' i = x := by
    intro x
    rw [hrange]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨swap12 i, by simp [s', swap12_invol]⟩
    · rintro ⟨i, rfl⟩; exact ⟨swap12 i, rfl⟩
  let E_in : List (Fin 7 × Fin 7) := [(0,1),(0,3),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  let E' : List (Fin 7 × Fin 7) := [(0,2),(0,3),(1,4),(1,5),(2,5),(3,6),(4,6),(5,6)]
  let E_TB : List (Fin 7 × Fin 7) := [(0,2),(0,3),(1,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  have hrel : ∀ i j : Fin 7, i ≠ j →
      containsSym E' i j = containsSym E_in (swap12 i) (swap12 j) := by decide
  have hM' : ∀ i j : Fin 7, i ≠ j → (containsSym E' i j = true ↔ ¬ G.graph.Adj (s' i) (s' j)) := by
    intro i j hij
    rw [hrel i j hij]
    exact hM (swap12 i) (swap12 j) (swap12_inj.ne hij)
  have hsub : ∀ i j : Fin 7, containsSym E_TB i j = false → containsSym E' i j = false := by decide
  have hEdgeTB : ∀ i j : Fin 7, i ≠ j → containsSym E_TB i j = false → G.graph.Adj (s' i) (s' j) :=
    fun i j hij hfalse => edge_of_hM hM' i j hij (hsub i j hfalse)
  have hcrit := rooted_criterion_B h lit.route s' hs' hrange' (containsSym E') hM'
  obtain ⟨c1, c2, c3⟩ := PaperFour.CriterionTBPrime.criterion_tbprime
  exact close_tb_core h lit.route s' hs' hrange' hEdgeTB
    ((hM' 0 3 (by decide)).mp (by decide))
    ((hM' 1 5 (by decide)).mp (by decide))
    (hcrit 0 2 4 6 1 3 5 (by decide) (Or.inr (Or.inl ⟨c1.1, c1.2.1⟩)) c1.2.2)
    (hcrit 2 3 5 6 0 1 4 (by decide) (Or.inr (Or.inr ⟨c2.1, c2.2.1⟩)) c2.2.2)
    (hcrit 2 4 5 6 0 1 3 (by decide) (Or.inr (Or.inr ⟨c3.1, c3.2.1⟩)) c3.2.2)

theorem close_tc {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,2),(0,3),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)]
  have hM' : ∀ i j : Fin 7, i ≠ j → (containsSym E i j = true ↔ ¬ G.graph.Adj (s i) (s j)) := hM
  have hEdge := edge_of_hM hM'
  have hcrit := rooted_criterion_B h lit.route s hs hrange (containsSym E) hM'
  obtain ⟨c1, c2, c3⟩ := PaperFour.CriterionTC.criterion_tc
  have hR1 : rootedB G s B [0,2,3,6] :=
    hcrit 0 2 3 6 1 4 5 (by decide) (Or.inr (Or.inr ⟨c1.1, c1.2.1⟩)) c1.2.2
  have hR2 : rootedB G s B [2,3,5,6] :=
    hcrit 2 3 5 6 0 1 4 (by decide) (Or.inr (Or.inr ⟨c2.1, c2.2.1⟩)) c2.2.2
  have hR3 : rootedB G s B [2,4,5,6] :=
    hcrit 2 4 5 6 0 1 3 (by decide) (Or.inr (Or.inr ⟨c3.1, c3.2.1⟩)) c3.2.2
  obtain ⟨H, L, M, hHA, hLA, hHne, hLne, hHLdisj, hHconn, hLconn, hHLtouch,
      hMbag, hMdisj, hMboth, hMeither⟩ :=
    routed_two_sets_for_D h lit.route s hs hrange [2,3,6] [0,1,4,5] [0,4]
      (by decide) (by decide)
      (fun i hi j hj hij hcol => (hM' i j hij).mp (by
        have hcheck : ∀ a ∈ ([0,1,4,5] : List (Fin 7)), ∀ b ∈ ([0,1,4,5] : List (Fin 7)),
            a ≠ b → ([0,4] : List (Fin 7)).contains a = ([0,4] : List (Fin 7)).contains b →
            containsSym E a b = true := by decide
        exact hcheck i hi j hj hij hcol))
  let f : Fin 7 → Bool := fun x =>
    @decide (∃ a ∈ M (s x), ∃ b ∈ H, G.graph.Adj a b) (Classical.propDecidable _)
  have hf : ∀ x : Fin 7, f x = true ↔ ∃ a ∈ M (s x), ∃ b ∈ H, G.graph.Adj a b := fun x => by
    simp [f]
  obtain ⟨c, hcov⟩ := PaperFour.CoverTC.cover_tc f
  have hno := PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T h.crit h.card h.cut
  have hbuild := fun (I R : List (Fin 7)) (hI : ∀ x ∈ ([0,1,4,5] : List (Fin 7)), f x = c ↔ x ∈ I)
      (hR : rootedB G s B R) =>
    build_bags_and_edges h s hs hrange E hEdge [2,3,6] [0,1,4,5] I R (by decide)
      hHA hLA hHne hLne hHLdisj hHconn hLconn hHLtouch hMbag hMdisj hMboth hMeither f hf c hI hR
  rcases hcov with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9 | h10
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h1 hR1
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inl ⟨h1, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h2 hR1
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inr (Or.inl ⟨h2, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h3 hR1
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inl ⟨h3, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h4 hR2
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h5 hR2
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h6 hR2
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h7 hR2
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h8 hR3
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h9 hR3
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h9, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h10 hR3
    exact hno (PaperFour.AssembleTC.assemble_tc G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h10, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))))))

private theorem close_td_core {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.RouteLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hEdge : ∀ i j : Fin 7, i ≠ j →
      containsSym [(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] i j = false →
      G.graph.Adj (s i) (s j))
    (hNonEdge25 : ¬ G.graph.Adj (s 2) (s 5))
    (hNonEdge36 : ¬ G.graph.Adj (s 3) (s 6))
    (hR1 : rootedB G s B [0,1,4,6])
    (hR2 : rootedB G s B [0,1,2,5])
    (hR3 : rootedB G s B [2,4,5,6]) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  obtain ⟨H, L, M, hHA, hLA, hHne, hLne, hHLdisj, hHconn, hLconn, hHLtouch,
      hMbag, hMdisj, hMboth, hMeither⟩ :=
    routed_two_sets_for_D h lit s hs hrange [0,1,4] [2,3,5,6] [2,5]
      (by decide) (by decide)
      (fun i hi j hj hij hcol => by
        have hcase : (i = 2 ∧ j = 5) ∨ (i = 5 ∧ j = 2) ∨ (i = 3 ∧ j = 6) ∨ (i = 6 ∧ j = 3) := by
          revert i j hi hj hij hcol; decide
        rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hNonEdge25
        · exact fun hadj => hNonEdge25 hadj.symm
        · exact hNonEdge36
        · exact fun hadj => hNonEdge36 hadj.symm)
  let f : Fin 7 → Bool := fun x =>
    @decide (∃ a ∈ M (s x), ∃ b ∈ H, G.graph.Adj a b) (Classical.propDecidable _)
  have hf : ∀ x : Fin 7, f x = true ↔ ∃ a ∈ M (s x), ∃ b ∈ H, G.graph.Adj a b := fun x => by
    simp [f]
  obtain ⟨c, hcov⟩ := PaperFour.CoverTD.cover_td f
  have hno := PaperFour.CriticalSixNoSevenAtCut.critical_six_no_seven_at_cut G T h.crit h.card h.cut
  have hbuild := fun (I R : List (Fin 7)) (hI : ∀ x ∈ ([2,3,5,6] : List (Fin 7)), f x = c ↔ x ∈ I)
      (hR : rootedB G s B R) =>
    build_bags_and_edges h s hs hrange E hEdge [0,1,4] [2,3,5,6] I R (by decide)
      hHA hLA hHne hLne hHLdisj hHconn hLconn hHLtouch hMbag hMdisj hMboth hMeither f hf c hI hR
  rcases hcov with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h1 hR1
    exact hno (PaperFour.AssembleTD.assemble_td G Bags hne hconn hdisj f c
      (Or.inl ⟨h1, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h2 hR1
    exact hno (PaperFour.AssembleTD.assemble_td G Bags hne hconn hdisj f c
      (Or.inr (Or.inl ⟨h2, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h3 hR2
    exact hno (PaperFour.AssembleTD.assemble_td G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inl ⟨h3, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h4 hR2
    exact hno (PaperFour.AssembleTD.assemble_td G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inl ⟨h4, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h5 hR3
    exact hno (PaperFour.AssembleTD.assemble_td G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h5, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h6 hR3
    exact hno (PaperFour.AssembleTD.assemble_td G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h6, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h7 hR3
    exact hno (PaperFour.AssembleTD.assemble_td G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h7, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩))))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h8 hR3
    exact hno (PaperFour.AssembleTD.assemble_td G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h8, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))))
  · obtain ⟨Bags, hne, hconn, hdisj, hedges⟩ := hbuild _ _ h9 hR3
    exact hno (PaperFour.AssembleTD.assemble_td G Bags hne hconn hdisj f c
      (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h9, fun e he => hedges e (List.all_eq_true.mp (by decide) e he)⟩)))))))))

theorem close_td {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let E : List (Fin 7 × Fin 7) := [(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  have hM' : ∀ i j : Fin 7, i ≠ j → (containsSym E i j = true ↔ ¬ G.graph.Adj (s i) (s j)) := hM
  have hcrit := rooted_criterion_B h lit.route s hs hrange (containsSym E) hM'
  obtain ⟨c1, c2, c3⟩ := PaperFour.CriterionTD.criterion_td
  exact close_td_core h lit.route s hs hrange (edge_of_hM hM')
    ((hM' 2 5 (by decide)).mp (by decide))
    ((hM' 3 6 (by decide)).mp (by decide))
    (hcrit 0 1 4 6 2 3 5 (by decide) (Or.inr (Or.inr ⟨c1.1, c1.2.1⟩)) c1.2.2)
    (hcrit 0 1 2 5 3 4 6 (by decide) (Or.inr (Or.inr ⟨c2.1, c2.2.1⟩)) c2.2.2)
    (hcrit 2 4 5 6 0 1 3 (by decide) (Or.inr (Or.inr ⟨c3.1, c3.2.1⟩)) c3.2.2)

theorem close_td_prime {G : Graph} {T A B : Finset (Fin G.n)}
    (h : PaperFour.DenseLiterature.DenseCut G T A B)
    (lit : PaperFour.DenseLiterature.Literature G)
    (s : Fin 7 → Fin G.n) (hs : Function.Injective s)
    (hrange : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s i = x)
    (hM : ∀ i j : Fin 7, i ≠ j →
      ((([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (i, j) ||
        ([(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)] : List (Fin 7 × Fin 7)).contains (j, i)) = true ↔
        ¬ G.graph.Adj (s i) (s j))) :
    False := by
  let s' : Fin 7 → Fin G.n := fun i => s (swap12 i)
  have hs' : Function.Injective s' := hs.comp swap12_inj
  have hrange' : ∀ x, x ∈ T ↔ ∃ i : Fin 7, s' i = x := by
    intro x
    rw [hrange]
    constructor
    · rintro ⟨i, rfl⟩; exact ⟨swap12 i, by simp [s', swap12_invol]⟩
    · rintro ⟨i, rfl⟩; exact ⟨swap12 i, rfl⟩
  let E_in : List (Fin 7 × Fin 7) := [(0,2),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)]
  let E' : List (Fin 7 × Fin 7) := [(0,1),(0,4),(1,5),(2,5),(3,6),(4,6),(5,6)]
  let E_TD : List (Fin 7 × Fin 7) := [(0,1),(0,4),(1,5),(2,4),(2,5),(3,6),(4,6),(5,6)]
  have hrel : ∀ i j : Fin 7, i ≠ j →
      containsSym E' i j = containsSym E_in (swap12 i) (swap12 j) := by decide
  have hM' : ∀ i j : Fin 7, i ≠ j → (containsSym E' i j = true ↔ ¬ G.graph.Adj (s' i) (s' j)) := by
    intro i j hij
    rw [hrel i j hij]
    exact hM (swap12 i) (swap12 j) (swap12_inj.ne hij)
  have hsub : ∀ i j : Fin 7, containsSym E_TD i j = false → containsSym E' i j = false := by decide
  have hEdgeTD : ∀ i j : Fin 7, i ≠ j → containsSym E_TD i j = false → G.graph.Adj (s' i) (s' j) :=
    fun i j hij hfalse => edge_of_hM hM' i j hij (hsub i j hfalse)
  have hcrit := rooted_criterion_B h lit.route s' hs' hrange' (containsSym E') hM'
  obtain ⟨c1, c2, c3⟩ := PaperFour.CriterionTDPrime.criterion_tdprime
  exact close_td_core h lit.route s' hs' hrange' hEdgeTD
    ((hM' 2 5 (by decide)).mp (by decide))
    ((hM' 3 6 (by decide)).mp (by decide))
    (hcrit 0 1 4 6 2 3 5 (by decide) (Or.inr (Or.inr ⟨c1.1, c1.2.1⟩)) c1.2.2)
    (hcrit 0 1 2 5 3 4 6 (by decide) (Or.inr (Or.inr ⟨c2.1, c2.2.1⟩)) c2.2.2)
    (hcrit 2 4 5 6 0 1 3 (by decide) (Or.inr (Or.inr ⟨c3.1, c3.2.1⟩)) c3.2.2)

#print axioms close_c7_cycle
#print axioms close_ta
#print axioms close_tb
#print axioms close_tb_prime
#print axioms close_tc
#print axioms close_td
#print axioms close_td_prime

end PaperFour.DenseCloseSmallModels
