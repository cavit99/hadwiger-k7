import PaperFour.FourRootRimCoalesce
import PaperFour.FourRootDiagonalFold
import PaperFour.FourRootAlternatingModel

namespace PaperFour.FourRootCycleCrossModel
open C21 C21.Graph Finset
open scoped Classical
private def cross_next {V : Type} (L : List V) (i : Fin L.length) : Fin L.length :=
  ⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

private theorem cross_sublist_positions {V : Type} {A L : List V} (h : A.Sublist L) :
    ∃ f : Fin A.length → Fin L.length, StrictMono f ∧ ∀ i, L.get (f i) = A.get i := by
  induction h with
  | slnil =>
      refine ⟨Fin.elim0, ?_, ?_⟩
      · intro i
        exact Fin.elim0 i
      · intro i
        exact Fin.elim0 i
  | cons u h ih =>
      obtain ⟨f, hf, he⟩ := ih
      refine ⟨fun i => (f i).succ, ?_, ?_⟩
      · intro i j hij
        exact Nat.succ_lt_succ (hf hij)
      · intro i
        exact he i
  | cons_cons u h ih =>
      obtain ⟨f, hf, he⟩ := ih
      refine ⟨Fin.cases 0 (fun i => (f i).succ), ?_, ?_⟩
      · intro i j
        refine Fin.cases ?_ (fun i => ?_) i <;>
          refine Fin.cases ?_ (fun j => ?_) j
        · intro h
          exact (lt_irrefl _ h).elim
        · intro _
          simp only [Fin.cases_zero, Fin.cases_succ]
          change 0 < (f j).val + 1
          omega
        · intro h
          change i.val + 1 < 0 at h
          omega
        · intro h
          simp only [Fin.cases_succ]
          have hij : i < j := by
            change i.val + 1 < j.val + 1 at h
            change i.val < j.val
            omega
          exact Nat.succ_lt_succ (hf hij)
      · intro i
        refine Fin.cases ?_ (fun i => ?_) i
        · first | rfl | simp
        · first
          | exact he i
          | simpa only [Fin.cases_succ] using he i
private theorem cross_nodup_get {V : Type} (L : List V) :
    L.Nodup → Function.Injective L.get := by
  induction L with
  | nil =>
      intro _ i
      exact Fin.elim0 i
  | cons u L ih =>
      intro h
      obtain ⟨hu, hL⟩ := List.nodup_cons.mp h
      have hm (i : Fin L.length) : L.get i ∈ L := by
        first | exact List.get_mem _ _ | exact List.get_mem _ | exact?
      intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;>
        refine Fin.cases ?_ (fun j => ?_) j
      · intro _
        rfl
      · intro he
        change u = L.get j at he
        exact (hu (he.symm ▸ hm j)).elim
      · intro he
        change L.get i = u at he
        exact (hu (he ▸ hm i)).elim
      · intro he
        change L.get i = L.get j at he
        exact congrArg Fin.succ (ih hL he)

private theorem cross_walk_ends {V : Type} {G : SimpleGraph V} {a b : V}
    (p : G.Walk a b) : a ∈ p.support ∧ b ∈ p.support := by
  induction p with
  | nil => simp [SimpleGraph.Walk.support]
  | @cons u v t e p ih =>
      change u ∈ u :: p.support ∧ t ∈ u :: p.support
      exact ⟨List.mem_cons.mpr (Or.inl rfl), List.mem_cons.mpr (Or.inr ih.2)⟩

private theorem cross_rim_root_edge {V : Type} {G : SimpleGraph V} {L : List V}
    {a b c d : V} (P : G.Walk a c) (Q : G.Walk b d)
    (hL : L.Nodup) (hroots : [a, b, c, d].Sublist L)
    (i : Fin L.length) (hi : L.get i ∈ [a, b, c, d])
    (hj : L.get (cross_next L i) ∈ [a, b, c, d]) :
    (L.get i ∈ P.support ∧ L.get (cross_next L i) ∈ Q.support) ∨
      (L.get i ∈ Q.support ∧ L.get (cross_next L i) ∈ P.support) := by
  obtain ⟨f, hf, he⟩ := cross_sublist_positions hroots
  let ia := f (0 : Fin 4)
  let ib := f (1 : Fin 4)
  let ic := f (2 : Fin 4)
  let id := f (3 : Fin 4)
  have ha : L.get ia = a := he (0 : Fin 4)
  have hb : L.get ib = b := he (1 : Fin 4)
  have hc : L.get ic = c := he (2 : Fin 4)
  have hd : L.get id = d := he (3 : Fin 4)
  have hab : ia.val < ib.val := hf (show (0 : Fin 4) < 1 by decide)
  have hbc : ib.val < ic.val := hf (show (1 : Fin 4) < 2 by decide)
  have hcd : ic.val < id.val := hf (show (2 : Fin 4) < 3 by decide)
  have hdlt : id.val < L.length := id.isLt
  have hinj := cross_nodup_get L hL
  have classify (k : Fin L.length) (hk : L.get k ∈ [a, b, c, d]) :
      (k = ia ∨ k = ic) ∨ (k = ib ∨ k = id) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hk
    rcases hk with hk | hk | hk | hk
    · exact Or.inl (Or.inl (hinj (hk.trans ha.symm)))
    · exact Or.inr (Or.inl (hinj (hk.trans hb.symm)))
    · exact Or.inl (Or.inr (hinj (hk.trans hc.symm)))
    · exact Or.inr (Or.inr (hinj (hk.trans hd.symm)))
  have onP (k : Fin L.length) (hk : k = ia ∨ k = ic) : L.get k ∈ P.support := by
    rcases hk with h | h
    · rw [h, ha]
      exact (cross_walk_ends P).1
    · rw [h, hc]
      exact (cross_walk_ends P).2
  have onQ (k : Fin L.length) (hk : k = ib ∨ k = id) : L.get k ∈ Q.support := by
    rcases hk with h | h
    · rw [h, hb]
      exact (cross_walk_ends Q).1
    · rw [h, hd]
      exact (cross_walk_ends Q).2
  let j := cross_next L i
  have hstep : j.val = i.val + 1 ∨ (i.val + 1 = L.length ∧ j.val = 0) := by
    change (i.val + 1) % L.length = i.val + 1 ∨
      (i.val + 1 = L.length ∧ (i.val + 1) % L.length = 0)
    by_cases h : i.val + 1 < L.length
    · exact Or.inl (Nat.mod_eq_of_lt h)
    · have hil := i.isLt
      have heq : i.val + 1 = L.length := by omega
      exact Or.inr ⟨heq, by rw [heq, Nat.mod_self]⟩
  change L.get j ∈ [a, b, c, d] at hj
  change (L.get i ∈ P.support ∧ L.get j ∈ Q.support) ∨
    (L.get i ∈ Q.support ∧ L.get j ∈ P.support)
  rcases classify i hi with hi | hi <;> rcases classify j hj with hj | hj
  · exfalso
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      have hiv := congrArg Fin.val hi <;>
      have hjv := congrArg Fin.val hj <;>
      rcases hstep with hstep | ⟨hwrap, hzero⟩ <;> omega
  · exact Or.inl ⟨onP i hi, onQ j hj⟩
  · exact Or.inr ⟨onQ i hi, onP j hj⟩
  · exfalso
    rcases hi with hi | hi <;> rcases hj with hj | hj <;>
      have hiv := congrArg Fin.val hi <;>
      have hjv := congrArg Fin.val hj <;>
      rcases hstep with hstep | ⟨hwrap, hzero⟩ <;> omega

private theorem cross_choose_edge {V : Type} {G : SimpleGraph V} {L : List V}
    {a b c d : V} (P : G.Walk a c) (Q : G.Walk b d)
    (hL : L.Nodup) (hroots : [a, b, c, d].Sublist L)
    (h : ¬ ∀ i : Fin L.length,
      (L.get i ∈ P.support ∧ L.get (cross_next L i) ∈ Q.support) ∨
        (L.get i ∈ Q.support ∧ L.get (cross_next L i) ∈ P.support)) :
    ∃ i : Fin L.length,
      (¬ ((L.get i ∈ P.support ∧ L.get (cross_next L i) ∈ Q.support) ∨
        (L.get i ∈ Q.support ∧ L.get (cross_next L i) ∈ P.support))) ∧
      ¬ (L.get i ∈ [a, b, c, d] ∧ L.get (cross_next L i) ∈ [a, b, c, d]) := by
  classical
  rw [not_forall] at h
  obtain ⟨i, hi⟩ := h
  exact ⟨i, hi, fun hr => hi (cross_rim_root_edge P Q hL hroots i hr.1 hr.2)⟩
private noncomputable def cross_fold_map {V : Type} {x y : V} (h : x ≠ y)
    (v : V) : {z : V // z ≠ y} := by
  classical
  exact if hv : v = y then ⟨x, h⟩ else ⟨v, hv⟩

private theorem cross_fold_same {V : Type} {x y : V} (h : x ≠ y) (u v : V) :
    cross_fold_map h u = cross_fold_map h v ↔
      u = v ∨ u = x ∧ v = y ∨ u = y ∧ v = x := by
  classical
  constructor
  · intro he
    have hval := congrArg Subtype.val he
    by_cases hu : u = y <;> by_cases hv : v = y
    · exact Or.inl (hu.trans hv.symm)
    · have hxv : x = v := by
        simpa only [cross_fold_map, dif_pos hu, dif_neg hv] using hval
      exact Or.inr (Or.inr ⟨hu, hxv.symm⟩)
    · have hux : u = x := by
        simpa only [cross_fold_map, dif_neg hu, dif_pos hv] using hval
      exact Or.inr (Or.inl ⟨hux, hv⟩)
    · have huv : u = v := by
        simpa only [cross_fold_map, dif_neg hu, dif_neg hv] using hval
      exact Or.inl huv
  · rintro (he | ⟨hu, hv⟩ | ⟨hu, hv⟩)
    · rw [he]
    · rw [hu, hv]
      apply Subtype.ext
      simp [cross_fold_map, h]
    · rw [hu, hv]
      apply Subtype.ext
      simp [cross_fold_map, h]

private def cross_fold_graph {V : Type} (G : SimpleGraph V) {x y : V}
    (h : x ≠ y) : SimpleGraph {z : V // z ≠ y} where
  Adj A B := A ≠ B ∧
    ∃ u v, cross_fold_map h u = A ∧ cross_fold_map h v = B ∧ G.Adj u v
  symm := by
    constructor
    intro A B e
    obtain ⟨hne, u, v, hu, hv, huv⟩ := e
    exact ⟨hne.symm, v, u, hv, hu, huv.symm⟩
  loopless := by
    constructor
    intro A e
    exact e.1 rfl
private theorem cross_fold_card {V : Type} [Fintype V] (y : V)
    [Fintype {z : V // z ≠ y}] :
    Fintype.card {z : V // z ≠ y} < Fintype.card V := by
  let f : {z : V // z ≠ y} → V := Subtype.val
  have hf : Function.Injective f := Subtype.val_injective
  have hns : ¬ Function.Surjective f := by
    intro hs
    obtain ⟨z, hz⟩ := hs y
    exact z.property hz
  first
  | exact Fintype.card_lt_of_injective_of_not_surjective f hf hns
  | exact Fintype.card_lt_of_injective_not_surjective f hf hns
  | exact?

private theorem cross_fold_separate {V : Type} {x y : V} (h : x ≠ y)
    (A B : List V) (hd : ∀ u ∈ A, u ∉ B)
    (he : ¬ ((x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A))) :
    ∀ u ∈ A, ∀ v ∈ B, cross_fold_map h u ≠ cross_fold_map h v := by
  intro u hu v hv heq
  rcases (cross_fold_same h u v).mp heq with huv | ⟨hux, hvy⟩ | ⟨huy, hvx⟩
  · exact hd u hu (huv.symm ▸ hv)
  · exact he (Or.inl ⟨hux ▸ hu, hvy ▸ hv⟩)
  · exact he (Or.inr ⟨hvx ▸ hv, huy ▸ hu⟩)

private theorem cross_fold_fibre_within {V : Type} {G : SimpleGraph V}
    {x y : V} (h : x ≠ y) (e : G.Adj x y)
    {D : {z : V // z ≠ y} → Prop} {u v : V}
    (hu : D (cross_fold_map h u)) (he : cross_fold_map h u = cross_fold_map h v) :
    C21.Within G (fun w => D (cross_fold_map h w)) u v := by
  have hv : D (cross_fold_map h v) := he ▸ hu
  rcases (cross_fold_same h u v).mp he with huv | ⟨hux, hvy⟩ | ⟨huy, hvx⟩
  · subst v
    exact .refl hu
  · exact .step (.refl hu) (by simpa only [hux, hvy] using e) hv
  · exact .step (.refl hu) (by simpa only [huy, hvx] using e.symm) hv

private theorem cross_fold_lift_within {V : Type} {G : SimpleGraph V}
    {x y : V} (h : x ≠ y) (e : G.Adj x y)
    {D : {z : V // z ≠ y} → Prop} {A B : {z : V // z ≠ y}}
    (p : C21.Within (cross_fold_graph G h) D A B) :
    ∀ u v, cross_fold_map h u = A → cross_fold_map h v = B →
      C21.Within G (fun w => D (cross_fold_map h w)) u v := by
  induction p with
  | refl hA =>
      intro u v hu hv
      exact cross_fold_fibre_within h e (hu.symm ▸ hA) (hu.trans hv.symm)
  | step p adj hz ih =>
      intro u v hu hv
      obtain ⟨_, s, t, hs, ht, he⟩ := adj
      have htD : D (cross_fold_map h t) := ht.symm ▸ hz
      exact ((ih u s hu hs).step he htD).trans
        (cross_fold_fibre_within h e htD (ht.trans hv.symm))

private theorem cross_fold_saturated {V : Type} {x y : V} (h : x ≠ y)
    {D : V → Prop} (hx : D x) (hy : D y) {u v : V}
    (he : cross_fold_map h u = cross_fold_map h v) (hv : D v) : D u := by
  rcases (cross_fold_same h u v).mp he with huv | ⟨hux, _⟩ | ⟨huy, _⟩
  · exact huv.symm ▸ hv
  · exact hux.symm ▸ hx
  · exact huy.symm ▸ hy
private theorem cross_induce_reachable {V : Type} {G : SimpleGraph V} {D : Set V}
    {u v : V} (p : C21.Within G (fun w => w ∈ D) u v) :
    ∀ (hu : u ∈ D) (hv : v ∈ D),
      (G.induce D).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
  induction p with
  | refl h =>
      intro hu hv
      exact ⟨.nil⟩
  | step p e hz ih =>
      intro hu hv
      obtain ⟨r⟩ := ih hu p.finish
      have he : (G.induce D).Adj ⟨_, p.finish⟩ ⟨_, hv⟩ := e
      exact ⟨r.append (.cons he .nil)⟩
private theorem cross_model_of_bags {V : Type} (G : SimpleGraph V)
    (B : Fin 4 → Set V)
    (hn : ∀ i, (B i).Nonempty)
    (hc : ∀ i u, u ∈ B i → ∀ v, v ∈ B i →
      C21.Within G (fun w => w ∈ B i) u v)
    (hd : ∀ i j, i ≠ j → Disjoint (B i) (B j))
    (he : ∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) :
    ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G, M.bag = B := by
  classical
  have htop (i j : Fin 4) (hij : (⊤ : SimpleGraph (Fin 4)).Adj i j) :
      ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v :=
    he i j (by simpa using hij)
  let M : C21.Model (⊤ : SimpleGraph (Fin 4)) G := by
    apply C21.Model.mk (bag := B)
    all_goals
      first
      | exact hn
      | intro i u v hu hv
        change u ∈ B i at hu
        change v ∈ B i at hv
        change C21.Within G (fun w => w ∈ B i) u v
        exact hc i u hu v hv
      | intro i j u hi hj
        by_contra hij
        exact (Set.disjoint_left.mp (hd i j hij)) hi hj
      | exact htop
      | exact fun _ _ hij => htop _ _ hij
      | intro i j hij
        obtain ⟨u, hu, v, hv, huv⟩ := htop i j hij
        exact ⟨u, v, hu, hv, huv⟩
  exact ⟨M, rfl⟩
private theorem cross_cycle_bags (n : ℕ) :
    ∀ (V : Type) (I : Fintype V), @Fintype.card V I = n →
      ∀ (G : SimpleGraph V) (L : List V) (a b c d : V)
        (P : G.Walk a c) (Q : G.Walk b d),
        L.Nodup → [a, b, c, d].Sublist L → P.IsPath → Q.IsPath →
        (∀ v ∈ P.support, v ∉ Q.support) →
        (∀ i : Fin L.length, G.Adj (L.get i) (L.get (cross_next L i))) →
        ∃ B : Fin 4 → Set V,
          (∀ i, [a, b, c, d].get i ∈ B i) ∧
          (∀ i v, v ∈ B i → v ∈ L ∨ v ∈ P.support ∨ v ∈ Q.support) ∧
          (∀ i u, u ∈ B i → ∀ v, v ∈ B i →
            C21.Within G (fun w => w ∈ B i) u v) ∧
          (∀ i j, i ≠ j → Disjoint (B i) (B j)) ∧
          (∀ i j, i ≠ j → ∃ u ∈ B i, ∃ v ∈ B j, G.Adj u v) := by
  classical
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro V I hn G L a b c d P Q hL hroots hP hQ hdis hedge
    letI : Fintype V := I
    by_cases halt : ∀ i : Fin L.length,
        (L.get i ∈ P.support ∧ L.get (cross_next L i) ∈ Q.support) ∨
          (L.get i ∈ Q.support ∧ L.get (cross_next L i) ∈ P.support)
    · obtain ⟨F, hr, hs, hc, hd, he⟩ :=
        PaperFour.FourRootAlternatingModel.four_root_alternating_bags
          V G L a b c d P Q hL hroots hP hQ hdis hedge halt
      exact ⟨F, hr, fun i v hv => Or.inr (hs i v hv), hc, hd, he⟩
    · obtain ⟨i, hnc, hnr⟩ := cross_choose_edge P Q hL hroots halt
      let x := L.get i
      let y := L.get (cross_next L i)
      have e : G.Adj x y := hedge i
      have hxy : x ≠ y := e.ne
      let W := {z : V // z ≠ y}
      letI IW : Fintype W := Fintype.ofFinite W
      let f : V → W := cross_fold_map hxy
      let H : SimpleGraph W := cross_fold_graph G hxy
      have hf (u v : V) (huv : G.Adj u v) (hne : f u ≠ f v) : H.Adj (f u) (f v) :=
        ⟨hne, u, v, rfl, rfl, huv⟩
      have hsmall : Fintype.card W < n := by
        rw [← hn]
        exact cross_fold_card y
      obtain ⟨K, hK, hKr, hKL, hKE⟩ :=
        PaperFour.FourRootRimCoalesce.four_root_rim_coalesce
          V W L f a b c d x y hL hroots hxy ⟨i, rfl, rfl⟩ hnr (cross_fold_same hxy)
      have hKedge (k : Fin K.length) : H.Adj (K.get k) (K.get (cross_next K k)) := by
        have hne : K.get k ≠ K.get (cross_next K k) := by
          intro heq
          have heIdx := cross_nodup_get K hK heq
          have hval : k.val = (k.val + 1) % K.length := congrArg Fin.val heIdx
          have hlen : 4 ≤ K.length := hKr.length_le
          by_cases hlt : k.val + 1 < K.length
          · rw [Nat.mod_eq_of_lt hlt] at hval
            omega
          · have hk := k.isLt
            have heq' : k.val + 1 = K.length := by omega
            rw [heq', Nat.mod_self] at hval
            omega
        obtain ⟨j, h₁, h₂⟩ := hKE k
        change K.get (cross_next K k) = f (L.get (cross_next L j)) at h₂
        rw [h₁, h₂] at hne ⊢
        exact hf _ _ (hedge j) hne
      obtain ⟨R, S, hR, hS, hRP, hSQ, hRS⟩ :=
        PaperFour.FourRootDiagonalFold.four_root_diagonal_fold
          V W G H f a b c d P Q hf (cross_fold_separate hxy P.support Q.support hdis hnc)
      obtain ⟨B, hBr, hBs, hBc, hBd, hBe⟩ :=
        ih (Fintype.card W) hsmall W IW rfl H K (f a) (f b) (f c) (f d) R S
          hK hKr hR hS hRS hKedge
      refine ⟨fun j => {v | f v ∈ B j}, ?_, ?_, ?_, ?_, ?_⟩
      · intro j
        change f ([a, b, c, d].get j) ∈ B j
        have heq : f ([a, b, c, d].get j) = [f a, f b, f c, f d].get j := by
          fin_cases j <;> rfl
        rw [heq]
        exact hBr j
      · intro j u hu
        have hx : x ∈ L := by
          first | exact List.get_mem _ _ | exact List.get_mem _ | exact?
        have hy : y ∈ L := by
          first | exact List.get_mem _ _ | exact List.get_mem _ | exact?
        have lift {v : V} (hv : f u = f v)
            (hm : v ∈ L ∨ v ∈ P.support ∨ v ∈ Q.support) :
            u ∈ L ∨ u ∈ P.support ∨ u ∈ Q.support :=
          cross_fold_saturated hxy
            (D := fun w => w ∈ L ∨ w ∈ P.support ∨ w ∈ Q.support)
            (Or.inl hx) (Or.inl hy) hv hm
        rcases hBs j (f u) hu with huK | huR | huS
        · obtain ⟨v, hv, heq⟩ := List.mem_map.mp (hKL.subset huK)
          exact lift heq.symm (Or.inl hv)
        · obtain ⟨v, hv, heq⟩ := hRP (f u) huR
          exact lift heq.symm (Or.inr (Or.inl hv))
        · obtain ⟨v, hv, heq⟩ := hSQ (f u) huS
          exact lift heq.symm (Or.inr (Or.inr hv))
      · intro j u hu v hv
        exact cross_fold_lift_within hxy e (D := fun z => z ∈ B j)
          (hBc j (f u) hu (f v) hv) u v rfl rfl
      · intro j k hjk
        apply Set.disjoint_left.mpr
        intro v hv hw
        exact (Set.disjoint_left.mp (hBd j k hjk)) hv hw
      · intro j k hjk
        obtain ⟨U, hU, T, hT, hUT⟩ := hBe j k hjk
        obtain ⟨_, u, v, hu, hv, huv⟩ := hUT
        have hu' : f u ∈ B j := by
          change cross_fold_map hxy u ∈ B j
          rw [hu]
          exact hU
        have hv' : f v ∈ B k := by
          change cross_fold_map hxy v ∈ B k
          rw [hv]
          exact hT
        exact ⟨u, hu', v, hv', huv⟩
theorem four_root_cycle_cross_model : ∀ (V : Type) [Fintype V] (G : SimpleGraph V) (L : List V) (a b c d : V) (P : G.Walk a c) (Q : G.Walk b d), let next := fun (i : Fin L.length) => (⟨(i.val + 1) % L.length, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩ : Fin L.length); L.Nodup → List.Sublist [a,b,c,d] L → P.IsPath → Q.IsPath → (∀ v ∈ P.support, v ∉ Q.support) → (∀ i : Fin L.length, G.Adj (L.get i) (L.get (next i))) → ∃ M : C21.Model (⊤ : SimpleGraph (Fin 4)) G, (∀ i : Fin 4, M.bag i ([a,b,c,d].get i)) ∧ (∀ i v, M.bag i v → v ∈ L ∨ v ∈ P.support ∨ v ∈ Q.support) := by
  intro V I G L a b c d P Q
  dsimp only
  intro hL hroots hP hQ hdis hedge
  obtain ⟨B, hr, hs, hc, hd, he⟩ :=
    cross_cycle_bags (@Fintype.card V I) V I rfl G L a b c d P Q
      hL hroots hP hQ hdis hedge
  obtain ⟨M, hM⟩ := cross_model_of_bags G B (fun i => ⟨_, hr i⟩) hc hd he
  refine ⟨M, ?_, ?_⟩
  · rw [hM]
    exact hr
  · rw [hM]
    exact hs

end PaperFour.FourRootCycleCrossModel

#print axioms PaperFour.FourRootCycleCrossModel.four_root_cycle_cross_model
