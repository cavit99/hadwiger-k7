module

public import Paper2.HighTangle.Linkage
import Mathlib.Data.Set.Card.Arithmetic

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {x : V} {Y : Set V} {d : ℕ}

/-- A fan splits each nontrivial arm at its first edge. The tails are disjoint
and avoid the centre. Two ends cannot coincide because they lie on the tails. -/
structure Fan (G : SimpleGraph V) (x : V) (Y : Set V) (d : ℕ) where
  first : Fin d → V
  last : Fin d → V
  edge : ∀ i, G.Adj x (first i)
  walk : ∀ i, G.Walk (first i) (last i)
  isPath : ∀ i, (walk i).IsPath
  last_mem : ∀ i, last i ∈ Y
  center_avoided : ∀ i, x ∉ (walk i).support
  disjoint : Pairwise fun i j => Disjoint {v | v ∈ (walk i).support} {v | v ∈ (walk j).support}

def Fan.vertices (P : Fan G x Y d) : Set V :=
  insert x (⋃ i, {v | v ∈ (P.walk i).support})

private theorem Fan.center_mem (P : Fan G x Y d) : x ∈ P.vertices := mem_insert _ _

private theorem Fan.mem_of_tail (P : Fan G x Y d) (i : Fin d) {v : V}
    (hv : v ∈ (P.walk i).support) : v ∈ P.vertices :=
  Or.inr (mem_iUnion.2 ⟨i, hv⟩)

/-- A four-vertex block consists of a centre and three neighbours in the star. -/
structure FanBlock (G : SimpleGraph V) (x : V) where
  vertex : Fin 4 ↪ V
  center : vertex 0 = x
  adjacent : ∀ i : Fin 3, G.Adj x (vertex i.succ)

def FanBlock.vertices (B : FanBlock G x) : Set V := range B.vertex

private theorem FanBlock.center_mem (B : FanBlock G x) : x ∈ B.vertices := ⟨0, B.center⟩

private theorem FanBlock.card (B : FanBlock G x) : B.vertices.ncard = 4 := by
  simp [FanBlock.vertices, ncard_range_of_injective B.vertex.injective]

private theorem FanBlock.subset_of_center_and_neighbors (B : FanBlock G x) {S : Set V}
    (hx : x ∈ S) (hS : G.neighborSet x ⊆ S) : B.vertices ⊆ S := by
  rintro _ ⟨i, rfl⟩
  induction i using Fin.cases with
  | zero => simpa [B.center] using hx
  | succ i => exact hS (B.adjacent i)

private def Fan.block (P : Fan G x Y 4) : FanBlock G x :=
  { vertex := ⟨(Fin.cases x (fun i : Fin 3 => P.first i.succ) : Fin 4 → V), by
      intro i j h
      induction i using Fin.cases <;> induction j using Fin.cases
      · rfl
      · exact (P.edge _ |>.ne h).elim
      · exact (P.edge _ |>.ne h.symm).elim
      · rename_i i j
        by_contra hne
        have hf : i.succ ≠ j.succ := by simpa using hne
        have he : P.first i.succ = P.first j.succ := h
        have hi := (P.walk i.succ).start_mem_support
        have hj : P.first i.succ ∈ (P.walk j.succ).support := by
          rw [he]; exact (P.walk j.succ).start_mem_support
        exact Set.disjoint_left.1 (P.disjoint hf) hi hj⟩
    center := rfl
    adjacent := fun i => by
      change G.Adj x (P.first i.succ)
      exact P.edge i.succ }

private def Fan.blockEnd (P : Fan G x Y 4) (i : Fin 4) : V :=
  P.last i

private def Fan.blockWalk (P : Fan G x Y 4) :
    ∀ i : Fin 4, G.Walk (P.block.vertex i) (P.blockEnd i) :=
  Fin.cases (.cons (P.edge 0) (P.walk 0)) (fun i => P.walk i.succ)

private theorem Fan.blockWalk_isPath (P : Fan G x Y 4) (i : Fin 4) :
    (P.blockWalk i).IsPath := by
  induction i using Fin.cases with
  | zero =>
    change (Walk.cons (P.edge 0) (P.walk 0)).IsPath
    exact (P.isPath 0).cons (P.center_avoided 0)
  | succ i => exact P.isPath i.succ

private theorem Fan.blockWalk_mem (P : Fan G x Y 4) (i : Fin 4) {v : V}
    (h : v ∈ (P.blockWalk i).support) :
    v ∈ (P.walk i).support ∨ (i = 0 ∧ v = x) := by
  induction i using Fin.cases with
  | zero =>
    change v ∈ x :: (P.walk 0).support at h
    exact (List.mem_cons.1 h).elim (fun hv => Or.inr ⟨rfl, hv⟩) Or.inl
  | succ i => exact Or.inl h

private theorem Fan.blockWalk_disjoint (P : Fan G x Y 4) :
    Pairwise fun i j => Disjoint {v | v ∈ (P.blockWalk i).support}
      {v | v ∈ (P.blockWalk j).support} := by
  intro i j hij
  refine Set.disjoint_left.2 ?_
  intro v hi hj
  rcases P.blockWalk_mem i hi with hi | ⟨rfl, rfl⟩
  · rcases P.blockWalk_mem j hj with hj | ⟨rfl, rfl⟩
    · exact Set.disjoint_left.1 (P.disjoint hij) hi hj
    · exact P.center_avoided i hi
  · rcases P.blockWalk_mem j hj with hj | ⟨rfl, _⟩
    · exact P.center_avoided j hj
    · exact hij rfl

private theorem Fan.blockWalk_vertices (P : Fan G x Y 4) (i : Fin 4) {v : V}
    (hv : v ∈ (P.blockWalk i).support) : v ∈ P.vertices :=
  (P.blockWalk_mem i hv).elim (P.mem_of_tail i) (fun h => h.2 ▸ P.center_mem)

private theorem Fan.block_subset (P : Fan G x Y 4) : P.block.vertices ⊆ P.vertices := by
  rintro _ ⟨i, rfl⟩
  exact P.blockWalk_vertices i (P.blockWalk i).start_mem_support

private theorem blocks_linkable [Finite V] {m : ℕ} {center : Fin m → V}
    (P : ∀ i, Fan G (center i) Y 4)
    (hd : Pairwise fun i j => Disjoint (P i).vertices (P j).vertices) :
    Linkable G (⋃ i, (P i).block.vertices) Y := by
  classical
  let U := ⋃ i, (P i).block.vertices
  let vertex (ij : Fin m × Fin 4) : U :=
    ⟨(P ij.1).block.vertex ij.2, mem_iUnion.2 ⟨ij.1, mem_range_self _⟩⟩
  have hinj : Function.Injective vertex := by
    rintro ⟨i, a⟩ ⟨j, b⟩ h
    have he : (P i).block.vertex a = (P j).block.vertex b := congrArg Subtype.val h
    have hi : i = j := by
      by_contra hn
      apply Set.disjoint_left.1 (hd hn) ((P i).block_subset (mem_range_self a))
      rw [he]
      exact (P j).block_subset (mem_range_self b)
    subst j
    exact Prod.ext rfl ((P i).block.vertex.injective he)
  have hsurj : Function.Surjective vertex := by
    rintro ⟨v, hv⟩
    obtain ⟨i, j, h⟩ := mem_iUnion.1 hv
    exact ⟨(i, j), Subtype.ext h⟩
  let e := (Equiv.ofBijective vertex ⟨hinj, hsurj⟩).symm
  have he (u : U) : (P (e u).1).block.vertex (e u).2 = u.val :=
    congrArg Subtype.val (e.symm_apply_apply u)
  refine linkable_iff_sourceLinkage.2 ⟨{
    finish := fun u => (P (e u).1).blockEnd (e u).2
    finish_mem := fun u => (P (e u).1).last_mem (e u).2
    walk := fun u => ((P (e u).1).blockWalk (e u).2).copy (he u) rfl
    isPath := fun u => by simpa using (P (e u).1).blockWalk_isPath (e u).2
    disjoint := ?_ }⟩
  intro u v huv
  simp only [Walk.support_copy]
  by_cases h : (e u).1 = (e v).1
  · generalize eu : e u = a
    generalize ev : e v = b
    have ha : a.1 = b.1 := by rwa [← eu, ← ev]
    have hab : a ≠ b := by rw [← eu, ← ev]; exact e.injective.ne huv
    obtain ⟨i, k⟩ := a
    obtain ⟨j, l⟩ := b
    change i = j at ha
    subst j
    exact (P i).blockWalk_disjoint (fun hl => hab (Prod.ext rfl hl))
  · exact (hd h).mono (fun _ h => (P (e u).1).blockWalk_vertices _ h)
      (fun _ h => (P (e v).1).blockWalk_vertices _ h)

/-- The four-arm case of Liu–Thomas, Theorem 3.5. -/
def LT2019_3_5 : Prop :=
  ∀ m : ℕ, ∃ z : ℕ, ∀ {V : Type} [Finite V] (G : SimpleGraph V) (X Y : Set V),
    Disjoint X Y →
    (∃ (center : Fin m → V) (P : ∀ i, Fan G (center i) Y 4),
      (∀ i, center i ∈ X) ∧ Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices)) ∨
    (∃ Z : Set V, Z.ncard ≤ z ∧
      ∀ x ∈ X, ∀ P : Fan G x Y 4, ¬ Disjoint P.vertices Z)

private theorem union_cards_le [Finite V] {i c : ℕ} (S : Fin i → Set V)
    (hS : ∀ j, (S j).ncard ≤ c) : (⋃ j, S j).ncard ≤ i * c := by
  classical
  calc
    (⋃ j, S j).ncard ≤ ∑ j : Fin i, (S j).ncard := ncard_iUnion_le_of_fintype S
    _ ≤ ∑ _ : Fin i, c := Finset.sum_le_sum fun j _ => hS j
    _ = i * c := by simp

private theorem reattach_blocks [Finite V] {k : ℕ} {center : Fin k → V}
    (B : ∀ i, FanBlock G (center i))
    (hd : Pairwise fun i j => Disjoint (B i).vertices (B j).vertices)
    (hlink : Linkable G (⋃ i, (B i).vertices) Y) :
    ∃ P : ∀ i, Fan G (center i) Y 3,
      Pairwise fun i j => Disjoint (P i).vertices (P j).vertices := by
  obtain ⟨L⟩ := linkable_iff_sourceLinkage.1 hlink
  let source (i : Fin k) (a : Fin 4) : ↥(⋃ i, (B i).vertices) :=
    ⟨(B i).vertex a, mem_iUnion.2 ⟨i, mem_range_self a⟩⟩
  have hc (i : Fin k) : (source i 0).val = center i := (B i).center
  have hinj {i j : Fin k} {a b : Fin 4} (h : source i a = source j b) :
      i = j ∧ a = b := by
    have he : (B i).vertex a = (B j).vertex b := congrArg Subtype.val h
    have hi : i = j := by
      by_contra hn
      refine Set.disjoint_left.1 (hd hn) (mem_range_self a) ?_
      rw [he]
      exact mem_range_self b
    subst j
    exact ⟨rfl, (B i).vertex.injective he⟩
  have havoid {i j : Fin k} {a : Fin 3} : center i ∉ (L.walk (source j a.succ)).support := by
    intro h
    have hne : source i 0 ≠ source j a.succ := fun h' => (Fin.succ_ne_zero a) (hinj h').2.symm
    have hm : (source i 0).val ∈ (L.walk (source j a.succ)).support := hc i ▸ h
    exact Set.disjoint_left.1 (L.disjoint hne) (L.walk (source i 0)).start_mem_support hm
  let P (i : Fin k) : Fan G (center i) Y 3 :=
    { first := fun a => (source i a.succ).val
      last := fun a => L.finish (source i a.succ)
      edge := (B i).adjacent
      walk := fun a => L.walk (source i a.succ)
      isPath := fun a => L.isPath (source i a.succ)
      last_mem := fun a => L.finish_mem (source i a.succ)
      center_avoided := fun _ => havoid
      disjoint := fun _ _ h => L.disjoint (fun he => h (Fin.succ_injective _ (hinj he).2)) }
  refine ⟨P, fun i j hij => Set.disjoint_left.2 ?_⟩
  intro v hi hj
  rcases hi with hi | hi
  · change v = center i at hi
    subst v
    rcases hj with hj | hj
    · change center i = center j at hj
      exact Set.disjoint_left.1 (hd hij) (B i).center_mem (by rw [hj]; exact (B j).center_mem)
    · obtain ⟨a, ha⟩ := mem_iUnion.1 hj
      exact havoid (j := j) (a := a) ha
  · obtain ⟨a, ha⟩ := mem_iUnion.1 hi
    rcases hj with hj | hj
    · change v = center j at hj
      exact havoid (j := i) (a := a) (hj ▸ ha)
    · obtain ⟨b, hb⟩ := mem_iUnion.1 hj
      exact Set.disjoint_left.1 (L.disjoint (fun he => hij (hinj he).1)) ha hb

/-- The graph-theoretic part of Lemma 4.7, from the deletion-robust
four-fan property and the external spider packing theorem. -/
theorem pack_fans_uniform (lt : LT2019_3_5) (k : ℕ) :
    ∃ budget : ℕ, ∀ {V : Type} [Finite V] {G : SimpleGraph V} {Y good : Set V} (star : V → Set V),
      Disjoint good Y →
      (∀ x ∈ good, x ∈ star x ∧ G.neighborSet x ⊆ star x ∧ (star x).ncard ≤ 16) →
      (∀ H : Set V, H.ncard ≤ budget →
        ∃ x ∈ good, ∃ P : Fan G x Y 4, Disjoint (star x) H ∧ Disjoint P.vertices H) →
      ∃ (center : Fin k → V) (P : ∀ i, Fan G (center i) Y 3),
        (∀ i, center i ∈ good) ∧
        Pairwise (fun i j => Disjoint (star (center i)) (star (center j))) ∧
        Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices) := by
  classical
  let m := 4 * k + 1
  obtain ⟨z, hz⟩ := lt m
  refine ⟨16 * k + z, ?_⟩
  intro V _ G Y good star hy hstar hrobust
  have choose_round :
      ∀ l ≤ k, ∃ (center : Fin l → V) (B : ∀ i, FanBlock G (center i)),
        (∀ i, center i ∈ good) ∧
        Pairwise (fun i j => Disjoint (star (center i)) (star (center j))) ∧
        Linkable G (⋃ i, (B i).vertices) Y := by
    intro l
    induction l with
    | zero =>
      intro _
      refine ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, ?_⟩
      have he : (⋃ i : Fin 0, ((i.elim0 : FanBlock G (i.elim0 : V))).vertices) = ∅ := by simp
      simpa only [he] using (show Linkable G (∅ : Set V) Y from by
        unfold Linkable
        rw [ncard_empty]
        exact ⟨Fin.elim0, fun i => i.elim0⟩)
    | succ l ih =>
      intro hl
      obtain ⟨center, B, hgood, hdisj, hlink⟩ := ih (Nat.le_of_succ_le hl)
      let I := ⋃ i, (B i).vertices
      let W := ⋃ i, star (center i)
      have hIW : I ⊆ W := iUnion_mono fun i =>
        (B i).subset_of_center_and_neighbors (hstar _ (hgood i)).1 (hstar _ (hgood i)).2.1
      let X := {x ∈ good | Disjoint (star x) W}
      have hXY : Disjoint X Y := hy.mono_left fun _ hx => hx.1
      have hround := hz G X Y hXY
      have hm : I.ncard < m := by
        have hle : I.ncard ≤ l * 4 := union_cards_le _ (fun i => (B i).card.le)
        have hmul : l * 4 ≤ k * 4 := Nat.mul_le_mul_right _ (Nat.le_of_succ_le hl)
        dsimp [m]
        omega
      rcases hround with ⟨head, Q, hh, hQ⟩ | ⟨Z, hZ, hhit⟩
      · have hQblock (i : Fin m) : Disjoint I (Q i).block.vertices := by
          have hs := ((hh i).2.symm).mono_left hIW
          exact hs.mono_right ((Q i).block.subset_of_center_and_neighbors
            (hstar _ (hh i).1).1 (hstar _ (hh i).1).2.1)
        obtain ⟨j, _, rfl, hnew⟩ := linkable_add_block (fun i => (Q i).block.vertices)
          (fun i i' hi => (hQ hi).mono (Q i).block_subset (Q i').block_subset)
          hQblock hlink (blocks_linkable Q hQ) hm
        let c : Fin (l + 1) → V := Fin.cases (head j) center
        let D : ∀ i, FanBlock G (c i) := Fin.cases (Q j).block B
        refine ⟨c, D, ?_, ?_, ?_⟩
        · intro i
          induction i using Fin.cases with
          | zero => exact (hh j).1
          | succ i => exact hgood i
        · intro i i' hi
          induction i using Fin.cases <;> induction i' using Fin.cases
          · exact (hi rfl).elim
          · exact (hh j).2.mono_right (subset_iUnion (fun i => star (center i)) _)
          · exact (hh j).2.symm.mono_left (subset_iUnion (fun i => star (center i)) _)
          · exact hdisj (fun e => hi (congrArg Fin.succ e))
        · have he : (⋃ i, (D i).vertices) = I ∪ (Q j).block.vertices := by
            ext x
            simp only [mem_iUnion, mem_union, I]
            constructor
            · rintro ⟨i, hi⟩
              induction i using Fin.cases with
              | zero => exact Or.inr hi
              | succ i => exact Or.inl ⟨i, hi⟩
            · rintro (⟨i, hi⟩ | hi)
              · exact ⟨i.succ, hi⟩
              · exact ⟨0, hi⟩
          rwa [he]
      · have hW : W.ncard ≤ l * 16 := union_cards_le _ (fun i => (hstar _ (hgood i)).2.2)
        have hbudget : (W ∪ Z).ncard ≤ 16 * k + z := by
          have hle := ncard_union_le W Z
          have hmul : l * 16 ≤ k * 16 := Nat.mul_le_mul_right _ (Nat.le_of_succ_le hl)
          omega
        obtain ⟨x, hx, P, hS, hP⟩ := hrobust (W ∪ Z) hbudget
        exact (hhit x ⟨hx, hS.mono_right subset_union_left⟩ P
          (hP.mono_right subset_union_right)).elim
  obtain ⟨center, B, hgood, hstars, hlink⟩ := choose_round k le_rfl
  obtain ⟨P, hP⟩ := reattach_blocks B (fun i j hij => (hstars hij).mono
    ((B i).subset_of_center_and_neighbors (hstar _ (hgood i)).1 (hstar _ (hgood i)).2.1)
    ((B j).subset_of_center_and_neighbors (hstar _ (hgood j)).1 (hstar _ (hgood j)).2.1)) hlink
  exact ⟨center, P, hgood, hstars, hP⟩

theorem pack_fans [Finite V] (lt : LT2019_3_5) (k : ℕ) :
    ∃ budget : ℕ, ∀ {G : SimpleGraph V} {Y good : Set V} (star : V → Set V),
      Disjoint good Y →
      (∀ x ∈ good, x ∈ star x ∧ G.neighborSet x ⊆ star x ∧ (star x).ncard ≤ 16) →
      (∀ H : Set V, H.ncard ≤ budget →
        ∃ x ∈ good, ∃ P : Fan G x Y 4, Disjoint (star x) H ∧ Disjoint P.vertices H) →
      ∃ (center : Fin k → V) (P : ∀ i, Fan G (center i) Y 3),
        (∀ i, center i ∈ good) ∧
        Pairwise (fun i j => Disjoint (star (center i)) (star (center j))) ∧
        Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices) := by
  obtain ⟨b, hb⟩ := pack_fans_uniform lt k
  exact ⟨b, hb⟩

private theorem constant_fiber {L : Type} [Finite L] {k u : ℕ} (f : Fin k → L)
    (hk : Nat.card L * (u - 1) < k) :
    ∃ a : L, ∃ e : Fin u ↪ Fin k, ∀ i, f (e i) = a := by
  classical
  let := Fintype.ofFinite L
  have hs : ∃ a : L, u ≤ (Finset.univ.filter (fun i => f i = a)).card := by
    by_contra! hn
    have hsum := Finset.card_eq_sum_card_fiberwise (f := f) (s := Finset.univ)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
    have hbound : ∑ a : L, (Finset.univ.filter (fun i => f i = a)).card ≤
        ∑ _ : L, (u - 1) := Finset.sum_le_sum (fun a _ => by have := hn a; omega)
    rw [Nat.card_eq_fintype_card] at hk
    simp only [Finset.card_univ, Fintype.card_fin] at hsum
    simp [← hsum] at hbound
    omega
  obtain ⟨a, ha⟩ := hs
  obtain ⟨S, hS, hcard⟩ := Finset.exists_subset_card_eq ha
  let e : Fin u ≃ S := (Fintype.equivFinOfCardEq (by simp [hcard])).symm
  exact ⟨a, ⟨fun i => (e i).val, Subtype.val_injective.comp e.injective⟩,
    fun i => (Finset.mem_filter.1 (hS (e i).2)).2⟩

/-- The common-label refinement of the fan-packing step. In Lemma 4.7 the
labels are the two-element subsets of the apex set. -/
theorem pack_fans_same_label_uniform (lt : LT2019_3_5) (u m : ℕ) :
    ∃ budget : ℕ, ∀ {V L : Type} [Finite V] [Finite L] {G : SimpleGraph V} {Y good : Set V}
      (_ : Nat.card L ≤ m) (star : V → Set V)
      (label : good → L),
      Disjoint good Y →
      (∀ x ∈ good, x ∈ star x ∧ G.neighborSet x ⊆ star x ∧ (star x).ncard ≤ 16) →
      (∀ H : Set V, H.ncard ≤ budget →
        ∃ x ∈ good, ∃ P : Fan G x Y 4, Disjoint (star x) H ∧ Disjoint P.vertices H) →
      ∃ (center : Fin u → good) (P : ∀ i, Fan G (center i).val Y 3) (a : L),
        (∀ i, label (center i) = a) ∧
        Pairwise (fun i j => Disjoint (star (center i).val) (star (center j).val)) ∧
        Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices) := by
  let k := m * (u - 1) + 1
  obtain ⟨budget, hpack⟩ := pack_fans_uniform lt k
  refine ⟨budget, ?_⟩
  intro V L _ _ G Y good hcard star label hY hstar hrobust
  obtain ⟨c, Q, hc, hstars, hQ⟩ := hpack star hY hstar hrobust
  obtain ⟨a, e, he⟩ := constant_fiber (fun i => label ⟨c i, hc i⟩)
    ((Nat.mul_le_mul_right (u - 1) hcard).trans_lt (Nat.lt_succ_self _))
  exact ⟨fun i => ⟨c (e i), hc (e i)⟩, fun i => Q (e i), a, he,
    fun _ _ h => hstars (e.injective.ne h), fun _ _ h => hQ (e.injective.ne h)⟩

theorem pack_fans_same_label [Finite V] {L : Type} [Finite L] (lt : LT2019_3_5) (u : ℕ) :
    ∃ budget : ℕ, ∀ {G : SimpleGraph V} {Y good : Set V} (star : V → Set V)
      (label : good → L),
      Disjoint good Y →
      (∀ x ∈ good, x ∈ star x ∧ G.neighborSet x ⊆ star x ∧ (star x).ncard ≤ 16) →
      (∀ H : Set V, H.ncard ≤ budget →
        ∃ x ∈ good, ∃ P : Fan G x Y 4, Disjoint (star x) H ∧ Disjoint P.vertices H) →
      ∃ (center : Fin u → good) (P : ∀ i, Fan G (center i).val Y 3) (a : L),
        (∀ i, label (center i) = a) ∧
        Pairwise (fun i j => Disjoint (star (center i).val) (star (center j).val)) ∧
        Pairwise (fun i j => Disjoint (P i).vertices (P j).vertices) := by
  obtain ⟨b, hb⟩ := pack_fans_same_label_uniform lt u (Nat.card L)
  exact ⟨b, hb (L := L) le_rfl⟩

/-- The separation condition on the internally four-connected torso needed
for the last step of Lemma 4.6. -/
def NoNontrivialThreeCut [Finite V] (G : SimpleGraph V) : Prop :=
  ∀ A B : Set V, Disjoint A B → (A ∪ B)ᶜ.ncard ≤ 3 →
    (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → A.ncard ≤ 1 ∨ B.ncard ≤ 1

/-- A degree-five vertex of the torso has a four-fan to any set of at
least five other retained vertices. -/
theorem four_fan_of_internal_connectivity [Finite V] (hc : NoNontrivialThreeCut G)
    (hx : 5 ≤ degree G x) (hY : 5 ≤ Y.ncard) (hxy : x ∉ Y) :
    Nonempty (Fan G x Y 4) := by
  classical
  let T := ({x} : Set V)ᶜ
  let H := G.induce T
  let X' : Set T := Subtype.val ⁻¹' G.neighborSet x
  let Y' : Set T := Subtype.val ⁻¹' Y
  have link : GraphMinor.HasDisjointPaths H X' Y' 4 := by
    apply GraphMinor.Menger.exists_disjointPaths H X' Y' inferInstance 4
    intro Z hZ
    by_contra! hz
    let cut : Set V := Subtype.val '' Z
    have hcZ : cut.ncard = Z.ncard := ncard_image_of_injective _ Subtype.val_injective
    let U : Set T := {v | ∃ a ∈ X', ∃ p : H.Walk a v, ∀ q ∈ p.support, q ∉ Z}
    have hUz : Disjoint U Z := Set.disjoint_left.2 (fun _ ⟨_, _, p, hp⟩ => hp _ p.end_mem_support)
    have hUY : Disjoint U Y' := by
      refine Set.disjoint_left.2 ?_
      rintro v ⟨a, ha, p, hp⟩ hv
      obtain ⟨q, hq, hqz⟩ := hZ ⟨a, v, p.toPath.val, p.toPath.property, ha, hv⟩
      exact hp q (p.support_toPath_subset_support hq) hqz
    let A := insert x (Subtype.val '' U)
    let B : Set V := Subtype.val '' (Zᶜ \ U)
    have hAB : Disjoint A B := by
      refine Set.disjoint_left.2 ?_
      rintro _ (rfl | ⟨a, ha, rfl⟩) ⟨b, hb, he⟩
      · exact b.2 he
      · have he' : b = a := Subtype.ext he
        exact hb.2 (he'.symm ▸ ha)
    have hoc : (A ∪ B)ᶜ = cut := by
      ext v
      by_cases hv : v = x
      · subst v
        refine ⟨fun h => (h (Or.inl (mem_insert _ _))).elim, ?_⟩
        rintro ⟨w, _, he⟩
        exact (w.2 he).elim
      · let v' : T := ⟨v, hv⟩
        have hvv : v'.val = v := rfl
        constructor
        · intro h
          refine ⟨v', ?_, hvv⟩
          by_contra hZ'
          by_cases hu : v' ∈ U
          · exact h (Or.inl (Or.inr ⟨v', hu, hvv⟩))
          · exact h (Or.inr ⟨v', ⟨hZ', hu⟩, hvv⟩)
        · rintro ⟨w, hw, rfl⟩ (ha | hb)
          · rcases ha with he | ⟨b, hb, he⟩
            · exact w.2 he
            · have he' : b = w := Subtype.ext he
              exact Set.disjoint_left.1 hUz (he' ▸ hb) hw
          · obtain ⟨b, hb, he⟩ := hb
            exact hb.1 ((Subtype.ext he : b = w).symm ▸ hw)
    have hA : 1 < A.ncard := by
      obtain ⟨v, hv, hvc⟩ := exists_mem_notMem_of_ncard_lt_ncard
        (show cut.ncard < (G.neighborSet x).ncard by
          rw [hcZ]
          exact hz.trans_le (Nat.le_trans (by decide : 4 ≤ 5) hx))
      let v' : T := ⟨v, hv.ne.symm⟩
      have hv' : v' ∈ U := ⟨v', hv, .nil, by
        intro a ha h
        have he : a = v' := by simpa using ha
        exact hvc ⟨a, h, congrArg Subtype.val he⟩⟩
      exact (one_lt_ncard (Set.toFinite A)).2 ⟨x, mem_insert _ _, v,
        Or.inr ⟨v', hv', rfl⟩, hv.ne⟩
    have hB : 1 < B.ncard := by
      have hs : Y \ cut ⊆ B := by
        intro v hv
        let v' : T := ⟨v, fun he => hxy (he ▸ hv.1)⟩
        exact ⟨v', ⟨fun h => hv.2 ⟨v', h, rfl⟩,
          fun h => Set.disjoint_left.1 hUY h hv.1⟩, rfl⟩
      have hcomp := ncard_le_ncard_sdiff_add_ncard Y cut
      have hsub := ncard_le_ncard hs
      omega
    have hres := hc A B hAB (by rw [hoc, hcZ]; omega) (by
      intro a ha b hb hab
      obtain ⟨v, hv, rfl⟩ := hb
      rcases ha with rfl | ⟨u, hu, rfl⟩
      · exact hv.2 ⟨v, hab, .nil, by
          intro w hw
          have he : w = v := by simpa using hw
          exact he ▸ hv.1⟩
      · obtain ⟨s, hs, p, hp⟩ := hu
        have e : H.Adj u v := hab
        apply hv.2
        refine ⟨s, hs, p.append e.toWalk, ?_⟩
        intro w hw
        rw [Walk.mem_support_append_iff] at hw
        rcases hw with hw | hw
        · exact hp w hw
        · have he : w = u ∨ w = v := by simpa [Adj.toWalk] using hw
          rcases he with rfl | rfl
          · exact hp _ p.end_mem_support
          · exact hv.1)
    omega
  obtain ⟨P, hP⟩ := link
  let incl : H →g G := ⟨Subtype.val, fun h => h⟩
  refine ⟨{
    first := fun i => (P i).first.val
    last := fun i => (P i).last.val
    edge := fun i => (P i).first_mem
    walk := fun i => (P i).walk.map incl
    isPath := fun i => (P i).isPath.map Subtype.val_injective
    last_mem := fun i => (P i).last_mem
    center_avoided := ?_
    disjoint := ?_ }⟩
  · intro i h
    rw [Walk.support_map] at h
    obtain ⟨w, _, he⟩ := List.mem_map.1 h
    exact w.2 he
  · intro i j hij
    refine Set.disjoint_left.2 ?_
    intro w hw hw'
    have hmem₁ : w ∈ ((P i).walk.support.map incl) := by simpa only [Walk.support_map, Set.mem_ofPred_eq] using hw
    have hmem₂ : w ∈ ((P j).walk.support.map incl) := by simpa only [Walk.support_map, Set.mem_ofPred_eq] using hw'
    obtain ⟨v, hv, he⟩ := List.mem_map.1 hmem₁
    obtain ⟨v', hv', he'⟩ := List.mem_map.1 hmem₂
    have eq : v = v' := Subtype.ext (he.trans he'.symm)
    exact Set.disjoint_left.1 (hP hij) hv (eq ▸ hv')

end Paper2.HighTangle
