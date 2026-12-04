module

public import Paper2.ExtKNTW18
import GraphMinor.GM09.Section8

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {S : Society V E}

/-- The slots of a directed circular arc, including its two ends.
Equal ends describe a single slot. -/
def arcSlots {n : ℕ} (a b : Fin (n + 1)) : Set (Fin (n + 1)) :=
  if a ≤ b then Icc a b else Ici a ∪ Iic b

/-- The gaps traversed by a directed circular arc. Gap `i` follows slot
`i`, including the wraparound gap after the last slot. -/
def arcGaps {n : ℕ} (a b : Fin (n + 1)) : Set (Fin (n + 1)) :=
  if a ≤ b then Ico a b else Ici a ∪ Iio b

/-- Cut at the wraparound gap and retain all vertices whose chosen arcs
traverse that gap in every bag. The depth is bounded by the budget at
the cut plus the budget at each remaining gap.

Using traversed gaps allows two adjacent slots to share a vertex whose
arc reaches them around the opposite side of the circle. -/
theorem linear_depth_of_arc_gaps {n d w : ℕ} {t : Fin (n + 1) → V}
    (ht : Function.Injective t) (hrange : range t = S.Ω.bar)
    (hcw : S.Ω.IsClockwiseSeq (List.ofFn t))
    (a b : V → Fin (n + 1))
    (hroot : ∀ i, i ∈ arcSlots (a (t i)) (b (t i)))
    (hcover : ∀ e ∈ E(S.G), ∃ i, ∀ v, S.G.Inc e v → i ∈ arcSlots (a v) (b v))
    (hgap : ∀ i : Fin n, {v ∈ V(S.G) | i.castSucc ∈ arcGaps (a v) (b v)}.ncard ≤ d)
    (hwrap : {v ∈ V(S.G) | Fin.last n ∈ arcGaps (a v) (b v)}.ncard ≤ w) :
    S.HasLinearDecompositionOfDepthLE (d + w) := by
  classical
  let lo (v : V) : ℕ := if a v ≤ b v then (a v).val else 0
  let hi (v : V) : ℕ := if a v ≤ b v then (b v).val else n
  have hbounds (v : V) : lo v ≤ hi v ∧ hi v ≤ n := by
    by_cases h : a v ≤ b v
    · simp only [lo, hi, h, ite_true]
      exact ⟨h, by have := (b v).isLt; omega⟩
    · simp [lo, hi, h]
  have hslot {v : V} {i : Fin (n + 1)} (h : i ∈ arcSlots (a v) (b v)) :
      lo v ≤ i.val ∧ i.val ≤ hi v := by
    by_cases hab : a v ≤ b v
    · simp only [arcSlots, lo, hi, hab, ite_true, mem_Icc] at h ⊢
      exact h
    · simp [lo, hi, hab]; omega
  choose index hindex using hcover
  let A (q : ℕ) : Set V := {v ∈ V(S.G) | lo v < q}
  let B (q : ℕ) : Set V := {v ∈ V(S.G) | q ≤ hi v}
  let L (q : ℕ) : Graph V E :=
    (S.G.induce (A q)).restrict {e | ∃ he : e ∈ E(S.G), (index e he).val < q}
  let R (q : ℕ) : Graph V E :=
    (S.G.induce (B q)).restrict {e | ∃ he : e ∈ E(S.G), q ≤ (index e he).val}
  have hL (q : ℕ) : L q ≤ S.G := restrict_le.trans (induce_le (fun _ h => h.1))
  have hR (q : ℕ) : R q ≤ S.G := restrict_le.trans (induce_le (fun _ h => h.1))
  have hLedge {q : ℕ} {e : E} (he : e ∈ E(S.G)) (hq : (index e he).val < q) :
      e ∈ E(L q) := by
    obtain ⟨x, y, hxy⟩ := S.G.exists_isLink_of_mem_edgeSet he
    exact (show (L q).IsLink e x y from
      ⟨⟨he, hq⟩, hxy, ⟨hxy.left_mem, (hslot (hindex e he x hxy.inc_left)).1.trans_lt hq⟩,
        ⟨hxy.right_mem, (hslot (hindex e he y hxy.inc_right)).1.trans_lt hq⟩⟩).edge_mem
  have hRedge {q : ℕ} {e : E} (he : e ∈ E(S.G)) (hq : q ≤ (index e he).val) :
      e ∈ E(R q) := by
    obtain ⟨x, y, hxy⟩ := S.G.exists_isLink_of_mem_edgeSet he
    exact (show (R q).IsLink e x y from
      ⟨⟨he, hq⟩, hxy, ⟨hxy.left_mem, hq.trans (hslot (hindex e he x hxy.inc_left)).2⟩,
        ⟨hxy.right_mem, hq.trans (hslot (hindex e he y hxy.inc_right)).2⟩⟩).edge_mem
  have hsep (q : ℕ) : IsGraphSeparation S.G (L q) (R q) := by
    refine ⟨hL q, hR q, ?_, ?_, ?_⟩
    · refine union_subset (hL q).vertexSet_mono (hR q).vertexSet_mono |>.antisymm ?_
      intro v hv
      rcases lt_or_ge (lo v) q with h | h
      · exact Or.inl ⟨hv, h⟩
      · exact Or.inr ⟨hv, h.trans (hbounds v).1⟩
    · refine union_subset (hL q).edgeSet_mono (hR q).edgeSet_mono |>.antisymm ?_
      intro e he
      rcases lt_or_ge (index e he).val q with h | h
      · exact Or.inl (hLedge he h)
      · exact Or.inr (hRedge he h)
    · rw [Set.disjoint_left]
      rintro e ⟨_, he, hl⟩ ⟨_, _, hr⟩
      exact (not_lt_of_ge hr) hl
  have hL0 : L 0 = ⊥ := by
    apply (Compatible.of_le_le (hL 0) bot_le).ext
    · change A 0 = ∅
      simp [A]
    · apply eq_empty_iff_forall_notMem.mpr
      rintro e ⟨_, he, h⟩
      exact Nat.not_lt_zero (index e he).val h
  have hLn : L (n + 1) = S.G := by
    refine (Compatible.of_le_le (hL _) le_rfl).ext ?_ ?_
    · exact (hL _).vertexSet_mono.antisymm fun v hv =>
        ⟨hv, Nat.lt_succ_of_le ((hbounds v).1.trans (hbounds v).2)⟩
    · exact (hL _).edgeSet_mono.antisymm fun _ he => hLedge he (index _ he).isLt
  have hLm : ∀ p q, p ≤ q → q ≤ n + 1 → L p ≤ L q := by
    intro p q hp _
    rw [(Compatible.of_le_le (hL p) (hL q)).le_iff]
    refine ⟨fun v hv => ⟨hv.1, hv.2.trans_le hp⟩, ?_⟩
    rintro e ⟨_, he, he'⟩
    exact hLedge he (he'.trans_le hp)
  have hRm : ∀ p q, p ≤ q → q ≤ n + 1 → R q ≤ R p := by
    intro p q hp _
    rw [(Compatible.of_le_le (hR q) (hR p)).le_iff]
    refine ⟨fun v hv => ⟨hv.1, hp.trans hv.2⟩, ?_⟩
    rintro e ⟨_, he, he'⟩
    exact hRedge he (hp.trans he')
  have hpref : ∀ q ≤ n + 1, CyclicPerm.prefixSet t q ⊆ V(L q) := by
    intro q _ v hv
    have hv' : v ∈ range t := CyclicPerm.prefixSet_union_suffixSet t q ▸ Or.inl hv
    obtain ⟨i, rfl⟩ := hv'
    have hiq : i.val < q := by
      by_contra! h
      exact Set.disjoint_left.mp (CyclicPerm.disjoint_prefixSet_suffixSet ht q) hv
        (CyclicPerm.suffixSet_anti t h (CyclicPerm.mem_suffixSet_self t i))
    exact ⟨S.bar_subset (hrange ▸ mem_range_self i), (hslot (hroot i)).1.trans_lt hiq⟩
  have hsuff : ∀ q ≤ n + 1, CyclicPerm.suffixSet t q ⊆ V(R q) := by
    intro q _ v hv
    have hv' : v ∈ range t := CyclicPerm.prefixSet_union_suffixSet t q ▸ Or.inr hv
    obtain ⟨i, rfl⟩ := hv'
    have hiq : q ≤ i.val := by
      by_contra! h
      exact Set.disjoint_left.mp (CyclicPerm.disjoint_prefixSet_suffixSet ht q)
        (CyclicPerm.prefixSet_mono t (Nat.succ_le_of_lt h) (CyclicPerm.mem_prefixSet_succ t i)) hv
    exact ⟨S.bar_subset (hrange ▸ mem_range_self i), hiq.trans (hslot (hroot i)).2⟩
  have hd : ∀ q, 1 ≤ q → q < n + 1 → (V(L q) ∩ V(R q)).ncard ≤ d + w := by
    intro q hq hqn
    let i : Fin n := ⟨q - 1, by omega⟩
    let D := {v ∈ V(S.G) | i.castSucc ∈ arcGaps (a v) (b v)}
    let W := {v ∈ V(S.G) | Fin.last n ∈ arcGaps (a v) (b v)}
    have hfin : (D ∪ W).Finite := S.finite_V.subset (union_subset (fun _ h => h.1) (fun _ h => h.1))
    refine (ncard_le_ncard ?_ hfin).trans ((ncard_union_le D W).trans (Nat.add_le_add (hgap i) hwrap))
    rintro v ⟨hvL, hvR⟩
    by_cases hab : a v ≤ b v
    · left
      refine ⟨hvL.1, ?_⟩
      have h₁ : (a v).val < q := by simpa [A, lo, hab] using hvL.2
      have h₂ : q ≤ (b v).val := by simpa [B, hi, hab] using hvR.2
      simp only [arcGaps, hab, ite_true, mem_Ico, Fin.le_def, Fin.lt_def, Fin.val_castSucc]
      exact ⟨by change (a v).val ≤ q - 1; omega, by change q - 1 < (b v).val; omega⟩
    · exact Or.inr ⟨hvL.1, by simp [arcGaps, hab, Fin.le_last]⟩
  obtain ⟨hX, hXd⟩ :=
    S.isLinearDecomposition_of_nested_separations ht hrange hcw hL0 hLn (fun q _ => hsep q) hLm hRm hpref hsuff hd
  exact ⟨n + 1, t, _, hX, hXd⟩

/-- The bags of a linear decomposition give directed arcs with the same
internal gap budget and zero load at the wraparound gap. -/
theorem arcs_of_linear_decomposition {n d : ℕ} {t : Fin (n + 1) → V}
    {X : Fin (n + 1) → Graph V E} (hX : S.IsLinearDecomposition t X)
    (hd : ∀ i j, i < j → (V(X i) ∩ V(X j)).ncard ≤ d) :
    ∃ a b : V → Fin (n + 1),
      (∀ i, i ∈ arcSlots (a (t i)) (b (t i))) ∧
      (∀ e ∈ E(S.G), ∃ i, ∀ v, S.G.Inc e v → i ∈ arcSlots (a v) (b v)) ∧
      (∀ i : Fin n, {v ∈ V(S.G) | i.castSucc ∈ arcGaps (a v) (b v)}.ncard ≤ d) ∧
      {v ∈ V(S.G) | Fin.last n ∈ arcGaps (a v) (b v)} = ∅ := by
  classical
  have hinterval (v : V) (hv : v ∈ V(S.G)) :
      ∃ a b : Fin (n + 1), a ≤ b ∧ ∀ i, v ∈ V(X i) ↔ i ∈ Icc a b := by
    let I := Finset.univ.filter fun i : Fin (n + 1) => v ∈ V(X i)
    have hI : I.Nonempty := by
      rw [← hX.union_eq, vertexSet_subgraphSUnion] at hv
      obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.mp hv
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩⟩
    let a := I.min' hI
    let b := I.max' hI
    have ha := Finset.min'_mem I hI
    have hb := Finset.max'_mem I hI
    refine ⟨a, b, Finset.min'_le I b hb, ?_⟩
    intro i
    constructor
    · intro hi
      have hI' : i ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩
      exact ⟨Finset.min'_le I i hI', Finset.le_max' I i hI'⟩
    · intro hi
      have hAB : v ∈ V(subgraphInter S.G (X a) (X b)) :=
        (vertexSet_subgraphInter _ _ _).symm ▸
          ⟨(Finset.mem_filter.mp ha).2, (Finset.mem_filter.mp hb).2⟩
      exact (hX.inter_le a i b hi.1 hi.2).vertexSet_mono hAB
  choose lo hi hlohi hslots using hinterval
  let a (v : V) := if hv : v ∈ V(S.G) then lo v hv else 0
  let b (v : V) := if hv : v ∈ V(S.G) then hi v hv else 0
  have hle {v : V} (hv : v ∈ V(S.G)) : a v ≤ b v := by
    simpa only [a, b, hv, dite_true] using hlohi v hv
  have hmem {v : V} {i : Fin (n + 1)} (hv : v ∈ V(S.G)) :
      v ∈ V(X i) ↔ i ∈ arcSlots (a v) (b v) := by
    rw [arcSlots, ite_eq_left (hle hv)]
    simpa only [a, b, hv, dite_true] using hslots v hv i
  refine ⟨a, b, fun i => (hmem (hX.le_G i |>.vertexSet_mono (hX.mem_vertexSet i))).mp
    (hX.mem_vertexSet i), ?_, ?_, ?_⟩
  · intro e he
    rw [← hX.union_eq, edgeSet_subgraphSUnion (by rintro _ ⟨i, rfl⟩; exact hX.le_G i)] at he
    obtain ⟨_, ⟨i, rfl⟩, hei⟩ := mem_iUnion₂.mp he
    refine ⟨i, fun v hv => (hmem hv.vertex_mem).mp ?_⟩
    obtain ⟨x, y, hxy⟩ := (X i).exists_isLink_of_mem_edgeSet hei
    exact isLink_iff_inc.mp (hxy.mono (hX.le_G i)) |>.2.2 v hv |>.elim
      (fun h => h ▸ hxy.left_mem) (fun h => h ▸ hxy.right_mem)
  · intro i
    refine (ncard_le_ncard ?_ (S.finite_V.subset
      (inter_subset_left.trans (hX.le_G i.castSucc).vertexSet_mono))).trans
      (hd i.castSucc i.succ i.castSucc_lt_succ)
    rintro v ⟨hv, hg⟩
    have h := hle hv
    simp only [arcGaps, h, ite_true, mem_Ico] at hg
    have h₁ : i.castSucc ≤ b v := hg.2.le
    have h₂ : a v ≤ i.succ := hg.1.trans i.castSucc_le_succ
    have h₃ : i.succ ≤ b v := show i.val + 1 ≤ (b v).val from hg.2
    exact ⟨(hmem hv).mpr (by simp [arcSlots, h, hg.1, h₁]),
      (hmem hv).mpr (by simp [arcSlots, h, h₂, h₃])⟩
  · rw [eq_empty_iff_forall_notMem]
    rintro v ⟨hv, hlast⟩
    simp only [arcGaps, hle hv, ite_true, mem_Ico] at hlast
    exact (not_lt_of_ge (Fin.le_last _)) hlast.2

/-- Collapse or subdivide boundary blocks. Old slots map by `f`, and the
gap following a new slot `j` is charged to the last old slot `g j` mapped
at or before `j`. The same old gap can be used for several new gaps.
When the two ends of a wrapped arc collapse to one slot, the entire new
circle of slots may be needed. -/
theorem reindex_arc {m n : ℕ} {f : Fin (n + 1) → Fin (m + 1)}
    {g : Fin (m + 1) → Fin (n + 1)} (hfg : GaloisConnection f g)
    (a b : Fin (n + 1)) :
    ∃ p q : Fin (m + 1), f '' arcSlots a b ⊆ arcSlots p q ∧
      ∀ j ∈ arcGaps p q, g j ∈ arcGaps a b := by
  have hmono := hfg.monotone_l
  have le_cut {u : Fin (n + 1)} {j : Fin (m + 1)} (h : f u ≤ j) : u ≤ g j :=
    (hfg u j).mp h
  have cut_lt {u : Fin (n + 1)} {j : Fin (m + 1)} (h : j < f u) : g j < u :=
    lt_of_not_ge (fun h' => h.not_ge ((hfg u j).mpr h'))
  by_cases h : a ≤ b
  · have hf := hmono h
    refine ⟨f a, f b, ?_, ?_⟩
    · rw [arcSlots, arcSlots, ite_eq_left h, ite_eq_left hf]
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨hmono hi.1, hmono hi.2⟩
    · intro j hj
      rw [arcGaps, ite_eq_left hf] at hj
      rw [arcGaps, ite_eq_left h]
      exact ⟨le_cut hj.1, cut_lt hj.2⟩
  · have hf := hmono (le_of_not_ge h)
    rcases hf.lt_or_eq with hf | he
    · refine ⟨f a, f b, ?_, ?_⟩
      · rw [arcSlots, arcSlots, ite_eq_right h, ite_eq_right hf.not_ge]
        rintro _ ⟨i, hi | hi, rfl⟩
        · exact Or.inl (hmono hi)
        · exact Or.inr (hmono hi)
      · intro j hj
        rw [arcGaps, ite_eq_right hf.not_ge] at hj
        rw [arcGaps, ite_eq_right h]
        exact hj.imp le_cut cut_lt
    · refine ⟨0, Fin.last m, ?_, ?_⟩
      · intro j _
        rw [arcSlots, ite_eq_left (Fin.zero_le _)]
        exact ⟨Fin.zero_le _, Fin.le_last _⟩
      · intro j _
        rw [arcGaps, ite_eq_right h]
        rcases le_or_gt (f a) j with hj | hj
        · exact Or.inl (le_cut hj)
        · exact Or.inr (cut_lt (he.symm ▸ hj))

private theorem merge_straight_and_wrapped {n : ℕ} {a b c d : Fin (n + 1)}
    (hcd : d < c) (h : (Icc a b ∩ (Ici c ∪ Iic d)).Nonempty) :
    ∃ p q : Fin (n + 1), Icc a b ∪ (Ici c ∪ Iic d) ⊆ arcSlots p q ∧
      arcGaps p q ⊆ Ico a b ∪ (Ici c ∪ Iio d) := by
  obtain ⟨i, hi, hj⟩ := h
  have hoverlap : a ≤ d ∨ c ≤ b :=
    hj.elim (fun hc => Or.inr (hc.trans hi.2)) (fun hd => Or.inl (hi.1.trans hd))
  by_cases had : a ≤ d
  · by_cases hcb : c ≤ b
    · refine ⟨0, Fin.last n, ?_, ?_⟩
      · exact fun j _ => by simp [arcSlots, Fin.le_last]
      · intro j _
        simp only [mem_union, mem_Ici, mem_Iio, mem_Ico]
        omega
    · have hb : max b d < c := max_lt (lt_of_not_ge hcb) hcd
      refine ⟨c, max b d, ?_, ?_⟩
      · rw [arcSlots, ite_eq_right hb.not_ge]
        intro j hj'
        simp only [mem_union, mem_Icc, mem_Ici, mem_Iic, le_max_iff] at hj' ⊢
        omega
      · rw [arcGaps, ite_eq_right hb.not_ge]
        intro j hj'
        simp only [mem_union, mem_Ici, mem_Iio, mem_Ico, lt_max_iff] at hj' ⊢
        omega
  · have hcb := hoverlap.resolve_left had
    have ha : d < min a c := lt_min (lt_of_not_ge had) hcd
    refine ⟨min a c, d, ?_, ?_⟩
    · rw [arcSlots, ite_eq_right ha.not_ge]
      intro j hj'
      simp only [mem_union, mem_Icc, mem_Ici, mem_Iic, min_le_iff] at hj' ⊢
      omega
    · rw [arcGaps, ite_eq_right ha.not_ge]
      intro j hj'
      simp only [mem_union, mem_Ici, mem_Iio, mem_Ico, min_le_iff] at hj' ⊢
      omega

/-- Attach an arc of occurrences to an existing arc at a shared slot.
The combined arc needs only gaps traversed by at least one of the two
original arcs. -/
theorem merge_arcs_at_common_slot {n : ℕ} {a b c d : Fin (n + 1)}
    (h : (arcSlots a b ∩ arcSlots c d).Nonempty) :
    ∃ p q, arcSlots a b ∪ arcSlots c d ⊆ arcSlots p q ∧
      arcGaps p q ⊆ arcGaps a b ∪ arcGaps c d := by
  by_cases hab : a ≤ b <;> by_cases hcd : c ≤ d
  · simp only [arcSlots, arcGaps, hab, hcd, ite_true] at h ⊢
    obtain ⟨i, hi, hj⟩ := h
    have hbc : c ≤ b := hj.1.trans hi.2
    have had : a ≤ d := hi.1.trans hj.2
    have hm : min a c ≤ max b d := (min_le_left _ _).trans (hab.trans (le_max_left _ _))
    refine ⟨min a c, max b d, ?_, ?_⟩
    · intro j hj'
      simp only [hm, ite_true, mem_union, mem_Icc, min_le_iff, le_max_iff] at hj' ⊢
      omega
    · intro j hj'
      simp only [hm, ite_true, mem_union, mem_Ico, min_le_iff, lt_max_iff] at hj' ⊢
      omega
  · simpa only [arcSlots, arcGaps, hab, hcd, ite_true, ite_false] using
      merge_straight_and_wrapped (lt_of_not_ge hcd)
        (by simpa only [arcSlots, hab, hcd, ite_true, ite_false] using h)
  · simp only [arcSlots, arcGaps, hab, hcd, ite_true, ite_false] at h ⊢
    rw [union_comm (Ici a ∪ Iic b) (Icc c d), union_comm (Ici a ∪ Iio b) (Ico c d)]
    rw [inter_comm] at h
    exact merge_straight_and_wrapped (lt_of_not_ge hab) h
  · simp only [arcSlots, arcGaps, hab, hcd, ite_false] at h ⊢
    by_cases hm : max b d < min a c
    · refine ⟨min a c, max b d, ?_, ?_⟩
      · intro j hj'
        simp only [hm.not_ge, ite_false, mem_union, mem_Ici, mem_Iic, min_le_iff, le_max_iff] at hj' ⊢
        omega
      · intro j hj'
        simp only [hm.not_ge, ite_false, mem_union, mem_Ici, mem_Iio, min_le_iff, lt_max_iff] at hj' ⊢
        omega
    · refine ⟨0, Fin.last n, fun j _ => by simp [Fin.le_last], ?_⟩
      intro j _
      have hm' : min a c ≤ max b d := le_of_not_gt hm
      simp only [mem_union, mem_Ici, mem_Iio]
      rw [min_le_iff] at hm'
      simp only [le_max_iff] at hm'
      omega

end Paper2.ExtKNTW18Leaps
