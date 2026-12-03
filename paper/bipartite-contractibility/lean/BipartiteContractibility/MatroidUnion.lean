import BipartiteContractibility.GraphicRank
import Mathlib.Data.Fintype.Sigma

/-! The graphic matroid union rank formula by tight-set induction. -/

namespace BipartiteContractibility

open Set
open scoped BigOperators

universe u v w

variable {E : Type u} {J : Type w} {V : J → Type v}

/-- A family of pairwise disjoint forests drawn from the available labels. -/
def Packing (M : (j : J) → LabelledGraph E (V j)) (S : Set E) (I : J → Set E) : Prop :=
  (∀ j, I j ⊆ S ∧ (M j).Forest (I j)) ∧
    Pairwise (fun i j => Disjoint (I i) (I j))

variable [Finite E] [Fintype J]

private theorem sum_ncard_le_of_disjoint {S : Set E} {I : J → Set E}
    (hI : ∀ j, I j ⊆ S) (hd : Pairwise (fun i j => Disjoint (I i) (I j))) :
    ∑ j, (I j).ncard ≤ S.ncard := by
  classical
  letI (j : J) := Fintype.ofFinite (I j)
  letI := Fintype.ofFinite S
  let f : (Σ j, I j) → S := fun p => ⟨p.2, hI p.1 p.2.2⟩
  have hf : Function.Injective f := by
    intro ⟨i, x⟩ ⟨j, y⟩ h
    have hxy : x.1 = y.1 := congrArg Subtype.val h
    by_cases hij : i = j
    · subst j
      rw [Subtype.ext hxy]
    · exact ((Set.disjoint_left.mp (hd hij)) x.2 (hxy.symm ▸ y.2)).elim
  simpa only [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card, Fintype.card_sigma] using
    (Nat.card_le_card_of_injective f hf)

private theorem pointwise_eq_of_sum_eq {f g : J → ℕ}
    (hle : ∀ j, f j ≤ g j) (heq : ∑ j, f j = ∑ j, g j) (j : J) : f j = g j := by
  by_contra hne
  have hlt : f j < g j := lt_of_le_of_ne (hle j) hne
  exact (Finset.sum_lt_sum (fun i _ => hle i) ⟨j, Finset.mem_univ j, hlt⟩).ne heq

variable [∀ j, Finite (V j)] (M : (j : J) → LabelledGraph E (V j))

/-- The elementary upper bound at an arbitrary label set. -/
theorem packing_upper_bound {S X : Set E} {I : J → Set E} (hI : Packing M S I) :
    ∑ j, Nat.card (I j) ≤ Nat.card ↥(S \ X) + ∑ j, (M j).rank X := by
  simp only [Nat.card_coe_set_eq]
  have hsplit (j : J) : (I j).ncard = (I j \ X).ncard + (I j ∩ X).ncard := by
    have hd : Disjoint (I j \ X) (I j ∩ X) := by
      exact Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.2)
    rw [← ncard_union_eq hd, diff_union_inter]
  have hd : Pairwise (fun i j => Disjoint (I i \ X) (I j \ X)) :=
    fun i j hij => (hI.2 hij).mono diff_subset diff_subset
  have h₁ := sum_ncard_le_of_disjoint (fun j => diff_subset_diff_left (hI.1 j).1) hd
  have h₂ : ∑ j, (I j ∩ X).ncard ≤ ∑ j, (M j).rank X :=
    Finset.sum_le_sum (fun j _ => by
      rw [((hI.1 j).2.mono inter_subset_left).ncard_eq]
      exact (M j).rank_mono inter_subset_right)
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib]
  omega

omit [Finite E] [Fintype J] [∀ j, Finite (V j)] in
private theorem empty_packing (S : Set E) : Packing M S (fun _ => ∅) :=
  ⟨fun j => ⟨empty_subset S, (M j).forest_empty⟩, fun _ _ _ => by simp⟩

omit [∀ j, Finite (V j)] in
private theorem union_packing {T U : Set E} {I K : J → Set E}
    (hI : Packing M T I) (hK : (∀ j, K j ⊆ U) ∧ Pairwise (fun i j => Disjoint (K i) (K j)))
    (hdisj : Disjoint T U) (hF : ∀ j, (M j).Forest (I j ∪ K j)) :
    Packing M (T ∪ U) (fun j => I j ∪ K j) ∧
      ∑ j, (I j ∪ K j).ncard = ∑ j, (I j).ncard + ∑ j, (K j).ncard := by
  constructor
  · refine ⟨fun j => ⟨union_subset_union (hI.1 j).1 (hK.1 j), hF j⟩, ?_⟩
    intro i j hij
    exact disjoint_union_left.mpr ⟨disjoint_union_right.mpr
      ⟨hI.2 hij, hdisj.mono (hI.1 i).1 (hK.1 j)⟩, disjoint_union_right.mpr
      ⟨hdisj.symm.mono (hK.1 i) (hI.1 j).1, hK.2 hij⟩⟩
  · rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun j _ => ncard_union_eq (hdisj.mono (hI.1 j).1 (hK.1 j)))

private theorem ncard_lt_of_subset_ne {X S : Set E} (h : X ⊆ S) (hne : X ≠ S) :
    X.ncard < S.ncard := Set.ncard_lt_ncard (Set.ssubset_iff_subset_ne.mpr ⟨h, hne⟩)

omit [Finite E] in
private theorem nonempty_diff_ne_self {S X : Set E} (hXS : X ⊆ S) (hX : X.Nonempty) :
    S \ X ≠ S := by
  intro h
  obtain ⟨x, hx⟩ := hX
  have hx' : x ∈ S \ X := by rw [h]; exact hXS hx
  exact hx'.2 hx

/--
A budget of (k) unallocated labels suffices exactly when each subset
has at most (k) more labels than the sum of its graphic ranks.

For sufficiency, split at a nonempty proper subset attaining equality.
Allocate that subset first, then work in the projections contracted by it.
If every such subset has slack, set aside an edge or allocate a nonloop,
and use the slack to pass to the smaller remaining label set.
-/
private theorem exists_packing_of_capacity :
    ∀ (S : Set E) (k : ℕ) (W : J → Type v) [∀ j, Finite (W j)]
      (N : (j : J) → LabelledGraph E (W j)),
      (∀ X ⊆ S, X.ncard ≤ k + ∑ j, (N j).rank X) →
      ∃ I, Packing N S I ∧ S.ncard ≤ k + ∑ j, (I j).ncard := by
  classical
  intro S
  induction S using (measure (fun s : Set E => s.ncard)).wf.induction with
  | h S ih =>
    intro k W _ N hcap
    by_cases hempty : S = ∅
    · subst S
      exact ⟨fun _ => ∅, empty_packing N _, by simp⟩
    by_cases htight : ∃ T ⊆ S, T.Nonempty ∧ T ≠ S ∧
        T.ncard = k + ∑ j, (N j).rank T
    · obtain ⟨T, hTS, hT, hnTS, hTc⟩ := htight
      obtain ⟨I, hI, hIc⟩ := ih T (ncard_lt_of_subset_ne hTS hnTS) k W N
        (fun Y hYT => hcap Y (hYT.trans hTS))
      have hle (j : J) : (I j).ncard ≤ (N j).rank T := by
        rw [(hI.1 j).2.ncard_eq]
        exact (N j).rank_mono (hI.1 j).1
      have hisum : ∑ j, (I j).ncard = ∑ j, (N j).rank T := by
        have := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => hle j)
        omega
      have hr (j : J) : (N j).rank (I j) = (N j).rank T :=
        (hI.1 j).2.ncard_eq.symm.trans (pointwise_eq_of_sum_eq hle hisum j)
      let U := S \ T
      let C (j : J) := (N j).contract T
      have hU : U.ncard < S.ncard :=
        ncard_lt_of_subset_ne diff_subset (nonempty_diff_ne_self hTS hT)
      have hc (Y : Set E) (hYU : Y ⊆ U) : Y.ncard ≤ 0 + ∑ j, (C j).rank Y := by
        have hd : Disjoint T Y := disjoint_sdiff_right.mono_right hYU
        have hs := hcap (T ∪ Y) (union_subset hTS (hYU.trans diff_subset))
        rw [ncard_union_eq hd, Finset.sum_congr rfl
          (fun j _ => (N j).rank_union_contract T Y), Finset.sum_add_distrib] at hs
        change T.ncard + Y.ncard ≤ k + ((∑ j, (N j).rank T) + ∑ j, (C j).rank Y) at hs
        omega
      obtain ⟨K, hK, hKc⟩ := ih U hU 0 (fun j => Quotient ((N j).componentSetoid T)) C hc
      have hF (j : J) : (N j).Forest (I j ∪ K j) := by
        have hspan := (N j).spans_of_rank_eq (hI.1 j).1 (hr j)
        have hcard := ncard_union_eq (disjoint_sdiff_right.mono (hI.1 j).1 (hK.1 j).1)
        rw [(N j).forest_iff_ncard, hcard, (N j).rank_union_eq_of_spans (hI.1 j).1 hspan,
          (N j).rank_union_contract, (hI.1 j).2.ncard_eq, hr]
        rw [(hK.1 j).2.ncard_eq]
      obtain ⟨hp, hcard⟩ := union_packing N hI ⟨fun j => (hK.1 j).1, hK.2⟩
        disjoint_sdiff_right hF
      have hTU : T ∪ U = S := by rw [union_comm, diff_union_of_subset hTS]
      rw [hTU] at hp
      have hS : S.ncard = T.ncard + U.ncard := by
        rw [← ncard_union_eq disjoint_sdiff_right, hTU]
      exact ⟨_, hp, by omega⟩
    · obtain ⟨e, he⟩ := nonempty_iff_ne_empty.mpr hempty
      let T : Set E := {e}
      let U := S \ T
      have hTS : T ⊆ S := singleton_subset_iff.mpr he
      have hU : U.ncard < S.ncard :=
        ncard_lt_of_subset_ne diff_subset (nonempty_diff_ne_self hTS ⟨e, rfl⟩)
      have hTc : T.ncard = 1 := ncard_singleton e
      have hTU : T ∪ U = S := by rw [union_comm, diff_union_of_subset hTS]
      have hS : S.ncard = 1 + U.ncard := by
        rw [← hTc, ← ncard_union_eq disjoint_sdiff_right, hTU]
      have hslack {Y : Set E} (hYU : Y ⊆ U) (hY : Y.Nonempty) :
          Y.ncard < k + ∑ j, (N j).rank Y := by
        have hYS := hYU.trans (show U ⊆ S from diff_subset)
        have hne : Y ≠ S := by
          intro h
          subst Y
          exact (hYU he).2 rfl
        have hle := hcap Y hYS
        exact lt_of_le_of_ne hle (fun heq => htight ⟨Y, hYS, hY, hne, heq⟩)
      by_cases hall : ∃ i : J, (N i).rank T = 1
      · obtain ⟨i, hi⟩ := hall
        let A (j : J) := if j = i then T else ∅
        let C (j : J) := (N j).contract (A j)
        have hA : Packing N T A := by
          constructor
          · intro j
            by_cases hj : j = i
            · subst j
              simpa only [A, if_pos rfl, subset_refl, true_and, (N i).forest_iff_ncard, hTc] using hi.symm
            · simp [A, hj]
          · intro j l hjl
            by_cases hj : j = i
            · have hl : l ≠ i := fun h => hjl (hj.trans h.symm)
              simp [A, hj, hl]
            · simp [A, hj]
        have hasum : ∑ j, (A j).ncard = 1 := by simp [A, apply_ite, hTc]
        have hrsum : ∑ j, (N j).rank (A j) = 1 := by
          rw [← hasum]
          exact Finset.sum_congr rfl (fun j _ => (hA.1 j).2.ncard_eq.symm)
        have hc (Y : Set E) (hYU : Y ⊆ U) : Y.ncard ≤ k + ∑ j, (C j).rank Y := by
          by_cases hY : Y.Nonempty
          · have hs := hslack hYU hY
            have hle : ∑ j, (N j).rank Y ≤ ∑ j, ((N j).rank (A j) + (C j).rank Y) :=
              Finset.sum_le_sum (fun j _ => by
                change _ ≤ _ + ((N j).contract (A j)).rank Y
                rw [← (N j).rank_union_contract]
                exact (N j).rank_mono subset_union_right)
            rw [Finset.sum_add_distrib, hrsum] at hle
            omega
          · obtain rfl : Y = ∅ := not_nonempty_iff_eq_empty.mp hY
            simp
        obtain ⟨K, hK, hKc⟩ := ih U hU k (fun j => Quotient ((N j).componentSetoid (A j))) C hc
        have hF (j : J) : (N j).Forest (A j ∪ K j) :=
          (N j).forest_union_of_contract (hA.1 j).2 (hK.1 j).2
            (disjoint_sdiff_right.mono (hA.1 j).1 (hK.1 j).1)
        obtain ⟨hp, hcard⟩ := union_packing N hA ⟨fun j => (hK.1 j).1, hK.2⟩
          disjoint_sdiff_right hF
        rw [hTU] at hp
        exact ⟨_, hp, by omega⟩
      · have hz : ∑ j, (N j).rank T = 0 := Finset.sum_eq_zero (fun j _ => by
          have h := (N j).rank_singleton_le e
          have hne : (N j).rank T ≠ 1 := fun h' => hall ⟨j, h'⟩
          change (N j).rank T ≤ 1 at h
          omega)
        have htk := hcap T hTS
        have hc (Y : Set E) (hYU : Y ⊆ U) : Y.ncard ≤ k - 1 + ∑ j, (N j).rank Y := by
          by_cases hY : Y.Nonempty
          · have hs := hslack hYU hY
            omega
          · obtain rfl : Y = ∅ := not_nonempty_iff_eq_empty.mp hY
            simp
        obtain ⟨K, hK, hKc⟩ := ih U hU (k - 1) W N hc
        exact ⟨K, ⟨fun j => ⟨(hK.1 j).1.trans diff_subset, (hK.1 j).2⟩, hK.2⟩, by omega⟩

omit [∀ j, Finite (V j)] in
theorem exists_maximizing_packing (S : Set E) :
    ∃ I, Packing M S I ∧
      ∀ K, Packing M S K → ∑ j, Nat.card (K j) ≤ ∑ j, Nat.card (I j) := by
  classical
  let P (n : ℕ) := ∃ I, Packing M S I ∧ (∑ j, Nat.card (I j)) = n
  have hP : P 0 := ⟨fun _ => ∅, empty_packing M S, by simp [Nat.card_coe_set_eq]⟩
  obtain ⟨I, hI, hIc⟩ := Nat.findGreatest_spec (Nat.zero_le S.ncard) hP
  refine ⟨I, hI, fun K hK => ?_⟩
  rw [hIc]
  apply Nat.le_findGreatest
  · simp only [Nat.card_coe_set_eq]
    exact sum_ncard_le_of_disjoint (fun j => (hK.1 j).1) hK.2
  · exact ⟨K, hK, rfl⟩

/-- Edmonds' rank equality for a finite family of edge-labelled multigraphs. -/
theorem graphic_union_rank {S : Set E} {I : J → Set E} (hI : Packing M S I)
    (hmax : ∀ K, Packing M S K → ∑ j, Nat.card (K j) ≤ ∑ j, Nat.card (I j)) :
    ∃ X ⊆ S, ∑ j, Nat.card (I j) = Nat.card ↥(S \ X) + ∑ j, (M j).rank X := by
  classical
  simp only [Nat.card_coe_set_eq] at hmax ⊢
  let r := ∑ j, (I j).ncard
  have hrle : r ≤ S.ncard := sum_ncard_le_of_disjoint (fun j => (hI.1 j).1) hI.2
  by_cases hr : r = S.ncard
  · exact ⟨∅, empty_subset S, by simpa using hr⟩
  by_contra h
  have hc (X : Set E) (hXS : X ⊆ S) :
      X.ncard ≤ S.ncard - r - 1 + ∑ j, (M j).rank X := by
    have hle := packing_upper_bound M (X := X) hI
    simp only [Nat.card_coe_set_eq] at hle
    have hlt : r < (S \ X).ncard + ∑ j, (M j).rank X :=
      lt_of_le_of_ne hle (fun heq => h ⟨X, hXS, heq⟩)
    have hXS' := Set.ncard_le_ncard hXS
    rw [ncard_diff hXS] at hlt
    omega
  obtain ⟨K, hK, hKc⟩ := exists_packing_of_capacity S (S.ncard - r - 1) V M hc
  have hKle : ∑ j, (K j).ncard ≤ r := hmax K hK
  omega

/-- Equality in the rank bound forces each selected forest to span its projection. -/
theorem graphic_union_equality_spans {S X : Set E} {I : J → Set E} (hI : Packing M S I)
    (heq : ∑ j, Nat.card (I j) = Nat.card ↥(S \ X) + ∑ j, (M j).rank X) :
    ∀ j, (M j).Spans (I j ∩ X) X := by
  simp only [Nat.card_coe_set_eq] at heq
  have hsplit (j : J) : (I j).ncard = (I j \ X).ncard + (I j ∩ X).ncard := by
    have hd : Disjoint (I j \ X) (I j ∩ X) :=
      Set.disjoint_left.mpr (fun _ hx hy => hx.2 hy.2)
    rw [← ncard_union_eq hd, diff_union_inter]
  have hd : Pairwise (fun i j => Disjoint (I i \ X) (I j \ X)) :=
    fun i j hij => (hI.2 hij).mono diff_subset diff_subset
  have h₁ := sum_ncard_le_of_disjoint (fun j => diff_subset_diff_left (hI.1 j).1) hd
  have h₂ (j : J) : (I j ∩ X).ncard ≤ (M j).rank X := by
    rw [((hI.1 j).2.mono inter_subset_left).ncard_eq]
    exact (M j).rank_mono inter_subset_right
  have hsum₁ := Finset.sum_le_sum (fun j (_ : j ∈ Finset.univ) => h₂ j)
  rw [Finset.sum_congr rfl (fun j _ => hsplit j), Finset.sum_add_distrib] at heq
  have hsum₂ : ∑ j, (I j ∩ X).ncard = ∑ j, (M j).rank X := by omega
  intro j
  refine (M j).spans_of_rank_eq inter_subset_right ?_
  rw [← ((hI.1 j).2.mono inter_subset_left).ncard_eq]
  exact pointwise_eq_of_sum_eq h₂ hsum₂ j

end BipartiteContractibility
