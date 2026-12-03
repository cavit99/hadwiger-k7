module

public import Paper2.ExtDT2014.DrawingMinor
public import GraphMinor.GM14.Defs
public import GraphMinor.GM12.Defs
import GraphMinor.GM11.CitedResults
import GraphMinor.GM12.Section2NonemptyEdges
import GraphMinor.GM12.Section4DiscFamilyMatch
import GraphMinor.GM12.Section4FeasibilityTransport
import GraphMinor.GM12.Section4FiniteSourceDiscs
import GraphMinor.GM12.Section3DiscRegion
import GraphMinor.GM12.Section3Theorem
import GraphMinor.GM12.Section4DiscTangency
import GraphMinor.GM12.Section4DisjointDiscs
import GraphMinor.GM12.Section4EdgeRegionDistance
import GraphMinor.GM12.Section4FreeEdgeDiscs
import GraphMinor.GM12.Section4FreeSingleton
import GraphMinor.GM12.Section4MarkedDiscMatch
import GraphMinor.GM12.Section4SingletonDiscs
import GraphMinor.GM12.Section4TopologicalFeasibility

@[expose] public section

namespace Paper2.ExtDT2014

open Set Topology GraphMinor GraphMinor.Surface GraphMinor.GM10 GraphMinor.GM12 GraphMinor.GM14

universe u

variable {S : Type u} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]

omit [T2Space S] [ConnectedSpace S] in
private theorem image_inter_eq_of_fixed {e : S ≃ₜ S} {A B : Set S}
    (h : ∀ x ∈ B, e x = x) : (e '' A) ∩ B = A ∩ B := by
  ext x
  constructor
  · rintro ⟨⟨y, hy, hyx⟩, hxB⟩
    exact ⟨e.injective (hyx.trans (h x hxB).symm) ▸ hy, hxB⟩
  · rintro ⟨hxA, hxB⟩
    exact ⟨⟨x, hxA, h x hxB⟩, hxB⟩

/-- Add one prescribed singleton contact per class to a topologically feasible disc system. -/
theorem topologicallyFeasible_with_singletons (hS : IsClosedSurface S) {p t : ℕ}
    {Δ : Fin t → Set S} {Z : Fin p → Set S} (hfeas : IsTopologicallyFeasible Δ Z)
    (hΔ : ∀ i, IsClosedDisc (Δ i))
    (hΔΔ : Pairwise fun i j => Disjoint (Δ i) (Δ j))
    (hZ : ∀ v, (Z v).Finite)
    (Q : Fin p → Set S) (q : Fin p → S) (hQ : ∀ v, IsClosedDisc (Q v))
    (hq : ∀ v, q v ∈ discBd (Q v))
    (hQQ : Pairwise fun v w => Disjoint (Q v) (Q w))
    (hΔQ : ∀ i v, Disjoint (Δ i) (Q v)) :
    IsTopologicallyFeasible (Sum.elim Δ Q ∘ finSumFinEquiv.symm)
      (fun v => Z v ∪ {q v}) := by
  classical
  have hbuild : ∀ F : Set (Fin p), F.Finite →
      ∃ B : Fin p → Set S, (∀ v, IsClosedDisc (B v)) ∧
        Pairwise (fun v w => Disjoint (B v) (B w)) ∧
        (∀ v, B v ∩ ⋃ j, Δ j = Z v) ∧
        ∀ v i, i ∈ F → B v ∩ Q i = if i = v then {q i} else ∅ := by
    intro F hF
    induction F, hF using Set.Finite.induction_on with
    | empty =>
      obtain ⟨B, hB, hBB, hcontact⟩ := hfeas
      exact ⟨B, hB, hBB, hcontact, by simp⟩
    | @insert i F hi hF ih =>
      obtain ⟨B, hB, hBB, hcontact, hprior⟩ := ih
      let P : Fin t ⊕ F → Set S := Sum.elim Δ (fun j => Q j.val)
      have hP : ∀ j, IsClosedDisc (P j) := by
        intro j
        cases j with
        | inl j => exact hΔ j
        | inr j => exact hQ j
      have hPP : Pairwise fun j k => Disjoint (P j) (P k) := by
        intro j k hjk
        rcases j with j | j <;> rcases k with k | k
        · exact hΔΔ (fun h => hjk (congrArg Sum.inl h))
        · exact hΔQ j k
        · exact (hΔQ k j).symm
        · exact hQQ (fun h => hjk (congrArg Sum.inr (Subtype.ext h)))
      let X := (⋃ j, P j) ∪ ⋃ w : {w : Fin p // w ≠ i}, B w.val
      have hX : IsClosed X :=
        (isClosed_iUnion_of_finite fun j => (hP j).isClosed).union
          (isClosed_iUnion_of_finite fun w : {w : Fin p // w ≠ i} => (hB w.val).isClosed)
      obtain ⟨x, hxbd, hxZ⟩ := ((infinite_oArc (hB i).isOArc_discBd).sdiff (hZ i)).nonempty
      have hxB := discBd_subset _ hxbd
      have hxX : x ∉ X := by
        rintro (hxP | hxOther)
        · obtain ⟨j, hxj⟩ := mem_iUnion.mp hxP
          rcases j with j | j
          · exact hxZ ((hcontact i).subset ⟨hxB, mem_iUnion.mpr ⟨j, hxj⟩⟩)
          · have h := (hprior i j j.property).subset ⟨hxB, hxj⟩
            have hne : j.val ≠ i := fun heq => hi (by simpa only [← heq] using j.property)
            simp only [ite_eq_right hne, mem_empty_iff_false] at h
        · obtain ⟨w, hxw⟩ := mem_iUnion.mp hxOther
          exact disjoint_left.mp (hBB w.property.symm) hxB hxw
      obtain ⟨A, y, hA, hAB, hAX, hxy, hAy⟩ :=
        exists_disc_touching_boundary_point hS (hB i) hX hxbd hxX
      have hAP : Disjoint A (⋃ j, P j) := hAX.mono_right subset_union_left
      have hQP : Disjoint (Q i) (⋃ j, P j) := by
        apply disjoint_left.mpr
        intro a haQ haP
        obtain ⟨j, haj⟩ := mem_iUnion.mp haP
        rcases j with j | j
        · exact disjoint_left.mp (hΔQ j i) haj haQ
        · exact disjoint_left.mp (hQQ (fun heq : i = j.val => hi (by simpa only [heq] using j.property))) haQ haj
      obtain ⟨q', hq'bd, hq'ne⟩ :=
        ((infinite_oArc (hQ i).isOArc_discBd).sdiff (finite_singleton (q i))).nonempty
      obtain ⟨e, heA, hex, _, hefix⟩ := exists_marked_disc_match_fixing_discs
        hS P hP hPP hA (hQ i) hAP hQP (hAy (by simp)) (hAy (by simp)) hxy
        (hq i) hq'bd (fun heq => hq'ne (mem_singleton_iff.mpr heq.symm))
      refine ⟨fun w => e '' B w, ?_, ?_, ?_, ?_⟩
      · intro w
        exact ((hB w).image e.continuous.continuousOn e.symm.continuous.continuousOn
          (fun a _ => e.symm_apply_apply a)).1
      · intro w w' hww'
        rw [disjoint_iff_inter_eq_empty, ← image_inter e.injective, (hBB hww').inter_eq, image_empty]
      · intro w
        rw [image_inter_eq_of_fixed (fun a ha => by
          obtain ⟨j, haj⟩ := mem_iUnion.mp ha
          exact hefix (Sum.inl j) a haj)]
        exact hcontact w
      · intro w j hj
        rcases mem_insert_iff.mp hj with hji | hj
        · subst j
          rw [← heA, ← image_inter e.injective]
          by_cases hw : w = i
          · subst w
            rw [Set.inter_comm, hAB, image_singleton, hex, ite_eq_left rfl]
          · have hBA : Disjoint (B w) A := (hAX.mono_right (fun a ha =>
              Or.inr (mem_iUnion.mpr ⟨⟨w, hw⟩, ha⟩))).symm
            rw [hBA.inter_eq, image_empty, ite_eq_right (Ne.symm hw)]
        · rw [image_inter_eq_of_fixed (show ∀ x ∈ Q j, e x = x from hefix (Sum.inr ⟨j, hj⟩))]
          exact hprior w j hj
  obtain ⟨B, hB, hBB, he, hv⟩ := hbuild univ (toFinite _)
  refine ⟨B, hB, hBB, ?_⟩
  intro v
  have hUnion : (⋃ j : Fin (t + p), (Sum.elim Δ Q ∘ finSumFinEquiv.symm) j) =
      (⋃ j, Δ j) ∪ ⋃ w, Q w := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      cases h : finSumFinEquiv.symm j with
      | inl j' => exact Or.inl (mem_iUnion.mpr ⟨j', by simpa [Function.comp_def, h] using hj⟩)
      | inr j' => exact Or.inr (mem_iUnion.mpr ⟨j', by simpa [Function.comp_def, h] using hj⟩)
    · rintro (hx | hx)
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨finSumFinEquiv (Sum.inl j), by simpa using hj⟩
      · obtain ⟨j, hj⟩ := mem_iUnion.mp hx
        exact mem_iUnion.mpr ⟨finSumFinEquiv (Sum.inr j), by simpa using hj⟩
  rw [hUnion, inter_union_distrib_left, he v]
  congr 1
  ext x
  constructor
  · rintro ⟨hxB, hxQ⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp hxQ
    have hx := (hv v i (mem_univ i)).subset ⟨hxB, hi⟩
    by_cases hiv : i = v
    · simpa [hiv] using hx
    · simp [hiv] at hx
  · intro hx
    have hx' : x ∈ B v ∩ Q v := (hv v v (mem_univ v)).symm.subset (by simpa using hx)
    exact ⟨hx'.1, mem_iUnion.mpr ⟨v, hx'.2⟩⟩


private theorem choose_avoiding_roots {Γ : Drawing S} {θ p t L : ℕ}
    {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hS : IsClosedSurface S) (hm : HasTangleMetric Γ θ T d)
    {R : Set (Fin p)} (f : R → S) (hf : ∀ v, f v ∈ Γ.V)
    (e : Fin (t + 2 * p) → Set S) (he : ∀ i, e i ∈ Γ.E)
    (hfar : ∀ i j, i ≠ j → 2 * L ≤ d (e i) (e j)) :
    ∃ σ : Fin (t + p) ↪ Fin (t + 2 * p), ∀ i v, L ≤ d {f v} (e (σ i)) := by
  classical
  have h91 := GM11.gm15_theorem_9_1 Γ θ T d hS inferInstance hm
  let bad (i : Fin (t + 2 * p)) := ∃ v, d {f v} (e i) < L
  let root (i : {i // bad i}) : R := i.property.choose
  have root_inj : Function.Injective root := by
    intro i j heq
    apply Subtype.ext
    by_contra hne
    have hfi : ({f (root i)} : Set S) ∈ Γ.A := Or.inl (Or.inl ⟨_, hf _, rfl⟩)
    have hei : e i.val ∈ Γ.A := Or.inl (Or.inr (he i.val))
    have hej : e j.val ∈ Γ.A := Or.inl (Or.inr (he j.val))
    have h1 : d {f (root i)} (e i.val) < L := i.property.choose_spec
    have h2 : d {f (root i)} (e j.val) < L := heq.symm ▸ j.property.choose_spec
    have hsum := h91.2.2.2.2.1 (e i.val) hei {f (root i)} hfi (e j.val) hej
    rw [h91.2.2.2.1 (e i.val) hei {f (root i)} hfi] at hsum
    have := hfar i.val j.val hne
    omega
  let : Fintype R := Fintype.ofFinite R
  let : Fintype {i // bad i} := Fintype.ofFinite _
  let : Fintype {i // ¬bad i} := Fintype.ofFinite _
  have hBad := Fintype.card_le_of_injective root root_inj
  have hR := Fintype.card_le_of_injective (fun v : R => v.val) Subtype.val_injective
  have hGood := Fintype.card_subtype_compl bad
  simp only [Fintype.card_fin] at hR hGood
  have hLe : t + p ≤ Fintype.card {i // ¬bad i} := by omega
  let F := (Fintype.equivFin {i // ¬bad i}).symm
  let g (i : Fin (t + p)) := F (Fin.castLE hLe i)
  refine ⟨⟨fun i => (g i).val, ?_⟩, ?_⟩
  · intro i j hij
    exact Fin.ext (congrArg (fun x : Fin (Fintype.card {i // ¬bad i}) => x.val)
      (F.injective (Subtype.ext hij)))
  · intro i v
    exact Nat.le_of_not_lt (fun h => (g i).property ⟨v, h⟩)

private theorem exists_singletons_away_from_discs (hS : IsClosedSurface S)
    (Γ : Drawing S) {p t : ℕ} (z : Fin p → S) (hz : ∀ v, z v ∈ Γ.V)
    (hinj : Function.Injective z) {Δ : Fin t → Set S} (hΔ : ∀ i, IsClosedDisc (Δ i))
    (hzΔ : ∀ v i, z v ∉ Δ i) :
    ∃ Q : Fin p → Set S,
      (∀ v, IsClosedDisc (Q v) ∧ Γ.U ∩ Q v = Γ.V ∩ discBd (Q v) ∧
        Γ.V ∩ discBd (Q v) = {z v}) ∧
      Pairwise (fun v w => Disjoint (Q v) (Q w)) ∧
      ∀ i v, Disjoint (Δ i) (Q v) := by
  obtain ⟨U, hU, hUdisj⟩ := (finite_range z).t2_separation
  have hClosed : IsClosed (⋃ i, Δ i) := isClosed_iUnion_of_finite fun i => (hΔ i).isClosed
  have hex : ∀ v, ∃ Q, IsClosedDisc Q ∧ Q ⊆ U (z v) \ (⋃ i, Δ i) ∧
      Γ.U ∩ Q = {z v} ∧ z v ∈ discBd Q := fun v =>
    exists_single_vertex_disc_in_open hS Γ (hz v) ((hU (z v)).2.sdiff hClosed)
      ⟨(hU (z v)).1, fun h => let ⟨i, hi⟩ := mem_iUnion.mp h; hzΔ v i hi⟩
  choose Q hQ hsub hmeet hbd using hex
  refine ⟨Q, ?_, ?_, ?_⟩
  · intro v
    have h : Γ.V ∩ discBd (Q v) = {z v} := by
      refine subset_antisymm (fun x hx =>
        (hmeet v).subset ⟨Γ.V_subset_U hx.1, discBd_subset _ hx.2⟩) ?_
      rintro _ rfl
      exact ⟨hz v, hbd v⟩
    exact ⟨hQ v, (hmeet v).trans h.symm, h⟩
  · intro v w hvw
    exact (hUdisj (mem_range_self v) (mem_range_self w) (fun h => hvw (hinj h))).mono
      ((hsub v).trans sdiff_subset) ((hsub w).trans sdiff_subset)
  · intro i v
    exact disjoint_left.mpr fun x hx hy => (hsub v hy).2 (mem_iUnion.mpr ⟨i, hx⟩)


private theorem topologicallyFeasible_edge_discs (hS : IsClosedSurface S) {p t : ℕ}
    {H : Drawing S} (ν : Fin p ≃ H.V) (ε : Fin t ≃ H.E) (κ : Fin t × Bool → Fin p)
    (hl : ∀ i, H.toGraph.IsLink (ε i).val (ν (κ (i, true))).val (ν (κ (i, false))).val)
    (hne : ∀ i, κ (i, true) ≠ κ (i, false))
    (Δ : Fin t → Set S) (a b : Fin t → S)
    (hΔ : ∀ i, IsClosedDisc (Δ i) ∧ a i ≠ b i ∧ ({a i, b i} : Set S) ⊆ discBd (Δ i))
    (hdisj : Pairwise fun i j => Disjoint (Δ i) (Δ j)) :
    IsTopologicallyFeasible Δ
      (edgeEndClass (fun q : Fin t × Bool => if q.2 then a q.1 else b q.1) κ) := by
  obtain ⟨Δ₀, a₀, b₀, hΔ₀, hdisj₀, hfeas₀⟩ := exists_finite_source_disc_system hS H ν ε κ hl hne
  obtain ⟨e, he⟩ := exists_disc_family_match hS Δ₀ Δ
    (fun i => (hΔ₀ i).1) (fun i => (hΔ i).1)
    (fun i j hij => hdisj₀ i j hij) (fun _ _ hij => hdisj hij)
    a₀ b₀ a b (fun i => (hΔ₀ i).2.2 (by simp)) (fun i => (hΔ₀ i).2.2 (by simp))
    (fun i => (hΔ₀ i).2.1) (fun i => (hΔ i).2.2 (by simp))
    (fun i => (hΔ i).2.2 (by simp)) (fun i => (hΔ i).2.1)
  apply topologicallyFeasible_of_homeomorph hfeas₀ e (fun i => (he i).1)
  intro v
  change e '' ((fun q : Fin t × Bool => if q.2 then a₀ q.1 else b₀ q.1) '' {q | κ q = v}) =
    (fun q : Fin t × Bool => if q.2 then a q.1 else b q.1) '' {q | κ q = v}
  rw [image_image]
  apply image_congr
  rintro ⟨i, c⟩ _
  cases c
  · exact (he i).2.2
  · exact (he i).2.1

private theorem distance_le_of_discs_at_distant_atoms (hS : IsClosedSurface S)
    {Γ : Drawing S} {θ η : ℕ} {T : Set (Hypergraph S (Set S) × Hypergraph S (Set S))}
    {d : Set S → Set S → ℕ} (hm : HasTangleMetric Γ θ T d)
    {x y r s : Set S} (hx : x ∈ Γ.A) (hy : y ∈ Γ.A) (hr : r ∈ Γ.R) (hs : s ∈ Γ.R)
    (hxr : d x r ≤ 2) (hys : d y s ≤ 2) (hxy : η + 4 ≤ d x y) :
    η ≤ d r s := by
  have h91 := GM11.gm15_theorem_9_1 Γ θ T d hS inferInstance hm
  have h1 := h91.2.2.2.2.1 x hx r (Or.inr hr) y hy
  have h2 := h91.2.2.2.2.1 r (Or.inr hr) s (Or.inr hs) y hy
  rw [h91.2.2.2.1 s (Or.inr hs) y hy] at h2
  omega

private theorem rooted_connections (hS : IsClosedSurface S) {p t : ℕ}
    {H : Drawing S} (ν : Fin p ≃ H.V) (ε : Fin t ≃ H.E) (κ : Fin t × Bool → Fin p)
    (hl : ∀ i, H.toGraph.IsLink (ε i).val (ν (κ (i, true))).val (ν (κ (i, false))).val)
    (hne : ∀ i, κ (i, true) ≠ κ (i, false)) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (Γ : Drawing S) (θ : ℕ) (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
        (d : Set S → Set S → ℕ), HasTangleMetric Γ θ T d → N ≤ θ →
        ∀ (R : Set (Fin p)) (f : R → S),
          (∀ v, f v ∈ Γ.V) → (∀ v w, v ≠ w → N ≤ d {f v} {f w}) →
          ∃ B : Fin p → Drawing S,
            (∀ v, (B v).IsSubdrawing Γ ∧ (B v).IsConnected) ∧
            Pairwise (fun v w => Disjoint (B v).V (B w).V) ∧
            (∀ v : R, f v ∈ (B v).V) ∧
            ∀ i, ∃ x ∈ (B (κ (i, true))).V, ∃ y ∈ (B (κ (i, false))).V, Γ.toGraph.Adj x y := by
  classical
  obtain ⟨η, hη, hconnect⟩ := theorem_3_2_proof hS (t + p) (2 * t + p)
  let L := η + 6
  let N := max L (5 + (t + 2 * p) * (2 * L + 7))
  refine ⟨N, (show 1 ≤ L by dsimp [L]; omega).trans (le_max_left _ _), ?_⟩
  intro Γ θ T d hm hN R f hf hff
  have hηL : η + 6 = L := rfl
  have hLN : L ≤ N := le_max_left _ _
  obtain ⟨es, as, bs, Ds, rs, hEs, hDDs, _, hFar⟩ :=
    exists_spaced_free_edge_discs (k := 2 * L) hS hm (by omega) ((le_max_right _ _).trans hN)
  obtain ⟨σ, hAvoid⟩ := choose_avoiding_roots hS hm f hf es (fun i => (hEs i).1.1)
    (fun i j hij => (show 2 * L ≤ 2 * L + 4 by omega).trans (hFar i j hij))
  let I : Fin t ⊕ Fin p ≃ Fin (t + p) := finSumFinEquiv
  let E (i : Fin t) := σ (I (Sum.inl i))
  let X (v : Fin p) := σ (I (Sum.inr v))
  let a (i : Fin t) := as (E i)
  let b (i : Fin t) := bs (E i)
  let Δ (i : Fin t) := Ds (E i)
  have hE_inj : Function.Injective E := fun _ _ h => Sum.inl.inj (I.injective (σ.injective h))
  have hX_inj : Function.Injective X := fun _ _ h => Sum.inr.inj (I.injective (σ.injective h))
  have hEX : ∀ i v, E i ≠ X v := fun _ _ h => Sum.inl_ne_inr (I.injective (σ.injective h))
  let z (v : Fin p) : S := if hv : v ∈ R then f ⟨v, hv⟩ else as (X v)
  have hz : ∀ v, z v ∈ Γ.V := by
    intro v
    by_cases hv : v ∈ R
    · simpa only [z, dite_eq_left hv] using hf ⟨v, hv⟩
    · simpa only [z, dite_eq_right hv] using (hEs (X v)).1.2.1
  have h91 := GM11.gm15_theorem_9_1 Γ θ T d hS inferInstance hm
  have hzA (v) : ({z v} : Set S) ∈ Γ.A := Or.inl (Or.inl ⟨_, hz v, rfl⟩)
  have heA (j) : es j ∈ Γ.A := Or.inl (Or.inr (hEs j).1.1)
  have hLoc (j) : d {as j} (es j) ≤ 2 := by
    have h := (hEs j).1
    exact h91.2.2.2.2.2.2 (as j) h.2.1 (es j) h.1
      ((h.2.2.2.symm.subset (by simp)).1)
  have hLocalNear (v) : v ∉ R → d {z v} (es (X v)) ≤ 2 := fun hv => by
    simpa only [z, dite_eq_right hv] using hLoc (X v)
  have hFF : ∀ v w, v ≠ w → η + 4 ≤ d {z v} {z w} := by
    intro v w hvw
    by_cases hv : v ∈ R <;> by_cases hw : w ∈ R
    · have h := hff ⟨v, hv⟩ ⟨w, hw⟩ (fun heq => hvw (congrArg Subtype.val heq))
      exact (show η + 4 ≤ N by omega).trans (by simpa only [z, dite_eq_left hv, dite_eq_left hw] using h)
    · have h1 : L ≤ d {z v} (es (X w)) := by
        simpa only [X, z, dite_eq_left hv] using hAvoid (I (Sum.inr w)) ⟨v, hv⟩
      have h2 := h91.2.2.2.2.1 {z v} (hzA v) {z w} (hzA w) (es (X w)) (heA (X w))
      have := hLocalNear w hw
      omega
    · have h1 : L ≤ d {z w} (es (X v)) := by
        simpa only [X, z, dite_eq_left hw] using hAvoid (I (Sum.inr v)) ⟨w, hw⟩
      have h2 := h91.2.2.2.2.1 {z w} (hzA w) {z v} (hzA v) (es (X v)) (heA (X v))
      rw [h91.2.2.2.1 {z w} (hzA w) {z v} (hzA v)] at h2
      have := hLocalNear v hv
      omega
    · have h1 := hFar (X v) (X w) (fun h => hvw (hX_inj h))
      have h2 := h91.2.2.2.2.1 (es (X v)) (heA (X v)) {z v} (hzA v) (es (X w)) (heA (X w))
      have h3 := h91.2.2.2.2.1 {z v} (hzA v) {z w} (hzA w) (es (X w)) (heA (X w))
      rw [h91.2.2.2.1 (es (X v)) (heA (X v)) {z v} (hzA v)] at h2
      have := hLocalNear v hv
      have := hLocalNear w hw
      omega
  have hFE (v : Fin p) (i : Fin t) : η + 4 ≤ d {z v} (es (E i)) := by
    by_cases hv : v ∈ R
    · exact (show η + 4 ≤ L by omega).trans (by
        simpa only [E, z, dite_eq_left hv] using hAvoid (I (Sum.inl i)) ⟨v, hv⟩)
    · have h1 := hFar (X v) (E i) (hEX i v).symm
      have h2 := h91.2.2.2.2.1 (es (X v)) (heA (X v)) {z v} (hzA v) (es (E i)) (heA (E i))
      rw [h91.2.2.2.1 (es (X v)) (heA (X v)) {z v} (hzA v)] at h2
      have := hLocalNear v hv
      omega
  have hz_inj : Function.Injective z := by
    intro v w heq
    by_contra hne
    have := hFF v w hne
    rw [← heq, h91.2.1 _ (hzA v)] at this
    omega
  have hzΔ (v : Fin p) (i : Fin t) : z v ∉ Δ i := by
    intro hv
    have hl := (hEs (E i)).1
    have hx : z v ∈ ({a i, b i} : Set S) :=
      ((hEs (E i)).2.2.2.1).subset ⟨Γ.V_subset_U (hz v), hv⟩
    have hvcl : z v ∈ closure (es (E i)) := (hl.2.2.2.symm.subset hx).1
    have hd := h91.2.2.2.2.2.2 (z v) (hz v) (es (E i)) hl.1 hvcl
    have := hFE v i
    omega
  have hΔ (i) : IsClosedDisc (Δ i) := (hEs (E i)).2.2.1
  have hΔΔ : Pairwise fun i j : Fin t => Disjoint (Δ i) (Δ j) :=
    fun i j hij => hDDs (E i) (E j) (fun h => hij (hE_inj h))
  obtain ⟨Q, hQ, hQQ, hΔQ⟩ := exists_singletons_away_from_discs hS Γ z hz hz_inj hΔ hzΔ
  let ends (j : Fin t × Bool) := if j.2 then a j.1 else b j.1
  let Ze := edgeEndClass ends κ
  let Z (v : Fin p) := Ze v ∪ {z v}
  have hfeEdge : IsTopologicallyFeasible Δ Ze :=
    topologicallyFeasible_edge_discs hS ν ε κ hl hne Δ a b
      (fun i => ⟨hΔ i, (hEs (E i)).2.1, (hEs (E i)).2.2.2.2.1⟩) hΔΔ
  let D : Fin (t + p) → Set S := Sum.elim Δ Q ∘ I.symm
  have hZfe : IsTopologicallyFeasible D Z :=
    topologicallyFeasible_with_singletons hS hfeEdge hΔ hΔΔ
      (fun v => (toFinite {j : Fin t × Bool | κ j = v}).image ends)
      Q z (fun v => (hQ v).1) (fun v => ((hQ v).2.2.symm.subset (by simp)).2) hQQ hΔQ
  have hDrawΔ (i) : Γ.U ∩ Δ i = Γ.V ∩ discBd (Δ i) := (hEs (E i)).2.2.2.2.2.1
  have hBdryΔ (i) : Γ.V ∩ discBd (Δ i) = {a i, b i} :=
    (hDrawΔ i).symm.trans (hEs (E i)).2.2.2.1
  have hD (i) : IsClosedDisc (D i) ∧ Γ.U ∩ D i = Γ.V ∩ discBd (D i) := by
    obtain ⟨j, rfl⟩ := I.surjective i
    rcases j with j | j
    · simpa [D] using And.intro (hΔ j) (hDrawΔ j)
    · simpa [D] using And.intro (hQ j).1 (hQ j).2.1
  have hDD : Pairwise fun i j => Disjoint (D i) (D j) := by
    intro i j hij
    obtain ⟨u, rfl⟩ := I.surjective i
    obtain ⟨v, rfl⟩ := I.surjective j
    rcases u with u | u <;> rcases v with v | v
    · simpa [D] using hΔΔ (fun heq : u = v => hij (congrArg (I ∘ Sum.inl) heq))
    · simpa [D] using hΔQ u v
    · simpa [D] using (hΔQ v u).symm
    · simpa [D] using hQQ (fun heq : u = v => hij (congrArg (I ∘ Sum.inr) heq))
  let contact : (Fin t × Bool) ⊕ Fin p → S := Sum.elim ends z
  let owner : (Fin t × Bool) ⊕ Fin p → Fin p := Sum.elim κ id
  have hContact_inj : Function.Injective contact := by
    have hEnds_inj : Function.Injective ends :=
      edge_ends_injective_of_disjoint_discs a b Δ (fun i => (hEs (E i)).2.1)
        (fun i => discBd_subset _ ((hBdryΔ i).symm.subset (by simp)).2)
        (fun i => discBd_subset _ ((hBdryΔ i).symm.subset (by simp)).2)
        (fun _ _ hij => hΔΔ hij)
    intro j k heq
    rcases j with j | j <;> rcases k with k | k
    · exact congrArg Sum.inl (hEnds_inj heq)
    · have hx : ends j ∈ Δ j.1 := by
        obtain ⟨i, b'⟩ := j
        cases b' <;> exact discBd_subset _ ((hBdryΔ i).symm.subset (by simp [ends])).2
      change ends j = z k at heq
      exact (hzΔ k j.1 (heq ▸ hx)).elim
    · have hx : ends k ∈ Δ k.1 := by
        obtain ⟨i, b'⟩ := k
        cases b' <;> exact discBd_subset _ ((hBdryΔ i).symm.subset (by simp [ends])).2
      change z j = ends k at heq
      exact (hzΔ j k.1 (heq.symm ▸ hx)).elim
    · exact congrArg Sum.inr (hz_inj heq)
  have hZid : ∀ v, Z v = edgeEndClass contact owner v := by
    intro v
    ext x
    constructor
    · rintro (⟨j, hj, rfl⟩ | hx)
      · exact ⟨Sum.inl j, hj, rfl⟩
      · rw [mem_singleton_iff] at hx
        exact ⟨Sum.inr v, rfl, hx.symm⟩
    · rintro ⟨j, hj, rfl⟩
      rcases j with j | j
      · exact Or.inl ⟨j, hj, rfl⟩
      · change j = v at hj
        exact Or.inr (mem_singleton_iff.mpr (congrArg z hj))
  have hZset : discBoundaryVertices Γ D = range contact := by
    ext x
    constructor
    · intro hx
      obtain ⟨j, hj⟩ := mem_iUnion.mp hx
      obtain ⟨k, rfl⟩ := I.surjective j
      rcases k with k | k
      · have hx : x ∈ ({a k, b k} : Set S) := by
          simpa only [D, Function.comp_apply, I.symm_apply_apply, Sum.elim_inl, hBdryΔ] using hj
        rcases hx with hx | hx
        · exact ⟨Sum.inl (k, true), hx.symm⟩
        · exact ⟨Sum.inl (k, false), (mem_singleton_iff.mp hx).symm⟩
      · have hx : x = z k := by
          simpa [D, (hQ k).2.2] using hj
        exact ⟨Sum.inr k, hx.symm⟩
    · rintro ⟨k, rfl⟩
      rcases k with ⟨k, c⟩ | k
      · apply mem_iUnion.mpr
        refine ⟨I (Sum.inl k), ?_⟩
        cases c <;> simp [D, contact, ends, hBdryΔ]
      · exact mem_iUnion.mpr ⟨I (Sum.inr k), by simp [D, contact, (hQ k).2.2]⟩
  have hZcount : (discBoundaryVertices Γ D).ncard ≤ 2 * t + p := by
    rw [hZset, ncard_range_of_injective hContact_inj, Nat.card_eq_fintype_card]
    simp [Nat.mul_comm]
  have hZcover : (⋃ v, Z v) = discBoundaryVertices Γ D := by
    simp only [hZid, iUnion_edgeEndClass, hZset]
  have hZZ : ∀ i j, i ≠ j → Disjoint (Z i) (Z j) := by
    intro i j hij
    rw [hZid i, hZid j]
    exact disjoint_edgeEndClass contact owner hContact_inj hij
  have hFree (i) : IsFreeSet Γ.toHypergraph T θ (Γ.V ∩ discBd (D i)) := by
    obtain ⟨j, rfl⟩ := I.surjective i
    rcases j with j | j
    · simpa [D, Δ] using (hEs (E j)).2.2.2.2.2.2.1
    · simpa [D, (hQ j).2.2] using isFreeSet_singleton_of_respectful_drawing hS hm.1 (hz j)
  have hE : Γ.E.Nonempty := edges_nonempty_of_tangle_order_two hm.1.2.1
    ((show 2 ≤ L by omega).trans (hLN.trans hN))
  let atom : Fin (t + p) → Set S := Sum.elim (es ∘ E) (fun v => {z v}) ∘ I.symm
  have hAtom (i) : atom i ∈ Γ.A := by
    obtain ⟨j, rfl⟩ := I.surjective i
    rcases j with j | j
    · simpa [atom] using heA (E j)
    · simpa [atom] using hzA j
  have hAtomLocal : ∀ i r, r ∈ Γ.R → (r ∩ D i).Nonempty → d (atom i) r ≤ 2 := by
    intro i r hr hrD
    obtain ⟨j, rfl⟩ := I.surjective i
    rcases j with j | j
    · obtain ⟨s, _, _, _, huniq⟩ := exists_unique_region_meeting_disc hS (hΔ j) (hDrawΔ j)
      have hr' : r = rs (E j) :=
        (huniq r hr (by simpa [D] using hrD)).trans (huniq _ (hEs (E j)).2.2.2.2.2.2.2.1
          (hEs (E j)).2.2.2.2.2.2.2.2.2).symm
      simpa [atom] using edge_atom_distance_le_two_of_subset_closure hS hm (hEs (E j)).1.1
        (Or.inr hr) (hr'.symm ▸ (hEs (E j)).2.2.2.2.2.2.2.2.1)
    · obtain ⟨s, _, _, hs, huniq⟩ := exists_unique_region_meeting_disc hS (hQ j).1 (hQ j).2.1
      have hzr : z j ∈ closure r := by
        rw [huniq r hr (by simpa [D] using hrD)]
        exact hs (discBd_subset _ ((hQ j).2.2.symm.subset (by simp)).2)
      simpa [atom] using (h91.2.2.2.2.2.1 hE (z j) (hz j) r hr hzr).trans (by decide : 1 ≤ 2)
  have hAtomSep : ∀ i j, i ≠ j → η + 4 ≤ d (atom i) (atom j) := by
    intro i j hij
    obtain ⟨u, rfl⟩ := I.surjective i
    obtain ⟨v, rfl⟩ := I.surjective j
    rcases u with u | u <;> rcases v with v | v
    · have h := hFar (E u) (E v) (fun heq => hij (congrArg (I ∘ Sum.inl) (hE_inj heq)))
      simpa [atom] using (show η + 4 ≤ 2 * L + 4 by omega).trans h
    · simpa [atom, h91.2.2.2.1 (es (E u)) (heA (E u)) {z v} (hzA v)] using hFE v u
    · simpa [atom] using hFE u v
    · simpa [atom] using hFF u v (fun heq => hij (congrArg (I ∘ Sum.inr) heq))
  obtain ⟨B, hB, hBC, hBDis, hBZ⟩ := hconnect D Γ θ T d p Z hD hDD hZcount hZcover hZZ hZfe
    ((show η ≤ L by omega).trans (hLN.trans hN)) hm
    (fun i j hij r hr hrD s hs hsD =>
      distance_le_of_discs_at_distant_atoms hS hm (hAtom i) (hAtom j) hr hs
        (hAtomLocal i r hr hrD) (hAtomLocal j s hs hsD) (hAtomSep i j hij)) hFree
  have hzB (v) : z v ∈ (B v).V := ((hBZ v).symm.subset (Or.inr (mem_singleton _))).1
  refine ⟨B, fun v => ⟨hB v, ⟨⟨z v, hzB v⟩, hBC v⟩⟩, hBDis, ?_, ?_⟩
  · intro v
    simpa only [z, dite_eq_left v.property] using hzB v
  · intro i
    exact ⟨a i, ((hBZ (κ (i, true))).symm.subset (Or.inl ⟨(i, true), rfl, rfl⟩)).1,
      b i, ((hBZ (κ (i, false))).symm.subset (Or.inl ⟨(i, false), rfl, rfl⟩)).1, es (E i),
      (hEs (E i)).1⟩


/-- Dvořák–Thomas (27). Every drawable target has a minor model with the specified roots,
provided the respectful tangle order and the pairwise root distances meet a threshold
depending only on the surface and the target. -/
theorem DT2014_27 {S W : Type} [TopologicalSpace S] [T2Space S] [ConnectedSpace S]
    (hS : IsClosedSurface S) {H : SimpleGraph W} (D : GraphDrawing (Graph.ofSimpleGraph H) S) :
    ∃ N : ℕ, 1 ≤ N ∧
      ∀ (Γ : Drawing S) (θ : ℕ) (T : Set (Hypergraph S (Set S) × Hypergraph S (Set S)))
        (d : Set S → Set S → ℕ), HasTangleMetric Γ θ T d → N ≤ θ →
        ∀ (R : Set W) (f : R → Γ.V),
          (∀ v w, v ≠ w → N ≤ d {(f v).val} {(f w).val}) →
          ∃ M : MinorModel H Γ.toGraph.toSimpleGraph, ∀ v : R, f v ∈ M.bag v.val := by
  classical
  let : Fintype D.drawing.V := D.drawing.finite_V.fintype
  let : Fintype D.drawing.E := D.drawing.finite_edges.fintype
  let p := Fintype.card D.drawing.V
  let t := Fintype.card D.drawing.E
  let ν : Fin p ≃ D.drawing.V := (Fintype.equivFin D.drawing.V).symm
  let ε : Fin t ≃ D.drawing.E := (Fintype.equivFin D.drawing.E).symm
  let σ : W ≃ Fin p := (Equiv.Set.univ W).symm.trans (D.iso.vertexEquiv.trans ν.symm)
  have hσ (v : W) : ν (σ v) = D.iso.vertexEquiv ⟨v, mem_univ _⟩ := ν.apply_symm_apply _
  let e (i : Fin t) := D.iso.edgeEquiv.symm (ε i)
  have he (i : Fin t) := (Graph.ofSimpleGraph H).exists_isLink_of_mem_edgeSet (e i).property
  choose u v huv using he
  let κ (q : Fin t × Bool) : Fin p := if q.2 then σ (u q.1) else σ (v q.1)
  have hl (i) : D.drawing.toGraph.IsLink (ε i).val
      (ν (κ (i, true))).val (ν (κ (i, false))).val := by
    have h := (D.iso.isLink_iff (e i) ⟨u i, mem_univ _⟩ ⟨v i, mem_univ _⟩).mp (huv i)
    have heq : D.iso.edgeEquiv (e i) = ε i := D.iso.edgeEquiv.apply_symm_apply _
    rw [heq] at h
    simpa [κ, hσ] using h
  have hne (i) : κ (i, true) ≠ κ (i, false) := by
    intro h
    have hx : u i = v i := σ.injective (by simpa [κ] using h)
    have heq : (e i).val = s(u i, v i) := (huv i).1
    have hadj : H.Adj (u i) (v i) := H.mem_edgeSet.mp (heq ▸ (e i).property)
    exact hadj.ne hx
  obtain ⟨N, hN, hrooted⟩ := rooted_connections hS ν ε κ hl hne
  refine ⟨N, hN, ?_⟩
  intro Γ θ T d hm hθ R f hff
  let R' := σ '' R
  let lift (j : R') : R := ⟨σ.symm j.val, by
    obtain ⟨v, hv, heq⟩ := j.property
    exact (σ.symm_apply_eq.mpr heq.symm).symm ▸ hv⟩
  have hLift : Function.Injective lift := by
    intro a b hab
    exact Subtype.ext (σ.symm.injective (congrArg (fun x : R => x.val) hab))
  obtain ⟨B, hB, hBB, hfB, hcontact⟩ := hrooted Γ θ T d hm hθ R' (fun j => (f (lift j)).val)
    (fun j => (f (lift j)).property) (fun _ _ hij => hff _ _ (fun h => hij (hLift h)))
  let bag (v : W) : Set Γ.V := {x | x.val ∈ (B (σ v)).V}
  refine ⟨⟨bag, fun v => connected_induce_of_subdrawing (hB (σ v)).1 (hB (σ v)).2, ?_, ?_⟩, ?_⟩
  · intro i j hij
    exact disjoint_left.mpr (fun x hx hy =>
      disjoint_left.mp (hBB (fun heq => hij (σ.injective heq))) hx hy)
  · intro i j hij
    let ej : (Graph.ofSimpleGraph H).edgeSet := ⟨s(i, j), H.mem_edgeSet.mpr hij⟩
    let k := ε.symm (D.iso.edgeEquiv ej)
    have hek : e k = ej := by
      change D.iso.edgeEquiv.symm (ε (ε.symm (D.iso.edgeEquiv ej))) = ej
      exact (congrArg (fun x : D.drawing.E => D.iso.edgeEquiv.symm x)
        (ε.apply_symm_apply (D.iso.edgeEquiv ej))).trans (D.iso.edgeEquiv.symm_apply_apply ej)
    have hEnds : s(u k, v k) = s(i, j) := ((huv k).1).symm.trans (congrArg Subtype.val hek)
    obtain ⟨x, hx, y, hy, hxy⟩ := hcontact k
    let x' : Γ.V := ⟨x, (hB _).1.1 hx⟩
    let y' : Γ.V := ⟨y, (hB _).1.1 hy⟩
    have hxy' : Γ.toGraph.toSimpleGraph.Adj x' y' := by
      refine ⟨?_, hxy⟩
      intro h
      have heq : x = y := congrArg (fun z : Γ.V => z.val) h
      exact disjoint_left.mp (hBB (hne k)) hx (heq.symm ▸ hy)
    have hx' : x' ∈ bag (u k) := by simpa [bag, x', κ] using hx
    have hy' : y' ∈ bag (v k) := by simpa [bag, y', κ] using hy
    rcases Sym2.eq_iff.mp hEnds with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · exact ⟨x', hu ▸ hx', y', hv ▸ hy', hxy'⟩
    · exact ⟨y', hv ▸ hy', x', hu ▸ hx', hxy'.symm⟩
  · intro v
    let j : R' := ⟨σ v.val, ⟨v.val, v.property, rfl⟩⟩
    have hj : lift j = v := Subtype.ext (σ.symm_apply_apply v.val)
    change (f v).val ∈ (B (σ v.val)).V
    have hroot : (f (lift j)).val ∈ (B (σ v.val)).V := hfB j
    rw [hj] at hroot
    exact hroot

end Paper2.ExtDT2014
