module

public import Paper2.HighTangle.CycleSplice
public import Paper2.HighTangle.AnnulusObstruction

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- A set of marks stays connected after any deletion of fewer than three
vertices, in the sense that its surviving marks can still reach one another. -/
def ThreeInseparable (G : SimpleGraph V) (M : Set V) : Prop :=
  ∀ Z : Set V, Z.ncard ≤ 2 → ∀ x ∈ M \ Z, ∀ y ∈ M \ Z,
    ∃ P : G.Walk x y, P.IsPath ∧ Disjoint (walkVertices P) Z

/-- A cycle detour with both ends indexed in increasing order. -/
structure CycleDetour {v : V} (C : G.Walk v v) where
  lo : ℕ
  hi : ℕ
  ordered : lo < hi
  bounded : hi < C.length
  path : G.Walk (C.getVert lo) (C.getVert hi)
  simple : path.IsPath
  internal : Disjoint (walkInterior path) (walkVertices C)

/-- Index the vertices of a cycle before its final repeated vertex. -/
theorem cycle_support {v : V} (C : G.Walk v v) (hc : C.IsCycle) :
    walkVertices C = C.getVert '' Iio C.length := by
  ext x
  change x ∈ C.support ↔ _
  constructor
  · intro hx
    obtain ⟨k, hk, hl⟩ := Walk.mem_support_iff_exists_getVert.1 hx
    by_cases he : k = C.length
    · subst k
      exact ⟨0, by change 0 < C.length; have := hc.three_le_length; omega, by simpa using hk⟩
    · exact ⟨k, lt_of_le_of_ne hl he, hk⟩
  · rintro ⟨k, _, rfl⟩
    exact C.getVert_mem_support k

/-- Trim a path to the portion between two vertex sets. -/
theorem trim_between_vertex_sets [Finite V] {a b : V} (P : G.Walk a b) (hp : P.IsPath)
    {U W : Set V} (ha : a ∈ U) (hb : b ∈ W) :
    ∃ a' ∈ U, ∃ b' ∈ W, ∃ Q : G.Walk a' b', Q.IsPath ∧
      walkVertices Q ⊆ walkVertices P ∧ Disjoint (walkInterior Q) (U ∪ W) := by
  classical
  let u := (Set.toFinite U).toFinset
  let w := (Set.toFinite W).toFinset
  obtain ⟨b', hb', hp', hfirst⟩ := P.exists_mem_support_forall_mem_support_imp_eq w
    ⟨b, Finset.mem_filter.2 ⟨(Set.toFinite W).mem_toFinset.2 hb, P.end_mem_support⟩⟩
  let A := (P.takeUntil b' hp').reverse
  have haA : a ∈ A.support := A.end_mem_support
  obtain ⟨a', ha', hA', hlast⟩ := A.exists_mem_support_forall_mem_support_imp_eq u
    ⟨a, Finset.mem_filter.2 ⟨(Set.toFinite U).mem_toFinset.2 ha, haA⟩⟩
  let Q := (A.takeUntil a' hA').reverse
  have hQA {x : V} (hx : x ∈ walkVertices Q) : x ∈ (A.takeUntil a' hA').support := by
    change x ∈ (A.takeUntil a' hA').reverse.support at hx
    simpa only [Walk.support_reverse, List.mem_reverse] using hx
  have hsub {x : V} (hx : x ∈ walkVertices Q) : x ∈ (P.takeUntil b' hp').support := by
    have hh := A.support_takeUntil_subset_support hA' (hQA hx)
    change x ∈ (P.takeUntil b' hp').reverse.support at hh
    simpa only [Walk.support_reverse, List.mem_reverse] using hh
  refine ⟨a', (Set.toFinite U).mem_toFinset.1 ha', b', (Set.toFinite W).mem_toFinset.1 hb',
    Q, ((hp.takeUntil hp').reverse.takeUntil hA').reverse,
    fun _ hx => P.support_takeUntil_subset_support hp' (hsub hx), ?_⟩
  refine Set.disjoint_left.2 ?_
  rintro x ⟨hx, hne⟩ (hU | hW)
  · exact hne (Or.inl (hlast x ((Set.toFinite U).mem_toFinset.2 hU) (hQA hx)))
  · exact hne (Or.inr (hfirst x ((Set.toFinite W).mem_toFinset.2 hW) (hsub hx)))

/-- If marks lie on both open arcs of a two-vertex deletion, trim a path
between the marks to a detour with one end on each open arc. -/
theorem detour_across_marked_cut [Finite V] {M : Set V} (hM : ThreeInseparable G M)
    {v : V} {C : G.Walk v v} (hC : C.IsCycle) {a b p q : ℕ}
    (hap : a < p) (hpb : p < b) (hb : b < C.length) (hqa : q < a)
    (hp : C.getVert p ∈ M) (hq : C.getVert q ∈ M) :
    ∃ D : CycleDetour C,
      (D.lo < a ∧ a < D.hi ∧ D.hi < b) ∨ (a < D.lo ∧ D.lo < b ∧ b < D.hi) := by
  classical
  let Z : Set V := {C.getVert a, C.getVert b}
  have hZ : Z.ncard ≤ 2 := by
    have h := cycle_vertex_inj hC (hap.trans (hpb.trans hb)) hb
    have hne : C.getVert a ≠ C.getVert b := fun he => (hap.trans hpb).ne (h he)
    rw [show Z = {C.getVert a, C.getVert b} from rfl, ncard_pair hne]
  have avoid {k : ℕ} (hk : k < C.length) (hka : k ≠ a) (hkb : k ≠ b) : C.getVert k ∉ Z := by
    rintro (h | h)
    · exact hka (cycle_vertex_inj hC hk (hap.trans (hpb.trans hb)) h)
    · exact hkb (cycle_vertex_inj hC hk hb h)
  let U := C.getVert '' Ioo a b
  let W := C.getVert '' {k : ℕ | k < C.length ∧ (k < a ∨ b < k)}
  obtain ⟨P, hP, hPZ⟩ := hM Z hZ _ ⟨hp, avoid (hpb.trans hb) hap.ne.symm hpb.ne⟩
    _ ⟨hq, avoid (hqa.trans (hap.trans (hpb.trans hb))) hqa.ne (hqa.trans (hap.trans hpb)).ne⟩
  obtain ⟨x, hx, y, hy, Q, hQ, hsub, htrim⟩ := trim_between_vertex_sets P hP
    (show C.getVert p ∈ U from ⟨p, ⟨hap, hpb⟩, rfl⟩)
    (show C.getVert q ∈ W from ⟨q, ⟨hqa.trans (hap.trans (hpb.trans hb)), Or.inl hqa⟩, rfl⟩)
  have havoid : Disjoint (walkInterior Q) (walkVertices C) := by
    refine Set.disjoint_left.2 fun w hw hwC => ?_
    rw [cycle_support C hC] at hwC
    obtain ⟨k, hk, rfl⟩ := hwC
    by_cases ha : k = a
    · exact Set.disjoint_left.1 hPZ (hsub hw.1) (Or.inl (congrArg C.getVert ha))
    by_cases hb' : k = b
    · exact Set.disjoint_left.1 hPZ (hsub hw.1) (Or.inr (congrArg C.getVert hb'))
    apply Set.disjoint_left.1 htrim hw
    by_cases h : a < k ∧ k < b
    · exact Or.inl ⟨k, h, rfl⟩
    · have hh : k < a ∨ b < k := by omega
      exact Or.inr ⟨k, ⟨hk, hh⟩, rfl⟩
  obtain ⟨i, ⟨hai, hib⟩, rfl⟩ := hx
  obtain ⟨j, ⟨hj, hja | hbj⟩, rfl⟩ := hy
  · have hre : walkInterior Q.reverse = walkInterior Q := by
      ext w
      simp [walkInterior, walkVertices, or_comm]
    exact ⟨⟨j, i, hja.trans hai, hib.trans hb, Q.reverse, hQ.reverse, hre.symm ▸ havoid⟩,
      Or.inl ⟨hja, hai, hib⟩⟩
  · exact ⟨⟨i, j, hib.trans hbj, hj, Q, hQ, havoid⟩, Or.inr ⟨hai, hib, hbj⟩⟩

private theorem detour_of_meeting {v : V} {C : G.Walk v v} (A B : CycleDetour C)
    (h : A.lo < B.lo) (hx : (walkInterior A.path ∩ walkInterior B.path).Nonempty) :
    ∃ D : CycleDetour C, D.lo = A.lo ∧ D.hi = B.lo := by
  classical
  obtain ⟨x, hxA, hxB⟩ := hx
  let P := A.path.takeUntil x hxA.1
  let Q := B.path.takeUntil x hxB.1
  have hprefix (L : CycleDetour C) (hx : x ∈ walkInterior L.path)
      {z : V} (hz : z ∈ (L.path.takeUntil x hx.1).support) (hzC : z ∈ walkVertices C) :
      z = C.getVert L.lo := by
    have hend : C.getVert L.hi ≠ x := fun he => hx.2 (Or.inr he.symm)
    have hpath := L.path.support_takeUntil_subset_support hx.1 hz
    have h := not_not.mp (fun hn => Set.disjoint_left.1 L.internal ⟨hpath, hn⟩ hzC)
    exact h.resolve_right (fun he => Walk.endpoint_notMem_support_takeUntil L.simple hx.1 hend (he ▸ hz))
  let R := P.append Q.reverse
  refine ⟨⟨A.lo, B.lo, h, B.ordered.trans B.bounded, R.bypass, R.bypass_isPath, ?_⟩, rfl, rfl⟩
  refine Set.disjoint_left.2 fun z hz hzC => hz.2 ?_
  have hzR := R.support_bypass_subset_support hz.1
  rcases (Walk.mem_support_append_iff _ _).1 hzR with hzP | hzQ
  · exact Or.inl (hprefix A hxA hzP hzC)
  · exact Or.inr (hprefix B hxB (by simpa only [Walk.support_reverse, List.mem_reverse] using hzQ) hzC)

private def CycleDetour.innerArc {v : V} {C : G.Walk v v} (D : CycleDetour C) : Set V :=
  cycleInterval C D.lo D.hi \ {C.getVert D.lo, C.getVert D.hi}

private def CycleDetour.outerArc {v : V} {C : G.Walk v v} (D : CycleDetour C) : Set V :=
  cycleComplementArc C D.lo D.hi \ {C.getVert D.lo, C.getVert D.hi}

private theorem inside_arc {v : V} {C : G.Walk v v} (hC : C.IsCycle) (D : CycleDetour C)
    {k : ℕ} (hl : D.lo < k) (hh : k < D.hi) : C.getVert k ∈ D.innerArc := by
  refine ⟨⟨k, ⟨hl.le, hh.le⟩, rfl⟩, ?_⟩
  rintro (h | h)
  · exact hl.ne.symm (cycle_vertex_inj hC (hh.trans D.bounded) (D.ordered.trans D.bounded) h)
  · exact hh.ne (cycle_vertex_inj hC (hh.trans D.bounded) D.bounded h)

private theorem outside_arc {v : V} {C : G.Walk v v} (hC : C.IsCycle) (D : CycleDetour C)
    {k : ℕ} (hk : k < C.length) (h : k < D.lo ∨ D.hi < k) : C.getVert k ∈ D.outerArc := by
  refine ⟨⟨k, ⟨hk, h.imp Nat.le_of_lt Nat.le_of_lt⟩, rfl⟩, ?_⟩
  rintro (he | he)
  · have hkl := cycle_vertex_inj hC hk (D.ordered.trans D.bounded) he
    have := D.ordered
    omega
  · have hkH := cycle_vertex_inj hC hk D.bounded he
    have := D.ordered
    omega

private theorem innerArc_avoids_comp {v : V} {C : G.Walk v v} (hC : C.IsCycle)
    (D : CycleDetour C) : Disjoint D.innerArc (cycleComplementArc C D.lo D.hi) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨⟨i, ⟨hiL, hiH⟩, rfl⟩, hn⟩ ⟨j, ⟨hjC, h⟩, he⟩
  have hEq := cycle_vertex_inj hC hjC (hiH.trans_lt D.bounded) he
  subst j
  rcases h with hi | hi
  · exact hn (Or.inl (congrArg C.getVert (le_antisymm hi hiL)))
  · exact hn (Or.inr (congrArg C.getVert (le_antisymm hiH hi)))

private theorem outerArc_avoids_interval {v : V} {C : G.Walk v v} (hC : C.IsCycle)
    (D : CycleDetour C) : Disjoint D.outerArc (cycleInterval C D.lo D.hi) := by
  refine Set.disjoint_left.2 ?_
  rintro x ⟨⟨i, ⟨hiC, h⟩, rfl⟩, hn⟩ ⟨j, ⟨hjL, hjH⟩, he⟩
  have hEq := cycle_vertex_inj hC (hjH.trans_lt D.bounded) hiC he
  subst j
  rcases h with hi | hi
  · exact hn (Or.inl (congrArg C.getVert (le_antisymm hi hjL)))
  · exact hn (Or.inr (congrArg C.getVert (le_antisymm hjH hi)))

private theorem arc_inner_sub {v : V} {C : G.Walk v v} (D : CycleDetour C) :
    D.innerArc ⊆ walkVertices C := by
  rintro x ⟨⟨i, _, rfl⟩, _⟩
  exact C.getVert_mem_support i

private theorem arc_outer_sub {v : V} {C : G.Walk v v} (D : CycleDetour C) :
    D.outerArc ⊆ walkVertices C := by
  rintro x ⟨⟨i, _, rfl⟩, _⟩
  exact C.getVert_mem_support i

private theorem arc_avoids_detour {v : V} {C : G.Walk v v}
    (D : CycleDetour C) {S : Set V} (hS : S ⊆ walkVertices C)
    (hne : S ⊆ ({C.getVert D.lo, C.getVert D.hi} : Set V)ᶜ) :
    Disjoint S (walkVertices D.path) :=
  Set.disjoint_left.2 fun _ hSx hx => Set.disjoint_left.1 D.internal ⟨hx, hne hSx⟩ (hS hSx)

private theorem three_le_of_distinct [Finite V] {S : Set V} {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    3 ≤ S.ncard := by
  have hs : ({a, b, c} : Set V) ⊆ S := by rintro x (rfl | rfl | rfl) <;> assumption
  have ht := ncard_le_ncard hs
  rw [ncard_insert_of_notMem (show a ∉ ({b, c} : Set V) by simp [hab, hac]), ncard_pair hbc] at ht
  exact ht

private theorem has_cycle_of_two_large_arcs [Finite V] (M : Set V) {v : V} {C : G.Walk v v}
    (hC : C.IsCycle) (D : CycleDetour C) (hin : 3 ≤ (M ∩ D.innerArc).ncard)
    (hout : 3 ≤ (M ∩ D.outerArc).ncard) :
    ∃ (w : V) (C' : G.Walk w w),
      C'.IsCycle ∧ 3 ≤ (M ∩ walkVertices C').ncard ∧ 3 ≤ (M \ walkVertices C').ncard := by
  have ine : D.innerArc.Nonempty :=
    ((ncard_pos (Set.toFinite _)).1 (show 0 < (M ∩ D.innerArc).ncard by omega)).mono inter_subset_right
  have one : D.outerArc.Nonempty :=
    ((ncard_pos (Set.toFinite _)).1 (show 0 < (M ∩ D.outerArc).ncard by omega)).mono inter_subset_right
  obtain ⟨C', hC', he⟩ := (cycles_from_detour C hC D.ordered D.bounded D.path D.simple D.internal (Or.inl ine) (Or.inl one)).1
  have hno := (outerArc_avoids_interval hC D).union_right
    (arc_avoids_detour D (arc_outer_sub D) (sdiff_subset_compl _ _))
  refine ⟨_, C', hC', hin.trans (ncard_le_ncard ?_), hout.trans (ncard_le_ncard ?_)⟩
  · exact fun _ h => ⟨h.1, he.symm ▸ Or.inl h.2.1⟩
  · exact fun _ h => ⟨h.1, fun h' => Set.disjoint_left.1 hno h.2 (he ▸ h')⟩

private theorem shorter_marked_cycle [Finite V] (M : Set V) {v : V} {C : G.Walk v v}
    (hC : C.IsCycle) (D : CycleDetour C) (hin : (M ∩ D.innerArc).Nonempty)
    (hout : 3 ≤ (M ∩ D.outerArc).ncard)
    (havoid : Disjoint (walkInterior D.path) (M \ walkVertices C)) :
    ∃ (w : V) (C' : G.Walk w w),
      C'.IsCycle ∧ 3 ≤ (M ∩ walkVertices C').ncard ∧
        (M ∩ walkVertices C').ncard < (M ∩ walkVertices C).ncard := by
  have ine : D.innerArc.Nonempty := hin.mono inter_subset_right
  have one : D.outerArc.Nonempty :=
    ((ncard_pos (Set.toFinite _)).1 (show 0 < (M ∩ D.outerArc).ncard by omega)).mono inter_subset_right
  obtain ⟨C', hC', he⟩ := (cycles_from_detour C hC D.ordered D.bounded D.path D.simple D.internal (Or.inl ine) (Or.inl one)).2
  have hno := ((innerArc_avoids_comp hC D).union_right
    (arc_avoids_detour D (arc_inner_sub D) (sdiff_subset_compl _ _))).mono_right
      (show walkVertices C' ⊆ cycleComplementArc C D.lo D.hi ∪ walkVertices D.path by rw [he, union_comm])
  have hsub : M ∩ walkVertices C' ⊆ M ∩ walkVertices C := by
    intro x hx
    refine ⟨hx.1, ?_⟩
    rcases (he ▸ hx.2) with hxP | ⟨k, _, rfl⟩
    · by_contra hn
      have hne : x ∉ ({C.getVert D.lo, C.getVert D.hi} : Set V) := by
        rintro (rfl | rfl) <;> exact hn (C.getVert_mem_support _)
      exact Set.disjoint_left.1 havoid ⟨hxP, hne⟩ ⟨hx.1, hn⟩
    · exact C.getVert_mem_support _
  refine ⟨_, C', hC', hout.trans (ncard_le_ncard ?_),
    ncard_lt_ncard (ssubset_iff_subset_ne.2 ⟨hsub, ?_⟩)⟩
  · exact fun _ hx => ⟨hx.1, he.symm ▸ Or.inr hx.2.1⟩
  · obtain ⟨x, hx, hxD⟩ := hin
    intro hEq
    have hn : x ∈ M ∩ walkVertices C' := hEq.symm ▸ ⟨hx, arc_inner_sub D hxD⟩
    exact Set.disjoint_left.1 hno hxD hn.2

/-- The cycle-shortening part of Lemma 2.1. Minimise the number of marked
vertices on a cycle containing at least three marks. If it omits at most
two marks, three separated detours give a strictly smaller such cycle. -/
theorem exists_marked_cycle_omitting_three [Finite V] (M : Set V) (hM : ThreeInseparable G M)
    (hm : 98 ≤ M.ncard)
    (hex : ∃ (v : V) (C : G.Walk v v), C.IsCycle ∧ 3 ≤ (M ∩ walkVertices C).ncard) :
    ∃ (v : V) (C : G.Walk v v),
      C.IsCycle ∧ 3 ≤ (M ∩ walkVertices C).ncard ∧ 3 ≤ (M \ walkVertices C).ncard := by
  classical
  by_contra hno
  let feasible (n : ℕ) :=
    ∃ (v : V) (C : G.Walk v v), C.IsCycle ∧ 3 ≤ (M ∩ walkVertices C).ncard ∧
      (M ∩ walkVertices C).ncard = n
  have hex' : ∃ n, feasible n := by
    obtain ⟨v, C, hC, h⟩ := hex
    exact ⟨_, v, C, hC, h, rfl⟩
  obtain ⟨v, C, hC, hthree, hmin⟩ := Nat.find_spec hex'
  let Z := M \ walkVertices C
  have hZ : Z.ncard < 3 :=
    lt_of_not_ge (fun h => hno ⟨v, C, hC, hthree, h⟩)
  have h96 : 96 ≤ (M ∩ walkVertices C).ncard := by
    have hsum := ncard_inter_add_ncard_sdiff_eq_ncard M (walkVertices C)
    change (M ∩ walkVertices C).ncard + Z.ncard = M.ncard at hsum
    omega
  let positions : Set (Fin C.length) := {i | C.getVert i.val ∈ M}
  let point (i : Fin C.length) := C.getVert i.val
  have hpoint : Function.Injective point := fun i j he =>
    Fin.ext (cycle_vertex_inj hC i.isLt j.isLt he)
  have he : point '' positions = M ∩ walkVertices C := by
    apply Subset.antisymm
    · rintro _ ⟨i, hi, rfl⟩
      exact ⟨hi, C.getVert_mem_support i⟩
    · rintro x ⟨hx, hxC⟩
      rw [cycle_support C hC] at hxC
      obtain ⟨i, hi, rfl⟩ := hxC
      exact ⟨⟨i, hi⟩, hx, rfl⟩
  have hpos : 96 ≤ (Set.toFinite positions).toFinset.card := by
    rw [← he, ncard_image_of_injective _ hpoint, ncard_eq_toFinset_card] at h96
    exact h96
  let slot := (Set.toFinite positions).toFinset.orderEmbOfCardLe hpos
  let m (i : ℕ) : ℕ := (slot ⟨i % 96, Nat.mod_lt _ (by decide)⟩).val
  have m_lt {i j : ℕ} (hij : i < j) (hj : j < 96) : m i < m j := by
    apply slot.strictMono
    change i % 96 < j % 96
    rw [Nat.mod_eq_of_lt (hij.trans hj), Nat.mod_eq_of_lt hj]
    exact hij
  have m_bound (i : ℕ) : m i < C.length := (slot _).isLt
  have m_mark (i : ℕ) : C.getVert (m i) ∈ M :=
    (Set.toFinite positions).mem_toFinset.1 (Finset.orderEmbOfCardLe_mem _ _ _)
  have m_ne {i j : ℕ} (hij : i < j) (hj : j < 96) : C.getVert (m i) ≠ C.getVert (m j) :=
    fun h => (m_lt hij hj).ne (cycle_vertex_inj hC (m_bound i) (m_bound j) h)
  have threeInside (D : CycleDetour C) {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < 96)
      (hl : D.lo < m i) (hh : m k < D.hi) : 3 ≤ (M ∩ D.innerArc).ncard := by
    have hij' := m_lt hij (hjk.trans hk)
    have hjk' := m_lt hjk hk
    exact three_le_of_distinct
      ⟨m_mark i, inside_arc hC D hl (hij'.trans (hjk'.trans hh))⟩
      ⟨m_mark j, inside_arc hC D (hl.trans hij') (hjk'.trans hh)⟩
      ⟨m_mark k, inside_arc hC D (hl.trans (hij'.trans hjk')) hh⟩
      (m_ne hij (hjk.trans hk)) (m_ne (hij.trans hjk) hk) (m_ne hjk hk)
  have threeOutside (D : CycleDetour C) {i j k : ℕ} (hij : i < j) (hjk : j < k) (hk : k < 96)
      (h : m k < D.lo ∨ D.hi < m i) : 3 ≤ (M ∩ D.outerArc).ncard := by
    have hij' := m_lt hij (hjk.trans hk)
    have hjk' := m_lt hjk hk
    exact three_le_of_distinct
      ⟨m_mark i, outside_arc hC D (m_bound i) (h.imp ((hij'.trans hjk').trans) id)⟩
      ⟨m_mark j, outside_arc hC D (m_bound j) (h.imp hjk'.trans (fun h => h.trans hij'))⟩
      ⟨m_mark k, outside_arc hC D (m_bound k) (h.imp id (fun h => h.trans (hij'.trans hjk')))⟩
      (m_ne hij (hjk.trans hk)) (m_ne (hij.trans hjk) hk) (m_ne hjk hk)
  have noTwo (D : CycleDetour C) (hi : 3 ≤ (M ∩ D.innerArc).ncard)
      (ho : 3 ≤ (M ∩ D.outerArc).ncard) : False :=
    hno (has_cycle_of_two_large_arcs M hC D hi ho)
  let lower (j : ℕ) := m (16 * j + 4)
  let middle (j : ℕ) := m (16 * j + 8)
  let upper (j : ℕ) := m (16 * j + 12)
  have chooseWindow (i : Fin 3) :
      ∃ (D : CycleDetour C) (j : ℕ), 2 * i.val ≤ j ∧ j ≤ 2 * i.val + 1 ∧
        lower j ≤ D.lo ∧ D.lo < middle j ∧ middle j < D.hi ∧ D.hi ≤ upper j ∧
        3 ≤ (M ∩ D.outerArc).ncard := by
    let a := 2 * i.val
    let b := a + 1
    have ha : a ≤ 4 := by dsimp [a]; have := i.isLt; omega
    have hb : b ≤ 5 := by dsimp [b]; omega
    have hpa : middle a < m (16 * a + 10) := m_lt (by omega) (by omega)
    have hpb : m (16 * a + 10) < middle b := m_lt (by dsimp [b]; omega) (by omega)
    have hqa : m 0 < middle a := m_lt (by omega) (by omega)
    obtain ⟨D, hD⟩ := detour_across_marked_cut hM hC hpa hpb (m_bound _) hqa (m_mark _) (m_mark _)
    have near :
        ∃ j, a ≤ j ∧ j ≤ b ∧ D.lo < middle j ∧ middle j < D.hi ∧
          3 ≤ (M ∩ D.outerArc).ncard := by
      rcases hD with h | h
      · have he : middle b < m 93 := m_lt (by omega) (by omega)
        exact ⟨a, le_rfl, by dsimp [b]; omega, h.1, h.2.1,
          threeOutside D (i := 93) (j := 94) (k := 95) (by decide) (by decide) (by decide)
            (Or.inr (h.2.2.trans he))⟩
      · have he : m 2 < middle a := m_lt (by omega) (by omega)
        exact ⟨b, by dsimp [b]; omega, le_rfl, h.2.1, h.2.2,
          threeOutside D (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
            (Or.inl (he.trans h.1))⟩
    obtain ⟨j, hj, hj', hlo, hhi, hout⟩ := near
    have hj5 : j ≤ 5 := hj'.trans hb
    have hL : lower j ≤ D.lo := by
      by_contra! hn
      have h₁ : lower j < m (16 * j + 5) := m_lt (by omega) (by omega)
      have h₂ : m (16 * j + 7) < middle j := m_lt (by omega) (by omega)
      exact noTwo D
        (threeInside D (j := 16 * j + 6) (by omega) (by omega) (by omega)
          (hn.trans h₁) (h₂.trans hhi)) hout
    have hR : D.hi ≤ upper j := by
      by_contra! hn
      have h₁ : middle j < m (16 * j + 9) := m_lt (by omega) (by omega)
      have h₂ : m (16 * j + 11) < upper j := m_lt (by omega) (by omega)
      exact noTwo D
        (threeInside D (j := 16 * j + 10) (by omega) (by omega) (by omega)
          (hlo.trans h₁) (h₂.trans hn)) hout
    exact ⟨D, j, hj, hj', hL, hlo, hhi, hR, hout⟩
  choose D w hwlo hwhi hlow hmid1 hmid2 hhigh houter using chooseWindow
  have separated (i j : Fin 3) (h : w i < w j) :
      Disjoint (walkInterior (D i).path) (walkInterior (D j).path) := by
    refine Set.not_nonempty_iff_eq_empty.1 ?_ |> Set.disjoint_iff_inter_eq_empty.2
    intro hmeet
    have hi : w i ≤ 5 := by have := hwhi i; have := i.isLt; omega
    have hj : w j ≤ 5 := by have := hwhi j; have := j.isLt; omega
    have gap : upper (w i) < lower (w j) := m_lt (by omega) (by omega)
    have hlo : (D i).lo < (D j).lo :=
      (D i).ordered.trans ((hhigh i).trans_lt (gap.trans_le (hlow j)))
    obtain ⟨Q, hQlo, hQhi⟩ := detour_of_meeting (D i) (D j) hlo hmeet
    have hleft : upper (w i) < m (16 * w i + 13) := m_lt (by omega) (by omega)
    have hright : m (16 * w i + 15) < lower (w j) := m_lt (by omega) (by omega)
    have hpre : m 2 < lower (w i) := m_lt (by omega) (by omega)
    apply noTwo Q
    · apply threeInside Q (i := 16 * w i + 13) (j := 16 * w i + 14) (k := 16 * w i + 15)
        (by omega) (by omega) (by omega)
      · rw [hQlo]
        exact (D i).ordered.trans ((hhigh i).trans_lt hleft)
      · rw [hQhi]
        exact hright.trans_le (hlow j)
    · exact threeOutside Q (i := 0) (j := 1) (k := 2) (by decide) (by decide) (by decide)
        (Or.inl (hQlo ▸ hpre.trans_le (hlow i)))
  have hdisj : Pairwise (fun i j => Disjoint (walkInterior (D i).path) (walkInterior (D j).path)) := by
    intro i j hne
    have hwij : w i ≠ w j := by
      have hne' : i.val ≠ j.val := fun he => hne (Fin.ext he)
      have := hwlo i
      have := hwhi i
      have := hwlo j
      have := hwhi j
      omega
    rcases lt_or_gt_of_ne hwij with h | h
    · exact separated i j h
    · exact (separated j i h).symm
  obtain ⟨i, hi⟩ := exists_disjoint_member_of_small_set hdisj hZ
  have hin : (M ∩ (D i).innerArc).Nonempty :=
    ⟨middle (w i) |> C.getVert, m_mark _, inside_arc hC (D i) (hmid1 i) (hmid2 i)⟩
  obtain ⟨x, C', hC', hthree', hlt⟩ := shorter_marked_cycle M hC (D i) hin (houter i) hi
  exact (Nat.find_min' hex' ⟨x, C', hC', hthree', rfl⟩).not_gt (hmin ▸ hlt)

end Paper2.HighTangle
