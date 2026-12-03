module

public import Paper2.Returns

/-! Splitting a path at retained vertices gives the original pieces used
in the Return Lemma. -/

@[expose] public section

namespace Paper2
namespace ReturnSplit

open GraphMinor SimpleGraph

variable {V : Type} {G : SimpleGraph V} {u v : V}

/-- Positions marked for splitting include the two ends, regardless of
whether the corresponding vertices are in the marked set. -/
def Marked (p : G.Walk u v) (S : Set V) (i : ℕ) : Prop :=
  i ≤ p.length ∧ (i = 0 ∨ i = p.length ∨ p.getVert i ∈ S)

/-- The interval between consecutive split positions in a path. -/
structure Interval (p : G.Walk u v) (S : Set V) where
  first : ℕ
  last : ℕ
  marked_first : Marked p S first
  marked_last : Marked p S last
  nonempty : first < last
  no_middle : ∀ ⦃i⦄, first < i → i < last → ¬ Marked p S i

private theorem Interval.last_bound {p : G.Walk u v} {S : Set V} (I : Interval p S) :
    I.last ≤ p.length := I.marked_last.1

/-- Every edge position lies between two consecutive split positions. -/
theorem interval_covers {p : G.Walk u v} (S : Set V) {k : ℕ} (hk : k < p.length) :
    ∃ I : Interval p S, I.first ≤ k ∧ k < I.last := by
  classical
  let ls := (Finset.range (p.length + 1)).filter (fun i => Marked p S i ∧ i ≤ k)
  let rs := (Finset.range (p.length + 1)).filter (fun i => Marked p S i ∧ k < i)
  have lsEmp : ls.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨Nat.zero_le _, Or.inl rfl⟩, Nat.zero_le _⟩⟩
  have rsEmp : rs.Nonempty := ⟨p.length, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), ⟨le_rfl, Or.inr (Or.inl rfl)⟩, hk⟩⟩
  let a := ls.max' lsEmp
  let b := rs.min' rsEmp
  obtain ⟨hA, hak⟩ := (Finset.mem_filter.mp (Finset.max'_mem ls lsEmp)).2
  obtain ⟨hB, hkb⟩ := (Finset.mem_filter.mp (Finset.min'_mem rs rsEmp)).2
  refine ⟨⟨a, b, hA, hB, lt_of_le_of_lt hak hkb, ?_⟩, hak, hkb⟩
  intro i hai hib hi
  have hRange := Finset.mem_range.mpr (show i < p.length + 1 from by have := hi.1; omega)
  by_cases hik : i ≤ k
  · exact hai.not_ge (ls.le_max' i (Finset.mem_filter.mpr ⟨hRange, hi, hik⟩))
  · exact hib.not_ge (rs.min'_le i (Finset.mem_filter.mpr ⟨hRange, hi, Nat.lt_of_not_ge hik⟩))

/-- The actual subwalk between two consecutive marked positions. -/
def Interval.walk {p : G.Walk u v} {S : Set V} (I : Interval p S) :
    G.Walk (p.getVert I.first) (p.getVert I.last) :=
  ((p.drop I.first).take (I.last - I.first)).copy rfl (by
    rw [Walk.drop_getVert, Nat.add_sub_of_le I.nonempty.le])

theorem Interval.walk_isPath {p : G.Walk u v} {S : Set V} (I : Interval p S)
    (hp : p.IsPath) : I.walk.IsPath := by
  unfold walk
  rw [Walk.isPath_copy]
  exact (hp.drop _).take _

/-- A vertex of an interval walk occurs in the original path at a position
between the chosen ends. -/
theorem Interval.vertex_position {p : G.Walk u v} {S : Set V}
    (I : Interval p S) {x : V} (hx : x ∈ I.walk.support) :
    ∃ i, p.getVert i = x ∧ I.first ≤ i ∧ i ≤ I.last := by
  unfold walk at hx
  rw [Walk.support_copy] at hx
  obtain ⟨i, hi, hiLe⟩ := Walk.mem_support_iff_exists_getVert.mp hx
  rw [Walk.take_getVert, Walk.drop_getVert] at hi
  refine ⟨I.first + min (I.last - I.first) i, hi, by omega, ?_⟩
  have hb := Nat.min_le_left (I.last - I.first) i
  have hnon := I.nonempty
  omega

theorem Interval.interior_unmarked {p : G.Walk u v} {S : Set V}
    (I : Interval p S) {x : V} (hx : x ∈ I.walk.support)
    (h₁ : x ≠ p.getVert I.first) (h₂ : x ≠ p.getVert I.last) :
    x ∉ S := by
  intro hS
  obtain ⟨i, hi, hfirst, hlast⟩ := I.vertex_position hx
  have hiL : I.first < i := hfirst.lt_of_ne (fun e => h₁ (e ▸ hi.symm))
  have hiR : i < I.last := hlast.lt_of_ne (fun e => h₂ (e ▸ hi.symm))
  exact I.no_middle hiL hiR ⟨hlast.trans I.last_bound, Or.inr (Or.inr (hi.symm ▸ hS))⟩

private theorem internal_mem_of_first {p : G.Walk u v} {X Y : Set V}
    (hinside : ∀ i, 0 < i → i < p.length → p.getVert i ∈ X ∪ Y)
    (hcross : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y)
    (hfirst : p.getVert 1 ∈ X) (i : ℕ) (hi : 0 < i) (hl : i < p.length) :
    p.getVert i ∈ X := by
  induction i with
  | zero => omega
  | succ i ih =>
      by_cases h : i = 0
      · subst i
        exact hfirst
      · rcases hinside (i + 1) hi hl with hx | hy
        · exact hx
        · have hPrev := ih (Nat.pos_of_ne_zero h) (by omega)
          exact (hcross _ hPrev _ hy (p.adj_getVert_succ (by omega))).elim

/-- Between two marked separator contacts, the vertices of an elementary
piece lie on one strict shore. The endpoints may themselves be in the
separator. -/
theorem Interval.interior_one_shore {p : G.Walk u v} {S X Y : Set V}
    (I : Interval p S) (hp : p.IsPath) (hcover : Sᶜ ⊆ X ∪ Y)
    (hcross : ∀ x ∈ X, ∀ y ∈ Y, ¬ G.Adj x y) :
    let interior := walkVertices I.walk \ {p.getVert I.first, p.getVert I.last}
    interior ⊆ X ∨ interior ⊆ Y := by
  let R := I.walk
  have hpath := I.walk_isPath hp
  have hinside (i : ℕ) (hi : 0 < i) (hl : i < R.length) : R.getVert i ∈ X ∪ Y :=
    hcover (I.interior_unmarked (R.getVert_mem_support i)
      (fun he => hi.ne' ((hpath.getVert_eq_start_iff hl.le).mp he))
      (fun he => hl.ne ((hpath.getVert_eq_end_iff hl.le).mp he)))
  have lift {T : Set V} (h : ∀ i, 0 < i → i < R.length → R.getVert i ∈ T) :
      walkVertices I.walk \ {p.getVert I.first, p.getVert I.last} ⊆ T := by
    intro x hx
    obtain ⟨i, hxi, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hx.1
    change i ≤ R.length at hi
    have h₁ : 0 < i := by
      by_contra! hzero
      have he : i = 0 := by omega
      exact hx.2 (Or.inl ((hxi.symm.trans (congrArg R.getVert he)).trans R.getVert_zero))
    have h₂ : i < R.length := by
      by_contra! hlast
      have he : i = R.length := by omega
      exact hx.2 (Or.inr ((hxi.symm.trans (congrArg R.getVert he)).trans R.getVert_length))
    exact hxi ▸ h i h₁ h₂
  by_cases hn : 1 < R.length
  · rcases hinside 1 (by omega) hn with hx | hy
    · exact Or.inl (lift (internal_mem_of_first hinside hcross hx))
    · have hc (y : V) (hy : y ∈ Y) (x : V) (hx : x ∈ X) : ¬ G.Adj y x :=
        fun he => hcross x hx y hy he.symm
      exact Or.inr (lift (internal_mem_of_first
        (fun i ha hb => (hinside i ha hb : _ ∨ _).symm) hc hy))
  · exact Or.inl (lift (by intro i ha hb; omega))

private theorem Interval.ends_injective {p : G.Walk u v} {S : Set V} :
    Function.Injective (fun I : Interval p S => (I.first, I.last)) := by
  rintro ⟨a, b, ha, hb, hab, h⟩ ⟨c, d, hc, hd, hcd, k⟩ e
  cases (Prod.mk.injEq _ _ _ _).mp e with
  | intro h₁ h₂ =>
      change a = c at h₁
      change b = d at h₂
      subst c
      subst d
      rfl

private theorem Interval.unique_start {p : G.Walk u v} {S : Set V}
    {I J : Interval p S} (h : I.first = J.first) : I = J := by
  apply ends_injective
  refine Prod.ext h ?_
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact J.no_middle (h ▸ I.nonempty) hlt I.marked_last
  · exact I.no_middle (h.symm ▸ J.nonempty) hgt J.marked_last

private theorem Interval.disjoint_intervals {p : G.Walk u v} {S : Set V}
    {I J : Interval p S} (h : I.first < J.first) : I.last ≤ J.first := by
  by_contra! hne
  exact I.no_middle h hne J.marked_first

/-- The orientation and vertex ownership required for reassembly are
inherited by the pieces of a split simple path. -/
def pieces {p : G.Walk u v} (hp : p.IsPath) (S : Set V) : ReturnPieces G (Interval p S) where
  start I := p.getVert I.first
  finish I := p.getVert I.last
  walk := Interval.walk
  isPath I := I.walk_isPath hp
  distinct_ends I h := I.nonempty.ne (hp.getVert_injOn I.marked_first.1 I.marked_last.1 h)
  ownership := by
    intro I J x hIJ hxI hxJ
    obtain ⟨i, hi, hiL, hiR⟩ := I.vertex_position hxI
    obtain ⟨j, hj, hjL, hjR⟩ := J.vertex_position hxJ
    have e : i = j := hp.getVert_injOn (hiR.trans I.last_bound) (hjR.trans J.last_bound)
      (hi.trans hj.symm)
    subst j
    have hne : I.first ≠ J.first := fun h => hIJ (Interval.unique_start h)
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hsep := Interval.disjoint_intervals hlt
      have ei : i = I.last := by omega
      have ej : i = J.first := by omega
      exact Or.inr ⟨ei ▸ hi.symm, ej ▸ hi.symm⟩
    · have hsep := Interval.disjoint_intervals hgt
      have ei : i = I.first := by omega
      have ej : i = J.last := by omega
      exact Or.inl ⟨ei ▸ hi.symm, ej ▸ hi.symm⟩

theorem Interval.dart_list {p : G.Walk u v} {S : Set V} (I : Interval p S) :
    I.walk.darts = (p.darts.drop I.first).take (I.last - I.first) := by
  simp only [walk, Walk.darts_copy, Walk.darts_take, Walk.darts_drop]

/-- The split preserves the directed edges of the path. -/
theorem dart_covered {p : G.Walk u v} (S : Set V) {d : G.Dart} (hd : d ∈ p.darts) :
    ∃ I : Interval p S, d ∈ I.walk.darts := by
  obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hd
  have hiLe : i < p.length := by simpa [Walk.length_darts] using hi
  obtain ⟨I, hL, hR⟩ := interval_covers S hiLe
  refine ⟨I, ?_⟩
  rw [I.dart_list, List.mem_iff_getElem]
  refine ⟨i - I.first, ?_, ?_⟩
  · simp only [List.length_take, List.length_drop, Walk.length_darts]
    omega
  · simp only [List.getElem_take, List.getElem_drop, Nat.add_sub_of_le hL]

theorem Interval.dart_in_original {p : G.Walk u v} {S : Set V} (I : Interval p S)
    {d : G.Dart} (h : d ∈ I.walk.darts) : d ∈ p.darts := by
  rw [I.dart_list] at h
  exact (List.drop_sublist _ _).subset ((List.take_sublist _ _).subset h)

private theorem interval_starts_at {p : G.Walk u v} {S : Set V} {i : ℕ}
    (hi : Marked p S i) (hlt : i < p.length) : ∃ I : Interval p S, I.first = i := by
  obtain ⟨I, hL, hR⟩ := interval_covers S hlt
  exact ⟨I, hL.eq_of_not_lt (fun h => I.no_middle h hR hi)⟩

private theorem interval_ends_at {p : G.Walk u v} {S : Set V} {i : ℕ}
    (hi : Marked p S i) (hpos : 0 < i) : ∃ I : Interval p S, I.last = i := by
  obtain ⟨I, hL, hR⟩ := interval_covers (p := p) S (k := i - 1) (by have := hi.1; omega)
  have hIi : i ≤ I.last := by omega
  exact ⟨I, (hIi.eq_of_not_lt (fun h => I.no_middle (by omega) h hi)).symm⟩

/-- A simple nonempty path and its split pieces have the same unmatched
source and sink. -/
theorem pieces_sources_sinks {p : G.Walk u v} (hp : p.IsPath) (hl : 0 < p.length) (S : Set V) :
    (pieces hp S).sources = {u} ∧ (pieces hp S).sinks = {v} := by
  let P := pieces hp S
  have start_at_zero : u ∈ Set.range P.start := by
    obtain ⟨I, hi⟩ := interval_starts_at (S := S) ⟨Nat.zero_le _, Or.inl rfl⟩ hl
    exact ⟨I, by change p.getVert I.first = u; rw [hi, p.getVert_zero]⟩
  have end_at_last : v ∈ Set.range P.finish := by
    obtain ⟨I, hi⟩ := interval_ends_at (S := S) ⟨le_rfl, Or.inr (Or.inl rfl)⟩ hl
    exact ⟨I, by change p.getVert I.last = v; rw [hi, p.getVert_length]⟩
  constructor
  · ext x
    constructor
    · rintro ⟨⟨I, rfl⟩, hn⟩
      have h : I.first = 0 := by
        by_contra! he
        obtain ⟨J, hJ⟩ := interval_ends_at I.marked_first (Nat.pos_of_ne_zero he)
        exact hn ⟨J, congrArg p.getVert hJ⟩
      change p.getVert I.first = u
      rw [h, p.getVert_zero]
    · intro hx
      change x = u at hx
      subst x
      refine ⟨start_at_zero, ?_⟩
      rintro ⟨I, hI⟩
      have h := hp.getVert_injOn I.last_bound (Nat.zero_le _) (hI.trans p.getVert_zero.symm)
      have := I.nonempty
      omega
  · ext x
    constructor
    · rintro ⟨⟨I, rfl⟩, hn⟩
      have h : I.last = p.length := by
        by_contra! he
        obtain ⟨J, hJ⟩ := interval_starts_at I.marked_last (lt_of_le_of_ne I.last_bound he)
        exact hn ⟨J, congrArg p.getVert hJ⟩
      change p.getVert I.last = v
      rw [h, p.getVert_length]
    · intro hx
      change x = v at hx
      subst x
      refine ⟨end_at_last, ?_⟩
      rintro ⟨I, hI⟩
      have h := hp.getVert_injOn I.marked_first.1 (le_refl p.length)
        (hI.trans p.getVert_length.symm)
      have := I.nonempty
      have := I.last_bound
      omega

/-- Splitting each path in a linkage preserves vertex ownership between
different paths as well as within each path. -/
def linkagePieces {A B : Set V} {k : ℕ} (P : Fin k → PathFromTo G A B)
    (hP : Pairwise fun i j => Disjoint (walkVertices (P i).walk) (walkVertices (P j).walk))
    (S : Set V) : ReturnPieces G (Σ i, Interval (P i).walk S) where
  start t := (P t.1).walk.getVert t.2.first
  finish t := (P t.1).walk.getVert t.2.last
  walk t := t.2.walk
  isPath t := t.2.walk_isPath (P t.1).isPath
  distinct_ends t := (pieces (P t.1).isPath S).distinct_ends t.2
  ownership := by
    rintro ⟨i, I⟩ ⟨j, J⟩ x hIJ hx hy
    by_cases h : i = j
    · subst j
      exact (pieces (P i).isPath S).ownership (fun h => hIJ (congrArg (Sigma.mk i) h)) hx hy
    · obtain ⟨a, rfl, _, _⟩ := I.vertex_position hx
      obtain ⟨b, hb, _, _⟩ := J.vertex_position hy
      exact (Set.disjoint_left.mp (hP h) ((P i).walk.getVert_mem_support a)
        (hb ▸ (P j).walk.getVert_mem_support b)).elim

/-- The unmatched starts of the split pieces are exactly the starts of
the original linkage paths. -/
theorem linkagePieces_sources {A B : Set V} {k : ℕ} (P : Fin k → PathFromTo G A B)
    (hP : Pairwise fun i j => Disjoint (walkVertices (P i).walk) (walkVertices (P j).walk))
    (hAB : Disjoint A B) (S : Set V) :
    (linkagePieces P hP S).sources = Set.range (fun i => (P i).first) := by
  have lengths (i : Fin k) : 0 < (P i).walk.length := by
    by_contra! h
    have hn := (Walk.length_eq_zero_iff).mp (Nat.le_zero.mp h)
    exact Set.disjoint_left.mp hAB (P i).first_mem (hn.eq.symm ▸ (P i).last_mem)
  ext x
  constructor
  · rintro ⟨⟨⟨i, I⟩, hI⟩, hn⟩
    have hr : x ∈ (pieces (P i).isPath S).sources := by
      refine ⟨⟨I, hI⟩, ?_⟩
      rintro ⟨J, hJ⟩
      exact hn ⟨⟨i, J⟩, hJ⟩
    rw [(pieces_sources_sinks (P i).isPath (lengths i) S).1] at hr
    exact ⟨i, hr.symm⟩
  · rintro ⟨i, rfl⟩
    have hh := (pieces_sources_sinks (P i).isPath (lengths i) S).1
    have hr : (P i).first ∈ (pieces (P i).isPath S).sources := by rw [hh]; exact rfl
    obtain ⟨⟨I, hI⟩, hn⟩ := hr
    refine ⟨⟨⟨i, I⟩, hI⟩, ?_⟩
    rintro ⟨⟨j, J⟩, hJ⟩
    by_cases h : i = j
    · subst j
      exact hn ⟨J, hJ⟩
    · change (P j).walk.getVert J.last = (P i).first at hJ
      have hm : (P i).first ∈ (P j).walk.support :=
        hJ ▸ (P j).walk.getVert_mem_support J.last
      exact Set.disjoint_left.mp (hP h) (P i).walk.start_mem_support hm

/-- The unmatched ends of the split pieces are exactly the ends of the
original linkage paths. -/
theorem linkagePieces_sinks {A B : Set V} {k : ℕ} (P : Fin k → PathFromTo G A B)
    (hP : Pairwise fun i j => Disjoint (walkVertices (P i).walk) (walkVertices (P j).walk))
    (hAB : Disjoint A B) (S : Set V) :
    (linkagePieces P hP S).sinks = Set.range (fun i => (P i).last) := by
  have lengths (i : Fin k) : 0 < (P i).walk.length := by
    by_contra! h
    have hn := (Walk.length_eq_zero_iff).mp (Nat.le_zero.mp h)
    exact Set.disjoint_left.mp hAB (P i).first_mem (hn.eq.symm ▸ (P i).last_mem)
  ext x
  constructor
  · rintro ⟨⟨⟨i, I⟩, hI⟩, hn⟩
    have hr : x ∈ (pieces (P i).isPath S).sinks := by
      refine ⟨⟨I, hI⟩, ?_⟩
      rintro ⟨J, hJ⟩
      exact hn ⟨⟨i, J⟩, hJ⟩
    rw [(pieces_sources_sinks (P i).isPath (lengths i) S).2] at hr
    exact ⟨i, hr.symm⟩
  · rintro ⟨i, rfl⟩
    have hh := (pieces_sources_sinks (P i).isPath (lengths i) S).2
    have hr : (P i).last ∈ (pieces (P i).isPath S).sinks := by rw [hh]; exact rfl
    obtain ⟨⟨I, hI⟩, hn⟩ := hr
    refine ⟨⟨⟨i, I⟩, hI⟩, ?_⟩
    rintro ⟨⟨j, J⟩, hJ⟩
    by_cases h : i = j
    · subst j
      exact hn ⟨J, hJ⟩
    · change (P j).walk.getVert J.first = (P i).last at hJ
      have hm : (P i).last ∈ (P j).walk.support :=
        hJ ▸ (P j).walk.getVert_mem_support J.first
      exact Set.disjoint_left.mp (hP h) (P i).walk.end_mem_support hm

end ReturnSplit
end Paper2
