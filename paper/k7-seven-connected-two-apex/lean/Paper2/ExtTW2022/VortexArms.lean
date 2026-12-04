module

public import Paper2.ExtTW2022.RimCross

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

/-- A packing of rim paths using the vortex has two exterior arms per path.
The arms are indexed by the two copies of the original linkage. The middle
sections retain their entire original vertex sets between the vortex contacts. -/
theorem exists_vortex_arms_of_rim_linkage {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) {n m : ℕ} (N : R.Nest n) (hn : 2 ≤ n)
    (K : TWLinkage G Ω.bar Ω.bar m)
    (hUses : ∀ i, ∃ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∈ (K.path i).edges) :
    ∃ P : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) (m + m),
      (∀ i, P.first (Fin.castAdd m i) = K.first i ∧ P.first (Fin.natAdd m i) = K.last i) ∧
      (∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ R.vortex) ∧
      (∀ i k, (twWalkVertices (P.path i) ∩ (N.cycle k).vertices).Nonempty) ∧
      ∃ Q : TWLinkage G (R.rendition.dec.boundary R.vortex)
          (R.rendition.dec.boundary R.vortex) m,
        (∀ i, Q.first i = P.last (Fin.castAdd m i) ∧ Q.last i = P.last (Fin.natAdd m i)) ∧
        (∀ i j, twWalkVertices (Q.path i) ∩ twWalkVertices (P.path j) ⊆ {Q.first i, Q.last i}) ∧
        (∀ i, (Q.path i).edgeSet ⊆ (K.path i).edgeSet) ∧
        ∀ i, twWalkVertices (Q.path i) ∪
          (twWalkVertices (P.path (Fin.castAdd m i)) ∪ twWalkVertices (P.path (Fin.natAdd m i))) =
          twWalkVertices (K.path i) := by
  classical
  let D := R.rendition.dec
  have hV := vortex_strictly_inside_of_two_cycles hS N hn
  have hRim (v : V) (hv : v ∈ Ω.bar) : R.point v ∉ R.vortex :=
    fun h => (hV h).2 (show v ∈ D.boundary R.rendition.disk from R.rendition.rim ▸ hv)
  have hCut (i : Fin m) : ∃ l r : ℕ, 0 < l ∧ l < r ∧ r < (K.path i).length ∧
      R.point ((K.path i).getVert l) ∈ discBd R.vortex ∧
      R.point ((K.path i).getVert r) ∈ discBd R.vortex ∧
      ∀ j ≤ (K.path i).length, R.point ((K.path i).getVert j) ∈ R.vortex → j ∈ Icc l r := by
    obtain ⟨e, he, hp⟩ := hUses i
    exact exists_first_last_noose_contacts hS D.drawing (D.closedDisc _ R.vortex_mem)
      (D.boundary_vertices _ R.vortex_mem) (K.path i)
      (hRim _ (K.first_mem i)) (hRim _ (K.last_mem i)) hp he
  choose l r _hl hlt hr hLeft hRight hBetween using hCut
  have hlLe i : l i ≤ (K.path i).length := ((hlt i).trans (hr i)).le
  let A (i : Fin m) := (K.path i).take (l i)
  let B (i : Fin m) := ((K.path i).drop (r i)).reverse
  have hA i v : v ∈ (A i).support ↔ ∃ k ≤ l i, (K.path i).getVert k = v := by
    rw [Walk.mem_support_iff_exists_getVert]
    simp only [A, Walk.take_length, Walk.take_getVert, min_eq_left (hlLe i)]
    constructor
    · rintro ⟨k, hk, hkl⟩
      exact ⟨k, hkl, by rwa [min_eq_right hkl] at hk⟩
    · rintro ⟨k, hkl, hk⟩
      exact ⟨k, by rwa [min_eq_right hkl], hkl⟩
  have hB i v : v ∈ (B i).support ↔ ∃ k ∈ Icc (r i) (K.path i).length,
      (K.path i).getVert k = v := by
    simp only [B, Walk.support_reverse, List.mem_reverse, Walk.mem_support_iff_exists_getVert,
      Walk.drop_getVert, Walk.drop_length]
    constructor
    · rintro ⟨k, hk, hkl⟩
      have := hr i
      exact ⟨r i + k, ⟨by omega, by omega⟩, hk⟩
    · rintro ⟨k, ⟨hk₁, hk₂⟩, hk⟩
      exact ⟨k - r i, by rwa [Nat.add_sub_of_le hk₁], by omega⟩
  have hASub i : twWalkVertices (A i) ⊆ twWalkVertices (K.path i) := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := (hA i v).mp hv
    exact (K.path i).getVert_mem_support k
  have hBSub i : twWalkVertices (B i) ⊆ twWalkVertices (K.path i) := by
    intro v hv
    obtain ⟨k, _, rfl⟩ := (hB i v).mp hv
    exact (K.path i).getVert_mem_support k
  have hAB i : Disjoint (twWalkVertices (A i)) (twWalkVertices (B i)) := by
    refine Set.disjoint_left.mpr fun v hv hw => ?_
    obtain ⟨k, hk, he⟩ := (hA i v).mp hv
    obtain ⟨j, hj, he'⟩ := (hB i v).mp hw
    have hEq := (K.isPath i).getVert_injOn (hk.trans (hlLe i)) hj.2 (he.trans he'.symm)
    exact (hlt i).not_ge (hj.1.trans (hEq ▸ hk))
  let P : TWLinkage G Ω.bar (D.boundary R.vortex) (m + m) := {
    first := fun i => Sum.elim K.first K.last (finSumFinEquiv.symm i)
    last := fun i => Sum.elim (fun j => (K.path j).getVert (l j))
      (fun j => (K.path j).getVert (r j)) (finSumFinEquiv.symm i)
    path := fun i => match finSumFinEquiv.symm i with
      | .inl j => A j
      | .inr j => B j
    isPath := fun i => by
      generalize finSumFinEquiv.symm i = z
      rcases z with j | j
      · exact (K.isPath j).take (l j)
      · exact ((K.isPath j).drop (r j)).reverse
    first_mem := fun i => by
      generalize finSumFinEquiv.symm i = z
      rcases z with j | j
      · exact K.first_mem j
      · exact K.last_mem j
    last_mem := fun i => by
      generalize finSumFinEquiv.symm i = z
      rcases z with j | j
      · exact hLeft j
      · exact hRight j
    disjoint := by
      intro i j hij
      have hne := finSumFinEquiv.symm.injective.ne hij
      generalize finSumFinEquiv.symm i = x at hne ⊢
      generalize finSumFinEquiv.symm j = y at hne ⊢
      rcases x with i | i <;> rcases y with j | j
      · exact (K.disjoint (fun h => hne (congrArg Sum.inl h))).mono (hASub _) (hASub _)
      · by_cases h : i = j
        · exact h ▸ hAB i
        · exact (K.disjoint h).mono (hASub _) (hBSub _)
      · by_cases h : i = j
        · exact h ▸ (hAB i).symm
        · exact (K.disjoint h).mono (hBSub _) (hASub _)
      · exact (K.disjoint (fun h => hne (congrArg Sum.inr h))).mono (hBSub _) (hBSub _) }
  have hOutside : ∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ R.vortex := by
    intro i
    simp only [P]
    generalize finSumFinEquiv.symm i = z
    rcases z with i | i
    · intro v hv hn hIn
      obtain ⟨k, hk, rfl⟩ := (hA i v).mp hv
      have hkl := (hBetween i k (hk.trans (hlLe i)) hIn).1
      exact hn (congrArg (K.path i).getVert (hk.antisymm hkl))
    · intro v hv hn hIn
      obtain ⟨k, hk, rfl⟩ := (hB i v).mp hv
      have hkr := (hBetween i k hk.2 hIn).2
      exact hn (congrArg (K.path i).getVert (hkr.antisymm hk.1))
  choose Q hQ hEdges hSupport using fun i => exists_path_section (K.isPath i) (hlt i).le (hr i).le
  have hQSub i : twWalkVertices (Q i) ⊆ twWalkVertices (K.path i) := by
    intro v hv
    obtain ⟨k, _, _, rfl⟩ := (hSupport i v).mp hv
    exact (K.path i).getVert_mem_support k
  refine ⟨P, fun i => by simp only [P, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, and_self], hOutside,
    fun i k => rim_walk_to_vortex_meets_nest hS N (P.path i) (P.first_mem i)
      (discBd_subset _ (P.last_mem i)) k, ?_⟩
  refine ⟨{
    first := fun i => (K.path i).getVert (l i)
    last := fun i => (K.path i).getVert (r i)
    path := Q
    isPath := hQ
    first_mem := hLeft
    last_mem := hRight
    disjoint := fun i j h => (K.disjoint h).mono (hQSub i) (hQSub j) },
    fun i => by simp only [P, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr, and_self], ?_, hEdges, ?_⟩
  · intro i j
    change twWalkVertices (Q i) ∩ twWalkVertices (P.path j) ⊆
      {(K.path i).getVert (l i), (K.path i).getVert (r i)}
    simp only [P]
    generalize finSumFinEquiv.symm j = z
    rcases z with j | j
    · rintro v ⟨hv, hw⟩
      by_cases h : i = j
      · subst j
        obtain ⟨k, hkl, hkr, he⟩ := (hSupport i v).mp hv
        obtain ⟨d, hd, he'⟩ := (hA i v).mp hw
        have hEq := (K.isPath i).getVert_injOn (hkr.trans (hr i).le) (hd.trans (hlLe i))
          (he.trans he'.symm)
        exact Or.inl (he.symm.trans (congrArg (K.path i).getVert (by omega)))
      · exact (Set.disjoint_left.mp (K.disjoint h) (hQSub i hv) (hASub j hw)).elim
    · rintro v ⟨hv, hw⟩
      by_cases h : i = j
      · subst j
        obtain ⟨k, _, hkr, he⟩ := (hSupport i v).mp hv
        obtain ⟨d, ⟨h₁, h₂⟩, he'⟩ := (hB i v).mp hw
        have hEq := (K.isPath i).getVert_injOn (hkr.trans (hr i).le) h₂ (he.trans he'.symm)
        exact Or.inr (he.symm.trans (congrArg (K.path i).getVert (by omega)))
      · exact (Set.disjoint_left.mp (K.disjoint h) (hQSub i hv) (hBSub j hw)).elim
  intro i
  have hPa : twWalkVertices (P.path (Fin.castAdd m i)) = twWalkVertices (A i) := by
    simp only [P]
    generalize he : finSumFinEquiv.symm (Fin.castAdd m i) = z
    rw [finSumFinEquiv_symm_apply_castAdd] at he
    subst z
    rfl
  have hPb : twWalkVertices (P.path (Fin.natAdd m i)) = twWalkVertices (B i) := by
    simp only [P]
    generalize he : finSumFinEquiv.symm (Fin.natAdd m i) = z
    rw [finSumFinEquiv_symm_apply_natAdd] at he
    subst z
    rfl
  rw [hPa, hPb]
  refine (union_subset (hQSub i) (union_subset (hASub i) (hBSub i))).antisymm ?_
  intro v hv
  obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hv
  by_cases hkl : k ≤ l i
  · exact Or.inr (Or.inl ((hA i _).mpr ⟨k, hkl, rfl⟩))
  by_cases hkr : r i ≤ k
  · exact Or.inr (Or.inr ((hB i _).mpr ⟨k, ⟨hkr, hk⟩, rfl⟩))
  · exact Or.inl ((hSupport i _).mpr ⟨k, le_of_not_ge hkl, le_of_not_ge hkr, rfl⟩)

end Paper2.ExtTW2022
