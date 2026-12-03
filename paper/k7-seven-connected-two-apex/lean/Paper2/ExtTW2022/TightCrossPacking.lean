module

public import Paper2.ExtTW2022.CrossSplice

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem path_indices_ne {k : ℕ} (i j : Fin k) :
    Fin.castAdd k i ≠ Fin.natAdd k j := by
  rw [← finSumFinEquiv_apply_left, ← finSumFinEquiv_apply_right]
  exact fun h => Sum.inl_ne_inr (finSumFinEquiv.injective h)

private def crossLinkage {V : Type} {G : SimpleGraph V} {B : Set V} {rank : V → ℕ} {k : ℕ}
    (C : Fin k → OrderedCross G B rank)
    (hC : Pairwise fun i j => Disjoint (C i).vertices (C j).vertices) :
    TWLinkage G ((range fun i => (C i).a) ∪ (range fun i => (C i).b))
      ((range fun i => (C i).c) ∪ (range fun i => (C i).d)) (k + k) where
  first i := Sum.elim (fun j => (C j).a) (fun j => (C j).b) (finSumFinEquiv.symm i)
  last i := Sum.elim (fun j => (C j).c) (fun j => (C j).d) (finSumFinEquiv.symm i)
  path i := match finSumFinEquiv.symm i with
    | .inl j => (C j).p
    | .inr j => (C j).q
  isPath i := by
    generalize finSumFinEquiv.symm i = z
    cases z with
    | inl j => exact (C j).p_path
    | inr j => exact (C j).q_path
  first_mem i := by
    generalize finSumFinEquiv.symm i = z
    cases z with
    | inl j => exact Or.inl (mem_range_self j)
    | inr j => exact Or.inr (mem_range_self j)
  last_mem i := by
    generalize finSumFinEquiv.symm i = z
    cases z with
    | inl j => exact Or.inl (mem_range_self j)
    | inr j => exact Or.inr (mem_range_self j)
  disjoint := by
    intro i j hij
    have hne := finSumFinEquiv.symm.injective.ne hij
    generalize finSumFinEquiv.symm i = x at hne ⊢
    generalize finSumFinEquiv.symm j = y at hne ⊢
    rcases x with x | x <;> rcases y with y | y
    · exact (hC (fun h => hne (congrArg Sum.inl h))).mono subset_union_left subset_union_left
    · by_cases h : x = y
      · subst y
        exact (C x).disjoint
      · exact (hC h).mono subset_union_left subset_union_right
    · by_cases h : x = y
      · subst y
        exact (C x).disjoint.symm
      · exact (hC h).mono subset_union_right subset_union_left
    · exact (hC (fun h => hne (congrArg Sum.inr h))).mono subset_union_right subset_union_right

private theorem crossLinkage_ends_disjoint {V : Type} {G : SimpleGraph V} {B : Set V}
    {rank : V → ℕ} {k : ℕ} (C : Fin k → OrderedCross G B rank)
    (hC : Pairwise fun i j => Disjoint (C i).vertices (C j).vertices) :
    Disjoint ((range fun i => (C i).a) ∪ (range fun i => (C i).b))
      ((range fun i => (C i).c) ∪ (range fun i => (C i).d)) := by
  have hEnds {i j : Fin k} {v : V} (hi : v ∈ (C i).vertices) (hj : v ∈ (C j).vertices) : i = j := by
    by_contra h
    exact Set.disjoint_left.mp (hC h) hi hj
  refine Set.disjoint_left.mpr ?_
  rintro v (⟨i,rfl⟩ | ⟨i,rfl⟩) (⟨j,h⟩ | ⟨j,h⟩)
  · change (C j).c = (C i).a at h
    have hj : (C i).a ∈ (C j).vertices := by
      rw [← h]
      exact Or.inl (C j).p.end_mem_support
    have e := hEnds (Or.inl (C i).p.start_mem_support) hj
    subst j
    exact (ne_of_lt ((C i).ab.trans (C i).bc)) (congrArg rank h).symm
  · change (C j).d = (C i).a at h
    have hj : (C i).a ∈ (C j).vertices := by
      rw [← h]
      exact Or.inr (C j).q.end_mem_support
    have e := hEnds (Or.inl (C i).p.start_mem_support) hj
    subst j
    exact (ne_of_lt ((C i).ab.trans ((C i).bc.trans (C i).cd))) (congrArg rank h).symm
  · change (C j).c = (C i).b at h
    have hj : (C i).b ∈ (C j).vertices := by
      rw [← h]
      exact Or.inl (C j).p.end_mem_support
    have e := hEnds (Or.inr (C i).q.start_mem_support) hj
    subst j
    exact (ne_of_lt (C i).bc) (congrArg rank h).symm
  · change (C j).d = (C i).b at h
    have hj : (C i).b ∈ (C j).vertices := by
      rw [← h]
      exact Or.inr (C j).q.end_mem_support
    have e := hEnds (Or.inr (C i).q.start_mem_support) hj
    subst j
    exact (ne_of_lt ((C i).bc.trans (C i).cd)) (congrArg rank h).symm

/-- A depth-bound cut in the tight inner graph, or disjoint rim crosses
whose paths all meet every cycle of the nest. The inner pieces use
successive disjoint intervals of the inner rim. -/
theorem tight_inner_crosses_or_small_deletion {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R) {n : ℕ}
    (N : R.Nest n) {Δ : Set S} (hΔ : IsClosedDisc Δ) (hSub : Δ ⊆ R.rendition.disk)
    (hVor : R.vortex ⊆ Δ) (hBd : discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes)
    (L : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) (R.rendition.dec.boundary Δ).ncard)
    {U : Set V} (hU : U ⊆ R.rendition.dec.discVertices Δ) {Ψ : CyclicPerm U}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ)
    (hOrder : GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ψ (discBd Δ))
    {θ : ℕ} (hDepth : twDepthAtMost (G.induce U) Ψ (3 * θ)) (hθ : 0 < θ) (r : ℕ) :
    (∃ Z : Set U, Z.ncard ≤ 12 * θ * r ∧ ¬ HasCrossIn (G.induce U) Ψ (univ \ Z)) ∨
    ∃ K : TWLinkage G Ω.bar Ω.bar ((r + 1) + (r + 1)), ∃ O : RimLinearOrder Ψ,
      ∃ C : Fin (r + 1) → OrderedCross (G.induce U) Ψ.bar O.rank,
      (∀ i, Ω.Crosses (K.first (Fin.castAdd (r + 1) i)) (K.last (Fin.castAdd (r + 1) i))
        (K.first (Fin.natAdd (r + 1) i)) (K.last (Fin.natAdd (r + 1) i))) ∧
      (∀ j i, (twWalkVertices (K.path j) ∩ (N.cycle i).vertices).Nonempty) ∧
      (∀ i, (twWalkVertices (K.path (Fin.castAdd (r + 1) i)) ∪ twWalkVertices (K.path (Fin.natAdd (r + 1) i))) ∩ U =
        Subtype.val '' (C i).vertices) ∧
      ∀ ⦃i j⦄, i < j → ∀ ⦃x y⦄, x ∈ (C i).vertices → x ∈ Ψ.bar →
        y ∈ (C j).vertices → y ∈ Ψ.bar → O.rank x < O.rank y := by
  rcases consecutive_crosses_or_small_deletion hDepth r univ with h | ⟨O,C,_,hC,hRank⟩
  · obtain ⟨Z,hZ,hNo⟩ := h
    exact Or.inl ⟨Z,hZ.trans (Nat.mul_le_mul_right r (by omega)),hNo⟩
  let Q := crossLinkage C hC
  obtain ⟨K, hK, hCross⟩ := exists_rim_linkage_preserving_crosses hS R hClean hΔ hSub hVor hBd
    L hU hBar hOrder Q (crossLinkage_ends_disjoint C hC)
    (union_subset (range_subset_iff.mpr fun i => (C i).a_mem)
      (range_subset_iff.mpr fun i => (C i).b_mem))
    (union_subset (range_subset_iff.mpr fun i => (C i).c_mem)
      (range_subset_iff.mpr fun i => (C i).d_mem))
  have hX (i : Fin (r + 1)) := (hCross (path_indices_ne i i)).mpr (by
    simpa only [Q, crossLinkage, finSumFinEquiv_symm_apply_castAdd,
      finSumFinEquiv_symm_apply_natAdd, Sum.elim_inl, Sum.elim_inr] using OrderedCross.crosses O (C i))
  refine Or.inr ⟨K, O, C, hX, ?_, ?_, hRank⟩
  · intro j i
    obtain ⟨a,rfl⟩ := finSumFinEquiv.surjective j
    rcases a with j | j
    · obtain ⟨⟨e,heV,he⟩,_⟩ := cross_walks_use_vortex hClean _ _ (K.disjoint (path_indices_ne j j)) (hX j)
      exact rim_walk_using_vortex_meets_nest hS N _ (K.first_mem _) heV he i
    · obtain ⟨_,⟨e,heV,he⟩⟩ := cross_walks_use_vortex hClean _ _ (K.disjoint (path_indices_ne j j)) (hX j)
      exact rim_walk_using_vortex_meets_nest hS N _ (K.first_mem _) heV he i
  · intro i
    rw [union_inter_distrib_right, (hK (Fin.castAdd (r + 1) i)).2, (hK (Fin.natAdd (r + 1) i)).2]
    have hp : twWalkVertices (Q.path (Fin.castAdd (r + 1) i)) = twWalkVertices (C i).p := by
      simp only [Q, crossLinkage]
      generalize he : finSumFinEquiv.symm (Fin.castAdd (r + 1) i) = j
      rw [finSumFinEquiv_symm_apply_castAdd] at he
      subst j
      rfl
    have hq : twWalkVertices (Q.path (Fin.natAdd (r + 1) i)) = twWalkVertices (C i).q := by
      simp only [Q, crossLinkage]
      generalize he : finSumFinEquiv.symm (Fin.natAdd (r + 1) i) = j
      rw [finSumFinEquiv_symm_apply_natAdd] at he
      subst j
      rfl
    rw [hp, hq, OrderedCross.vertices, image_union]

end Paper2.ExtTW2022
