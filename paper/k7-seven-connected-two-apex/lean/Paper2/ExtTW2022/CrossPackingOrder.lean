module

public import Paper2.ExtTW2022.TightCrossPacking
public import Paper2.ExtTW2022.AnnulusPresentation
import GraphMinor.GM09.Section9
public import Paper2.ExtTW2022.ShallowGridRouting
import Mathlib.Data.Fin.VecNotation
import GraphMinor.Compute.Bridge13
import GraphMinor.GM09.Section3a

@[expose] public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

def crossPackingColumnEquiv (t : ℕ) : Fin t × Fin 4 ≃ Fin (4 * t) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm t 4))

/-- Convert the grid's consecutive blocks of four columns into the
arm linkage's indexing by two copies of its path family. -/
def crossPackingArmIndex (t : ℕ) : Fin (4 * t) ≃ Fin ((t + t) + (t + t)) :=
  (crossPackingColumnEquiv t).symm.trans ((Equiv.prodComm _ _).trans
    ((finProdFinEquiv (m := 4) (n := t)).trans (finCongr (by omega))))

/-- The column of the indicated terminal of a cross. -/
def crossPackingColumn {t : ℕ} (i : Fin t) (k : Fin 4) : Fin (4 * t) :=
  crossPackingColumnEquiv t (i, k)

theorem crossPackingArmIndex_column {t : ℕ} (i : Fin t) (k : Fin 4) :
    crossPackingArmIndex t (crossPackingColumn i k) = ⟨t * k.val + i.val, by
      have hi := i.isLt
      have hj : k.val + 1 ≤ 4 := k.isLt
      have hn := Nat.mul_le_mul_left t hj
      rw [Nat.mul_add] at hn
      omega⟩ := by
  apply Fin.ext
  simp [crossPackingArmIndex, crossPackingColumn, Nat.add_comm]

theorem crossPackingArmIndex_diagonal_start {t : ℕ} (i : Fin t × Fin 2) :
    crossPackingArmIndex t (shallowVortexDiagonalColumn i false) =
      Fin.castAdd (t + t) (finSumFinEquiv (if i.2.val = 0 then Sum.inl i.1 else Sum.inr i.1)) := by
  have h : shallowVortexDiagonalColumn i false =
      crossPackingColumn i.1 (i.2.castLE (by decide)) := by
    apply Fin.ext
    simp [shallowVortexDiagonalColumn, crossPackingColumn, crossPackingColumnEquiv]
    omega
  rw [h, crossPackingArmIndex_column]
  rcases i with ⟨a, b⟩
  fin_cases b <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.ext_iff, Nat.add_comm]

theorem crossPackingArmIndex_diagonal_end {t : ℕ} (i : Fin t × Fin 2) :
    crossPackingArmIndex t (shallowVortexDiagonalColumn i true) =
      Fin.natAdd (t + t) (finSumFinEquiv (if i.2.val = 0 then Sum.inl i.1 else Sum.inr i.1)) := by
  have h : shallowVortexDiagonalColumn i true = crossPackingColumn i.1 (Fin.natAdd 2 i.2) := by
    apply Fin.ext
    simp [shallowVortexDiagonalColumn, crossPackingColumn, crossPackingColumnEquiv]
    omega
  rw [h, crossPackingArmIndex_column]
  rcases i with ⟨a, b⟩
  fin_cases b <;> simp [finSumFinEquiv_apply_left, finSumFinEquiv_apply_right, Fin.ext_iff, Nat.mul_succ,
    Nat.add_comm, Nat.add_left_comm]

/-- Two successive marks in a linear enumeration, including the two
extreme marks at the wrap, cannot alternate with a pair of other marks. -/
theorem RimLinearOrder.not_crosses_successive {V : Type} {Ψ : CyclicPerm V} {m : ℕ}
    (O : RimLinearOrder Ψ) (u : Fin m → V) (hu : ∀ i, u i ∈ Ψ.bar)
    (hRank : StrictMono (O.rank ∘ u))
    {i j k l : Fin m} (hij : (i.val + 1) % m = j.val) :
    ¬ Ψ.Crosses (u i) (u j) (u k) (u l) := by
  intro h
  have hSorted {a b c d : Fin m} (hab : a < b) (hcd : c < d)
      (h : Ψ.Crosses (u a) (u b) (u c) (u d)) :
      (a < c ∧ c < b ∧ b < d) ∨ (c < a ∧ a < d ∧ d < b) := by
    rcases (O.crosses_iff (hu a) (hu b) (hu c) (hu d) (hRank hab) (hRank hcd)).mp h with h | h
    · exact Or.inl ⟨hRank.lt_iff_lt.mp h.1, hRank.lt_iff_lt.mp h.2.1, hRank.lt_iff_lt.mp h.2.2⟩
    · exact Or.inr ⟨hRank.lt_iff_lt.mp h.1, hRank.lt_iff_lt.mp h.2.1, hRank.lt_iff_lt.mp h.2.2⟩
  have hBetween : (i < k ∧ k < j) ∨ (i < l ∧ l < j) ∨
      (j < k ∧ k < i) ∨ (j < l ∧ l < i) := by
    have hkl : k ≠ l := fun e => (Compute.crosses_mem_and_ne h).2.2.2.2.2 (congrArg u e)
    have hi' : i ≠ j := fun e => (Compute.crosses_mem_and_ne h).2.2.2.2.1 (congrArg u e)
    rcases lt_or_gt_of_ne hi' with h₀ | h₀ <;> rcases lt_or_gt_of_ne hkl with h₁ | h₁
    · rcases hSorted h₀ h₁ h with h' | h'
      · exact Or.inl ⟨h'.1, h'.2.1⟩
      · exact Or.inr (Or.inl ⟨h'.2.1, h'.2.2⟩)
    · rcases hSorted h₀ h₁ h.swap_right with h' | h'
      · exact Or.inr (Or.inl ⟨h'.1, h'.2.1⟩)
      · exact Or.inl ⟨h'.2.1, h'.2.2⟩
    · rcases hSorted h₀ h₁ h.swap_left with h' | h'
      · exact Or.inr (Or.inr (Or.inl ⟨h'.1, h'.2.1⟩))
      · exact Or.inr (Or.inr (Or.inr ⟨h'.2.1, h'.2.2⟩))
    · rcases hSorted h₀ h₁ h.swap_left.swap_right with h' | h'
      · exact Or.inr (Or.inr (Or.inr ⟨h'.1, h'.2.1⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨h'.2.1, h'.2.2⟩))
  by_cases hNext : i.val + 1 < m
  · rw [Nat.mod_eq_of_lt hNext] at hij
    rcases hBetween with h' | h' | h' | h' <;> omega
  · have hLast : i.val + 1 = m := by have := i.isLt; omega
    rw [hLast, Nat.mod_self] at hij
    -- The crossing must alternate between the two sides of a pair.
    -- In this ordering there is no mark outside the extreme endpoints.
    have hji : j < i := by
      have hne : i ≠ j := fun e => (Compute.crosses_mem_and_ne h).2.2.2.2.1 (congrArg u e)
      have := Fin.val_ne_iff.mpr hne
      omega
    have hk := k.isLt
    have hl := l.isLt
    rcases lt_or_ge k l with hkl | hlk
    · rcases hSorted hji hkl h.swap_left with h' | h' <;> omega
    · have hlk' : l < k := lt_of_le_of_ne hlk fun e =>
        (Compute.crosses_mem_and_ne h).2.2.2.2.2 (congrArg u e.symm)
      rcases hSorted hji hlk' h.swap_left.swap_right with h' | h' <;> omega

private def crossPackingMark {V : Type} {G : SimpleGraph V} {Ω : CyclicPerm V}
    {rank : V → ℕ} {t : ℕ} (C : Fin t → OrderedCross G Ω.bar rank) (j : Fin (4 * t)) : V :=
  let ik := (crossPackingColumnEquiv t).symm j
  ![(C ik.1).a, (C ik.1).b, (C ik.1).c, (C ik.1).d] ik.2

/-- The lifted endpoints of two consecutive columns cannot alternate
with any pair of other packed endpoints. -/
theorem PreservesCrossPackingOrder.not_crosses_successive {V U : Type}
    {G : SimpleGraph V} {H : SimpleGraph U} {Ω : CyclicPerm V} {Ψ : CyclicPerm U} {t : ℕ}
    (O : RimLinearOrder Ψ) {K : TWLinkage G Ω.bar Ω.bar (t + t)}
    {C : Fin t → OrderedCross H Ψ.bar O.rank} (hOrder : PreservesCrossPackingOrder K C)
    (hRank : ∀ ⦃i j⦄, i < j → ∀ ⦃x y⦄, x ∈ (C i).vertices → x ∈ Ψ.bar →
        y ∈ (C j).vertices → y ∈ Ψ.bar → O.rank x < O.rank y)
    {i j k l : Fin (4 * t)} (hij : (i.val + 1) % (4 * t) = j.val)
    (hNe : Pairwise (fun a b : Fin 4 => ![i, k, j, l] a ≠ ![i, k, j, l] b)) :
    ¬ Ω.Crosses
      (linkageTerminal K (finSumFinEquiv.symm (crossPackingArmIndex t i)))
      (linkageTerminal K (finSumFinEquiv.symm (crossPackingArmIndex t j)))
      (linkageTerminal K (finSumFinEquiv.symm (crossPackingArmIndex t k)))
      (linkageTerminal K (finSumFinEquiv.symm (crossPackingArmIndex t l))) := by
  classical
  let e : Fin (4 * t) ≃ Fin (t + t) ⊕ Fin (t + t) :=
    (crossPackingArmIndex t).trans finSumFinEquiv.symm
  let u := crossPackingMark C
  have hMark (x : Fin t) (q : Fin 4) : u (crossPackingColumn x q) =
      ![(C x).a, (C x).b, (C x).c, (C x).d] q := by
    simp [u, crossPackingMark, crossPackingColumn, Equiv.symm_apply_apply]
  have hMem : ∀ x q, u (crossPackingColumn x q) ∈ (C x).vertices ∩ Ψ.bar := by
    intro x q
    rw [hMark]
    fin_cases q
    · exact ⟨Or.inl (C x).p.start_mem_support, (C x).a_mem⟩
    · exact ⟨Or.inr (C x).q.start_mem_support, (C x).b_mem⟩
    · exact ⟨Or.inl (C x).p.end_mem_support, (C x).c_mem⟩
    · exact ⟨Or.inr (C x).q.end_mem_support, (C x).d_mem⟩
  have hAll (x : Fin (4 * t)) : u x ∈ Ψ.bar := by
    obtain ⟨⟨a, b⟩, rfl⟩ := (crossPackingColumnEquiv t).surjective x
    exact (hMem a b).2
  have hMono : StrictMono (O.rank ∘ u) := by
    intro p q hpq
    obtain ⟨⟨x, a⟩, rfl⟩ := (crossPackingColumnEquiv t).surjective p
    obtain ⟨⟨y, b⟩, rfl⟩ := (crossPackingColumnEquiv t).surjective q
    have hlt : a.val + 4 * x.val < b.val + 4 * y.val := hpq
    rcases show x < y ∨ (x = y ∧ a < b) from by
      have ha := a.isLt
      have hb := b.isLt
      omega with h | ⟨rfl, h⟩
    · exact hRank h (hMem x a).1 (hMem x a).2 (hMem y b).1 (hMem y b).2
    · change O.rank (u (crossPackingColumn x a)) < O.rank (u (crossPackingColumn x b))
      rw [hMark, hMark]
      have h₁ := (C x).ab
      have h₂ := (C x).bc
      have h₃ := (C x).cd
      fin_cases a <;> fin_cases b <;> simp at h ⊢ <;> omega
  let term : Fin (t + t) ⊕ Fin (t + t) → U := Sum.elim
    (Sum.elim (fun j => (C j).a) (fun j => (C j).b) ∘ finSumFinEquiv.symm)
    (Sum.elim (fun j => (C j).c) (fun j => (C j).d) ∘ finSumFinEquiv.symm)
  have hTerm (p : Fin (4 * t)) : term (e p) = u p := by
    obtain ⟨⟨x,q⟩, rfl⟩ := (crossPackingColumnEquiv t).surjective p
    change term (finSumFinEquiv.symm (crossPackingArmIndex t (crossPackingColumn x q))) =
      u (crossPackingColumn x q)
    rw [hMark, crossPackingArmIndex_column]
    have h₀ : (⟨t * (0 : Fin 4).val + x.val, by have := x.isLt; omega⟩ :
        Fin ((t + t) + (t + t))) = Fin.castAdd _ (Fin.castAdd t x) := by
      apply Fin.ext
      simp
    have h₁ : (⟨t * (1 : Fin 4).val + x.val, by have := x.isLt; omega⟩ :
        Fin ((t + t) + (t + t))) = Fin.castAdd _ (Fin.natAdd t x) := by
      apply Fin.ext
      simp [Nat.add_comm]
    have h₂ : (⟨t * (2 : Fin 4).val + x.val, by have := x.isLt; omega⟩ :
        Fin ((t + t) + (t + t))) = Fin.natAdd _ (Fin.castAdd t x) := by
      apply Fin.ext
      simp [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm]
    have h₃ : (⟨t * (3 : Fin 4).val + x.val, by have := x.isLt; omega⟩ :
        Fin ((t + t) + (t + t))) = Fin.natAdd _ (Fin.natAdd t x) := by
      apply Fin.ext
      simp [Nat.mul_succ, Nat.add_comm, Nat.add_left_comm]
    fin_cases q
    · change term (finSumFinEquiv.symm ⟨t * (0 : Fin 4).val + x.val,
        by have := x.isLt; omega⟩) = (C x).a
      rw [h₀]
      simp only [term, finSumFinEquiv_symm_apply_castAdd, Sum.elim_inl, Function.comp_apply]
    · change term (finSumFinEquiv.symm ⟨t * (1 : Fin 4).val + x.val,
        by have := x.isLt; omega⟩) = (C x).b
      rw [h₁]
      simp only [term, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    · change term (finSumFinEquiv.symm ⟨t * (2 : Fin 4).val + x.val,
        by have := x.isLt; omega⟩) = (C x).c
      rw [h₂]
      simp only [term, finSumFinEquiv_symm_apply_castAdd, finSumFinEquiv_symm_apply_natAdd,
        Sum.elim_inl, Sum.elim_inr, Function.comp_apply]
    · change term (finSumFinEquiv.symm ⟨t * (3 : Fin 4).val + x.val,
        by have := x.isLt; omega⟩) = (C x).d
      rw [h₃]
      simp only [term, finSumFinEquiv_symm_apply_natAdd, Sum.elim_inr, Function.comp_apply]
  let J : Fin 4 ↪ Fin (t + t) ⊕ Fin (t + t) :=
    ⟨fun a => e (![i,k,j,l] a), fun a b h => Classical.byContradiction
      fun he => hNe he (e.injective h)⟩
  intro h
  have hTransfer := (hOrder.2 J).mp h
  change Ψ.Crosses (term (e i)) (term (e j)) (term (e k)) (term (e l)) at hTransfer
  rw [hTerm, hTerm, hTerm, hTerm] at hTransfer
  exact O.not_crosses_successive u hAll hMono hij hTransfer

/-- The planar images of the exterior arms preserve the nonalternation
of the pairs of their prescribed rim endpoints. -/
theorem PresentedCylindricalExterior.not_pairsCrossOn_of_exterior_arms {S V : Type}
    [TopologicalSpace S] [T2Space S] [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V}
    (hS : Surface.IsClosedSurface S) {R : TWCylindricalRendition (S := S) G Ω}
    (A : PresentedCylindricalExterior R) (hClean : HasCleanCells R)
    {r : ℕ} (P : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) r)
    (hOut : ∀ i v, v ∈ (P.path i).support → v ≠ P.last i → R.point v ∉ R.vortex)
    (J : Fin 4 ↪ Fin r) (hOuter : ¬ Ω.Crosses (P.first (J 0)) (P.first (J 2))
      (P.first (J 1)) (P.first (J 3))) :
    ¬ Surface.PairsCrossOn (Surface.discBd A.presentation.Δ₀)
      (A.coordinates (R.point (P.last (J 0)))) (A.coordinates (R.point (P.last (J 2))))
      (A.coordinates (R.point (P.last (J 1)))) (A.coordinates (R.point (P.last (J 3)))) := by
  classical
  have hI := R.rendition.dec.closedDisc _ R.vortex_mem
  have hSub := R.rendition.cells_le _ R.vortex_mem
  obtain ⟨L, hL, hDis, _⟩ := exists_clean_exterior_arms hS R hClean hI Subset.rfl
    (R.rendition.dec.boundary_vertices _ R.vortex_mem) P hOut
  let X (i : Fin 4) := A.coordinates '' L (J i)
  let o (i : Fin 4) := A.coordinates (R.point (P.first (J i)))
  let u (i : Fin 4) := A.coordinates (R.point (P.last (J i)))
  have hInj : Function.Injective u := by
    intro i j h
    by_contra hn
    have he := R.point.injective (A.injectiveOn_coordinates
      (hSub (discBd_subset _ (P.last_mem _))) (hSub (discBd_subset _ (P.last_mem _))) h)
    exact Set.disjoint_left.mp (P.disjoint (J.injective.ne hn)) (P.path (J i)).end_mem_support
      (he.symm ▸ (P.path (J j)).end_mem_support)
  have hArms (i : Fin 4) : IsCompact (X i) ∧ IsConnected (X i) ∧ X i ⊆ A.presentation.Δ ∧
      o i ∈ X i ∧ u i ∈ X i ∧ u i ∈ discBd A.presentation.Δ₀ ∧
      X i ∩ A.presentation.Δ₀ ⊆ {u i} := by
    have h := hL (J i)
    have hBd : discBd A.presentation.Δ₀ = A.coordinates '' discBd R.vortex := by
      rw [A.innerDisc, ← subBd_eq_discBd_plane (A.discImage _ hSub hI).1]
      exact (A.discImage _ hSub hI).2
    refine ⟨h.1.image A.continuous_coordinates, h.2.1.image _ A.continuous_coordinates.continuousOn,
      A.outerDisc.symm ▸ image_mono h.2.2.1, mem_image_of_mem _ h.2.2.2.1,
      mem_image_of_mem _ h.2.2.2.2.1, hBd.symm ▸ mem_image_of_mem _ (P.last_mem _), ?_⟩
    rintro _ ⟨⟨x, hx, rfl⟩, hV⟩
    obtain ⟨y, hy, hyx⟩ := A.innerDisc ▸ hV
    have hxy := A.injectiveOn_coordinates (hSub hy) (h.2.2.1 hx) hyx
    have hx' := h.2.2.2.2.2 ⟨hx, hxy ▸ hy⟩
    exact congrArg A.coordinates hx'
  have hX : Pairwise (fun i j : Fin 4 => Disjoint (X i) (X j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, h⟩
    have he := A.injectiveOn_coordinates ((hL (J j)).2.2.1 hy) ((hL (J i)).2.2.1 hx) h
    exact Set.disjoint_left.mp (hDis (J.injective.ne hij)) hx (he ▸ hy)
  have hFirstInj : Function.Injective P.first := by
    intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (P.disjoint hn) (P.path i).start_mem_support
      (h.symm ▸ (P.path j).start_mem_support)
  have hn := hFirstInj.comp J.injective
  have hPt (i : Fin 4) : o i ∈ graphDrawingVertexSet A.presentation.Γ (P.first (J i)) := by
    have hv : P.first (J i) ∈ A.annulus.Ω.bar :=
      (congrArg CyclicPerm.bar A.composition.2.1).symm ▸ P.first_mem _
    have hg := A.annulus.bar_subset hv
    let W := (A.annulus.G.induce {P.first (J i)}).restrict (∅ : Set (Sym2 V))
    have hW {U : Type} [TopologicalSpace U] (Y : GraphDrawing A.annulus.G U) :
        graphDrawingSubgraphU Y W = graphDrawingVertexSet Y (P.first (J i)) := by
      simp [W, graphDrawingSubgraphU, Graph.edgeSet_restrict]
    rw [← hW A.presentation.Γ, A.subgraphImage, hW A.drawing,
      graphDrawingVertexSet_eq_singleton A.drawing hg, A.drawingVertex, image_singleton]
    exact mem_singleton _
  obtain ⟨φ, _, hφ⟩ := A.presentation.agrees_Δ
  have hForward (σ : Fin 4 ≃ Fin 4)
      (h : Ω.Crosses (P.first (J (σ 0))) (P.first (J (σ 2)))
        (P.first (J (σ 1))) (P.first (J (σ 3)))) :
      PairsCrossOn (discBd A.presentation.Δ₀) (u (σ 0)) (u (σ 2)) (u (σ 1)) (u (σ 3)) := by
    have h' := GM09.pairsCrossOn_of_crosses hφ (A.composition.2.1.symm ▸ h)
      (hPt (σ 0)) (hPt (σ 2)) (hPt (σ 1)) (hPt (σ 3))
    rw [subBd_eq_discBd_plane A.presentation.isClosedDisc_Δ] at h'
    exact outer_crosses_imp_inner_crosses A.presentation.isClosedDisc_Δ A.clean.disc₀
      A.presentation.Δ₀_subset_Δ (X ∘ σ) (o ∘ σ) (u ∘ σ)
      (hInj.comp σ.injective) (fun i => hArms (σ i)) (fun _ _ h => hX (σ.injective.ne h)) h'
  intro h
  have hNo := pairsCrossOn_other_pairings_excluded A.clean.disc₀.isOArc_discBd h
  rcases cyclic_crossing_pairing (P.first_mem (J 0)) (P.first_mem (J 2))
    (P.first_mem (J 1)) (P.first_mem (J 3))
    (hn.ne (by decide)) (hn.ne (by decide)) (hn.ne (by decide))
    (hn.ne (by decide)) (hn.ne (by decide)) (hn.ne (by decide)) with h' | h' | h'
  · exact hOuter h'
  · exact hNo.1 (hForward (Equiv.swap 1 2) h')
  · exact hNo.2 (hForward (Equiv.swap 2 3) h')

end Paper2.ExtTW2022
