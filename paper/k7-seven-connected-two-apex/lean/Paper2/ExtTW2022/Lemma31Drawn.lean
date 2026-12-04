module

public import Paper2.ExtTW2022.CrossReturns
public import Paper2.ExtTW2022.CrossPackingOrder
public import Paper2.ExtTW2022.Lemma31Reduction

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.Surface Paper2.Surfaces Set SimpleGraph

/-- The drawn form of Lemma 31 at a fixed order. The nest depth is uniform
over all clean renditions and depth bounds at this order. -/
theorem twLemma31_drawn_at_fixed_order (t : ℕ) (ht : 0 < t) :
    ∃ c : ℕ, 0 < c ∧ ∀ {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
      {G : SimpleGraph V} {Ω : CyclicPerm V} (_ : IsClosedSurface S)
      (R : TWCylindricalRendition (S := S) G Ω) (_ : HasCleanCells R)
      {n θ : ℕ} (N : R.Nest n) (_ : N.IsRendition) (_ : t ≤ θ)
      (_ : 12 * t ^ 2 + c ≤ n) (_ : R.IsTightDrawn θ),
      TWVortexFreeSide S G Ω (12 * θ * (t - 1)) ∨ IsMinor (shallowVortexGrid t) G := by
  obtain ⟨d, hReturns⟩ := exists_cross_linkage_with_middle_sections_clear_of_rings t
  refine ⟨2 * (d + t + 1) + 2, by omega, ?_⟩
  intro S V _ _ _ G Ω hS R hClean n θ N hN htθ hn hTight
  rcases twLemma31_drawn_reduction hS R hClean N hN ht htθ hTight with h | h | h
  · exact Or.inl h
  · exact Or.inr h
  obtain ⟨_, _, _, _, _, _, _, _, K, O, C, hCross, _, _, hRank, hPattern⟩ := h
  right
  have hTwo : 2 ≤ n := by omega
  let pick (j : Fin (d + (t + 1))) : Fin n := ⟨2 * j.val + 1, by have := j.isLt; omega⟩
  have hFirst (j : Fin (d + (t + 1))) : 0 < (pick j).val := by dsimp [pick]; omega
  have hLast (j : Fin (d + (t + 1))) : (pick j).val + 1 < n := by
    dsimp [pick]
    have := j.isLt
    omega
  have hGap ⦃i j : Fin (d + (t + 1))⦄ (h : i < j) : (pick i).val + 2 ≤ (pick j).val := by
    dsimp [pick]
    omega
  obtain ⟨F, hF, P, hPStart, hP, _, M, hMEnd, hMP, hMOff⟩ :=
    hReturns hS R hClean N hTwo pick hFirst hLast hGap K hCross
  let lastPick (j : Fin (t + 1)) : Fin n := pick (Fin.natAdd d j)
  let arm := crossPackingArmIndex t
  let Q : TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex) (4 * t) :=
    { first := P.first ∘ arm
      last := P.last ∘ arm
      path := fun i => P.path (arm i)
      isPath := fun i => P.isPath (arm i)
      first_mem := fun i => P.first_mem (arm i)
      last_mem := fun i => P.last_mem (arm i)
      disjoint := fun _ _ h => P.disjoint (arm.injective.ne h) }
  have hQ (i : Fin (4 * t)) : Q.first i = linkageTerminal K (finSumFinEquiv.symm (arm i)) := by
    change P.first (arm i) = _
    obtain ⟨z, hz⟩ := finSumFinEquiv.surjective (arm i)
    rw [← hz, Equiv.symm_apply_apply]
    rcases z with j | j
    · rw [finSumFinEquiv_apply_left, (hPStart j).1, hF.1]
      rfl
    · rw [finSumFinEquiv_apply_right, (hPStart j).2, hF.2]
      rfl
  obtain ⟨A⟩ := exists_presented_cylindrical_exterior hS R hClean
    (vortex_strictly_inside_of_two_cycles hS N hTwo)
  have hOrder (i j k l : Fin (4 * t)) (hSucc : (i.val + 1) % (4 * t) = j.val) :
      ¬ PairsCrossOn (discBd A.presentation.Δ₀)
        (A.coordinates (R.point (Q.last i))) (A.coordinates (R.point (Q.last j)))
        (A.coordinates (R.point (Q.last k))) (A.coordinates (R.point (Q.last l))) := by
    intro hCrossing
    have h := hCrossing
    obtain ⟨_, _, _, _, hij, hkl, hik, hil, hjk, hjl, _⟩ := hCrossing
    let x : Fin 4 → Fin (4 * t) := ![i, k, j, l]
    let φ (v : Fin (4 * t)) := A.coordinates (R.point (Q.last v))
    have hx : Function.Injective x := by
      have h₀ : i ≠ j := fun e => hij (congrArg φ e)
      have h₁ : k ≠ l := fun e => hkl (congrArg φ e)
      have h₂ : i ≠ k := fun e => hik (congrArg φ e)
      have h₃ : i ≠ l := fun e => hil (congrArg φ e)
      have h₄ : j ≠ k := fun e => hjk (congrArg φ e)
      have h₅ : j ≠ l := fun e => hjl (congrArg φ e)
      intro a b e
      fin_cases a <;> fin_cases b <;> simp [x] at e ⊢
      all_goals
        first
        | contradiction
        | exact h₀ e.symm
        | exact h₁ e.symm
        | exact h₂ e.symm
        | exact h₃ e.symm
        | exact h₄ e.symm
        | exact h₅ e.symm
    have ho := A.not_pairsCrossOn_of_exterior_arms hS hClean Q (fun i => hP (arm i))
      ⟨x, hx⟩ (by
        change ¬ Ω.Crosses (Q.first i) (Q.first j) (Q.first k) (Q.first l)
        rw [hQ, hQ, hQ, hQ]
        exact hPattern.not_crosses_successive O hRank hSucc (fun _ _ he => hx.ne he))
    exact ho h
  obtain ⟨B, hRoot, hBag⟩ := A.exists_rooted_shallowVortexCylinder_on_arms_and_rings
    hS hClean N hTwo ht lastPick (fun j => hFirst (Fin.natAdd d j))
    (fun j => hLast (Fin.natAdd d j))
    (fun {i j} h => hGap (show Fin.natAdd d i < Fin.natAdd d j by simpa using h))
    Q (fun i => hP (arm i)) hOrder
  let e (i : Fin t × Fin 2) : Fin (t + t) :=
    finSumFinEquiv (if i.2.val = 0 then Sum.inl i.1 else Sum.inr i.1)
  have he : Function.Injective e := by
    intro ⟨a,b⟩ ⟨c,f⟩ h
    have he := finSumFinEquiv.injective h
    fin_cases b <;> fin_cases f <;> simp at he ⊢ <;> assumption
  have hs (i : Fin t × Fin 2) : M.first (e i) = Q.last (shallowVortexDiagonalColumn i false) := by
    change M.first (e i) = P.last (crossPackingArmIndex t (shallowVortexDiagonalColumn i false))
    rw [crossPackingArmIndex_diagonal_start]
    exact (hMEnd (e i)).1
  have hl (i : Fin t × Fin 2) : M.last (e i) = Q.last (shallowVortexDiagonalColumn i true) := by
    change M.last (e i) = P.last (crossPackingArmIndex t (shallowVortexDiagonalColumn i true))
    rw [crossPackingArmIndex_diagonal_end]
    exact (hMEnd (e i)).2
  let D (i : Fin t × Fin 2) := (M.path (e i)).copy (hs i) (hl i)
  have hV (i : Fin t × Fin 2) : twWalkVertices (D i) = twWalkVertices (M.path (e i)) := by
    ext x
    change x ∈ (D i).support ↔ x ∈ (M.path (e i)).support
    simp only [D, Walk.support_copy]
  refine isMinor_shallowVortexGrid_of_rooted_cylinder ht B hRoot D
    (fun i => (Walk.isPath_copy _ _ _).mpr (M.isPath (e i)))
    (fun i j h => by
      change Disjoint (twWalkVertices (D i)) (twWalkVertices (D j))
      rw [hV, hV]
      exact M.disjoint (he.ne h)) ?_
  intro i u z hz
  have hzM : z ∈ twWalkVertices (M.path (e i)) := hV i ▸ hz.1
  rcases hBag u hz.2 with hA | hR
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hA
    have hzE := hMP (e i) (arm j) ⟨hzM, hj⟩
    simpa only [hs i, hl i] using hzE
  · obtain ⟨j, hj⟩ := mem_iUnion.mp hR
    exact (Set.disjoint_left.mp (hMOff (e i) (Fin.natAdd d j) (by simp)) hzM hj).elim

/-- In particular, order 18 admits a single absolute depth constant. -/
theorem twLemma31_drawn_order_eighteen :
    ∃ c : ℕ, 0 < c ∧ ∀ {S V : Type} [TopologicalSpace S] [T2Space S] [Finite V]
      {G : SimpleGraph V} {Ω : CyclicPerm V} (_ : IsClosedSurface S)
      (R : TWCylindricalRendition (S := S) G Ω) (_ : HasCleanCells R)
      {n θ : ℕ} (N : R.Nest n) (_ : N.IsRendition) (_ : 18 ≤ θ)
      (_ : 12 * 18 ^ 2 + c ≤ n) (_ : R.IsTightDrawn θ),
      TWVortexFreeSide S G Ω (12 * θ * 17) ∨ IsMinor (shallowVortexGrid 18) G :=
  twLemma31_drawn_at_fixed_order 18 (by decide)

end Paper2.ExtTW2022
