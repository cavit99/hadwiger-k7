module

public import Paper2.ExtTW2022.RimCross
public import Paper2.ExtTW2022.RoutedMinor
import Mathlib.Order.Prod.Lex.Basic

public section

namespace Paper2.ExtTW2022

open Paper2.Surfaces Set SimpleGraph

/-- The cylindrical grid underlying the shallow vortex grid. -/
@[expose] def shallowVortexCylinder (t : ℕ) : SimpleGraph (Fin t × Fin (4 * t)) :=
  fromRel fun u v => (u.2 = v.2 ∧ u.1.val + 1 = v.1.val) ∨
    (u.1 = v.1 ∧ (u.2.val + 1) % (4 * t) = v.2.val)

/-- The column of one of the two diagonals in a block of four columns. -/
@[expose] def shallowVortexDiagonalColumn {t : ℕ} (i : Fin t × Fin 2) (e : Bool) : Fin (4 * t) :=
  ⟨4 * i.1.val + i.2.val + if e then 2 else 0, by
    have hi := i.1.isLt
    have hj := i.2.isLt
    cases e <;> simp <;> omega⟩

/-- Add the two diagonals in each block of four to a rooted minor model
of the cylindrical grid. The added paths are disjoint and may meet the
model at their assigned roots on the inner ring. -/
theorem isMinor_shallowVortexGrid_of_rooted_cylinder {V : Type} {G : SimpleGraph V}
    {t : ℕ} (ht : 0 < t) (B : MinorModel (shallowVortexCylinder t) G)
    {root : Fin (4 * t) → V} (hRoot : ∀ j, root j ∈ B.bag (⟨0, ht⟩, j))
    (Q : ∀ i : Fin t × Fin 2, G.Walk (root (shallowVortexDiagonalColumn i false))
      (root (shallowVortexDiagonalColumn i true)))
    (hQ : ∀ i, (Q i).IsPath)
    (hDis : Pairwise fun i j => Disjoint (twWalkVertices (Q i)) (twWalkVertices (Q j)))
    (hTouch : ∀ i u, twWalkVertices (Q i) ∩ B.bag u ⊆
      {root (shallowVortexDiagonalColumn i false), root (shallowVortexDiagonalColumn i true)}) :
    IsMinor (shallowVortexGrid t) G := by
  let a (i : Fin t × Fin 2) : Fin t × Fin (4 * t) := (⟨0, ht⟩, shallowVortexDiagonalColumn i false)
  let b (i : Fin t × Fin 2) : Fin t × Fin (4 * t) := (⟨0, ht⟩, shallowVortexDiagonalColumn i true)
  refine isMinor_of_model_and_disjoint_added_paths B (a := a) (b := b) Q hQ
    (fun i => ⟨hRoot _, hRoot _⟩) (fun i h => ?_) hDis hTouch ?_
  · have he := congrArg (fun z : Fin t × Fin (4 * t) => z.2.val) h
    simp [a, b, shallowVortexDiagonalColumn] at he
  have hForward {u v : Fin t × Fin (4 * t)} (h : u.1.val = 0 ∧ v.1.val = 0 ∧
      u.2.val % 4 < 2 ∧ u.2.val + 2 = v.2.val) : ∃ i, s(u, v) = s(a i, b i) := by
    have hu := u.2.isLt
    let i : Fin t × Fin 2 := (⟨u.2.val / 4, by omega⟩, ⟨u.2.val % 4, h.2.2.1⟩)
    have hA : u = a i := Prod.ext (Fin.ext h.1) (Fin.ext (by simp [a, shallowVortexDiagonalColumn, i]; omega))
    have hB : v = b i := Prod.ext (Fin.ext h.2.1) (Fin.ext (by simp [b, shallowVortexDiagonalColumn, i]; omega))
    exact ⟨i, by rw [hA, hB]⟩
  intro u v e
  rcases e with ⟨hNe, h | h⟩
  · rcases h with h | h | h
    · exact Or.inl ⟨hNe, Or.inl (Or.inl h)⟩
    · exact Or.inl ⟨hNe, Or.inl (Or.inr h)⟩
    · exact Or.inr (hForward h)
  · rcases h with h | h | h
    · exact Or.inl ⟨hNe, Or.inr (Or.inl h)⟩
    · exact Or.inl ⟨hNe, Or.inr (Or.inr h)⟩
    · obtain ⟨i, hi⟩ := hForward h
      exact Or.inr ⟨i, (Sym2.eq_swap).trans hi⟩

/-- Assemble a subgraph of the shallow vortex grid from ordered contacts along disjoint columns.
The row and diagonal routes may attach at different vertices of the same contact
interval. Their interiors avoid all the columns and all other route interiors. -/
theorem exists_shallow_grid_model_of_column_intervals {V : Type} {G : SimpleGraph V}
    {t : ℕ} {H : SimpleGraph (Fin t × Fin (4 * t))} (hH : H ≤ shallowVortexGrid t)
    {a b : Fin (4 * t) → V} (P : ∀ j, G.Walk (a j) (b j))
    (hPath : ∀ j, (P j).IsPath)
    (hDis : Pairwise fun j k => Disjoint (twWalkVertices (P j)) (twWalkVertices (P k)))
    (lo hi : Fin t × Fin (4 * t) → ℕ)
    (hInterval : ∀ u, lo u ≤ hi u ∧ hi u ≤ (P u.2).length)
    (hOrder : ∀ {i k : Fin t}, i < k → ∀ j, hi (i, j) < lo (k, j))
    (first last : (Fin t × Fin (4 * t)) → (Fin t × Fin (4 * t)) → ℕ)
    (Q : ∀ u v, u.1 = v.1 → H.Adj u v →
      G.Walk ((P u.2).getVert (first u v)) ((P v.2).getVert (last u v)))
    (hEnds : ∀ u v, u.1 = v.1 → H.Adj u v →
      first u v ∈ Icc (lo u) (hi u) ∧ last u v ∈ Icc (lo v) (hi v))
    (hAvoid : ∀ u v (huv : u.1 = v.1) (e : H.Adj u v) j,
      twWalkVertices (Q u v huv e) ∩ twWalkVertices (P j) ⊆
        {(P u.2).getVert (first u v), (P v.2).getVert (last u v)})
    (hRoutes : ∀ u v (huv : u.1 = v.1) (e : H.Adj u v)
      x y (hxy : x.1 = y.1) (f : H.Adj x y), s(u, v) ≠ s(x, y) →
      twWalkVertices (Q u v huv e) ∩ twWalkVertices (Q x y hxy f) ⊆
        {(P u.2).getVert (first u v), (P v.2).getVert (last u v)})
    (U : Set V) (hPU : ∀ j, twWalkVertices (P j) ⊆ U)
    (hQU : ∀ u v (h : u.1 = v.1) (e : H.Adj u v), twWalkVertices (Q u v h e) ⊆ U) :
    ∃ B : MinorModel H G, (∀ u k, k ∈ Icc (lo u) (hi u) → (P u.2).getVert k ∈ B.bag u) ∧
      ∀ u, B.bag u ⊆ U := by
  classical
  let W := Fin t × Fin (4 * t)
  let order : LinearOrder W := LinearOrder.lift' (toLex : W → Lex W) toLex.injective
  let endOf (u : W) := if h : u.1.val + 1 < t then lo (⟨u.1.val + 1, h⟩, u.2) - 1
    else (P u.2).length
  have hEnd (u : W) : hi u ≤ endOf u ∧ endOf u ≤ (P u.2).length := by
    dsimp only [endOf]
    split
    · next h =>
        have hh := hOrder (show u.1 < (⟨u.1.val + 1, h⟩ : Fin t) from Nat.lt_succ_self _) u.2
        have hn := hInterval (⟨u.1.val + 1, h⟩, u.2)
        change hi u < _ at hh
        change _ ≤ _ ∧ _ ≤ (P u.2).length at hn
        omega
    · exact ⟨(hInterval u).2, le_rfl⟩
  have hBelow {i k : Fin t} (h : i < k) (j : Fin (4 * t)) : endOf (i, j) < lo (k, j) := by
    have hlt : i.val + 1 < t := (Nat.succ_le_of_lt h).trans_lt k.isLt
    let l : Fin t := ⟨i.val + 1, hlt⟩
    have hPos : 0 < lo (l, j) := Nat.zero_lt_of_lt (hOrder (show i < l from Nat.lt_succ_self _) j)
    have hLe : lo (l, j) ≤ lo (k, j) := by
      rcases (show l ≤ k from Nat.succ_le_of_lt h).lt_or_eq with h' | rfl
      · exact ((hInterval (l, j)).1.trans_lt (hOrder h' j)).le
      · exact le_rfl
    have hEq : endOf (i, j) = lo (l, j) - 1 := dite_eq_left hlt
    omega
  let branch (u : W) := (P u.2).getVert '' Icc (lo u) (endOf u)
  have hCol (u : W) : branch u ⊆ twWalkVertices (P u.2) := by
    rintro _ ⟨i, _, rfl⟩
    exact (P u.2).getVert_mem_support i
  have hMember (u : W) {i : ℕ} (h : i ∈ Icc (lo u) (hi u)) : (P u.2).getVert i ∈ branch u :=
    mem_image_of_mem _ ⟨h.1, h.2.trans (hEnd u).1⟩
  have hConn (u : W) : (G.induce (branch u)).Connected := by
    obtain ⟨w, _, hw⟩ := exists_walk_section (P u.2) ((hInterval u).1.trans (hEnd u).1) (hEnd u).2
    have he : twWalkVertices w = branch u := by
      ext x
      exact (hw x).trans ⟨fun ⟨k, hl, hr, hk⟩ => ⟨k, ⟨hl, hr⟩, hk⟩,
        fun ⟨k, hk, he⟩ => ⟨k, hk.1, hk.2, he⟩⟩
    exact he ▸ w.connected_induce_support
  have hBranchDis : Pairwise fun u v : W => Disjoint (branch u) (branch v) := by
    intro u v hn
    by_cases hColEq : u.2 = v.2
    · obtain ⟨i, j⟩ := u
      obtain ⟨k, j'⟩ := v
      change j = j' at hColEq
      subst j'
      have hik : i ≠ k := fun he => hn (he ▸ rfl)
      refine Set.disjoint_left.mpr ?_
      rintro x ⟨l, hl, rfl⟩ ⟨r, hr, he⟩
      have hl' : l ≤ (P j).length := hl.2.trans (hEnd (i, j)).2
      have hr' : r ≤ (P j).length := hr.2.trans (hEnd (k, j)).2
      have he' := (hPath j).getVert_injOn hr' hl' he
      rcases lt_or_gt_of_ne hik with h | h
      · exact (hBelow h j).not_ge (hr.1.trans (he'.symm ▸ hl.2))
      · exact (hBelow h j).not_ge (hl.1.trans (he' ▸ hr.2))
    · exact (hDis hColEq).mono (hCol u) (hCol v)
  have hVertical {u v : W} (e : H.Adj u v) (h : u.1 ≠ v.1) :
      ∃ x ∈ branch u, ∃ y ∈ branch v, G.Adj x y := by
    have hContact (i k : Fin t) (j : Fin (4 * t)) (h : i.val + 1 = k.val) :
        ∃ x ∈ branch (i, j), ∃ y ∈ branch (k, j), G.Adj x y := by
      have hlt : i.val + 1 < t := h ▸ k.isLt
      have hFin : (⟨i.val + 1, hlt⟩ : Fin t) = k := Fin.ext h
      have hEq : endOf (i, j) = lo (k, j) - 1 := by
        rw [show endOf (i, j) = lo (⟨i.val + 1, hlt⟩, j) - 1 from dite_eq_left hlt, hFin]
      have hLo : lo (k, j) ≤ (P j).length := (hInterval (k, j)).1.trans (hInterval (k, j)).2
      have hik : i < k := show i.val < k.val from h ▸ Nat.lt_succ_self _
      have hPos : 0 < lo (k, j) := Nat.zero_lt_of_lt (hOrder hik j)
      have hAdj := (P j).adj_getVert_succ (show endOf (i, j) < (P j).length by omega)
      rw [show endOf (i, j) + 1 = lo (k, j) by omega] at hAdj
      exact ⟨_, mem_image_of_mem _ ⟨(hInterval (i, j)).1.trans (hEnd (i, j)).1, le_rfl⟩,
        _, hMember (k, j) ⟨le_rfl, (hInterval (k, j)).1⟩, hAdj⟩
    have e' := hH e
    change _ ∧ (_ ∨ _) at e'
    rcases e'.2 with he | he
    · rcases he with ⟨hc, hs⟩ | ⟨hr, _⟩ | ⟨hu, hv, _⟩
      · obtain ⟨i, j⟩ := u
        obtain ⟨k, l⟩ := v
        change j = l at hc
        subst l
        exact hContact i k j hs
      · exact (h hr).elim
      · exact (h (Fin.ext (hu.trans hv.symm))).elim
    · rcases he with ⟨hc, hs⟩ | ⟨hr, _⟩ | ⟨hv, hu, _⟩
      · obtain ⟨i, j⟩ := u
        obtain ⟨k, l⟩ := v
        change l = j at hc
        subst l
        obtain ⟨y, hy, x, hx, hxy⟩ := hContact k i j hs
        exact ⟨x, hx, y, hy, hxy.symm⟩
      · exact (h hr.symm).elim
      · exact (h (Fin.ext (hu.trans hv.symm))).elim
  have hRoute (u v : W) (e : H.Adj u v) :
      ∃ x ∈ branch u, ∃ y ∈ branch v, ∃ w : G.Walk x y, w.IsPath ∧
        (∀ j, twWalkVertices w ∩ twWalkVertices (P j) ⊆ {x, y}) ∧
        (u.1 ≠ v.1 → twWalkVertices w ⊆ {x, y}) ∧
        ∀ h : u.1 = v.1, twWalkVertices w ⊆ twWalkVertices (Q u v h e) := by
    by_cases h : u.1 = v.1
    · obtain ⟨hx, hy⟩ := hEnds u v h e
      let w := Q u v h e
      exact ⟨_, hMember u hx, _, hMember v hy, w.bypass, w.bypass_isPath,
        fun j => (inter_subset_inter_left _ w.support_bypass_subset_support).trans (hAvoid u v h e j),
        fun hn => (hn h).elim, fun _ => w.support_bypass_subset_support⟩
    · obtain ⟨x, hx, y, hy, hxy⟩ := hVertical e h
      have hw : twWalkVertices hxy.toWalk ⊆ {x, y} := by
        intro z hz
        change z ∈ hxy.toWalk.support at hz
        simpa [Adj.toWalk] using hz
      exact ⟨x, hx, y, hy, hxy.toWalk, hxy.isPath_toWalk, fun _ => inter_subset_left.trans hw,
        fun _ => hw, fun he => (h he).elim⟩
  let x (u v : W) : V := if e : H.Adj u v then (hRoute u v e).choose
    else (P u.2).getVert (lo u)
  let y (u v : W) : V := if e : H.Adj u v then (hRoute u v e).choose_spec.2.choose
    else (P v.2).getVert (lo v)
  have hPick (u v : W) (e : H.Adj u v) :
      x u v ∈ branch u ∧ y u v ∈ branch v ∧ ∃ w : G.Walk (x u v) (y u v), w.IsPath ∧
        (∀ j, twWalkVertices w ∩ twWalkVertices (P j) ⊆ {x u v, y u v}) ∧
        (u.1 ≠ v.1 → twWalkVertices w ⊆ {x u v, y u v}) ∧
        ∀ h : u.1 = v.1, twWalkVertices w ⊆ twWalkVertices (Q u v h e) := by
    rw [show x u v = (hRoute u v e).choose from dite_eq_left e,
      show y u v = (hRoute u v e).choose_spec.2.choose from dite_eq_left e]
    exact ⟨(hRoute u v e).choose_spec.1, (hRoute u v e).choose_spec.2.choose_spec⟩
  choose w hw hOff hRad hLat using fun u v e => (hPick u v e).2.2
  have hOwn {u v : W} (e : H.Adj u v) :
      {x u v, y u v} ⊆ ⋃ u, branch u := by
    rw [pair_subset_iff]
    exact ⟨mem_iUnion.mpr ⟨u, (hPick u v e).1⟩, mem_iUnion.mpr ⟨v, (hPick u v e).2.1⟩⟩
  have hApart (u v : W) (huv : @LT.lt W order.toLT u v) (e : H.Adj u v)
      (z z' : W) (hzz' : @LT.lt W order.toLT z z') (f : H.Adj z z') (hn : (u, v) ≠ (z, z')) :
      twWalkVertices (w u v e) ∩ twWalkVertices (w z z' f) ⊆ ⋃ k, branch k := by
    by_cases h : u.1 = v.1
    · by_cases h' : z.1 = z'.1
      · have he : s(u, v) ≠ s(z, z') := by
          intro he
          rcases Sym2.eq_iff.mp he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact hn rfl
          · exact lt_asymm (show toLex u < toLex v from huv) (show toLex v < toLex u from hzz')
        intro p hp
        have hp' := hRoutes u v h e z z' h' f he ⟨hLat u v e h hp.1, hLat z z' f h' hp.2⟩
        have hs := hEnds u v h e
        rcases hp' with hp' | hp'
        · exact hOwn e (hOff u v e u.2 ⟨hp.1, hCol u (hp'.symm ▸ hMember u hs.1)⟩)
        · exact hOwn e (hOff u v e v.2 ⟨hp.1, hCol v (hp'.symm ▸ hMember v hs.2)⟩)
      · exact inter_subset_right.trans ((hRad z z' f h').trans (hOwn f))
    · exact inter_subset_left.trans ((hRad u v e h).trans (hOwn e))
  have hBranchU (u : W) : branch u ⊆ U := (hCol u).trans (hPU u.2)
  have hRouteU (u v : W) (e : H.Adj u v) : twWalkVertices (w u v e) ⊆ U := by
    by_cases h : u.1 = v.1
    · exact (hLat u v e h).trans (hQU u v h e)
    · exact (hRad u v e h).trans (pair_subset_iff.mpr
        ⟨hBranchU u (hPick u v e).1, hBranchU v (hPick u v e).2.1⟩)
  obtain ⟨B, hB, hBU⟩ := @exists_model_of_connected_sets_and_paths V W order G H
    branch hConn hBranchDis x y (fun u v _ e => w u v e)
    (fun u v _ e => hw u v e) (fun u v _ e => ⟨(hPick u v e).1, (hPick u v e).2.1⟩)
    (fun u v _ e z => (inter_subset_inter_right _ (hCol z)).trans (hOff u v e z.2))
    hApart U hBranchU (fun u v _ e => hRouteU u v e)
  exact ⟨B, fun u _ hk => hB u (hMember u hk), hBU⟩

/-- Assemble a shallow vortex grid from ordered contacts along disjoint columns. -/
theorem isMinor_shallowVortexGrid_of_column_intervals {V : Type} {G : SimpleGraph V}
    {t : ℕ} {a b : Fin (4 * t) → V} (P : ∀ j, G.Walk (a j) (b j))
    (hPath : ∀ j, (P j).IsPath)
    (hDis : Pairwise fun j k => Disjoint (twWalkVertices (P j)) (twWalkVertices (P k)))
    (lo hi : Fin t × Fin (4 * t) → ℕ)
    (hInterval : ∀ u, lo u ≤ hi u ∧ hi u ≤ (P u.2).length)
    (hOrder : ∀ {i k : Fin t}, i < k → ∀ j, hi (i, j) < lo (k, j))
    (first last : (Fin t × Fin (4 * t)) → (Fin t × Fin (4 * t)) → ℕ)
    (Q : ∀ u v, u.1 = v.1 → (shallowVortexGrid t).Adj u v →
      G.Walk ((P u.2).getVert (first u v)) ((P v.2).getVert (last u v)))
    (hEnds : ∀ u v, u.1 = v.1 → (shallowVortexGrid t).Adj u v →
      first u v ∈ Icc (lo u) (hi u) ∧ last u v ∈ Icc (lo v) (hi v))
    (hAvoid : ∀ u v (huv : u.1 = v.1) (e : (shallowVortexGrid t).Adj u v) j,
      twWalkVertices (Q u v huv e) ∩ twWalkVertices (P j) ⊆
        {(P u.2).getVert (first u v), (P v.2).getVert (last u v)})
    (hRoutes : ∀ u v (huv : u.1 = v.1) (e : (shallowVortexGrid t).Adj u v)
      x y (hxy : x.1 = y.1) (f : (shallowVortexGrid t).Adj x y), s(u, v) ≠ s(x, y) →
      twWalkVertices (Q u v huv e) ∩ twWalkVertices (Q x y hxy f) ⊆
        {(P u.2).getVert (first u v), (P v.2).getVert (last u v)}) :
    IsMinor (shallowVortexGrid t) G := by
  obtain ⟨B, _, _⟩ := exists_shallow_grid_model_of_column_intervals le_rfl P hPath hDis lo hi
    hInterval hOrder first last Q hEnds hAvoid hRoutes univ (fun _ => subset_univ _)
    (fun _ _ _ _ => subset_univ _)
  exact ⟨B⟩

end Paper2.ExtTW2022
