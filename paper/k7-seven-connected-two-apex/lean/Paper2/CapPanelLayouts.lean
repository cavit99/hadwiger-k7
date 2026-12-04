module

public import Paper2.CapExteriorCross

/-! The endpoint order in the three cap-cross panels. -/

@[expose] public section

namespace Paper2.CapModels

open SimpleGraph Set PathRailShifts

/-- The rank of an endpoint when the boundary lists the left rails in
decreasing order and the right rails in increasing order. -/
def portalRank {l k : ℕ} (h : l + k = 4) : Fin l ⊕ Fin k → Fin 4
  | .inl i => ⟨l - 1 - i.val,by have := i.isLt; omega⟩
  | .inr i => ⟨l + i.val,by have := i.isLt; omega⟩

/-- The panel assigns each of its two ordered cross edges to the four
shifted collar arms. The panel slots are numbered from the bottom rail. -/
structure PanelLayout {r : ℕ} (T : Template r) (l k : ℕ) where
  count : l + k = 4
  left : Positions l r
  right : Positions k r
  arm : Fin 2 × Bool ↪ Fin l ⊕ Fin k
  owner : Fin 2 → Bool → Cell r
  avoidsReserve : ∀ i s, owner i s ≠ T.reserve
  target : ∀ i s, owner i s = Sum.elim (fun j => ((left j).rev,0))
    (fun j => ((right j).rev,5)) (arm (i,s))
  perm : Fin 2 ≃ Fin 2
  reverse : Fin 2 → Bool
  alternating : ∀ i s, portalRank count (arm (i,s)) =
    if s = reverse i then firstCrossEnd (perm i) else secondCrossEnd (perm i)
  edgeIndex : ∀ x y, (x,y) ∈ T.cross → ∃ i, x = owner i false ∧ y = owner i true

private def smallPositions {p r : ℕ} (h : p ≤ r) : Positions p r :=
  Fin.castLEOrderEmb h

private def fourArm (e : Fin 2 × Bool) : Fin 0 ⊕ Fin 4 :=
  .inr (if e.1 = 0 then if e.2 then 1 else 3 else if e.2 then 0 else 2)

private def threeArm (e : Fin 2 × Bool) : Fin 1 ⊕ Fin 3 :=
  if e.1 = 0 then if e.2 then .inr 1 else .inl 0 else if e.2 then .inr 0 else .inr 2

private def twoArm (e : Fin 2 × Bool) : Fin 2 ⊕ Fin 2 :=
  if e.2 then .inr e.1 else .inl e.1.rev

@[no_expose] def fourLayout : PanelLayout fourRight 0 4 where
  count := rfl
  left := smallPositions (by decide)
  right := smallPositions (by decide)
  arm := ⟨fourArm, by decide⟩
  owner i s := (if i = 0 then if s then 2 else 0 else if s then 3 else 1,5)
  avoidsReserve := by decide
  target := by decide
  perm := Equiv.swap 0 1
  reverse _ := true
  alternating := by decide
  edgeIndex := by decide

@[no_expose] def threeLayout : PanelLayout threeRight 1 3 where
  count := rfl
  left := ⟨⟨fun _ => 1, by intro i j _; exact Subsingleton.elim i j⟩,
    fun {i j} => by have h : i = j := Subsingleton.elim _ _; simp [h]⟩
  right := smallPositions (by decide)
  arm := ⟨threeArm, by decide⟩
  owner i s := if i = 0 then (1,if s then 5 else 0) else (if s then 2 else 0,5)
  avoidsReserve := by decide
  target := by decide
  perm := Equiv.refl _
  reverse i := decide (i ≠ 0)
  alternating := by decide
  edgeIndex := by decide

@[no_expose] def twoLayout : PanelLayout twoRight 2 2 where
  count := rfl
  left := smallPositions (by decide)
  right := smallPositions (by decide)
  arm := ⟨twoArm, by decide⟩
  owner i s := if s then (i.rev,5) else (i,0)
  avoidsReserve := by decide
  target := by decide
  perm := Equiv.refl _
  reverse _ := false
  alternating := by decide
  edgeIndex := by decide

theorem ordered_end_cutoff {m t : ℕ} {ends : Fin 4 → Fin m} (ordered : StrictMono ends) :
    ∃ l ≤ 4, ∀ i, (ends i).val < t ↔ i.val < l := by
  by_cases h3 : (ends 3).val < t
  · refine ⟨4,le_rfl,fun i => ⟨fun _ => i.isLt,fun _ => ?_⟩⟩
    exact Nat.lt_of_le_of_lt (ordered.monotone (Fin.le_last i)) h3
  by_cases h2 : (ends 2).val < t
  · refine ⟨3,by decide,?_⟩
    intro i
    fin_cases i <;> simp_all [Nat.lt_trans (ordered (show (0 : Fin 4) < 2 by decide)) h2,
      Nat.lt_trans (ordered (show (1 : Fin 4) < 2 by decide)) h2]
  by_cases h1 : (ends 1).val < t
  · refine ⟨2,by decide,?_⟩
    intro i
    fin_cases i <;> simp_all [Nat.lt_trans (ordered (show (0 : Fin 4) < 1 by decide)) h1]
  by_cases h0 : (ends 0).val < t
  · refine ⟨1,by decide,?_⟩
    intro i
    fin_cases i <;> simp_all
  · refine ⟨0,by decide,?_⟩
    intro i
    fin_cases i <;> simp_all

namespace RailPortalPositions

variable {m t l k : ℕ}

def left {ends : Fin 4 → Fin m} (h : l + k = 4) (ordered : StrictMono ends)
    (cutoff : ∀ i, (ends i).val < t ↔ i.val < l) : Positions l t :=
  OrderEmbedding.ofStrictMono
    (fun i => (Fin.mk (ends (portalRank h (.inl i))).val
      ((cutoff _).mpr (by have := i.isLt; change l - 1 - i.val < l; omega)) : Fin t).rev)
    (by
      intro i j hij
      change i.val < j.val at hij
      have hi := i.isLt
      have hj := j.isLt
      have rank : portalRank h (.inl j) < portalRank h (.inl i) := by
        change l - 1 - j.val < l - 1 - i.val
        omega
      have hc := ordered rank
      simp only [Fin.lt_def,Fin.val_rev]
      have := (cutoff (portalRank h (.inl i))).mpr (show l - 1 - i.val < l by omega)
      change (ends (portalRank h (.inl j))).val < (ends (portalRank h (.inl i))).val at hc
      omega)

def right {ends : Fin 4 → Fin m} (h : l + k = 4) (ordered : StrictMono ends)
    (cutoff : ∀ i, (ends i).val < t ↔ i.val < l) (all : ∀ i, (ends i).val < t + t) : Positions k t :=
  OrderEmbedding.ofStrictMono
    (fun i => ⟨(ends (portalRank h (.inr i))).val - t,by have := all (portalRank h (.inr i)); omega⟩)
    (by
      intro i j hij
      change i.val < j.val at hij
      have rank : portalRank h (.inr i) < portalRank h (.inr j) := by
        change l + i.val < l + j.val
        omega
      have hc := ordered rank
      have lower : t ≤ (ends (portalRank h (.inr i))).val := by
        apply Nat.le_of_not_gt
        intro hlt
        have hc' := (cutoff (portalRank h (.inr i))).mp hlt
        change l + i.val < l at hc'
        omega
      change (ends (portalRank h (.inr i))).val - t < (ends (portalRank h (.inr j))).val - t
      change (ends (portalRank h (.inr i))).val < (ends (portalRank h (.inr j))).val at hc
      omega)

end RailPortalPositions

end Paper2.CapModels
