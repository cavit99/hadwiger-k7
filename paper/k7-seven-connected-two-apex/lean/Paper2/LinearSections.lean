module

public import Paper2.Basic

@[expose] public section

namespace Paper2

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {m : ℕ}

/-- Successive vertex separations along a chain, oriented towards the last
section. Each side includes the corresponding adhesion. -/
structure NestedVertexCuts (G : SimpleGraph V) (m : ℕ) where
  left : Fin m → Set V
  right : Fin m → Set V
  left_mono : Monotone left
  right_anti : Antitone right
  covers : ∀ i, left i ∪ right i = univ
  no_cross : ∀ i ⦃u v⦄, u ∈ left i \ right i → v ∈ right i \ left i → ¬ G.Adj u v

def NestedVertexCuts.leftAt (C : NestedVertexCuts G m) (i : Fin (m + 1)) :
    Set V :=
  if h : i.val < m then C.left ⟨i.val, h⟩ else univ

def NestedVertexCuts.rightBefore (C : NestedVertexCuts G m) (i : Fin (m + 1)) :
    Set V :=
  if h : i.val = 0 then univ else C.right ⟨i.val - 1, by omega⟩

theorem NestedVertexCuts.leftAt_mono (C : NestedVertexCuts G m) : Monotone C.leftAt := by
  intro i j hij
  change i.val ≤ j.val at hij
  by_cases hj : j.val < m
  · have hi : i.val < m := by omega
    simpa only [leftAt, hj, hi, dite_true] using
      C.left_mono (show (⟨i.val, hi⟩ : Fin m) ≤ ⟨j.val, hj⟩ from hij)
  · simp [leftAt, hj]

theorem NestedVertexCuts.rightBefore_anti (C : NestedVertexCuts G m) :
    Antitone C.rightBefore := by
  intro i j hij
  change i.val ≤ j.val at hij
  by_cases hi : i.val = 0
  · simp [rightBefore, hi]
  · have hj : j.val ≠ 0 := by omega
    simp only [rightBefore, hi, hj, dite_false]
    exact C.right_anti (Nat.sub_le_sub_right hij 1)

theorem NestedVertexCuts.leftAt_castSucc (C : NestedVertexCuts G m) (i : Fin m) :
    C.leftAt i.castSucc = C.left i := by simp [leftAt, i.isLt]

theorem NestedVertexCuts.rightBefore_succ (C : NestedVertexCuts G m) (i : Fin m) :
    C.rightBefore i.succ = C.right i := by simp [rightBefore]

noncomputable def NestedVertexCuts.firstBag (C : NestedVertexCuts G m) (v : V) :
    Fin (m + 1) := by
  classical
  exact (Finset.univ.filter (fun i => v ∈ C.leftAt i)).min'
    ⟨Fin.last m, Finset.mem_filter.2 ⟨Finset.mem_univ _, by simp [leftAt]⟩⟩

theorem NestedVertexCuts.mem_leftAt_firstBag (C : NestedVertexCuts G m) (v : V) :
    v ∈ C.leftAt (C.firstBag v) := by
  classical
  unfold firstBag
  exact (Finset.mem_filter.1
    (Finset.min'_mem (Finset.univ.filter (fun i => v ∈ C.leftAt i)) _)).2

theorem NestedVertexCuts.firstBag_le (C : NestedVertexCuts G m) {v : V}
    {i : Fin (m + 1)} (h : v ∈ C.leftAt i) : C.firstBag v ≤ i := by
  classical
  unfold firstBag
  exact Finset.min'_le (Finset.univ.filter (fun j => v ∈ C.leftAt j)) i
    (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)

theorem NestedVertexCuts.first_not_left (C : NestedVertexCuts G m)
    {v : V} (i : Fin m) (h : i.succ = C.firstBag v) : v ∉ C.left i := by
  intro hv
  have hle := C.firstBag_le ((C.leftAt_castSucc i).symm ▸ hv)
  rw [← h] at hle
  change i.val + 1 ≤ i.val at hle
  omega

def NestedVertexCuts.section (C : NestedVertexCuts G m) (i : Fin (m + 1)) : Set V :=
  C.leftAt i ∩ C.rightBefore i

theorem NestedVertexCuts.first_in_section (C : NestedVertexCuts G m) (v : V) :
    v ∈ C.section (C.firstBag v) := by
  refine ⟨C.mem_leftAt_firstBag v, ?_⟩
  generalize he : C.firstBag v = i
  cases i using Fin.cases with
  | zero => simp [rightBefore]
  | succ i =>
    rw [C.rightBefore_succ]
    have hu : v ∈ C.left i ∪ C.right i := C.covers i ▸ Set.mem_univ v
    exact hu.resolve_left (C.first_not_left i he.symm)

theorem NestedVertexCuts.edge_section (C : NestedVertexCuts G m) {u v : V}
    (huv : G.Adj u v) (ht : C.firstBag u ≤ C.firstBag v) :
    u ∈ C.section (C.firstBag v) ∧ v ∈ C.section (C.firstBag v) := by
  have hv := C.first_in_section v
  refine ⟨⟨C.leftAt_mono ht (C.mem_leftAt_firstBag u), ?_⟩, hv⟩
  revert hv
  generalize he : C.firstBag v = i
  cases i using Fin.cases with
  | zero => simp [rightBefore]
  | succ i =>
    intro hv
    rw [C.rightBefore_succ] at *
    by_contra h
    have hu : u ∈ C.left i ∪ C.right i := C.covers i ▸ Set.mem_univ u
    exact C.no_cross i ⟨hu.resolve_right h, h⟩ ⟨hv.2, C.first_not_left i he.symm⟩ huv

/-- Amalgamate along nested cuts to obtain a linear decomposition with
their exact adhesions. -/
def NestedVertexCuts.decomposition (C : NestedVertexCuts G m) : LinearDecomp G m where
  bag := C.section
  covers := Set.eq_univ_of_forall (fun v => Set.mem_iUnion.2 ⟨_, C.first_in_section v⟩)
  edge_bag := by
    intro u v e
    rcases le_total (C.firstBag u) (C.firstBag v) with h | h
    · obtain ⟨hu, hv⟩ := C.edge_section e h
      exact ⟨_, hu, hv⟩
    · obtain ⟨hv, hu⟩ := C.edge_section e.symm h
      exact ⟨_, hu, hv⟩
  interval := by
    intro i j k hij hjk v ⟨hi, hk⟩
    exact ⟨C.leftAt_mono hij hi.1, C.rightBefore_anti hjk hk.2⟩

theorem NestedVertexCuts.decomposition_portal (C : NestedVertexCuts G m) (i : Fin m) :
    C.decomposition.portal i = C.left i ∩ C.right i := by
  have hle : i.castSucc ≤ i.succ := Nat.le_succ _
  ext v
  unfold LinearDecomp.portal
  change v ∈ C.section i.castSucc ∩ C.section i.succ ↔ _
  constructor
  · intro hv
    exact ⟨C.leftAt_castSucc i ▸ hv.1.1, C.rightBefore_succ i ▸ hv.2.2⟩
  · rintro ⟨hleft, hright⟩
    have hl : v ∈ C.leftAt i.castSucc := (C.leftAt_castSucc i).symm ▸ hleft
    have hr : v ∈ C.rightBefore i.succ := (C.rightBefore_succ i).symm ▸ hright
    exact ⟨⟨hl, C.rightBefore_anti hle hr⟩, ⟨C.leftAt_mono hle hl, hr⟩⟩

end Paper2
