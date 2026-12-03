module

public import Paper2.HighTangle.ReceiverShellPlacement
public import Paper2.HighTangle.ReceiverPlanting
import Paper2.HighTangle.PlaneSphereDrawing

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.HP25 GraphMinor.Surface

variable {n q : ℕ}

/-- Every shell vertex keeps a horizontal neighbour by taking a step
away from the hole when necessary. -/
theorem WallRectangle.receiverShell_no_isolated (R : WallRectangle n) (v : ↥R.interiorᶜ) :
    ∃ w, R.receiverShell.Adj v w := by
  let x := v.val.1.val
  let y := v.val.2
  have hx : x < 2 * n + 1 := v.val.1.isLt
  have hn : 0 < n := Fin.pos y
  have hright := R.right_bound
  have hKeep (w : WallVertex n) (hR : w.2 = y)
      (hx : w.1.val ≤ R.left + 1 ∨ R.right ≤ w.1.val ∨
        (R.left + 1 < x ∧ x < R.right)) : w ∈ R.interiorᶜ := by
    intro h
    rcases hx with hl | hr | hc
    · exact h.1.not_ge hl
    · exact h.2.1.not_ge hr
    · have hv : R.bottom < y ∧ y < R.top := by
        simpa only [hR] using (show R.bottom < w.2 ∧ w.2 < R.top from h.2.2)
      exact v.2 ⟨hc.1, hc.2, hv.1, hv.2⟩
  have previous (h : 0 < x)
      (hstay : x - 1 ≤ R.left + 1 ∨ R.right ≤ x - 1 ∨ (R.left + 1 < x ∧ x < R.right)) :
      ∃ w, R.receiverShell.Adj v w := by
    let w : WallVertex n := (⟨x - 1, by omega⟩, y)
    refine ⟨⟨w, hKeep w rfl hstay⟩, Or.inl ⟨rfl, Or.inr ?_⟩⟩
    change x - 1 + 1 = x
    omega
  have following (h : x + 1 < 2 * n + 1)
      (hstay : x + 1 ≤ R.left + 1 ∨ R.right ≤ x + 1 ∨ (R.left + 1 < x ∧ x < R.right)) :
      ∃ w, R.receiverShell.Adj v w := by
    let w : WallVertex n := (⟨x + 1, h⟩, y)
    exact ⟨⟨w, hKeep w rfl hstay⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  by_cases h0 : x = 0
  · exact following (by omega) (Or.inl (by omega))
  by_cases hl : x ≤ R.left + 1
  · exact previous (by omega) (Or.inl (by omega))
  by_cases hr : R.right ≤ x
  · by_cases ht : x + 1 < 2 * n + 1
    · exact following ht (Or.inr (Or.inl (by omega)))
    · exact previous (by omega) (Or.inr (Or.inl (by omega)))
  · by_cases ht : x + 1 < 2 * n + 1
    · exact following ht (Or.inr (Or.inr ⟨by omega, by omega⟩))
    · exact previous (by omega) (Or.inr (Or.inr ⟨by omega, by omega⟩))

theorem WallRectangle.receiverShell_degree (R : WallRectangle n) (u : ↥R.interiorᶜ) :
    Paper2.degree R.receiverShell u ≤ 3 := by
  change (R.receiverShell.neighborSet u).ncard ≤ 3
  rw [← ncard_image_of_injective _ Subtype.val_injective]
  exact (ncard_le_ncard (show Subtype.val '' R.receiverShell.neighborSet u ⊆
    (sphereWallSimpleGraph n).neighborSet u.val from fun _ ⟨_, h, he⟩ => he ▸ h)).trans
      (sphereWall_neighborSet_ncard_le_three n _)

/-- A finite collar consisting of the shell and the added inward leaves. -/
def WallRectangle.receiverCollar (R : WallRectangle n) (a : Fin q ↪ ℕ)
    (right : ∀ i, a i < R.right) : SimpleGraph (↥R.interiorᶜ ⊕ Fin q) :=
  receiverMatchedSum R.receiverShell ⊥ (R.receiverGatewayEmbedding a right) (Equiv.refl _).toEmbedding

def receiverCollarLeaf (R : WallRectangle n) (q : ℕ) : Fin q ↪ (↥R.interiorᶜ ⊕ Fin q) :=
  ⟨Sum.inr, Sum.inr_injective⟩

/-- The added leaf raises the degree at its assigned gateway by one. Every
other shell vertex retains its original degree. -/
theorem WallRectangle.receiverCollar_degrees (R : WallRectangle n) (a : Fin q ↪ ℕ)
    (left : ∀ i, R.left + 1 < a i) (right : ∀ i, a i < R.right)
    (parity : ∀ i, ¬ Even (a i + R.top.val)) :
    (∀ u, Paper2.degree (R.receiverCollar a right) u ≤ 3) ∧
    (∀ u, ∃ w, (R.receiverCollar a right).Adj u w) ∧
    ∀ i, Paper2.degree (R.receiverCollar a right) (receiverCollarLeaf R q i) ≤ 1 := by
  let g := R.receiverGatewayEmbedding a right
  let C := R.receiverCollar a right
  have leafNeighbor (i : Fin q) : C.neighborSet (Sum.inr i) = {Sum.inl (g i)} := by
    ext v
    rcases v with u | j
    · constructor
      · rintro ⟨j, hj, hi⟩
        have e : j = i := hi
        exact congrArg Sum.inl (e ▸ hj).symm
      · intro h
        have he := Sum.inl.inj (mem_singleton_iff.1 h)
        exact ⟨i, he.symm, rfl⟩
    · constructor
      · exact False.elim
      · intro h
        exact (Sum.inr_ne_inl (mem_singleton_iff.1 h)).elim
  have leafDegree (i : Fin q) : Paper2.degree C (Sum.inr i) ≤ 1 := by
    change (C.neighborSet (Sum.inr i)).ncard ≤ 1
    rw [leafNeighbor, ncard_singleton]
  have graphDegree (u : ↥R.interiorᶜ) : Paper2.degree C (Sum.inl u) ≤ 3 := by
    change (C.neighborSet (Sum.inl u)).ncard ≤ 3
    by_cases h : u ∈ range g
    · obtain ⟨i, rfl⟩ := h
      have inc : C.neighborSet (Sum.inl (g i)) ⊆
          insert (Sum.inr i) (Sum.inl '' R.receiverShell.neighborSet (g i)) := by
        rintro (u | j) h
        · exact Or.inr ⟨u, h, rfl⟩
        · obtain ⟨k, hk, hj⟩ : ∃ k, g k = g i ∧ k = j := h
          exact Or.inl (congrArg Sum.inr (hj.symm.trans (g.injective hk)))
      calc
        _ ≤ (insert (Sum.inr i) (Sum.inl '' R.receiverShell.neighborSet (g i))).ncard := ncard_le_ncard inc
        _ ≤ (Sum.inl '' R.receiverShell.neighborSet (g i)).ncard + 1 := ncard_insert_le _ _
        _ ≤ 3 := by
          rw [ncard_image_of_injective _ Sum.inl_injective]
          exact Nat.add_le_add_right (R.receiverGateway_degree (left i) (right i) (parity i)) 1
    · have inc : C.neighborSet (Sum.inl u) ⊆ Sum.inl '' R.receiverShell.neighborSet u := by
        rintro (v | j) hv
        · exact ⟨v, hv, rfl⟩
        · obtain ⟨i, hi, _⟩ : ∃ i, g i = u ∧ i = j := hv
          exact (h ⟨i, hi⟩).elim
      calc
        _ ≤ (Sum.inl '' R.receiverShell.neighborSet u).ncard := ncard_le_ncard inc
        _ ≤ 3 := by
          rw [ncard_image_of_injective _ Sum.inl_injective]
          exact R.receiverShell_degree u
  refine ⟨Sum.rec graphDegree (fun i => (leafDegree i).trans (by decide)), ?_, leafDegree⟩
  rintro (u | i)
  · obtain ⟨v, hv⟩ := R.receiverShell_no_isolated u
    exact ⟨Sum.inl v, hv⟩
  · exact ⟨Sum.inl (g i), ⟨i, rfl, rfl⟩⟩

end Paper2.HighTangle
