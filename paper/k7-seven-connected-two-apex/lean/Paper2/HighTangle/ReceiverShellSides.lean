module

public import Paper2.HighTangle.ReceiverShellRails
public import Paper2.HighTangle.CleanDiscWallPlanting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.Surface

variable {n : ℕ}

/-- The upper part of an outer rectangle's strict interior remains a
whole wall rectangle after the smaller hole is deleted. -/
def WallRectangle.receiverUpperBox (R H : WallRectangle n) : Set ↥H.interiorᶜ :=
  {v | R.left + 1 < v.val.1.val ∧ v.val.1.val < R.right ∧ H.top ≤ v.val.2 ∧ v.val.2 < R.top}

theorem WallRectangle.receiverUpperBox_connected (R H : WallRectangle n) (ht : H.top < R.top) :
    (H.receiverShell.induce (R.receiverUpperBox H)).Connected := by
  let B : Set (WallVertex n) :=
    {v | R.left + 1 < v.1.val ∧ v.1.val < R.right ∧ H.top ≤ v.2 ∧ v.2 < R.top}
  have remain (v : B) : v.val ∈ H.interiorᶜ :=
    fun hi => hi.2.2.2.not_ge v.property.2.2.1
  let f : B ≃ ↥(R.receiverUpperBox H) :=
    { toFun := fun v => ⟨⟨v.val, remain v⟩, v.property⟩
      invFun := fun v => ⟨v.val.val, v.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let e : (sphereWallSimpleGraph n).induce B ≃g H.receiverShell.induce (R.receiverUpperBox H) :=
    { toEquiv := f
      map_rel_iff' := Iff.rfl }
  have hwidth := R.width
  have hright := R.right_bound
  have htop := R.top.isLt
  let t : Fin n := ⟨R.top.val - 1, by omega⟩
  have hEq : B = {v | R.left + 2 ≤ v.1.val ∧ v.1.val ≤ R.right - 1 ∧ H.top ≤ v.2 ∧ v.2 ≤ t} := by
    ext v
    change (R.left + 1 < v.1.val ∧ v.1.val < R.right ∧ H.top.val ≤ v.2.val ∧ v.2.val < R.top.val) ↔
      R.left + 2 ≤ v.1.val ∧ v.1.val ≤ R.right - 1 ∧ H.top.val ≤ v.2.val ∧ v.2.val ≤ R.top.val - 1
    change H.top.val < R.top.val at ht
    omega
  apply e.connected_iff.1
  rw [hEq]
  exact wall_box_connected (by omega) (by omega) H.top t (by change H.top.val ≤ R.top.val - 1; omega)

theorem WallRectangle.receiverUpperBox_avoids_ring (R H : WallRectangle n)
    (h : R.contains H) {u : ↥H.interiorᶜ} {C : H.receiverShell.Walk u u}
    (band : ∀ v ∈ walkVertices C,
      R.left ≤ v.val.1.val ∧ v.val.1.val ≤ R.right + 1 ∧ R.bottom ≤ v.val.2 ∧ v.val.2 ≤ R.top ∧
      (v.val.2 = R.bottom ∨ v.val.2 = R.top ∨ v.val.1.val ≤ R.left + 1 ∨ R.right ≤ v.val.1.val)) :
    Disjoint (R.receiverUpperBox H) (walkVertices C) := by
  refine disjoint_left.2 ?_
  intro v hv hC
  rcases (band v hC).2.2.2.2 with hb | ht | hl | hr
  · have hBt : H.bottom < H.top := by
      change H.bottom.val < H.top.val
      have := H.inside_height
      omega
    exact ((h.2.2.1.trans hBt).trans_le hv.2.2.1).ne' hb
  · exact hv.2.2.2.ne ht
  · exact hv.1.not_ge hl
  · exact hv.2.1.not_ge hr

theorem WallRectangle.receiverGateway_mem_upperBox (R H : WallRectangle n) (h : R.contains H)
    {q : ℕ} (a : Fin q ↪ ℕ) (left : ∀ i, H.left + 1 < a i) (right : ∀ i, a i < H.right) (i : Fin q) :
    H.receiverGatewayEmbedding a right i ∈ R.receiverUpperBox H := by
  change R.left + 1 < a i ∧ a i < R.right ∧ H.top ≤ H.top ∧ H.top < R.top
  have hl := h.1
  have hr := h.2.1
  have hai := left i
  have hbi := right i
  exact ⟨by omega, by omega, le_rfl, h.2.2.2⟩

end Paper2.HighTangle
