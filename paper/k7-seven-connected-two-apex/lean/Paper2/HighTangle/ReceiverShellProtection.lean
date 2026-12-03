module

public import Paper2.HighTangle.ReceiverShellEnclosure

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM16

variable {n : ℕ}

/-- Retain a designated long row in the connected upper box, with a
separate column interval from every rail to the receiver slots. -/
theorem WallRectangle.receiverShell_protected_path (R H : WallRectangle n) {p l : ℕ}
    (hp : 0 < p) (left : R.left + 1 < l) (right : l + p - 1 < R.right)
    (row : Fin n) (below : H.top ≤ row) (above : row < R.top) :
    ∃ (x y : ↥H.interiorᶜ) (P : H.receiverShell.Walk x y),
      P.IsPath ∧ P.length + 1 = p ∧ walkVertices P ⊆ R.receiverUpperBox H ∧
      ∀ v ∈ walkVertices P, v.val.2 = row ∧ l ≤ v.val.1.val ∧ v.val.1.val ≤ l + p - 1 := by
  have hright := R.right_bound
  obtain ⟨Q, hQ, vertices, len, _⟩ :=
    wall_row_path_ordered (show l ≤ l + p - 1 by omega)
      (show l + p - 1 < 2 * n + 1 by omega) row
  have bound (v : WallVertex n) (h : v ∈ Q.support) :
      v.2 = row ∧ l ≤ v.1.val ∧ v.1.val ≤ l + p - 1 :=
    (show v ∈ {v | v.2 = row ∧ l ≤ v.1.val ∧ v.1.val ≤ l + p - 1} from
      vertices ▸ (show v ∈ walkVertices Q from h))
  have stay (v : WallVertex n) (h : v ∈ Q.support) : v ∈ H.interiorᶜ := by
    intro hv
    exact hv.2.2.2.not_ge ((bound v h).1.symm ▸ below)
  let P := Q.induce H.interiorᶜ stay
  let f := (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) H.interiorᶜ).toHom
  have lift : P.map f = Q := Walk.map_induce ..
  have lEq : P.length = Q.length := by
    rw [← Walk.length_map f P, lift]
    rfl
  have support : P.support.map f = Q.support := by
    rw [← Walk.support_map, lift]
    rfl
  have hP : P.IsPath := (Walk.isPath_map_iff_of_injective
    (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) H.interiorᶜ).injective).1
    (lift.symm ▸ hQ)
  have allBound (v : ↥H.interiorᶜ) (h : v ∈ walkVertices P) :
      v.val.2 = row ∧ l ≤ v.val.1.val ∧ v.val.1.val ≤ l + p - 1 :=
    bound v.val (support ▸ List.mem_map.2 ⟨v, h, rfl⟩)
  have markedLength : P.length + 1 = p := by rw [lEq, len]; omega
  refine ⟨_, _, P, hP, markedLength, ?_, allBound⟩
  intro v hv
  obtain ⟨hrow, hlo, hup⟩ := allBound v hv
  exact ⟨left.trans_le hlo, hup.trans_lt right, hrow.symm ▸ below, hrow.symm ▸ above⟩

end Paper2.HighTangle
