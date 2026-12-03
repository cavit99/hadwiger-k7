module

public import Paper2.HighTangle.RetainedWallNesting
public import Paper2.HighTangle.WheelDiscChart

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.Surface

variable {n : ℕ} {V : Type} {G : SimpleGraph V} {keep : Set (WallVertex n)} [LinearOrder ↥keep]
variable {R : WallRectangle n} {low : Fin n}
variable {S : TemplateSubdivision ((sphereWallSimpleGraph n).induce keep) G}
variable {D : SurfaceGraphDrawing SphereSpace G}

/-- The reserved row of a retained wall supplies a literal path of the
required order in the chosen receiver disc, including its edge traces. -/
theorem RetainedWallEnclosure.lift_protected_row [Finite V] (A : RetainedWallEnclosure R low S D)
    (upper : {v : WallVertex n | low ≤ v.2} ⊆ keep)
    {p l : ℕ} (hp : 0 < p) (left : R.left + 1 < l) (right : l + p - 1 < R.right)
    (row : Fin n) (hlo : low ≤ row) (hhi : row < R.top) :
    ∃ (x y : V) (P : G.Walk x y),
      P.IsPath ∧ p ≤ (walkVertices P).ncard ∧ D.walkTrace P ⊆ interior A.disc := by
  classical
  have rb := R.right_bound
  obtain ⟨Q, simple, positions, len, _⟩ := wall_row_path_ordered
    (show l ≤ l + p - 1 by omega) (show l + p - 1 < 2 * n + 1 by omega) row
  have locate (v : WallVertex n) (hv : v ∈ Q.support) :
      v.2 = row ∧ l ≤ v.1.val ∧ v.1.val ≤ l + p - 1 :=
    (show v ∈ {w | w.2 = row ∧ l ≤ w.1.val ∧ w.1.val ≤ l + p - 1}
      from positions ▸ (show v ∈ walkVertices Q from hv))
  have keepQ (v : WallVertex n) (hv : v ∈ Q.support) : v ∈ keep := by
    apply upper
    change low ≤ v.2
    rw [(locate v hv).1]
    exact hlo
  let Q' := Q.induce keep keepQ
  let into := (Embedding.induce (G := sphereWallSimpleGraph n) keep).toHom
  have mapped : Q'.map into = Q := Walk.map_induce ..
  have supports : Q'.support.map into = Q.support := by
    rw [← Walk.support_map, mapped]
    rfl
  have hQ' : Q'.IsPath :=
    (Walk.isPath_map_iff_of_injective (Embedding.induce (G := sphereWallSimpleGraph n) keep).injective).1
      (mapped.symm ▸ simple)
  have place (v : keep) (hv : v ∈ walkVertices Q') : v ∈ R.retainedUpperBox keep low := by
    obtain ⟨r, hleft, hright⟩ := locate v.val (supports ▸ List.mem_map.2 ⟨v, hv, rfl⟩)
    exact ⟨left.trans_le hleft, hright.trans_lt right, r.symm ▸ hlo, r.symm ▸ hhi⟩
  have supported : p ≤ (walkVertices Q').ncard := by
    have len' : Q'.length = l + p - 1 - l := by
      exact (Walk.length_map into Q').symm.trans ((congrArg Walk.length mapped).trans len)
    change p ≤ {v | v ∈ Q'.support}.ncard
    rw [← show (Q'.support.toFinset : Set keep) = {v | v ∈ Q'.support} by ext; simp,
      ncard_coe_finset, List.toFinset_card_of_nodup hQ'.support_nodup, Walk.length_support, len']
    omega
  let P := S.liftWalk Q'
  have z : (walkVertices Q').ncard ≤ (walkVertices P).ncard :=
    ncard_le_ncard_of_injOn S.vertex (fun v hv => (S.branch_mem_liftWalk Q').2 hv) S.vertex.injective.injOn
  exact ⟨_, _, P, S.liftWalk_isPath hQ', supported.trans z, A.inside Q' place⟩

end Paper2.HighTangle
