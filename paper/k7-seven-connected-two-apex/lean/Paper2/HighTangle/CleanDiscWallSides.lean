module

public import Paper2.HighTangle.CleanDiscWallConnectivity
public import Paper2.HighTangle.CleanDiscEnclosures
import GraphMinor.GM11.CircuitRegions

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 Surface Set SimpleGraph

/-- All rows above a working rectangle form one connected part of the wall. -/
theorem WallRectangle.above_connected {n : ℕ} (R : WallRectangle n) :
    ((sphereWallSimpleGraph n).induce {v | R.top < v.2}).Connected := by
  have hn := R.above
  let b : Fin n := ⟨R.top.val + 1, hn⟩
  let t : Fin n := ⟨n - 1, by omega⟩
  have hEq : {v : WallVertex n | R.top < v.2} =
      {v | 0 ≤ v.1.val ∧ v.1.val ≤ 2 * n ∧ b ≤ v.2 ∧ v.2 ≤ t} := by
    ext v
    have := v.1.isLt
    have := v.2.isLt
    change R.top.val < v.2.val ↔
      0 ≤ v.1.val ∧ v.1.val ≤ 2 * n ∧ R.top.val + 1 ≤ v.2.val ∧ v.2.val ≤ n - 1
    omega
  rw [hEq]
  exact wall_box_connected (by omega) (by omega) b t (by change R.top.val + 1 ≤ n - 1; omega)

/-- A rectangle reaches the topmost wall row through its own left-hand
column pair, starting from its top side. -/
theorem WallRectangle.to_top_row {n : ℕ} (R : WallRectangle n) :
    ∃ (x y : WallVertex n) (P : (sphereWallSimpleGraph n).Walk x y),
      x.1.val = R.left + 1 ∧ x.2 = R.top ∧ y.2.val = n - 1 ∧ P.IsPath ∧
      ∀ v ∈ P.support, R.left + 1 ≤ v.1.val ∧ v.1.val ≤ R.left + 2 ∧ R.top ≤ v.2 := by
  have hn := R.above
  have hr := R.right_bound
  have hl := R.width
  let t : Fin n := ⟨n - 1, by omega⟩
  obtain ⟨P, hp, hv⟩ := wall_strip_path (n := n) (col := R.left + 1) (by omega)
    R.top t (by change R.top.val ≤ n - 1; omega) 0
  exact ⟨_, _, P, rfl, rfl, rfl, hp, fun v hvP => ⟨(hv v hvP).1, (hv v hvP).2.1, (hv v hvP).2.2.1⟩⟩

/-- If a connected set outside a disc can be joined to a circuit by a
connected set avoiding the boundary, that circuit is outside the disc. -/
theorem disjoint_from_disc_of_exterior_connection {S : Type} [TopologicalSpace S]
    {Δ A P B : Set S} (hΔ : IsClosed Δ) (hA : IsPreconnected A) (hP : IsPreconnected P)
    (hB : IsPreconnected B) (hAP : (A ∩ P).Nonempty) (hPB : (P ∩ B).Nonempty)
    (hout : Disjoint A Δ) (hPf : Disjoint P (frontier Δ)) (hBf : Disjoint B (frontier Δ)) :
    Disjoint B Δ := by
  obtain ⟨x, hxA, hxP⟩ := hAP
  obtain ⟨y, hyP, hyB⟩ := hPB
  have hAP' := IsPreconnected.union x hxA hxP hA hP
  have hconn := IsPreconnected.union y (Or.inr hyP) hyB hAP' hB
  have hdis : Disjoint ((A ∪ P) ∪ B) (frontier Δ) :=
    disjoint_union_left.2 ⟨disjoint_union_left.2 ⟨hout.mono_right hΔ.frontier_subset, hPf⟩, hBf⟩
  exact (GM11.subset_or_disjoint_of_frontier hΔ hconn hdis).elim
    (fun h => (Set.disjoint_left.1 hout hxA (h (Or.inl (Or.inl hxA)))).elim)
    (fun h => h.mono_left subset_union_right)

end Paper2.HighTangle
