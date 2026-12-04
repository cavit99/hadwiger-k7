module

public import Paper2.HighTangle.CleanDiscWallPlanting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM16

variable {n : ℕ}

/-- A connected induced wall region keeps its connectivity when
viewed inside any retained wall containing it. -/
theorem retained_wall_region_connected {A W : Set (WallVertex n)} (sub : A ⊆ W)
    (connected : ((sphereWallSimpleGraph n).induce A).Connected) :
    (((sphereWallSimpleGraph n).induce W).induce (Subtype.val ⁻¹' A)).Connected := by
  let e : (sphereWallSimpleGraph n).induce A ≃g
      ((sphereWallSimpleGraph n).induce W).induce (Subtype.val ⁻¹' A) :=
    { toEquiv :=
        { toFun := fun v => ⟨⟨v.val, sub v.property⟩, v.property⟩
          invFun := fun v => ⟨v.val.val, v.property⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      map_rel_iff' := Iff.rfl }
  exact e.connected_iff.1 connected

/-- The rectangle above the holes and under the chosen working ring. -/
def WallRectangle.retainedUpperBox (R : WallRectangle n) (W : Set (WallVertex n)) (low : Fin n) :
    Set ↥W :=
  {v | R.left + 1 < v.val.1.val ∧ v.val.1.val < R.right ∧ low ≤ v.val.2 ∧ v.val.2 < R.top}

theorem WallRectangle.retainedUpperBox_connected (R : WallRectangle n) (W : Set (WallVertex n))
    (low : Fin n) (ht : low < R.top) (keepUpper : {v : WallVertex n | low ≤ v.2} ⊆ W) :
    (((sphereWallSimpleGraph n).induce W).induce (R.retainedUpperBox W low)).Connected := by
  let B : Set (WallVertex n) := {v | R.left + 1 < v.1.val ∧ v.1.val < R.right ∧ low ≤ v.2 ∧ v.2 < R.top}
  have stay : B ⊆ W := fun _ h => keepUpper h.2.2.1
  apply retained_wall_region_connected stay
  have hwidth := R.width
  have hright := R.right_bound
  have htop := R.top.isLt
  have hlt : low.val < R.top.val := ht
  let t : Fin n := ⟨R.top.val - 1, by omega⟩
  have hEq : B = {v | R.left + 2 ≤ v.1.val ∧ v.1.val ≤ R.right - 1 ∧ low ≤ v.2 ∧ v.2 ≤ t} := by
    ext v
    change (R.left + 1 < v.1.val ∧ v.1.val < R.right ∧ low.val ≤ v.2.val ∧ v.2.val < R.top.val) ↔
      R.left + 2 ≤ v.1.val ∧ v.1.val ≤ R.right - 1 ∧ low.val ≤ v.2.val ∧ v.2.val ≤ R.top.val - 1
    omega
  rw [hEq]
  exact wall_box_connected (by omega) (by omega) low t (by change low.val ≤ R.top.val - 1; omega)

/-- The two alternating detours of a working ring remain available
when the retained wall contains every row from `low` upward. -/
theorem WallRectangle.retained_wall_detours (R : WallRectangle n) (keep : Set (WallVertex n)) (low : Fin n)
    (space : low.val + 1 < R.top.val) (keepUpper : {v : WallVertex n | low ≤ v.2} ⊆ keep) :
    let H := (sphereWallSimpleGraph n).induce keep
    ∃ (a : ℕ) (_left : R.left + 1 < a) (_right : a + 3 < R.right)
      (foot : Fin 4 → ↥keep)
      (P : H.Walk (foot 1) (foot 3)) (Q : H.Walk (foot 0) (foot 2)),
      (∀ i, (foot i).val.1.val = a + i.val ∧ (foot i).val.2 = R.top) ∧
      P.IsPath ∧ Q.IsPath ∧ Disjoint (walkVertices P) (walkVertices Q) ∧
      walkInterior P ⊆ R.retainedUpperBox keep low ∧
      walkInterior Q ⊆ {v | R.top < v.val.2} := by
  intro H
  obtain ⟨a, ha, hb, parity⟩ := R.alternating_feet
  have hright : R.right < 2 * n + 1 := by have := R.right_bound; omega
  have top : low ≤ R.top := by change low.val ≤ R.top.val; omega
  let F (i : Fin 4) : WallVertex n := (⟨a + i.val, by have := i.isLt; omega⟩, R.top)
  have fKeep (i : Fin 4) : F i ∈ keep := keepUpper top
  let foot (i : Fin 4) : ↥keep := ⟨F i, fKeep i⟩
  obtain ⟨P₀, Q₀, hP₀, hQ₀, apart, inward, outward⟩ :=
    wall_alternating_top_detours ha hb hright low R.top space R.above parity
  have keepP (v : WallVertex n) (hv : v ∈ P₀.support) : v ∈ keep := by
    by_cases h : v ∈ ({F 1, F 3} : Set (WallVertex n))
    · exact h.elim (fun eq => eq.symm ▸ fKeep 1) (fun eq => eq.symm ▸ fKeep 3)
    · exact keepUpper (inward ⟨hv, h⟩).2.2.1.le
  have keepQ (v : WallVertex n) (hv : v ∈ Q₀.support) : v ∈ keep := by
    by_cases h : v ∈ ({F 0, F 2} : Set (WallVertex n))
    · exact h.elim (fun eq => eq.symm ▸ fKeep 0) (fun eq => eq.symm ▸ fKeep 2)
    · exact keepUpper (top.trans (outward ⟨hv, h⟩).le)
  let P := P₀.induce keep keepP
  let Q := Q₀.induce keep keepQ
  let f := (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) keep).toHom
  have pEq : P.map f = P₀ := Walk.map_induce ..
  have qEq : Q.map f = Q₀ := Walk.map_induce ..
  have pSupport : P.support.map f = P₀.support := by
    rw [← Walk.support_map, pEq]
    rfl
  have qSupport : Q.support.map f = Q₀.support := by
    rw [← Walk.support_map, qEq]
    rfl
  have pPath : P.IsPath := (Walk.isPath_map_iff_of_injective
    (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) keep).injective).1 (pEq.symm ▸ hP₀)
  have qPath : Q.IsPath := (Walk.isPath_map_iff_of_injective
    (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) keep).injective).1 (qEq.symm ▸ hQ₀)
  have pMem (v : ↥keep) (hv : v ∈ walkVertices P) : v.val ∈ walkVertices P₀ := by
    change v.val ∈ P₀.support
    exact pSupport ▸ List.mem_map.2 ⟨v, hv, rfl⟩
  have qMem (v : ↥keep) (hv : v ∈ walkVertices Q) : v.val ∈ walkVertices Q₀ := by
    change v.val ∈ Q₀.support
    exact qSupport ▸ List.mem_map.2 ⟨v, hv, rfl⟩
  refine ⟨a, ha, hb, foot, P, Q, fun _ => ⟨rfl, rfl⟩, pPath, qPath, ?_, ?_, ?_⟩
  · exact disjoint_left.2 fun v hv hw => disjoint_left.1 apart (pMem v hv) (qMem v hw)
  · intro v hv
    have hh := inward ⟨pMem v hv.1, fun h => hv.2
      (h.imp (fun he => Subtype.ext he) (fun he => Subtype.ext he))⟩
    exact ⟨hh.1, hh.2.1, hh.2.2.1.le, hh.2.2.2⟩
  · intro v hv
    exact outward ⟨qMem v hv.1, fun h => hv.2
      (h.imp (fun he => Subtype.ext he) (fun he => Subtype.ext he))⟩

end Paper2.HighTangle
