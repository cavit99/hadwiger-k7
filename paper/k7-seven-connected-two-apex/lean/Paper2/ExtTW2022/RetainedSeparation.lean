module

public import Paper2.Surfaces.TWRendition

public section

namespace Paper2.ExtTW2022

open Paper2.Surfaces Set SimpleGraph

/-- The components of the graph minus a path separator that meet the
surviving sources give the retained shore. Its strict side is disjoint
from the targets. -/
theorem exists_reachable_shore_of_path_separator {V : Type} {G : SimpleGraph V}
    {X Y Z : Set V}
    (hHit : ∀ ⦃x y⦄, x ∈ X → y ∈ Y → ∀ p : G.Walk x y, p.IsPath →
      (twWalkVertices p ∩ Z).Nonempty) :
    ∃ A B : Set V, A ∪ B = univ ∧ A ∩ B = Z ∧
      (∀ ⦃x y⦄, x ∈ A \ B → y ∈ B \ A → ¬ G.Adj x y) ∧
      X ∩ B ⊆ A ∩ B ∧ Disjoint (A \ B) Y ∧
      ∀ y ∈ A \ B, ∃ x ∈ X, ∃ p : G.Walk x y, twWalkVertices p ⊆ Zᶜ := by
  classical
  let H := G.induce Zᶜ
  let K : Set V := {v | ∃ x y : ↥(Zᶜ : Set V), x.val ∈ X ∧ y.val = v ∧ H.Reachable x y}
  have hDisj : Disjoint K Z := Set.disjoint_left.mpr (by
    rintro v ⟨x, y, hx, rfl, hr⟩
    exact y.property)
  let A := K ∪ Z
  let B := Kᶜ
  have hAB : A ∩ B = Z := by
    ext v
    constructor
    · rintro ⟨hv | hv, hn⟩
      · exact (hn hv).elim
      · exact hv
    · exact fun hv => ⟨Or.inr hv, fun hk => Set.disjoint_left.mp hDisj hk hv⟩
  have hKeep : A \ B = K := by
    ext v
    simp [A, B]
  refine ⟨A, B, ?_, hAB, ?_, ?_, ?_, ?_⟩
  · apply eq_univ_of_forall
    intro v
    by_cases hv : v ∈ K
    · exact Or.inl (Or.inl hv)
    · exact Or.inr hv
  · intro x y hx hy he
    obtain ⟨u, v, hu, rfl, hr⟩ := hKeep ▸ hx
    have hyZ : y ∉ Z := fun hz => hy.2 (Or.inr hz)
    let z : ↥(Zᶜ : Set V) := ⟨y, hyZ⟩
    have he' : H.Adj v z := he
    exact hy.1 ⟨u, z, hu, rfl, hr.trans he'.reachable⟩
  · rintro v ⟨hv, hn⟩
    rw [hAB]
    by_contra hvZ
    let z : ↥(Zᶜ : Set V) := ⟨v, hvZ⟩
    exact hn ⟨z, z, hv, rfl, Reachable.rfl⟩
  · rw [hKeep, Set.disjoint_left]
    rintro z ⟨x, y, hx, rfl, ⟨w⟩⟩ hy
    let e : H →g G := ⟨Subtype.val, fun h => h⟩
    let p := (w.map e).bypass
    obtain ⟨u, hu, huZ⟩ := hHit hx hy p (w.map e).bypass_isPath
    have huW := (w.map e).support_bypass_subset_support hu
    rw [Walk.support_map, List.mem_map] at huW
    obtain ⟨v, _, rfl⟩ := huW
    exact v.property huZ
  · intro y hy
    obtain ⟨x, z, hx, rfl, ⟨w⟩⟩ := hKeep ▸ hy
    let e : H →g G := ⟨Subtype.val, fun h => h⟩
    refine ⟨x.val, hx, w.map e, ?_⟩
    intro u hu
    change u ∈ (w.map e).support at hu
    rw [Walk.support_map, List.mem_map] at hu
    obtain ⟨v, _, rfl⟩ := hu
    exact v.property

/-- The components of the graph minus a path separator that meet the
surviving sources give a strict retained shore disjoint from the targets. -/
theorem exists_separation_of_path_separator {V : Type} {G : SimpleGraph V}
    {X Y Z : Set V}
    (hHit : ∀ ⦃x y⦄, x ∈ X → y ∈ Y → ∀ p : G.Walk x y, p.IsPath →
      (twWalkVertices p ∩ Z).Nonempty) :
    ∃ A B : Set V, A ∪ B = univ ∧ A ∩ B = Z ∧
      (∀ ⦃x y⦄, x ∈ A \ B → y ∈ B \ A → ¬ G.Adj x y) ∧
      X ∩ B ⊆ A ∩ B ∧ Disjoint (A \ B) Y := by
  obtain ⟨A, B, hAB, hZ, hSep, hRim, hY, _⟩ := exists_reachable_shore_of_path_separator hHit
  exact ⟨A, B, hAB, hZ, hSep, hRim, hY⟩

end Paper2.ExtTW2022
