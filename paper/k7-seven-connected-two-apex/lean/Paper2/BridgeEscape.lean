module

public import Paper2.Returns
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

def bridgeSource (G : SimpleGraph V) (U K : Set V) : Set ↥(U \ K) :=
  {x | ∃ y ∈ K, G.Adj y x.val}

def bridgeBoundary (U K X : Set V) : Set ↥(U \ K) := {x | x.val ∈ X}

/-- The endpoint-allowing Menger step in Case 2 of the section separator
argument. The only exits from the bridge interior lead to its boundary
or to the four stationary vertices. -/
theorem three_escape_paths [Finite V] (hc : IsSevenConnected G) {U K X S : Set V}
    (hK : K.Nonempty) (hinside : K ⊆ U \ X) (hbound : S.ncard ≤ 4)
    (houtside : 3 ≤ ((U \ X) ∪ S)ᶜ.ncard)
    (hclosed : ∀ ⦃u v⦄, u ∈ U \ X → G.Adj u v → v ∈ U ∪ S) :
    HasDisjointPaths (G.induce (U \ K)) (bridgeSource G U K) (bridgeBoundary U K X) 3 := by
  classical
  let H := G.induce (U \ K)
  let A := bridgeSource G U K
  let B := bridgeBoundary U K X
  apply Menger.exists_disjointPaths H A B inferInstance 3
  intro T hT
  by_contra! hsmall
  let W : Set V := S ∪ Subtype.val '' T
  have hW : W.ncard ≤ 6 := by
    change (S ∪ Subtype.val '' T).ncard ≤ 6
    have h := Set.ncard_union_le S (Subtype.val '' T)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at h
    omega
  let R : Set ↥(U \ K) := {x | ∃ a ∈ A, ∃ p : H.Walk a x, ∀ z ∈ p.support, z ∉ T}
  have hR_not_T {x} (hx : x ∈ R) : x ∉ T := by
    obtain ⟨_, _, p, hp⟩ := hx
    exact hp x p.end_mem_support
  have hR_not_B {x} (hx : x ∈ R) : x ∉ B := by
    intro hxb
    obtain ⟨a, ha, p, hp⟩ := hx
    obtain ⟨z, hz, hzT⟩ := hT ⟨a, x, p.toPath.val, p.toPath.property, ha, hxb⟩
    exact (hp z (p.support_toPath_subset_support hz)) hzT
  let P : Set V := K ∪ Subtype.val '' R
  have hP : P ⊆ U \ X := by
    rintro x (hx | ⟨y, hy, rfl⟩)
    · exact hinside hx
    · exact ⟨y.2.1, hR_not_B hy⟩
  have hfar : (P ∪ W)ᶜ.Nonempty := by
    have hle : ¬ ((U \ X) ∪ S)ᶜ ⊆ Subtype.val '' T := by
      intro h
      have hn := Set.ncard_le_ncard h
      rw [Set.ncard_image_of_injective _ Subtype.val_injective] at hn
      omega
    obtain ⟨x, hbody, hcut⟩ := Set.not_subset.1 hle
    refine ⟨x, ?_⟩
    rintro (hx | hs | ht)
    · exact hbody (Or.inl (hP hx))
    · exact hbody (Or.inr hs)
    · exact hcut ht
  have no_exit {u v : V} (hu : u ∈ P) (hv : v ∉ W) (hadj : G.Adj u v) : v ∈ P := by
    by_cases hvK : v ∈ K
    · exact Or.inl hvK
    have hvU := (hclosed (hP hu) hadj).resolve_right (fun hs => hv (Or.inl hs))
    let v' : ↥(U \ K) := ⟨v, hvU, hvK⟩
    have hvT : v' ∉ T := fun h => hv (Or.inr ⟨v', h, rfl⟩)
    apply Or.inr
    refine ⟨v', ?_, rfl⟩
    rcases hu with hu | ⟨u', hu', rfl⟩
    · exact ⟨v', ⟨u, hu, hadj⟩, .nil, by simpa⟩
    · obtain ⟨a, ha, p, hp⟩ := hu'
      refine ⟨a, ha, p.concat (show H.Adj u' v' from hadj), ?_⟩
      intro z hz
      rw [Walk.support_concat, List.mem_append] at hz
      rcases hz with hz | hz
      · exact hp z hz
      · simpa using (List.mem_singleton.1 hz) ▸ hvT
  have hcut := hc.2 P (P ∪ W)ᶜ (hK.mono Set.subset_union_left) hfar
    (Set.disjoint_left.2 (fun _ hx hy => hy (Or.inl hx))) (by
      intro u hu v hv hadj
      exact hv (Or.inl (no_exit hu (fun h => hv (Or.inr h)) hadj)))
  have hsub : (P ∪ (P ∪ W)ᶜ)ᶜ ⊆ W := by
    intro x hx
    by_contra hn
    exact hx (Or.inr (by rintro (hp | hw); exact hx (Or.inl hp); exact hn hw))
  have hle := hcut.trans (Set.ncard_le_ncard hsub)
  omega

/-- A three-path linkage to the union of two rails has two distinct
terminal vertices on one of those rails. -/
theorem two_exits_one_rail {X Y A : Set V} (P : Fin 3 → PathFromTo G A (X ∪ Y))
    (hP : Pairwise fun i j => Disjoint (walkVertices (P i).walk) (walkVertices (P j).walk)) :
    ∃ i j, (P i).last ≠ (P j).last ∧
      (((P i).last ∈ X ∧ (P j).last ∈ X) ∨ ((P i).last ∈ Y ∧ (P j).last ∈ Y)) := by
  have hend {i j : Fin 3} (h : i ≠ j) : (P i).last ≠ (P j).last := by
    intro he
    exact Set.disjoint_left.1 (hP h) (P i).walk.end_mem_support
      (he.symm ▸ (P j).walk.end_mem_support)
  rcases (P 0).last_mem with h0 | h0 <;> rcases (P 1).last_mem with h1 | h1
  · exact ⟨0, 1, hend (by decide), Or.inl ⟨h0, h1⟩⟩
  · rcases (P 2).last_mem with h2 | h2
    · exact ⟨0, 2, hend (by decide), Or.inl ⟨h0, h2⟩⟩
    · exact ⟨1, 2, hend (by decide), Or.inr ⟨h1, h2⟩⟩
  · rcases (P 2).last_mem with h2 | h2
    · exact ⟨1, 2, hend (by decide), Or.inl ⟨h1, h2⟩⟩
    · exact ⟨0, 2, hend (by decide), Or.inr ⟨h0, h2⟩⟩
  · exact ⟨0, 1, hend (by decide), Or.inr ⟨h0, h1⟩⟩

end Paper2
