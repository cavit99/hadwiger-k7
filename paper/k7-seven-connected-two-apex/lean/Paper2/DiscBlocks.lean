module

public import Paper2.KNTWSections

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- The vertices drawn on the boundary of a unit-disc drawing. -/
def diskBoundaryVertices (E : HP25.PlaneEmbedding G univ) : Set V := {v | ‖E.pt v‖ = 1}

/-- KNTW Theorem 7.3. Doubling the inequality avoids rounding the two
half-integer terms separately. The sum uses truncated subtraction. -/
def KNTWbdtw_7_3 : Prop :=
  ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (E : HP25.PlaneEmbedding G univ), E.U ⊆ {z : ℂ | ‖z‖ ≤ 1} →
    let X := diskBoundaryVertices E
    3 ≤ X.ncard →
    (∑ v ∈ (Set.toFinite Xᶜ).toFinset, (6 - degree G v)) ≤ 5 →
    2 * order V + 2 ≤ X.ncard ^ 2 + 3 * X.ncard

theorem low_degree_in_large_disk (input : KNTWbdtw_7_3) [Fintype V]
    (E : HP25.PlaneEmbedding G univ) (hE : E.U ⊆ {z : ℂ | ‖z‖ ≤ 1})
    (hX : 3 ≤ (diskBoundaryVertices E).ncard)
    (hLarge : (diskBoundaryVertices E).ncard ^ 2 + 3 * (diskBoundaryVertices E).ncard
      < 2 * order V + 2) :
    ∃ v ∉ diskBoundaryVertices E, degree G v ≤ 5 := by
  classical
  by_contra! hn
  have hsum : (∑ v ∈ (Set.toFinite (diskBoundaryVertices E)ᶜ).toFinset,
      (6 - degree G v)) = 0 := by
    apply Finset.sum_eq_zero
    intro v hv
    exact Nat.sub_eq_zero_of_le (hn v ((Set.toFinite ((diskBoundaryVertices E)ᶜ)).mem_toFinset.1 hv))
  exact (not_le_of_gt hLarge) (input G E hE hX (hsum.trans_le (Nat.zero_le _)))

/-- The degree bound from vertex connectivity, including the order
condition that supplies a vertex outside a deficient neighbourhood. -/
theorem IsKConnected.minDegree [Finite V] {k : ℕ} (hG : IsKConnected k G) :
    MinDegree G k := by
  intro x
  by_contra! hn
  let N := G.neighborSet x
  let B := (insert x N)ᶜ
  have hn' : N.ncard < k := hn
  have hB : B.Nonempty := by
    by_contra ht
    have he : (insert x N : Set V) = univ := by
      apply Set.eq_univ_of_forall
      intro y
      by_contra h
      exact ht ⟨y, h⟩
    have hu := Set.ncard_insert_le x N
    rw [he, Set.ncard_univ] at hu
    change order V ≤ N.ncard + 1 at hu
    exact (not_lt_of_ge (show order V ≤ k by omega)) hG.1
  have sep := hG.2 {x} B (Set.singleton_nonempty x) hB
    (Set.disjoint_left.2 (fun u hu hb => hb (Or.inl hu)))
    (by
      intro u hu v hv e
      obtain rfl := Set.mem_singleton_iff.1 hu
      exact hv (Or.inr e))
  have hs : (({x} : Set V) ∪ B)ᶜ ⊆ N := by
    intro y hy
    by_contra hn
    exact hy (Or.inr (fun h => h.elim (fun he => hy (Or.inl he)) hn))
  exact (not_le_of_gt hn') (sep.trans (Set.ncard_le_ncard hs))

/-- A degree-at-most-five vertex of an augmented block sees at least two
stationary vertices. Each additional fan neighbour raises the lower bound
by one. The injections count actual, distinct retained neighbours. -/
theorem stationary_neighbours_of_block_degree [Finite V] {W : Type} [Finite W]
    {H : SimpleGraph W} {S : Set V} {x : V} {y : W} {f : ℕ}
    (hG : IsSevenConnected G) (hY : degree H y ≤ 5)
    (copy : ↥(G.neighborSet x \ S) ↪ W) (fan : Fin f ↪ W)
    (real_adj : ∀ z, H.Adj y (copy z)) (fan_adj : ∀ i, H.Adj y (fan i))
    (fresh : Disjoint (range copy) (range fan)) :
    2 + f ≤ (G.neighborSet x ∩ S).ncard := by
  have lower := hG.minDegree x
  have hn : (G.neighborSet x \ S ∪ G.neighborSet x ∩ S).ncard = degree G x := by
    change ((G.neighborSet x \ S) ∪ (G.neighborSet x ∩ S)).ncard = (G.neighborSet x).ncard
    rw [Set.sdiff_union_inter]
  rw [Set.ncard_union_eq (Set.disjoint_left.2 (fun _ h₁ h₂ => h₁.2 h₂.2))] at hn
  have hcopy : (range copy).ncard = (G.neighborSet x \ S).ncard := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ copy.injective, Set.ncard_univ,
      Nat.card_coe_set_eq]
  have hfan : (range fan).ncard = f := by
    rw [← Set.image_univ, Set.ncard_image_of_injective _ fan.injective, Set.ncard_univ, Nat.card_fin]
  have hsub : range copy ∪ range fan ⊆ H.neighborSet y := by
    rintro _ (⟨z, rfl⟩ | ⟨i, rfl⟩)
    · exact real_adj z
    · exact fan_adj i
  have hsize := Set.ncard_le_ncard hsub
  rw [Set.ncard_union_eq fresh, hcopy, hfan] at hsize
  change _ ≤ degree H y at hsize
  omega

end Paper2
