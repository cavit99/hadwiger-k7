module

public import Paper2.Surfaces.ZoneCuts

/-! Collapse the core's tangle-metric diameter once the common-neighbour
groups cannot send six paths to their zone boundaries. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Set

/-- The combinatorial and quantitative part of Proposition 3.6. The zones
are indexed by the common-neighbour groups and their vertices lie in the
enlarged apex balls. Nonexistence of the six-path linkage is the routing
obligation provided by Lemma 3.5. -/
theorem projective_core_order_of_zones {U V : Type} [Finite U] [Finite V]
    {F : SimpleGraph U} {G : SimpleGraph V} (hconn : F.Connected) (f : U ↪ V)
    (d : U → U → ℕ) (hzero : ∀ x, d x x = 0) (hsymm : ∀ x y, d x y = d y x)
    (htriangle : ∀ x y z, d x z ≤ d x y + d y z)
    {a u radius order m : ℕ} (hedge : ∀ ⦃x y⦄, F.Adj x y → d x y ≤ 4)
    (hfar : ∀ x, ∃ y, order ≤ d x y + 4)
    (A : Set V) (T : Set U) (hT : T.ncard ≤ u)
    (hMin : MinDegree G 7)
    (hout : ∀ x ∉ T, G.neighborSet (f x) ⊆
      f '' F.neighborSet x ∪ (G.neighborSet (f x) ∩ A))
    (hEuler : ∀ R : Set U, 2 * edgeCount (F.induce R) ≤ 6 * Paper2.order R)
    (Y Z rim : Fin m → Set U) (hm : m ≤ 5 * a.choose 2)
    (hGroups : ∀ x, 2 ≤ (G.neighborSet (f x) ∩ A).ncard → ∃ i, x ∈ Y i)
    (hY : ∀ i, Y i ⊆ Z i)
    (hguard : ∀ i, ∀ x ∈ Z i \ rim i, ∀ y ∉ Z i, ¬ F.Adj x y)
    (hNoPaths : ∀ i, ¬ HasDisjointPaths (F.induce (Z i))
      (Subtype.val ⁻¹' Y i) (Subtype.val ⁻¹' rim i) 6)
    (center : Fin (5 * a) → U)
    (hBalls : ∀ x, (∃ i, x ∈ Z i) ∨ (G.neighborSet (f x) ∩ A).Nonempty →
      ∃ j, d x (center j) ≤ radius) :
    order ≤ (5 * a + 7 * (u + 25 * a.choose 2) + 1) * (2 * radius + 4) + 4 := by
  choose C hC using fun i => exists_commonNeighbourCut (hY i) (hguard i) (hNoPaths i)
  let R := CommonNeighbourCut.retained C
  let S := CommonNeighbourCut.exceptional C T
  let N := {x | (G.neighborSet (f x) ∩ A).Nonempty}
  have hb : S.ncard ≤ u + 25 * a.choose 2 := by
    have hlim := Nat.mul_le_mul_left 5 hm
    rw [← Nat.mul_assoc] at hlim
    exact (CommonNeighbourCut.exceptional_card C T).trans (Nat.add_le_add hT hlim)
  have hd x (hx : x ∉ S) := degrees_after_common_neighbour_cuts f A T C hMin hout hGroups x hx
  apply projective_core_order_of_cut_regions hconn d hzero hsymm htriangle hedge (N := N) S hb
    (hEuler R) (fun x hx => (hd x hx).1) ?_ center ?_ hfar
  · intro x hx hNotN
    exact (hd x hx).2 (Set.not_nonempty_iff_eq_empty.mp hNotN)
  · intro x hx
    cases hx with
    | inl hDel =>
      have hx : x ∈ ⋃ i, (C i).region := not_not.mp hDel
      obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      exact hBalls x (Or.inl ⟨i, hC i hi⟩)
    | inr hN => exact hBalls x (Or.inr hN)

end Paper2.Surfaces
