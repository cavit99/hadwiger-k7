module

public import Paper2.Surfaces.LowContactCounts
public import Paper2.Surfaces.LowContactQuotient
import Paper2.Join
import Paper2.HandoffLifting

/-! The marked clique model in a quotient is lifted to the host, with the
original component contact edges available at each apex. -/

public section

namespace Paper2.Surfaces

open SimpleGraph Set

/-- Lift a rooted clique in the quotient so that each bag still meets
every designated apex. Spare marked fibres remain disjoint. -/
theorem complete_minor_of_marked_quotient {V Q : Type} [Finite Q]
    {G : SimpleGraph V} {J : SimpleGraph Q} {k l : ℕ} (apex : Fin (l+1) ↪ V)
    (M : MinorModel J G) (N : MinorModel (clique k) J) {X : Set Q}
    (hAvoid : ∀ x j, apex j ∉ M.bag x)
    (hApex : ∀ x ∈ X, ∀ j, ∃ v ∈ M.bag x, G.Adj v (apex j))
    (hRoots : ∀ i, (X ∩ N.bag i).Nonempty)
    (hSpare : l ≤ (X \ ⋃ i, N.bag i).ncard) :
    IsMinor (clique (k+(l+1))) G := by
  classical
  let R := X \ ⋃ i, N.bag i
  let : Fintype R := Fintype.ofFinite R
  have hCard : l ≤ Fintype.card R := by rwa [Set.fintypeCard_eq_ncard]
  let e := Fintype.equivFin R
  let z (i : Fin l) : R := e.symm (Fin.castLE hCard i)
  have hz : Function.Injective z := e.symm.injective.comp (Fin.castLE_injective hCard)
  let L := N.comp M
  refine complete_minor_of_spare_bags L (fun i => M.bag (z i).val) (fun i => M.connected _)
    (fun i j h => M.disjoint (fun he => h (hz (Subtype.ext he))))
    ?_ apex ?_ (fun i j => hAvoid _ j) ?_ (fun i j => hApex _ (z i).property.1 j)
  · intro i j
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    obtain ⟨u, hu, hx⟩ := hx
    by_cases he : u = (z j).val
    · exact (z j).property.2 (mem_iUnion.mpr ⟨i, he ▸ hu⟩)
    · exact Set.disjoint_left.mp (M.disjoint he) hx hy
  · intro i j hj
    obtain ⟨u, _, hu⟩ := hj
    exact hAvoid u j hu
  · intro i j
    obtain ⟨z, hzX, hzN⟩ := hRoots i
    obtain ⟨x, hx, hAdj⟩ := hApex z hzX j
    exact ⟨x, ⟨z, hzN, hx⟩, hAdj⟩

/-- At most seventeen pairwise nonadjacent components with at most three
external neighbours can all attach to the same four vertices of a
seven-connected graph with no \(K_7\) minor. -/
theorem four_apex_contracted_class_bound {V I : Type} [Finite V] [Finite I]
    {G : SimpleGraph V} (hG : IsSevenConnected G) (hNo : ¬ HasK7Minor G)
    (apex : Fin 4 ↪ V)
    (D : I → Set ↥((range apex)ᶜ))
    (hConn : ∀ i, ((delete G (range apex)).induce (D i)).Connected)
    (hDisj : Pairwise fun i j => Disjoint (D i) (D j))
    (hIndependent : ∀ i j, i ≠ j →
      ∀ x ∈ D i, ∀ y ∈ D j, ¬ (delete G (range apex)).Adj x y)
    (hContact : ∀ i, {x | x ∉ D i ∧ ∃ y ∈ D i, (delete G (range apex)).Adj x y}.ncard ≤ 3)
    (hApex : ∀ i j, ∃ x ∈ D i, G.Adj x.val (apex j)) : Nat.card I ≤ 17 := by
  classical
  by_contra! hMany
  let A := range apex
  let H := delete G A
  have hA : A.ncard = 4 := by rw [ncard_range_of_injective apex.injective, Nat.card_fin]
  have hH : IsKConnected 3 H := by
    simpa only [hA, Nat.reduceSub] using (hG.delete (S := A) (by rw [hA]; decide))
  obtain ⟨Q, hQ, q, m, hq, hFibre, hSingle, M, hM⟩ :=
    exists_marked_fibre_quotient D hConn hDisj
  let : Finite Q := hQ
  let X := range m
  let J := TreeContraction.quotientGraph H q
  have hMark (i : I) (x : ↥(Aᶜ)) : q x = m i ↔ x ∈ D i :=
    (show x ∈ q ⁻¹' {m i} ↔ x ∈ D i by rw [hFibre i])
  have hIndQ : ∀ x y, q x ∈ X → q y ∈ X → H.Adj x y → q x = q y := by
    intro x y ⟨i, hi⟩ ⟨j, hj⟩ hxy
    by_cases he : i = j
    · exact hi.symm.trans ((congrArg m he).trans hj)
    exact (hIndependent i j he x ((hMark i x).mp hi.symm)
      y ((hMark j y).mp hj.symm) hxy).elim
  have hInd : ∀ x ∈ X, ∀ y ∈ X, ¬ J.Adj x y := by
    rintro _ hx _ hy ⟨hne, v, w, rfl, rfl, hvw⟩
    exact hne (hIndQ v w hx hy hvw)
  have hBound : ∀ z ∈ X, {x | q x ≠ z ∧ ∃ y, q y = z ∧ H.Adj x y}.ncard ≤ 3 := by
    rintro _ ⟨i, rfl⟩
    refine (ncard_le_ncard ?_).trans (hContact i)
    rintro x ⟨hx, y, hy, hAdj⟩
    exact ⟨fun h => hx ((hMark i x).mpr h), y, (hMark i y).mp hy, hAdj⟩
  have hX : 18 ≤ X.ncard := by rw [ncard_range_of_injective m.injective]; omega
  obtain ⟨N, root, hRoot, hSpare⟩ := marked_triangle_of_relative_shore_bound X hX hInd
    (fun _ _ hd hl hr he => quotient_separator_order_of_small_fibres hH q hq X hSingle
      hIndQ hBound hd hl hr he)
  let f : H →g G := ⟨Subtype.val, fun h => h⟩
  let L := M.comp (MinorModel.ofHom f Subtype.val_injective)
  apply hNo
  refine complete_minor_of_marked_quotient apex L N ?_ ?_ (fun i => ⟨root i, hRoot i⟩) hSpare
  · intro z j hj
    obtain ⟨x, _, he⟩ := hj
    exact x.property ⟨j, he⟩
  · rintro _ ⟨i, rfl⟩ j
    obtain ⟨x, hx, hAdj⟩ := hApex i j
    exact ⟨x.val, ⟨x, (hM _).symm ▸ (hMark i x).mpr hx, rfl⟩, hAdj⟩

end Paper2.Surfaces
