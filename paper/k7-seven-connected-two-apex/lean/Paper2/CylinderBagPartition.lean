module

public import Paper2.CylindricalPortion

/-! Connected layer models can absorb every vertex without losing the roots. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set

variable {V W : Type} {G : SimpleGraph V} {H : SimpleGraph W}

namespace MinorModel

private theorem grow_one (M : MinorModel H G) (i : W) {x v : V}
    (hx : x ∈ M.bag i) (hfresh : ∀ j, v ∉ M.bag j) (he : G.Adj x v) :
    ∃ N : MinorModel H G, (∀ j, M.bag j ⊆ N.bag j) ∧ v ∈ N.bag i := by
  classical
  let bag (j : W) := if j = i then insert v (M.bag i) else M.bag j
  have sub (j : W) : M.bag j ⊆ bag j := by
    by_cases h : j = i
    · subst j
      exact fun _ hz => by simp only [bag, ite_eq_left rfl]; exact Or.inr hz
    · simp [bag, h]
  have hc (j : W) : (G.induce (bag j)).Connected := by
    by_cases h : j = i
    · subst j
      have hb : bag i = insert v (M.bag i) := ite_eq_left rfl
      rw [hb]
      apply (connected_iff_exists_forall_reachable (G := G.induce (insert v (M.bag i)))).mpr
      refine ⟨⟨x, Or.inr hx⟩, ?_⟩
      rintro ⟨z, rfl | hz⟩
      · exact Adj.reachable he
      · let inc := G.induceHomOfLE (show M.bag i ⊆ insert v (M.bag i) from fun _ h => Or.inr h)
        exact ((M.connected i).preconnected ⟨x, hx⟩ ⟨z, hz⟩).map inc.toHom
    · change (G.induce (if j = i then insert v (M.bag i) else M.bag j)).Connected
      rw [ite_eq_right h]
      exact M.connected j
  have hd : Pairwise (fun j k => Disjoint (bag j) (bag k)) := by
    intro j k hne
    by_cases hj : j = i
    · subst j
      have hk : k ≠ i := hne.symm
      simp only [bag, ite_eq_left rfl, ite_eq_right hk]
      exact Set.disjoint_left.mpr (by
        rintro z (rfl | hz) hw
        · exact hfresh k hw
        · exact Set.disjoint_left.mp (M.disjoint hne) hz hw)
    · by_cases hk : k = i
      · subst k
        simp only [bag, ite_eq_right hj, ite_eq_left rfl]
        exact Set.disjoint_left.mpr (by
          rintro z hz (rfl | hw)
          · exact hfresh j hz
          · exact Set.disjoint_left.mp (M.disjoint hne) hz hw)
      · simpa only [bag, ite_eq_right hj, ite_eq_right hk] using M.disjoint hne
  let N : MinorModel H G := {
    bag := bag
    connected := hc
    disjoint := hd
    contact := by
      intro j k hjk
      obtain ⟨x, hx, y, hy, he⟩ := M.contact hjk
      exact ⟨x, sub j hx, y, sub k hy, he⟩ }
  refine ⟨N, sub, ?_⟩
  change v ∈ if i = i then insert v (M.bag i) else M.bag i
  rw [ite_eq_left rfl]
  exact Or.inl rfl

private theorem adjacent_to_complement (hG : G.Connected) (X : Set V)
    (hX : X.Nonempty) (hstrict : X ≠ univ) : ∃ x ∈ X, ∃ y ∉ X, G.Adj x y := by
  classical
  by_contra! h
  obtain ⟨x, hx⟩ := hX
  have hit (u v : V) (p : G.Walk u v) (hu : u ∈ X) : v ∈ X := by
    induction p with
    | nil => exact hu
    | @cons u w v he p ih =>
      apply ih
      by_contra hn
      exact h u hu w hn he
  apply hstrict
  refine Set.eq_univ_iff_forall.mpr (fun y => ?_)
  obtain ⟨p⟩ := hG.preconnected x y
  exact hit x y p hx

/-- In a finite connected host, every branch-set model with a nonempty
index type extends to a partition of the host. Original contacts and
all original root vertices remain in their nominated bags. -/
theorem extend_partition [Finite V] [Nonempty W] (M : MinorModel H G) (hG : G.Connected) :
    ∃ N : MinorModel H G, (∀ i, M.bag i ⊆ N.bag i) ∧ (⋃ i, N.bag i) = univ := by
  classical
  let candidate (k : ℕ) := ∃ N : MinorModel H G, (∀ i, M.bag i ⊆ N.bag i) ∧ (⋃ i, N.bag i).ncard = k
  let k := Nat.findGreatest candidate (order V)
  have hle (X : Set V) : X.ncard ≤ order V := by
    change X.ncard ≤ Nat.card V
    rw [← Set.ncard_univ]
    exact Set.ncard_le_ncard (Set.subset_univ _)
  have q : candidate k := Nat.findGreatest_spec
    (P := candidate) (hle _) ⟨M, fun _ => Set.Subset.rfl, rfl⟩
  obtain ⟨N, hN, hc⟩ := q
  refine ⟨N, hN, ?_⟩
  by_contra h
  let j : W := Classical.choice inferInstance
  have nonempty : (⋃ i, N.bag i).Nonempty := by
    obtain ⟨x⟩ := (N.connected j).nonempty
    exact ⟨x.val, Set.mem_iUnion.mpr ⟨j, x.property⟩⟩
  obtain ⟨x, hx, y, hy, he⟩ := adjacent_to_complement hG _ nonempty h
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx
  obtain ⟨T, hT, hyT⟩ := N.grow_one i hi (fun j h => hy (Set.mem_iUnion.mpr ⟨j, h⟩)) he
  have hsub : (⋃ i, N.bag i) ⊆ ⋃ i, T.bag i := by
    intro z hz
    obtain ⟨j, hz⟩ := Set.mem_iUnion.mp hz
    exact Set.mem_iUnion.mpr ⟨j, hT j hz⟩
  have hneq : (⋃ i, N.bag i) ≠ ⋃ i, T.bag i := fun h =>
    hy (h.symm ▸ Set.mem_iUnion.mpr ⟨i, hyT⟩)
  have hgrow : (⋃ i, N.bag i).ncard < (⋃ i, T.bag i).ncard :=
    Set.ncard_lt_ncard (ssubset_of_subset_of_ne hsub hneq)
  exact Nat.findGreatest_is_greatest (P := candidate) (show k < (⋃ i, T.bag i).ncard by omega)
    (hle _) ⟨T, fun i => (hN i).trans (hT i), rfl⟩

end MinorModel

namespace CylindricalPortion

variable {S : Set V} {m t : ℕ}

/-- A layer's rooted cycle model can be made to cover all its vertices.
In particular every contact with an apex belongs to a nominated bag. -/
theorem cycle_covering_layer [Finite V] (P : CylindricalPortion G S m t) (i : Fin m) :
    ∃ M : MinorModel (railCycle t) (P.layer i).coe,
      (∀ j : Fin t, ⟨P.portal i.castSucc j, P.left_portal i ⟨j, rfl⟩⟩ ∈ M.bag j) ∧
      (∀ j : Fin t, ⟨P.portal i.succ j, P.right_portal i ⟨j, rfl⟩⟩ ∈ M.bag j) ∧
      (⋃ j, M.bag j) = univ := by
  have ht := P.circumference
  let := (show Nonempty (Fin t) from ⟨⟨0, by omega⟩⟩)
  obtain ⟨N, hN, hcover⟩ := (P.cycle i).extend_partition (P.connected i).coe
  exact ⟨N, fun j => hN j (P.cycle_left i j), fun j => hN j (P.cycle_right i j), hcover⟩

end CylindricalPortion
end Paper2
