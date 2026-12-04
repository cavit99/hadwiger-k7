module

public import Paper2.GroupedPathMarks

@[expose] public section

namespace Paper2

open Set SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q n k : ℕ} {D : RailDecomp G q (n + 1)}

namespace RailDecomp

private def prefixPath (k : ℕ) : SimpleGraph (Fin (k + 1)) where
  Adj i j := railLinearNext i j ∨ railLinearNext j i
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => h.elim (Nat.succ_ne_self i.val) (Nat.succ_ne_self i.val)⟩

private theorem prefixPath_connected : (prefixPath k).Connected := by
  apply (connected_iff_exists_forall_reachable (G := prefixPath k)).mpr
  refine ⟨0, fun i => ?_⟩
  induction i using Fin.induction with
  | zero => exact Reachable.rfl
  | succ i ih =>
    exact ih.trans ((show (prefixPath k).Adj i.castSucc i.succ from Or.inl rfl).reachable)

/-- A common neighbour of a stationary triple on the first rail accounts
for all stationary neighbours of the proper prefix of the path. -/
theorem Homogeneous.prefix_stationary_eq_triple [Finite V] (hom : D.Homogeneous)
    (hfree : ¬ HasK7Minor G) (hn : 11 ≤ n)
    (ρ : Fin (k + 2) ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i)) (j : Fin n)
    (path : ∀ i l, railLinearNext i l → D.BridgeAdjacent j.castSucc_le_succ (ρ i) (ρ l))
    {a b : Fin (n + 1)} (hab : a < b) {x : V} (hx : x ∈ (D.route hab.le (ρ 0)).support)
    (A : Fin 3 ↪ Fin q) (stationary : ∀ i, D.Stationary (A i))
    (sees : ∀ i, G.Adj x (D.contact 0 (A i))) :
    D.advancingSectionStationary j.castSucc_le_succ (ρ ∘ Fin.castSucc) =
      range (D.contact 0 ∘ A) := by
  classical
  let S := D.advancingSectionStationary j.castSucc_le_succ (ρ ∘ Fin.castSucc)
  let T := range (D.contact 0 ∘ A)
  have hsize : S.ncard ≤ 3 := by
    have hJadj : ∀ ⦃i l⦄, (prefixPath k).Adj i l →
        D.BridgeAdjacent j.castSucc_le_succ (ρ i.castSucc) (ρ l.castSucc) := by
      intro i l h
      rcases h with h | h
      · exact path i.castSucc l.castSucc h
      · exact D.bridgeAdjacent_symm _ (path l.castSucc i.castSucc h)
    have houter (i : Fin (k + 1)) : ρ i.castSucc ≠ ρ (Fin.last (k + 1)) := by
      intro eq
      have e := congrArg (Fin.val : Fin (k + 2) → ℕ) (ρ.injective eq)
      have := i.isLt
      simp only [Fin.val_castSucc, Fin.val_last] at e
      omega
    exact hom.proper_stationary_ncard_le_three hn hfree j (ρ ∘ Fin.castSucc)
      (prefixPath k) prefixPath_connected (fun i => moving i.castSucc) hJadj
      (Fin.last k) (ρ (Fin.last (k + 1))) (moving _) houter
      (path (Fin.last k).castSucc (Fin.last (k + 1)) rfl)
  have contains : T ⊆ S := by
    rintro _ ⟨i, rfl⟩
    have hneq : ρ 0 ≠ A i := fun he => moving 0 (he.symm ▸ stationary i)
    have hAdj : D.BridgeAdjacent hab.le (ρ 0) (A i) :=
      D.bridgeAdjacent_of_rail_edge hab.le hneq hx
        ((stationary i a) ▸ (D.route hab.le (A i)).start_mem_support) (sees i)
    obtain ⟨l, _, _, adj⟩ := (D.bridgeAdjacent_iff_exists_fine hab).mp hAdj
    exact ⟨A i, stationary i, rfl, 0, (hom.bridgeAdjacent l j (ρ 0) (A i)).mp adj⟩
  have hthree : T.ncard = 3 := by
    rw [ncard_range_of_injective ((D.contact_injective 0).comp A.injective), Nat.card_fin]
  exact (Set.eq_of_subset_of_ncard_le contains (hthree ▸ hsize)).symm

/-- An additional stationary attachment can have edges into the
component only at vertices of its far extreme rail. -/
theorem Homogeneous.extra_stationary_only_far [Finite V] (hom : D.Homogeneous)
    (ρ : Fin (k + 2) ↪ Fin q) (moving : ∀ i, ¬ D.Stationary (ρ i)) (j : Fin n)
    {A : Set V} (hPrefix : D.advancingSectionStationary j.castSucc_le_succ (ρ ∘ Fin.castSucc) = A)
    {r : Fin q} (stationary : D.Stationary r) (notA : D.contact 0 r ∉ A)
    {a b : Fin (n + 1)} (hab : a < b)
    (stable : (hom.boundary ρ ρ.injective moving hab).inducedLinkage.StableBridges)
    {x : V} (hx : x ∈ D.advancingSectionVertices hab.le ρ) (hAdj : G.Adj x (D.contact 0 r)) :
    x ∈ (D.route hab.le (ρ (Fin.last (k + 1)))).support := by
  have noPrefix (i : Fin (k + 1)) (adj : D.BridgeAdjacent hab.le (ρ i.castSucc) r) : False := by
    obtain ⟨l, _, _, h⟩ := (D.bridgeAdjacent_iff_exists_fine hab).mp adj
    apply notA
    rw [← hPrefix]
    exact ⟨r, stationary, rfl, i, (hom.bridgeAdjacent l j (ρ i.castSucc) r).mp h⟩
  have onR : D.contact 0 r ∈ (D.route hab.le r).support :=
    (stationary a) ▸ (D.route hab.le r).start_mem_support
  rcases hx with h | h
  · obtain ⟨i, hi⟩ := mem_iUnion.1 h
    cases i using Fin.lastCases with
    | last => exact hi
    | cast i => exact (noPrefix i (D.bridgeAdjacent_of_rail_edge hab.le
        (fun he => moving _ (he.symm ▸ stationary)) hi onR hAdj)).elim
  · obtain ⟨C, h⟩ := mem_iUnion.1 h
    obtain ⟨hC, h⟩ := mem_iUnion.1 h
    obtain ⟨z, hz, rfl⟩ := h
    have real : C.attaches r := ⟨_, onR, z, hz, hAdj⟩
    obtain ⟨i, l, hne, hi, hl⟩ := C.exists_two_attachments ρ ρ.injective
      (fun i => neq_of_not_stationary hom hab (moving i)) stable hC
    have far (u : Fin (k + 2)) (hu : C.attaches (ρ u)) : u = Fin.last (k + 1) := by
      cases u using Fin.lastCases with
      | last => rfl
      | cast u =>
        exact (noPrefix u (C.bridgeAdjacent hu real (fun he => moving _ (he.symm ▸ stationary)))).elim
    exact (hne ((far i hi).trans (far l hl).symm)).elim

end RailDecomp

end Paper2
