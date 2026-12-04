module

public import Paper2.Corollaries
public import Paper2.Join

@[expose] public section

namespace Paper2

open SimpleGraph

variable {n : ℕ} {G : SimpleGraph (Fin n)}

/-- The edge count and equality case for a seven-connected two-apex graph. -/
theorem twoApex_edge_bound_of_euler (euler : PlanarEulerBound) (hconn : IsSevenConnected G)
    (h : IsTwoApex G) :
    edgeCount G ≤ 5 * n - 15 ∧
    (edgeCount G = 5 * n - 15 ↔
      ∃ S : Set (Fin n), S.ncard = 2 ∧ IsKConnected 5 (delete G S) ∧
        IsTriangulation (delete G S) ∧ Nonempty (joinTwo (delete G S) ≃g G)) := by
  classical
  have hn : 7 < n := by simpa using hconn.1
  obtain ⟨S, hs, hp⟩ := h.exists_delete_eq (by simpa using (show 2 ≤ n by omega))
  let H := delete G S
  have horder : order ↥Sᶜ = n - 2 := by rw [order_delete, hs]; simp [order]
  have hconnH : IsKConnected 5 H := by simpa [hs, H] using hconn.delete (S := S) (by omega)
  let := Fintype.ofFinite ↥S
  let a : Fin 2 ≃ ↥S := Fintype.equivOfCardEq (by simp [Set.fintypeCard_eq_ncard, hs])
  let e : (Fin 2 ⊕ ↥Sᶜ) ≃ Fin n :=
    (Equiv.sumCongr a (Equiv.refl _)).trans (Equiv.Set.sumCompl S)
  let J := G.comap e
  have hJ : J ≤ joinTwo H := by
    intro u v huv
    cases u with
    | inl i =>
      cases v with
      | inl j => exact fun he => huv.ne (he ▸ rfl)
      | inr v => trivial
    | inr u =>
      cases v with
      | inl j => trivial
      | inr v => simpa [J, e, H, delete] using huv
  have hcount : edgeCount J = edgeCount G := edgeCount_iso (Iso.comap e G)
  have hEuler := euler H (by omega) hp
  have hupper : edgeCount (joinTwo H) ≤ 5 * n - 15 := by
    rw [edgeCount_joinTwo, horder]
    have he := hEuler.1
    omega
  have hGle : edgeCount G ≤ edgeCount (joinTwo H) := by
    rw [← hcount]
    exact Set.ncard_le_ncard (SimpleGraph.edgeSet_mono hJ)
  refine ⟨hGle.trans hupper, ?_⟩
  constructor
  · intro he
    have hJ_eq : J = joinTwo H := by
      by_contra hn
      have hlt := edgeCount_strict (lt_of_le_of_ne hJ hn)
      omega
    have hHEq : edgeCount H = 3 * order ↥Sᶜ - 6 := by
      have hh := edgeCount_joinTwo H
      rw [← hJ_eq, hcount] at hh
      omega
    exact ⟨S, hs, hconnH, hEuler.2.mp hHEq, ⟨hJ_eq ▸ Iso.comap e G⟩⟩
  · rintro ⟨T, ht, _, htri, ⟨e'⟩⟩
    have horderT : order ↥Tᶜ = n - 2 := by rw [order_delete, ht]; simp [order]
    have hplanar : IsPlanar (delete G T) := ⟨htri.choose⟩
    have he := (euler (delete G T) (by omega) hplanar).2.mpr htri
    rw [← edgeCount_iso e', edgeCount_joinTwo]
    omega

/-- The edge count and equality case with the introduction's input bundle. -/
theorem twoApex_edge_bound (ext : ExternalInputs) (hconn : IsSevenConnected G)
    (h : IsTwoApex G) :
    edgeCount G ≤ 5 * n - 15 ∧
    (edgeCount G = 5 * n - 15 ↔
      ∃ S : Set (Fin n), S.ncard = 2 ∧ IsKConnected 5 (delete G S) ∧
        IsTriangulation (delete G S) ∧ Nonempty (joinTwo (delete G S) ≃g G)) :=
  twoApex_edge_bound_of_euler ext.Euler hconn h

/-- Corollary 1.4. In the equality case the two join vertices are an explicit
two-vertex set in the host, and the induced remainder has order `n - 2`. -/
theorem corollary_1_4 (ext : ExternalInputs) {N₇ : ℕ}
    (main : ∀ {n} (G : SimpleGraph (Fin n)),
      IsSevenConnected G → ¬ HasK7Minor G → N₇ ≤ n → IsTwoApex G)
    (hconn : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hn : N₇ ≤ n) :
    edgeCount G ≤ 5 * n - 15 ∧
    (edgeCount G = 5 * n - 15 ↔
      ∃ S : Set (Fin n), S.ncard = 2 ∧ IsKConnected 5 (delete G S) ∧
        IsTriangulation (delete G S) ∧ Nonempty (joinTwo (delete G S) ≃g G)) :=
  twoApex_edge_bound ext hconn (main G hconn hfree hn)

/-- Each member of the equality family is seven-connected, excludes `K₇`,
and attains the bound independently of the large-order hypothesis. -/
theorem extremal_join (ext : ExternalInputs) {V : Type} [Finite V]
    (H : SimpleGraph V) (hconn : IsKConnected 5 H) (htri : IsTriangulation H) :
    IsSevenConnected (joinTwo H) ∧ ¬ HasK7Minor (joinTwo H) ∧
      edgeCount (joinTwo H) = 5 * order (Fin 2 ⊕ V) - 15 := by
  have hp : IsPlanar H := ⟨htri.choose⟩
  have hv := hconn.1
  have he := (ext.Euler H (by omega) hp).2.mpr htri
  refine ⟨joinTwo_connected hconn, fun hm => ext.Wagner1937 H hp (k5_minor_of_k7_joinTwo hm), ?_⟩
  rw [edgeCount_joinTwo]
  change _ = 5 * Nat.card (Fin 2 ⊕ V) - 15
  rw [Nat.card_sum, Nat.card_fin]
  change _ = 5 * (2 + order V) - 15
  omega

end Paper2
