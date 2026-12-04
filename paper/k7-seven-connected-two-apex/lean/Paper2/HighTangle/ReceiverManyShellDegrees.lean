module

public import Paper2.HighTangle.ReceiverManyShellPlacement
public import Paper2.HighTangle.ReceiverShellCollar

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM16

variable {n q : ℕ} {I : Type}

/-- A surviving vertex always has a horizontal neighbour in the common
wall. Two holes separated in column cannot delete both neighbours. -/
theorem receiverMultiShell_nonisolated (hole : I → WallRectangle n)
    (sep : Pairwise fun i j => (hole i).right < (hole j).left ∨ (hole j).right < (hole i).left)
    (v : ↥(receiverMultiOutside hole)) : ∃ w, (receiverMultiShell hole).Adj v w := by
  classical
  let x := v.val.1.val
  let y := v.val.2
  have hx : x < 2 * n + 1 := v.val.1.isLt
  have hn : 0 < n := Fin.pos y
  by_cases h0 : x = 0
  · let w : WallVertex n := (⟨x + 1, by omega⟩, y)
    have stay : w ∈ receiverMultiOutside hole := by
      intro i hi
      have hL : (hole i).left + 1 < x + 1 := hi.1
      omega
    exact ⟨⟨w, stay⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  by_cases hLast : x + 1 < 2 * n + 1
  · let w : WallVertex n := (⟨x - 1, by omega⟩, y)
    let z : WallVertex n := (⟨x + 1, hLast⟩, y)
    have wAdj (h : w ∈ receiverMultiOutside hole) :
        (receiverMultiShell hole).Adj v ⟨w, h⟩ := Or.inl ⟨rfl, Or.inr (by change x - 1 + 1 = x; omega)⟩
    by_cases hw : w ∈ receiverMultiOutside hole
    · exact ⟨⟨w, hw⟩, wAdj hw⟩
    · have hz : z ∈ receiverMultiOutside hole := by
        intro j hj
        have hex : ∃ i, w ∈ (hole i).interior := by
          by_contra! h
          exact hw h
        obtain ⟨i, hi⟩ := hex
        have h₁ : (hole i).left + 1 < x - 1 := hi.1
        have h₂ : x - 1 < (hole i).right := hi.2.1
        have h₃ : (hole j).left + 1 < x + 1 := hj.1
        have h₄ : x + 1 < (hole j).right := hj.2.1
        by_cases h : i = j
        · subst j
          exact v.2 i ⟨by change (hole i).left + 1 < x; omega, by change x < (hole i).right; omega,
            hi.2.2.1, hi.2.2.2⟩
        · rcases sep h with h | h <;> omega
      exact ⟨⟨z, hz⟩, Or.inl ⟨rfl, Or.inl rfl⟩⟩
  · let w : WallVertex n := (⟨x - 1, by omega⟩, y)
    have stay : w ∈ receiverMultiOutside hole := by
      intro i hi
      have hR := (hole i).right_bound
      have hR' : x - 1 < (hole i).right := hi.2.1
      omega
    exact ⟨⟨w, stay⟩, Or.inl ⟨rfl, Or.inr (by change x - 1 + 1 = x; omega)⟩⟩

/-- The common wall shell inherits subcubic degree from the wall. -/
theorem receiverMultiShell_degree (hole : I → WallRectangle n) (v : ↥(receiverMultiOutside hole)) :
    Paper2.degree (receiverMultiShell hole) v ≤ 3 := by
  change ((receiverMultiShell hole).neighborSet v).ncard ≤ 3
  rw [← ncard_image_of_injective _ Subtype.val_injective]
  exact (ncard_le_ncard (show Subtype.val '' (receiverMultiShell hole).neighborSet v ⊆
    (sphereWallSimpleGraph n).neighborSet v.val from fun _ ⟨_, h, e⟩ => e ▸ h)).trans
      (sphereWall_neighborSet_ncard_le_three n _)

theorem receiverMultiGateway_degree (hole : I → WallRectangle n) (column : I → Fin q ↪ ℕ)
    (left : ∀ i j, (hole i).left + 1 < column i j) (right : ∀ i j, column i j < (hole i).right)
    (sep : Pairwise fun i j => (hole i).right < (hole j).left ∨ (hole j).right < (hole i).left)
    (odd : ∀ i j, ¬ Even (column i j + (hole i).top.val)) (i : I × Fin q) :
    Paper2.degree (receiverMultiShell hole) (receiverMultiGateway hole column left right sep i) ≤ 2 := by
  let v := receiverMultiGateway hole column left right sep i
  let f (w : ↥(receiverMultiOutside hole)) : ↥(hole i.1).interiorᶜ := ⟨w.val, w.2 i.1⟩
  have inj : Function.Injective f := fun _ _ he =>
    Subtype.ext (congrArg (fun w : ↥(hole i.1).interiorᶜ => w.val) he)
  change ((receiverMultiShell hole).neighborSet v).ncard ≤ 2
  rw [← ncard_image_of_injective _ inj]
  have incl : f '' (receiverMultiShell hole).neighborSet v ⊆ ((hole i.1).receiverShell).neighborSet (f v) := by
    rintro _ ⟨w, hw, rfl⟩
    exact hw
  exact (ncard_le_ncard incl).trans ((hole i.1).receiverGateway_degree (left i.1 i.2) (right i.1 i.2) (odd i.1 i.2))

/-- Add one leaf at each of a set of degree-two vertices, preserving
subcubic degree and non-isolation. -/
theorem receiver_matched_leaves_degrees {X L : Type} [Finite X] [Finite L] (G : SimpleGraph X)
    (gateway : L ↪ X) (deg : ∀ v, Paper2.degree G v ≤ 3) (gateDeg : ∀ i, Paper2.degree G (gateway i) ≤ 2)
    (nonisolated : ∀ v, ∃ w, G.Adj v w) :
    let C := receiverMatchedSum G (⊥ : SimpleGraph L) gateway (Equiv.refl _).toEmbedding
    (∀ u, Paper2.degree C u ≤ 3) ∧ (∀ u, ∃ w, C.Adj u w) ∧
      ∀ i, Paper2.degree C (Sum.inr i) ≤ 1 := by
  intro C
  have leaves (i : L) : C.neighborSet (Sum.inr i) = {Sum.inl (gateway i)} := by
    ext v
    rcases v with u | j
    · constructor
      · rintro ⟨j, hj, hi⟩
        have he : j = i := hi
        exact congrArg Sum.inl (he ▸ hj).symm
      · intro h
        exact ⟨i, (Sum.inl.inj (mem_singleton_iff.1 h)).symm, rfl⟩
    · constructor
      · exact False.elim
      · intro h
        exact (Sum.inr_ne_inl (mem_singleton_iff.1 h)).elim
  have leafDeg (i : L) : Paper2.degree C (Sum.inr i) ≤ 1 := by
    change (C.neighborSet (Sum.inr i)).ncard ≤ 1
    rw [leaves, ncard_singleton]
  have coreDeg (u : X) : Paper2.degree C (Sum.inl u) ≤ 3 := by
    change (C.neighborSet (Sum.inl u)).ncard ≤ 3
    by_cases h : u ∈ range gateway
    · obtain ⟨i, rfl⟩ := h
      have inc : C.neighborSet (Sum.inl (gateway i)) ⊆
          insert (Sum.inr i) (Sum.inl '' G.neighborSet (gateway i)) := by
        rintro (u | j) h
        · exact Or.inr ⟨u, h, rfl⟩
        · obtain ⟨k, hk, hj⟩ : ∃ k, gateway k = gateway i ∧ k = j := h
          exact Or.inl (congrArg Sum.inr (hj.symm.trans (gateway.injective hk)))
      calc
        _ ≤ (insert (Sum.inr i) (Sum.inl '' G.neighborSet (gateway i))).ncard := ncard_le_ncard inc
        _ ≤ (Sum.inl '' G.neighborSet (gateway i)).ncard + 1 := ncard_insert_le _ _
        _ ≤ 3 := by
          rw [ncard_image_of_injective _ Sum.inl_injective]
          exact Nat.add_le_add_right (gateDeg i) 1
    · have inc : C.neighborSet (Sum.inl u) ⊆ Sum.inl '' G.neighborSet u := by
        rintro (v | j) hv
        · exact ⟨v, hv, rfl⟩
        · obtain ⟨i, hi, _⟩ : ∃ i, gateway i = u ∧ i = j := hv
          exact (h ⟨i, hi⟩).elim
      calc
        _ ≤ (Sum.inl '' G.neighborSet u).ncard := ncard_le_ncard inc
        _ ≤ 3 := by
          rw [ncard_image_of_injective _ Sum.inl_injective]
          exact deg u
  refine ⟨Sum.rec coreDeg (fun i => (leafDeg i).trans (by decide)), ?_, leafDeg⟩
  rintro (u | i)
  · obtain ⟨v, hv⟩ := nonisolated u
    exact ⟨Sum.inl v, hv⟩
  · exact ⟨Sum.inl (gateway i), ⟨i, rfl, rfl⟩⟩

end Paper2.HighTangle
