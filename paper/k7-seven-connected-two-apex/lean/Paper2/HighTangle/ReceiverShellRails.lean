module

public import Paper2.HighTangle.ReceiverShellPlacement
public import Paper2.HighTangle.CleanDiscWallConnectivity

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.GM16

variable {n q : ℕ}

/-- Any sufficiently wide gateway rectangle has the required number of
distinct, odd-parity gateways with disjoint two-column rails. -/
theorem WallRectangle.receiverShell_gateways (R : WallRectangle n)
    (width : R.left + 3 + 2 * q < R.right) (top : Fin n) (above : R.top ≤ top) :
    ∃ (a : Fin q ↪ ℕ) (_left : ∀ i, R.left + 1 < a i) (right : ∀ i, a i < R.right)
      (_parity : ∀ i, ¬ Even (a i + R.top.val))
      (endpoint : Fin q → ↥R.interiorᶜ)
      (P : ∀ i, R.receiverShell.Walk (R.receiverGatewayEmbedding a right i) (endpoint i)),
      (∀ i, (P i).IsPath ∧ (endpoint i).val.2 = top) ∧
      Pairwise (fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
      (∀ i v, v ∈ walkVertices (P i) →
        a i ≤ v.val.1.val ∧ v.val.1.val ≤ a i + 1 ∧ R.top ≤ v.val.2 ∧ v.val.2 ≤ top) ∧
      (∀ i, a i + 1 < R.right) ∧ (∀ i j : Fin q, i < j → a i + 1 < a j) := by
  have start : ∃ b, R.left + 2 ≤ b ∧ b ≤ R.left + 3 ∧ ¬ Even (b + R.top.val) := by
    by_cases h : Even (R.left + 2 + R.top.val)
    · refine ⟨R.left + 3, by omega, le_rfl, ?_⟩
      rw [show R.left + 3 + R.top.val = R.left + 2 + R.top.val + 1 by omega, Nat.even_add_one]
      simpa only [not_not] using h
    · exact ⟨R.left + 2, le_rfl, by omega, h⟩
  obtain ⟨b, hb₁, hb₂, hb⟩ := start
  let a : Fin q ↪ ℕ := ⟨fun i => b + 2 * i.val, fun i j he => Fin.ext (by
    change b + 2 * i.val = b + 2 * j.val at he
    omega)⟩
  have l (i : Fin q) : R.left + 1 < a i := by
    change R.left + 1 < b + 2 * i.val
    omega
  have cap (i : Fin q) : a i + 1 < R.right := by
    have := i.isLt
    change b + 2 * i.val + 1 < R.right
    omega
  have r (i : Fin q) : a i < R.right := (Nat.lt_succ_self _).trans (cap i)
  have parity (i : Fin q) : ¬ Even (a i + R.top.val) := by
    change ¬ Even (b + 2 * i.val + R.top.val)
    rw [show b + 2 * i.val + R.top.val = (b + R.top.val) + 2 * i.val by omega, Nat.even_add]
    have hei : Even (2 * i.val) := ⟨i.val, by omega⟩
    simpa only [hei, iff_true] using hb
  have bound (i : Fin q) : a i + 1 < 2 * n + 1 := by
    have := R.right_bound
    have := cap i
    omega
  have apart : Pairwise fun i j : Fin q => a i + 1 < a j ∨ a j + 1 < a i := by
    intro i j hne
    have h : i.val ≠ j.val := fun he => hne (Fin.ext he)
    change b + 2 * i.val + 1 < b + 2 * j.val ∨ b + 2 * j.val + 1 < b + 2 * i.val
    omega
  obtain ⟨z, P, hP, hdis, hband⟩ := R.receiverShell_strips a (fun _ => 0) top above bound apart
  refine ⟨a, l, r, parity, z, P, hP, hdis, hband, cap, ?_⟩
  intro i j lt
  change i.val < j.val at lt
  change b + 2 * i.val + 1 < b + 2 * j.val
  omega

end Paper2.HighTangle
