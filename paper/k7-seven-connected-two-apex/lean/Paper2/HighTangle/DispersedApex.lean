module

public import Paper2.HighTangle.External

@[expose] public section

namespace Paper2.HighTangle

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V}

/-- In the separation formulation of connectivity, the neighbours of a
vertex have order at least the connectivity. -/
theorem minDegree_of_connected [Finite V] {k : ℕ} (hc : IsKConnected k G) :
    MinDegree G k := by
  intro x
  by_contra! h
  let N := G.neighborSet x
  let A : Set V := {x}
  let B := (A ∪ N)ᶜ
  have hn : Disjoint A N := disjoint_left.2 (fun v hv ha => G.irrefl (mem_singleton_iff.1 hv ▸ ha))
  have hcard : (A ∪ N).ncard = N.ncard + 1 := by
    rw [ncard_union_eq hn]
    simp [A, Nat.add_comm]
  have hBn : B.Nonempty := by
    refine (ncard_pos (Set.toFinite B)).1 ?_
    change 0 < (A ∪ N)ᶜ.ncard
    rw [ncard_compl, hcard]
    have horder := hc.1
    change k < Nat.card V at horder
    change N.ncard < k at h
    omega
  have hcut := hc.2 A B ⟨x, rfl⟩ hBn (disjoint_left.2 (fun _ h₁ h₂ => h₂ (Or.inl h₁)))
    (by
      intro a ha b hb hab
      have he : a = x := ha
      subst a
      exact hb (Or.inr hab))
  have he : (A ∪ B)ᶜ = N := by
    ext v
    by_cases hv : v ∈ A
    · simp [B, hv, show v ∉ N from disjoint_left.1 hn hv]
    · by_cases hN : v ∈ N <;> simp [B, hv, hN]
  rw [he] at hcut
  exact h.not_ge hcut

/-- The triangle-deletion alternative of Proposition 4.3 fails in a
simple graph of minimum degree six. -/
theorem nonplanar_after_removing_three_edges [Finite V] {D : ArrangementProjection}
    (ext : HighTangleExternalInputs D) {H : SimpleGraph V}
    (hn : 3 ≤ order V) (hmin : MinDegree G 6) (h : edgeCount G ≤ edgeCount H + 3) :
    ¬ IsPlanar H := by
  intro hH
  have hedge := (ext.Euler H hn hH).1
  have hdegree := edges_ge_of_minDegree hmin
  omega

/-- A six-clique minor whose bags all see the apex extends to a seven-clique
minor while preserving the six original bags. -/
theorem k7_minor_of_labelled_k6 (M : MinorModel (clique 6) G) (a : V)
    (hout : ∀ i, a ∉ M.bag i)
    (hsee : ∀ i, ∃ v ∈ M.bag i, G.Adj a v) :
    HasK7Minor G := by
  let root : Fin 1 ↪ V := ⟨fun _ => a, fun _ _ _ => Subsingleton.elim _ _⟩
  exact clique_minor_of_common_contacts (s := 0) root Fin.elim0 M
    (fun i => i.elim0) (fun i => i.elim0) (fun _ j => j.elim0) (fun i => i.elim0)
    (fun _ j => hout j) (fun _ j => j.elim0) (fun _ j => hsee j)

end Paper2.HighTangle
