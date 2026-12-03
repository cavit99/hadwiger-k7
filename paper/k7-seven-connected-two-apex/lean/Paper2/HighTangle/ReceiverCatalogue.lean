module

public import Paper2.HighTangle.ReceiverOverlay

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25

/-- A receiver template with marked slots has a polygonal registration
in the specified disc. Unused slots carry no constraint on the drawing. -/
def HasPolygonalRegistration {n q : ℕ} (A : Set ℂ) (slot : Fin q → ℂ)
    (H : SimpleGraph (Fin n)) (ports : Fin q → Option (Fin n)) : Prop :=
  ∃ d : PlaneEmbedding H univ, d.U ⊆ A ∧
    (∀ u v, H.Adj u v →
      ∃ pieces : Finset (ℂ × ℂ), d.line u v = ⋃ p ∈ pieces, segment ℝ p.1 p.2) ∧
    ∀ i v, ports i = some v → d.pt v = slot i

/-- One finite plane receiver contains every feasibly registered graph
up to the given vertex bound, with each registration realised at its
specified slots. Choose one drawing for each feasible graph and partial
slot assignment, then overlay this finite family. -/
theorem receiver_for_bounded_polygonal_templates {q : ℕ} (N : ℕ) (A : Set ℂ)
    (slot : Fin q → ℂ) :
    ∃ (W : Set ℂ) (K : SimpleGraph W) (d : PlaneEmbedding K univ),
      W.Finite ∧ d.U ⊆ A ∧
      ∀ n ≤ N, ∀ (H : SimpleGraph (Fin n)) (ports : Fin q → Option (Fin n)),
        HasPolygonalRegistration A slot H ports →
        ∃ S : TemplateSubdivision H K, ∀ i v, ports i = some v → d.pt (S.vertex v) = slot i := by
  classical
  let Entries := Σ n : Fin (N + 1), SimpleGraph (Fin n.val) × (Fin q → Option (Fin n.val))
  let I := {e : Entries // HasPolygonalRegistration A slot e.2.1 e.2.2}
  let U (i : I) := Fin i.val.1.val
  let H₀ (i : I) : SimpleGraph (U i) := i.val.2.1
  let : ∀ i, Finite (U i) := fun _ => inferInstanceAs (Finite (Fin _))
  let : ∀ i, LinearOrder (U i) := fun _ => inferInstanceAs (LinearOrder (Fin _))
  choose D hA poly mark using fun i : I => i.2
  obtain ⟨W, K, d, hW, hd, sub⟩ := receiver_overlay_polygonal_templates U H₀ D A hA poly
  refine ⟨W, K, d, hW, hd, ?_⟩
  intro n hn H ports feasible
  let i : I := ⟨⟨⟨n, Nat.lt_succ_of_le hn⟩, H, ports⟩, feasible⟩
  obtain ⟨S, hS⟩ := sub i
  exact ⟨S, fun j v hj => (hS v).trans (mark i j v hj)⟩

end Paper2.HighTangle
