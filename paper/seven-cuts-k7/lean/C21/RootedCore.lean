import C21.Reduction

namespace C21.Graph.RootedSeparation
open C21
variable {G : Graph}

def rootSet (r : Fin 5 ↪ Fin G.n) : Finset (Fin G.n) := Finset.univ.image r

@[simp] theorem mem_roots (r : Fin 5 ↪ Fin G.n) (x : Fin G.n) :
    x ∈ rootSet r ↔ ∃ i, r i = x := by simp [rootSet]

@[simp] theorem roots_card (r : Fin 5 ↪ Fin G.n) : (rootSet r).card = 5 := by
  simp [rootSet,Finset.card_image_of_injective _ r.injective]

/-- The open side A, together with the five labelled roots, is an induced
rooted graph: no nonroot in A has a neighbour outside its closed side. -/
structure Side (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) : Prop where
  disjoint : Disjoint A (rootSet r)
  boundary : G.boundary A ⊆ rootSet r

noncomputable def density (G : Graph) (A : Finset (Fin G.n)) : ℤ :=
  (G.incident A : ℤ) - 4 * (A.card : ℤ)

noncomputable def globalDensity (G : Graph) : ℤ := (G.edges : ℤ) - 4 * (G.n : ℤ)

def Light (G : Graph) (A : Finset (Fin G.n)) : Prop :=
  ∀ Z ⊆ A, (G.boundary Z).card ≤ 4 → density G Z ≤ 0

def rootGraph (G : Graph) (r : Fin 5 ↪ Fin G.n) : SimpleGraph (Fin 5) :=
  G.graph.comap r

noncomputable def edgeCount {V : Type} (H : SimpleGraph V) : ℕ := Nat.card H.edgeSet

theorem edgeCount_finset {V : Type} (H : SimpleGraph V) [Fintype H.edgeSet] :
    edgeCount H = H.edgeFinset.card := by
  rw [edgeCount,Nat.card_eq_fintype_card,SimpleGraph.edgeFinset_card]

noncomputable def missing (G : Graph) (r : Fin 5 ↪ Fin G.n) : ℕ :=
  edgeCount (rootGraph G r)ᶜ

/-- Five roots are prescribed individually, and every bag of the displayed
minor, including any helper bags, stays inside the indicated closed side. -/
structure RootedModel {I : Type} (H : SimpleGraph I) (G : Graph)
    (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)) (slot : Fin 5 → I)
    extends Model H G.graph where
  rooted : ∀ i, bag (slot i) (r i)
  support : ∀ i x, bag i x → x ∈ A ∨ x ∈ rootSet r

def triangleAndEdge : SimpleGraph (Fin 5) where
  Adj i j := i ≠ j ∧ ((i.val < 3) = (j.val < 3))
  symm := by constructor; rintro i j ⟨n,s⟩; exact ⟨n.symm,s.symm⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The labelled target classes from Dvořák, Theorem 4, including the
disjoint triangle and edge exception at density three. -/
noncomputable def Allowed (d : ℤ) (H : SimpleGraph (Fin 5)) : Prop :=
  edgeCount H = 0 ∨ (1 ≤ d ∧ edgeCount H ≤ 1) ∨ (2 ≤ d ∧ edgeCount H ≤ 3) ∨
  (3 ≤ d ∧ edgeCount H ≤ 4 ∧ ¬ Nonempty (H ≃g triangleAndEdge)) ∨
  (4 ≤ d ∧ edgeCount H ≤ 6) ∨ (5 ≤ d ∧ edgeCount H ≤ 8) ∨
  (6 ≤ d ∧ edgeCount H ≤ 9) ∨ 7 ≤ d

def RootedTargets : Prop := ∀ (G : Graph) (r : Fin 5 ↪ Fin G.n) (A : Finset (Fin G.n)),
  Side G r A → Light G A → ∀ H : SimpleGraph (Fin 5), Allowed (density G A) H →
    Nonempty (RootedModel H G r A id)

end C21.Graph.RootedSeparation
