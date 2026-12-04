module


public import GraphMinor.GM10.TreeWidth
public import GraphMinor.HP25.Web
public import GraphMinor.Minor.Model
public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex

/-! The graph predicates used in the introduction and in the width split. -/

@[expose] public section

namespace Paper2

open SimpleGraph
open GraphMinor

variable {V W : Type}

noncomputable abbrev order (V : Type) : ℕ := Nat.card V

def delete (G : SimpleGraph V) (S : Set V) : SimpleGraph ↥Sᶜ :=
  G.induce Sᶜ

def IsPlanar (G : SimpleGraph V) : Prop :=
  Nonempty (HP25.PlaneEmbedding G Set.univ)

def IsTriangulation (G : SimpleGraph V) : Prop :=
  ∃ d : HP25.PlaneEmbedding G Set.univ, ∀ f ∈ d.faces,
    ∃ a b c, HP25.IsTriangleOn G Set.univ a b c ∧ frontier f = d.cycleImage [a, b, c]

def IsKApex [Finite V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  ∃ S : Set V, S.ncard ≤ k ∧ IsPlanar (delete G S)

abbrev IsTwoApex [Finite V] (G : SimpleGraph V) := IsKApex 2 G

/-- The separation formulation of vertex connectivity. -/
def IsKConnected [Finite V] (k : ℕ) (G : SimpleGraph V) : Prop :=
  k < order V ∧ ∀ A B : Set V, A.Nonempty → B.Nonempty → Disjoint A B →
    (∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) → k ≤ (A ∪ B)ᶜ.ncard

abbrev IsSevenConnected [Finite V] (G : SimpleGraph V) := IsKConnected 7 G

/-- The order of the host is finite in all applications. Each contact uses a host edge. -/
structure MinorModel (H : SimpleGraph W) (G : SimpleGraph V) where
  bag : W → Set V
  connected : ∀ i, (G.induce (bag i)).Connected
  disjoint : Pairwise (fun i j => Disjoint (bag i) (bag j))
  contact : ∀ ⦃i j⦄, H.Adj i j → ∃ x ∈ bag i, ∃ y ∈ bag j, G.Adj x y

def IsMinor (H : SimpleGraph W) (G : SimpleGraph V) : Prop := Nonempty (MinorModel H G)

abbrev clique (k : ℕ) : SimpleGraph (Fin k) := ⊤

abbrev HasK7Minor (G : SimpleGraph V) := IsMinor (clique 7) G

def asHypergraph [Finite V] (G : SimpleGraph V) : Hypergraph V (Sym2 V) :=
  Hypergraph.ofGraph (Graph.ofSimpleGraph G) Set.finite_univ (Set.toFinite _)

noncomputable def Treewidth [Finite V] (G : SimpleGraph V) : ℤ :=
  GM10.treeWidth (asHypergraph G)

def HasTangle [Finite V] (G : SimpleGraph V) (θ : ℕ) : Prop :=
  ∃ T, GM10.IsTangle (asHypergraph G) θ T

theorem hasTangle_of_treewidth [Finite V] {G : SimpleGraph V} {θ : ℕ}
    (hθ : 1 ≤ θ) (h : (3 * θ : ℤ) ≤ Treewidth G) : HasTangle G θ := by
  apply GM10.exists_isTangle_of_le_tangleNumber hθ
  have hw := (GM10.theorem_5_2_proof (asHypergraph G)).2
  unfold Treewidth GM10.treeWidth at h
  omega

/-- The vertex form of a linear decomposition. Edges can be allocated to any
section containing both endpoints. -/
structure LinearDecomp (G : SimpleGraph V) (m : ℕ) where
  bag : Fin (m + 1) → Set V
  covers : ⋃ i, bag i = Set.univ
  edge_bag : ∀ ⦃u v⦄, G.Adj u v → ∃ i, u ∈ bag i ∧ v ∈ bag i
  interval : ∀ ⦃i j k⦄, i ≤ j → j ≤ k → bag i ∩ bag k ⊆ bag j

def LinearDecomp.portal {G : SimpleGraph V} {m : ℕ}
    (D : LinearDecomp G m) (i : Fin m) : Set V := D.bag i.castSucc ∩ D.bag i.succ

noncomputable def edgeCount (G : SimpleGraph V) : ℕ := G.edgeSet.ncard

noncomputable def degree (G : SimpleGraph V) (v : V) : ℕ := (G.neighborSet v).ncard

def MinDegree (G : SimpleGraph V) (d : ℕ) : Prop := ∀ v, d ≤ degree G v

/-- Every proper minor admits a six-colouring. -/
def MinorMinimalNonSixColourable (G : SimpleGraph V) : Prop :=
  ¬ G.Colorable 6 ∧ ∀ {m} (H : SimpleGraph (Fin m)), IsMinor H G →
    IsEmpty (H ≃g G) → H.Colorable 6

end Paper2
