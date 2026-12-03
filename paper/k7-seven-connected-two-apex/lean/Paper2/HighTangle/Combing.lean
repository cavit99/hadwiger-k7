module

public import Paper2.HighTangle.AnnulusObstruction
public import Paper2.HighTangle.DiscRouting

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

/-- A partially embedded graph with a railed annulus. The two complementary
parts attach to the compass on its respective boundary cycles. -/
structure RailedAnnulus {V : Type} (G : SimpleGraph V) (p q : ℕ) where
  rings_ge : 3 ≤ p
  rails_ge : 3 ≤ q
  rings_odd : Odd p
  compass : G.Subgraph
  exterior : G.Subgraph
  interiorPart : G.Subgraph
  covers : exterior ⊔ compass ⊔ interiorPart = ⊤
  shores_disjoint : Disjoint exterior.verts interiorPart.verts
  drawing : PlaneEmbedding compass.spanningCoe compass.verts
  base : Fin p → V
  ring : ∀ i, G.Walk (base i) (base i)
  ring_cycle : ∀ i, (ring i).IsCycle
  ring_embedded : ∀ i, (ring i).toSubgraph ≤ compass
  ring_disjoint : Pairwise fun i j => Disjoint (ring i).toSubgraph.verts (ring j).toSubgraph.verts
  nested : ∀ i j, i < j →
    closedInner (drawing.cycleImage (ring j).support.dropLast) ⊆
      inner (drawing.cycleImage (ring i).support.dropLast)
  within : drawing.U ⊆
    closedInner (drawing.cycleImage (ring ⟨0, by omega⟩).support.dropLast) \
      inner (drawing.cycleImage (ring ⟨p - 1, by omega⟩).support.dropLast)
  exterior_contact : exterior.verts ∩ compass.verts = (ring ⟨0, by omega⟩).toSubgraph.verts
  interior_contact : interiorPart.verts ∩ compass.verts = (ring ⟨p - 1, by omega⟩).toSubgraph.verts
  start : Fin q → V
  finish : Fin q → V
  rail : ∀ i, G.Walk (start i) (finish i)
  rail_path : ∀ i, (rail i).IsPath
  rail_embedded : ∀ i, (rail i).toSubgraph ≤ compass
  rail_disjoint : Pairwise fun i j => Disjoint (rail i).toSubgraph.verts (rail j).toSubgraph.verts
  segment : ∀ i j, ∃ (u v : V) (Q : G.Walk u v),
    Q.IsPath ∧ Q.toSubgraph = (ring i).toSubgraph ⊓ (rail j).toSubgraph

/-- The drawn portion of a host subgraph in the compass. -/
def RailedAnnulus.image {V : Type} {G : SimpleGraph V} {p q : ℕ}
    (A : RailedAnnulus G p q) (B : G.Subgraph) : Set ℂ :=
  A.drawing.pt '' (B.verts ∩ A.compass.verts) ∪
    ⋃ u, ⋃ v, ⋃ (_ : B.Adj u v ∧ A.compass.Adj u v), A.drawing.line u v

/-- The closed belt bounded by the first and last of the five middle rings. -/
def RailedAnnulus.middleFive {V : Type} {G : SimpleGraph V} {p q : ℕ}
    (A : RailedAnnulus G p q) (hp : 5 ≤ p) : Set ℂ :=
  closedInner (A.drawing.cycleImage (A.ring ⟨p / 2 - 2, by omega⟩).support.dropLast) \
    inner (A.drawing.cycleImage (A.ring ⟨p / 2 + 2, by omega⟩).support.dropLast)

def SourceLinkage.carrier {V : Type} {G : SimpleGraph V} {X Y : Set V}
    (P : SourceLinkage G X Y) : G.Subgraph :=
  ⨆ i, (P.walk i).toSubgraph

/-- Golovach–Stamoulis–Thilikos, *Combing a Linkage in an Annulus*,
Corollary 1 (arXiv:2207.04798, p. 13), with belt width five and with all
rails permitted. The two constants are the lower bounds on the ring
count and rail count, including the requirement that the rail count
strictly exceed the unique-linkage bound. -/
def GST2022_middleFive : Prop :=
  ∀ k : ℕ, ∃ (p₀ q₀ : ℕ) (hmin : 5 ≤ p₀), 3 ≤ q₀ ∧
    ∀ {V : Type} [Finite V] {G : SimpleGraph V} {p q : ℕ}
      (hp : p₀ ≤ p) (_ : q₀ ≤ q) (A : RailedAnnulus G p q)
      {X Y : Set V} (L : SourceLinkage G X Y),
      X.ncard ≤ k → Disjoint X Y → Disjoint (X ∪ Y) A.compass.verts →
      ∃ R : SourceLinkage G X Y, R.finish = L.finish ∧
        R.carrier.verts \ A.compass.verts ⊆ L.carrier.verts \ A.compass.verts ∧
        R.carrier.edgeSet \ A.compass.edgeSet ⊆ L.carrier.edgeSet \ A.compass.edgeSet ∧
        A.image R.carrier ∩ A.middleFive (hmin.trans hp) ⊆ ⋃ i, A.image (A.rail i).toSubgraph

end Paper2.HighTangle
