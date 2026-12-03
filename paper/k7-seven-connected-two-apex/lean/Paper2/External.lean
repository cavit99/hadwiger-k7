module

public import Paper2.Basic
public import Paper2.Homogenisation
public import Paper2.BridgeNormalisation
public import Paper2.CapSociety
public import Paper2.DiscBlocks
public import Paper2.OrdinaryPinwheel
public import Paper2.CylinderGrids

@[expose] public section

namespace Paper2

open SimpleGraph

/-- The bipartite planar edge inequality from Euler's formula. -/
def BipartiteEulerBound : Prop :=
  ∀ {W : Type} [Finite W] (J : SimpleGraph W), 3 ≤ order W → IsPlanar J → J.Colorable 2 →
    edgeCount J ≤ 2 * order W - 4

/-- Euler’s planar edge bound and its triangulation equality case. -/
def PlanarEulerBound : Prop :=
  ∀ {V : Type} [Finite V] (G : SimpleGraph V), 3 ≤ order V → IsPlanar G →
      edgeCount G ≤ 3 * order V - 6 ∧
        (edgeCount G = 3 * order V - 6 ↔ IsTriangulation G)

/-- Literature inputs used in the bounded-treewidth proof. -/
structure BoundedTwExternalInputs : Prop where
  Euler : PlanarEulerBound
  /-- The bipartite form of Euler's planar edge bound. -/
  EulerBipartite : BipartiteEulerBound
  /-- The planar direction of Wagner's complete-minor exclusion. -/
  Wagner1937 :
    ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → ¬ IsMinor (clique 5) G
  /-- Kawarabayashi–Norine–Thomas–Wollan, consecutive record unions. -/
  KNTWbdtw : KNTWbdtw_3_4
  /-- The disjoint-path rerouting and pocket conclusion of Lemma 2.1. -/
  KNTWbdtw_2_1 : Paper2.KNTWbdtw_2_1
  /-- The disc and cylinder drawing alternatives from Lemmas 2.3 and 2.4. -/
  KNTWbdtw_2_3 : Paper2.KNTWbdtw_2_3
  KNTWbdtw_2_4 : Paper2.KNTWbdtw_2_4
  /-- The exterior society's rural-or-cross alternative (Theorem 2.5). -/
  KNTWbdtw_2_5 : Paper2.KNTWbdtw_2_5
  /-- The twelve-ring cylinder with two exterior returns (Lemma 4.1). -/
  KNTWbdtw_4_1 : Paper2.KNTWbdtw_4_1
  /-- The disc order bound with interior deficiency at most five (Theorem 7.3). -/
  KNTWbdtw_7_3 : Paper2.KNTWbdtw_7_3
  /-- The double-crossed cylinder (Lemma 8.1). -/
  KNTWbdtw_8_1 : Paper2.KNTWbdtw_8_1
  /-- Norin–Thomas (10.2), two hubs. -/
  NT2016 : OrdinaryPinwheel.NT2016_10_2

/-- Literature inputs used by the introduction. -/
structure ExternalInputs : Prop extends BoundedTwExternalInputs where
  /-- Robertson–Sanders–Seymour–Thomas, the Four Colour Theorem. -/
  RSST1997 :
    ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → G.Colorable 4
  /-- Mader, Satz 6, specialised to seven colours and proper-minor minimality. -/
  Mader1968b :
    ∀ {n} (G : SimpleGraph (Fin n)), G.Colorable 7 →
      MinorMinimalNonSixColourable G → IsEmpty (G ≃g clique 7) → IsSevenConnected G
  /-- Mader’s extremal bound for a complete minor of order seven. -/
  Mader1968a :
    ∀ {n} (G : SimpleGraph (Fin n)), 5 ≤ n → ¬ HasK7Minor G → edgeCount G ≤ 5 * n - 15

instance : Coe ExternalInputs BoundedTwExternalInputs := ⟨ExternalInputs.toBoundedTwExternalInputs⟩

end Paper2
