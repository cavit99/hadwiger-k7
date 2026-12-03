module

public import Paper2.Basic
public import Paper2.Homogenisation
public import Paper2.BridgeNormalisation
public import Paper2.CapSociety
public import Paper2.DiscBlocks
public import Paper2.OrdinaryPinwheel

@[expose] public section

namespace Paper2

open SimpleGraph

/-- Literature inputs used by the introduction. The manuscript's own
structural theorems are passed separately as `PaperObligations`. -/
structure ExternalInputs : Prop where
  /-- Euler's planar edge bound and its triangulation equality case. -/
  Euler :
    ∀ {V : Type} [Finite V] (G : SimpleGraph V), 3 ≤ order V → IsPlanar G →
      edgeCount G ≤ 3 * order V - 6 ∧
        (edgeCount G = 3 * order V - 6 ↔ IsTriangulation G)
  /-- The planar direction of Wagner's complete-minor exclusion. -/
  Wagner1937 :
    ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → ¬ IsMinor (clique 5) G
  /-- Robertson–Sanders–Seymour–Thomas, the Four Colour Theorem. -/
  RSST1997 :
    ∀ {V : Type} [Finite V] (G : SimpleGraph V), IsPlanar G → G.Colorable 4
  /-- Mader, Satz 6, specialised to seven colours and proper-minor minimality. -/
  Mader1968b :
    ∀ {n} (G : SimpleGraph (Fin n)), G.Colorable 7 →
      MinorMinimalNonSixColourable G → IsEmpty (G ≃g clique 7) → IsSevenConnected G
  /-- Kawarabayashi–Norine–Thomas–Wollan, consecutive record unions. -/
  KNTWbdtw : KNTWbdtw_3_4
  /-- The disjoint-path rerouting and pocket conclusion of Lemma 2.1. -/
  KNTWbdtw_2_1 : Paper2.KNTWbdtw_2_1
  /-- The disc and cylinder drawing alternatives from Lemmas 2.3 and 2.4. -/
  KNTWbdtw_2_3 : Paper2.KNTWbdtw_2_3
  KNTWbdtw_2_4 : Paper2.KNTWbdtw_2_4
  /-- The exterior society's rural-or-cross alternative (Theorem 2.5). -/
  KNTWbdtw_2_5 : Paper2.KNTWbdtw_2_5
  /-- The disc order bound with interior deficiency at most five (Theorem 7.3). -/
  KNTWbdtw_7_3 : Paper2.KNTWbdtw_7_3
  /-- Norin–Thomas (10.2), two hubs. -/
  NT2016 : OrdinaryPinwheel.NT2016_10_2
  /-- Mader's extremal bound for a complete minor of order seven. -/
  Mader1968a :
    ∀ {n} (G : SimpleGraph (Fin n)), 5 ≤ n → ¬ HasK7Minor G → edgeCount G ≤ 5 * n - 15

end Paper2
