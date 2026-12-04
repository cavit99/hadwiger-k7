module

public import Paper2.Basic
public import GraphMinor.GM09.Defs

@[expose] public section

namespace Paper2.HighTangle

open Set GraphMinor GraphMinor.GM09 Graph

variable {V E : Type}

/-- A planar truncation in the sense of Kawarabayashi–Norin–Thomas–Wollan
§1, with its complementary rural neighbourhood retained. -/
def IsPlanarTruncation (S U : Society V E) (N : Neighborhood V E) : Prop :=
  U.G ≤ S.G ∧ N.G ≤ S.G ∧ subgraphUnion S.G U.G N.G = S.G ∧
    N.Ω = S.Ω ∧ N.Ω₀ = U.Ω ∧ V(U.G) ∩ V(N.G) = U.Ω.bar ∧ N.IsRural

def IsNestedSociety (S : Society V E) (s : ℕ) : Prop :=
  ∃ U N, IsPlanarTruncation S U N ∧
    ∃ (P : Presentation N) (C : Fin s → Graph V E),
      Surface.IsClosedDisc P.Δ₀ ∧ N.IsNest P C

/-- Keeping the initial segment of a nest preserves the rural presentation. -/
theorem IsNestedSociety.mono {S : Society V E} {r s : ℕ} (h : IsNestedSociety S s)
    (hle : r ≤ s) : IsNestedSociety S r := by
  obtain ⟨U, N, htrunc, P, C, hdisc, hcircuits, hdisj, D, hbd, hcontain, hnest⟩ := h
  let i : Fin r ↪ Fin s := ⟨Fin.castLE hle, Fin.castLE_injective hle⟩
  refine ⟨U, N, htrunc, P, C ∘ i, hdisc, fun j => hcircuits (i j), ?_,
    D ∘ i, fun j => hbd (i j), fun j => hcontain (i j), ?_⟩
  · exact fun j k hne => hdisj (fun he => hne (i.injective he))
  · exact fun j k hjk => hnest (i j) (i k) hjk

def IsCosmopolitan (S : Society V E) (k : ℕ) : Prop :=
  ∀ U N, IsPlanarTruncation S U N →
    k ≤ {v ∈ U.Ω.bar | 2 ≤ {w | U.G.Adj v w}.ncard}.ncard

def IsNearlyRural (S : Society V E) : Prop :=
  ∃ v ∈ V(S.G), ∃ U : Society V E, U.G = deleteVertices S.G {v} ∧
    S.Ω.IsRestriction {v}ᶜ U.Ω ∧ U.IsRuralSociety

def IsBump (S : Society V E) (P : Graph V E) (a b : V) : Prop :=
  S.IsOmegaPathWithEnds P a b ∧ V(P) ∩ S.Ω.bar ⊆ {a, b}

def closedSocietyInterval (Ω : CyclicPerm V) (a b : V) : Set V :=
  {a, b} ∪ Ω.interval a b

def HasThreeCrossedPaths (S : Society V E) : Prop :=
  ∃ (u v : Fin 3 → V) (P : Fin 3 → Graph V E),
    S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 0, v 1, v 2] ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    Pairwise fun i j => Disjoint V(P i) V(P j)

def HasGridlet (S : Society V E) : Prop :=
  ∃ (u v : Fin 4 → V) (P : Fin 4 → Graph V E),
    (S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, u 3, v 0, v 3, v 2] ∨
      S.Ω.IsClockwiseSeq [u 0, u 1, u 2, u 3, v 1, v 0, v 3, v 2] ∨
      (v 1 = u 3 ∧ S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, v 0, v 3, v 2])) ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    ∀ i j, i ≠ j → ∀ w ∈ V(P i) ∩ V(P j),
      w = v 1 ∧ w = u 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))

/-- The order of the toes and both connector intervals are read in a
single choice of orientation of the society boundary. -/
def HasSeparatedDoublecross (S : Society V E) : Prop :=
  ∃ (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (Q : Graph V E) (a b : V) (Ω : CyclicPerm V),
    (Ω = S.Ω ∨ Ω = S.Ω.reverse) ∧
    Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    (Pairwise fun i j => Disjoint V(P i) V(P j)) ∧
    IsGraphPathWithEnds S.G Q a b ∧
    a ∈ (V(P 0) ∪ closedSocietyInterval Ω (v 3) (u 1)) \ {u 1, v 0, v 3} ∧
    b ∈ (V(P 2) ∪ closedSocietyInterval Ω (v 1) (u 3)) \ {v 1, v 2, u 3} ∧
    Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))

open Classical in
def IsTurtleNeck (S : Society V E) (u v : V) (L : Graph V E) (Z : Set V) : Prop :=
  (IsBump S L u v ∧ Z = ∅) ∨
    ∃ (x y : V) (P Q : Graph V E),
      x ∈ closedSocietyInterval S.Ω u v ∧ y ∈ closedSocietyInterval S.Ω u v ∧
      IsBump S P u x ∧ IsBump S Q v y ∧
      V(P) ∩ V(Q) ⊆ ({u, x} : Set V) ∩ {v, y} ∧ L = subgraphUnion S.G P Q ∧
      Z = (if x = y then {x}
        else if S.Ω.IsClockwise3 u x y ∨ x = u ∨ y = v then closedSocietyInterval S.Ω x y
        else closedSocietyInterval S.Ω y x)

def HasTurtle (S : Society V E) : Prop :=
  ∃ (u v : Fin 3 → V) (P : Fin 2 → Graph V E) (L : Graph V E) (Z : Set V)
    (a b : Fin 2 → V) (Q : Fin 2 → Graph V E),
    S.Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, v 2] ∧
    IsBump S (P 0) (u 0) (v 0) ∧ IsBump S (P 1) (u 1) (v 1) ∧
    IsTurtleNeck S (u 2) (v 2) L Z ∧ Disjoint V(P 0) V(P 1) ∧
    Disjoint V(P 0) V(L) ∧ Disjoint V(P 1) V(L) ∧ b 0 ≠ b 1 ∧
    (∀ j, b j ∈ (V(P 0) ∪ V(P 1) ∪ closedSocietyInterval S.Ω (v 2) (u 2)) \ {u 2, v 2}) ∧
    ¬ ({b 0, b 1} : Set V) ⊆ V(P 0) ∪ closedSocietyInterval S.Ω (v 2) (u 0) ∧
    ¬ ({b 0, b 1} : Set V) ⊆ V(P 1) ∪ closedSocietyInterval S.Ω (v 1) (u 2) ∧
    (∀ i, a i ∈ S.Ω.interval (u 2) (v 2) \ Z ∧ IsGraphPathWithEnds S.G (Q i) (a i) (b i) ∧
      Disjoint (V(Q i) \ {a i, b i}) (V(P 0) ∪ V(P 1) ∪ V(L) ∪ S.Ω.bar))

def HasSocietyObstruction (S : Society V E) : Prop :=
  HasTurtle S ∨ HasThreeCrossedPaths S ∨ HasGridlet S ∨ HasSeparatedDoublecross S

/-- The simple-graph form of Kawarabayashi–Norin–Thomas–Wollan, Theorem 1.8
of *K₆ minors in large 6-connected graphs*. A nest of depth `2 * s + 1`
supplies a nest of depth `s` in the obstruction outcome. -/
def KNTWlarge_1_8 : Prop :=
  ∀ s : ℕ, 25 ≤ s → ∃ k : ℕ, 1 ≤ k ∧ ∀ {V E : Type} (S : Society V E),
    S.G.Simple → S.IsKConnected 6 → IsCosmopolitan S k → IsNestedSociety S (2 * s + 1) →
    IsNearlyRural S ∨
      (∃ (C : Graph V E) (U : Society V E), IsTriangle S.G C ∧
        U.G = S.G.deleteEdges E(C) ∧ U.Ω = S.Ω ∧ U.IsRuralSociety) ∨
      ∃ U N, IsPlanarTruncation S U N ∧ IsNestedSociety U s ∧ HasSocietyObstruction U

/-- Kawarabayashi–Norin–Thomas–Wollan, Theorems 11.1 and 11.2, with a common
nesting threshold for the four obstructions in §1 (authors' copy, pp. 44–45).
The output model uses the underlying simple graph. -/
def KNTWlarge_11_1_11_2 : Prop :=
  ∃ L : ℕ, 1 ≤ L ∧ ∀ {V E : Type} (S : Society V E),
    IsNestedSociety S L → HasSocietyObstruction S → IsMinor (clique 6) S.G.toSimpleGraph

end Paper2.HighTangle
