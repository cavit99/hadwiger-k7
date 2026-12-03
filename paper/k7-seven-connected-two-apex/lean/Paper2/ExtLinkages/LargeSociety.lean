module

public import Paper2.Basic
public import GraphMinor.GM09.Defs
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section4b
import GraphMinor.GM09.Section10e

/-! The general-graph society predicates used by the high-tangle interface
for KNTWlarge Theorems 11.1 and 11.2. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set GraphMinor GraphMinor.GM09 Graph

variable {V E : Type}

def IsPlanarTruncation (S U : Society V E) (N : Neighborhood V E) : Prop :=
  U.G ≤ S.G ∧ N.G ≤ S.G ∧ subgraphUnion S.G U.G N.G = S.G ∧
    N.Ω = S.Ω ∧ N.Ω₀ = U.Ω ∧ V(U.G) ∩ V(N.G) = U.Ω.bar ∧ N.IsRural

def IsNestedSociety (S : Society V E) (s : ℕ) : Prop :=
  ∃ U N, IsPlanarTruncation S U N ∧
    ∃ (P : Presentation N) (C : Fin s → Graph V E),
      Surface.IsClosedDisc P.Δ₀ ∧ N.IsNest P C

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

def HasSeparatedDoublecross (S : Society V E) : Prop :=
  ∃ (u v : Fin 4 → V) (P : Fin 4 → Graph V E) (Q : Graph V E) (a b : V),
    (let L := [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3]
     S.Ω.IsClockwiseSeq L ∨ S.Ω.IsClockwiseSeq L.reverse) ∧
    (∀ i, IsBump S (P i) (u i) (v i)) ∧
    (Pairwise fun i j => Disjoint V(P i) V(P j)) ∧
    IsGraphPathWithEnds S.G Q a b ∧
    a ∈ (V(P 0) ∪ closedSocietyInterval S.Ω (v 3) (u 1)) \ {u 1, v 0, v 3} ∧
    b ∈ (V(P 2) ∪ closedSocietyInterval S.Ω (v 1) (u 3)) \ {v 1, v 2, u 3} ∧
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

/-- Shared edges may be assigned to the annulus, keeping the graph and
boundary of the annulus intact. -/
theorem IsPlanarTruncation.exists_composition {S U : Society V E} {N : Neighborhood V E}
    (h : IsPlanarTruncation S U N) :
    ∃ U' : Society V E, S.IsComposition U' N ∧ U'.Ω = U.Ω := by
  obtain ⟨hU, hN, hunion, hΩ, hΩ₀, hinter, _⟩ := h
  let U' : Society V E :=
    ⟨U.G.deleteEdges E(N.G), U.Ω, U.finite_V, U.finite_E.subset sdiff_subset, U.bar_subset⟩
  have hv : V(U.G) ∪ V(N.G) = V(S.G) :=
    (vertexSet_subgraphUnion S.G U.G N.G).symm.trans (congrArg Graph.vertexSet hunion)
  have he : E(U.G) ∪ E(N.G) = E(S.G) :=
    (edgeSet_subgraphUnion hU hN).symm.trans (congrArg Graph.edgeSet hunion)
  refine ⟨U', ⟨⟨⟨deleteEdges_le.trans hU, hN, hv, ?_, ?_⟩, hΩ ▸ N.bar_subset⟩,
    hΩ, hΩ₀, hinter.symm⟩, rfl⟩
  · change (E(U.G) \ E(N.G)) ∪ E(N.G) = E(S.G)
    rwa [union_comm, union_sdiff_self, union_comm]
  · exact disjoint_sdiff_left

/-- A connector entirely inside the gap between the first two right
ends is accepted by the reversed-order branch of the integration
predicate. The connector can be a single boundary edge. -/
theorem hasSeparatedDoublecross_of_reverse_gap {S : Society V E}
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E} {Q : Graph V E} {a b : V}
    (hcw : S.Ω.IsClockwiseSeq [v 3, v 2, u 3, u 2, v 1, b, a, v 0, u 1, u 0])
    (hP : ∀ i, IsBump S (P i) (u i) (v i))
    (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds S.G Q a b)
    (hQint : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i))) :
    HasSeparatedDoublecross S := by
  let L := [v 3, v 2, u 3, u 2, v 1, b, a, v 0, u 1, u 0]
  have hnd : L.Nodup := hcw.1
  have hne {i j : ℕ} (hi : i < L.length) (hj : j < L.length) (hij : i ≠ j) :
      L[i] ≠ L[j] := fun h => hij ((List.Nodup.getElem_inj_iff hnd).mp h)
  refine ⟨u, v, P, Q, a, b, Or.inr ?_, hP, hd, hQ, ?_, ?_, hQint⟩
  · refine hcw.sublist ?_
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · refine ⟨Or.inr (Or.inr ?_), ?_⟩
    · exact S.Ω.mem_interval_of_lt hcw (i₁ := 0) (i₂ := 6) (i₃ := 8)
        (by decide) (by decide) (by simp)
    · rintro (h | h | h)
      · exact hne (i := 6) (j := 8) (by simp [L]) (by simp [L]) (by decide) h
      · exact hne (i := 6) (j := 7) (by simp [L]) (by simp [L]) (by decide) h
      · exact hne (i := 6) (j := 0) (by simp [L]) (by simp [L]) (by decide) h
  · refine ⟨Or.inr (Or.inr ?_), ?_⟩
    · have hcw' : S.Ω.IsClockwiseSeq ([v 1, b, a, v 0, u 1, u 0] ++ [v 3, v 2, u 3, u 2]) :=
        (show S.Ω.IsClockwiseSeq ([v 3, v 2, u 3, u 2] ++ [v 1, b, a, v 0, u 1, u 0]) from hcw).append_comm
      exact S.Ω.mem_interval_of_lt hcw' (i₁ := 0) (i₂ := 1) (i₃ := 8)
        (by decide) (by decide) (by simp)
    · rintro (h | h | h)
      · exact hne (i := 5) (j := 4) (by simp [L]) (by simp [L]) (by decide) h
      · exact hne (i := 5) (j := 1) (by simp [L]) (by simp [L]) (by decide) h
      · exact hne (i := 5) (j := 2) (by simp [L]) (by simp [L]) (by decide) h

end Paper2.ExtLinkages
