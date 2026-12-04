module

public import Paper2.ExtLinkages.LargeSociety
public import Paper2.CylinderGrids
public import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Section10e
import GraphMinor.HP25.Gap43
import Mathlib.Data.List.FinRange

/-!
# The reversed-order separated doublecross

For any depth `s`, draw a cylinder with `s + 2` rings and ten rails.
Take the outside ring as the society boundary, in clockwise order
`9, 8, …, 0`. Add the four chords `02, 15, 68, 79` on the innermost
ring. The rural neighbourhood is the cylinder itself, with the two
extreme rings as its cuffs. The inner truncation consists of the inner
cuff vertices and the four chords. The other `s` rings give the nest.

The first four paths each follow a rail inwards, use their chord, and
follow another rail outwards. In the labels of the integration
predicate, `u = (0,1,6,7)` and `v = (2,5,8,9)`. The fifth path is the
outer ring edge `34`. Both extra feet are between `v 1` and `v 0` in the
clockwise order. The current intervals for the reversed-order case
accept these two feet. The Lean theorem below verifies this predicate
for every length of the cylinder.

The graph has no `K₆` minor. For the written proof, use a plane diagram
on the sphere with the four chords on one side of the inner cuff and
the rest of the cylinder on the other. Draw the first pair of chords
with one crossing, with `02` over `15`. Draw the second pair in a
disjoint patch, with `79` over `68`. Apart from the two crossings the
diagram is embedded.

For two vertex-disjoint cycles the number of crossings between the
components is even. If there are two such crossings, each cycle uses
one chord from each pair. Cutting the cycles at the four chords leaves
four disjoint paths on the cylinder side of the cuff. The paths match
the two ordered blocks of four terminals in reverse order. Indeed,
any other bijection has two paths with alternating ends on the
boundary of that disc. In particular `02` and `79` belong to the same
cycle. One component is thus over at both crossings. Computing the
linking number using the overcrossings of the other component gives
zero. The linking number is also zero when there are no crossings
between the components.

If the graph had a `K₆` minor, keep a tree in each branch set and one
contact edge for each adjacency and contract the trees in disjoint
regular neighbourhoods. A pair of disjoint cycles of the embedded
`K₆` lifts through these trees with its linking number preserved.
This contradicts Conway and Gordon's Theorem 1, which gives two
disjoint cycles with odd linking number in every spatial embedding
of `K₆` (https://doi.org/10.1002/jgt.3190070410).

Thus the exact integration statement is false even if the connector
is required to have distinct ends. For the usual separated geometry,
the two intervals must follow the orientation chosen for the list of
eight ends.
-/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09

/-- The cylinder with the two consecutive crosses, with two spare
columns between the first pair's right ends. -/
def reversedDoublecrossGraph (s : ℕ) : SimpleGraph (CylinderCoordinate (s + 2) 10) :=
  ringGrid (s + 2) 10 ⊔ fromEdgeSet
    {s(toLex (0, 0), toLex (0, 2)), s(toLex (0, 1), toLex (0, 5)),
      s(toLex (0, 6), toLex (0, 8)), s(toLex (0, 7), toLex (0, 9))}

/-- The outer endpoint of a rail in the counterexample. -/
def reversedDoublecrossOuterVertex (s : ℕ) (i : Fin 10) : CylinderCoordinate (s + 2) 10 :=
  toLex (Fin.last (s + 1), i)

/-- The clockwise boundary list in the counterexample. -/
def reversedDoublecrossOuterOrder (s : ℕ) : List (CylinderCoordinate (s + 2) 10) :=
  (List.finRange 10).reverse.map (reversedDoublecrossOuterVertex s)

theorem reversedDoublecrossOuterOrder_nodup (s : ℕ) : (reversedDoublecrossOuterOrder s).Nodup := by
  apply List.Nodup.map
  · intro i j h
    exact congrArg (fun k => (ofLex k).2) h
  · exact List.nodup_reverse.mpr (List.nodup_finRange 10)

/-- The boundary order of the cylinder with the two consecutive crosses. -/
noncomputable def reversedDoublecrossSociety (s : ℕ) :
    Society (CylinderCoordinate (s + 2) 10) (Sym2 (CylinderCoordinate (s + 2) 10)) where
  G := Graph.ofSimpleGraph (reversedDoublecrossGraph s)
  Ω := CyclicPerm.ofNodupList (reversedDoublecrossOuterOrder s)
    (reversedDoublecrossOuterOrder_nodup s) (by simp [reversedDoublecrossOuterOrder])
  finite_V := Set.toFinite _
  finite_E := Set.toFinite _
  bar_subset := subset_univ _

private abbrev outerVertex := reversedDoublecrossOuterVertex
private abbrev outerOrder := reversedDoublecrossOuterOrder

private theorem outerOrder_clockwise (s : ℕ) :
    (reversedDoublecrossSociety s).Ω.IsClockwiseSeq (outerOrder s) := by
  have h := CyclicPerm.ofNodupList_isClockwiseSeq_prefix (L₂ := [])
    (by simpa using reversedDoublecrossOuterOrder_nodup s)
    (by simp [reversedDoublecrossOuterOrder])
  simpa only [List.append_nil, reversedDoublecrossSociety] using h

private theorem mem_boundary {s : ℕ} (x : CylinderCoordinate (s + 2) 10) :
    x ∈ (reversedDoublecrossSociety s).Ω.bar ↔ (ofLex x).1 = Fin.last (s + 1) := by
  change x ∈ outerOrder s ↔ _
  simp only [reversedDoublecrossOuterOrder, List.mem_map, List.mem_reverse, List.mem_finRange, true_and]
  constructor
  · rintro ⟨i, rfl⟩
    rfl
  · intro hx
    exact ⟨(ofLex x).2, ofLex.injective (Prod.ext hx.symm rfl)⟩

private def railVertices (s : ℕ) (i : Fin 10) : List (CylinderCoordinate (s + 2) 10) :=
  List.ofFn (fun j => toLex (j, i))

private theorem mem_railVertices {s : ℕ} {i : Fin 10} {x : CylinderCoordinate (s + 2) 10} :
    x ∈ railVertices s i ↔ (ofLex x).2 = i := by
  unfold railVertices
  rw [List.mem_ofFn]
  constructor
  · rintro ⟨j, rfl⟩
    rfl
  · intro h
    exact ⟨(ofLex x).1, ofLex.injective (Prod.ext rfl h.symm)⟩

private theorem rail_chain (s : ℕ) (i : Fin 10) :
    (railVertices s i).IsChain (reversedDoublecrossGraph s).Adj := by
  rw [List.isChain_iff_getElem]
  intro n hn
  unfold railVertices at hn ⊢
  rw [List.getElem_ofFn, List.getElem_ofFn]
  exact Or.inl (Or.inr ⟨rfl, Or.inl rfl⟩)

private theorem rail_nodup (s : ℕ) (i : Fin 10) : (railVertices s i).Nodup :=
  List.nodup_ofFn_ofInjective (fun _ _ h => congrArg (fun x => (ofLex x).1) h)

private theorem rail_ne_nil (s : ℕ) (i : Fin 10) : railVertices s i ≠ [] := by
  simp [railVertices]

private theorem rail_head (s : ℕ) (i : Fin 10) : (railVertices s i).head? = some (toLex (0, i)) := by
  simp [railVertices, List.ofFn_succ]

private theorem rail_last (s : ℕ) (i : Fin 10) :
    (railVertices s i).getLast? = some (outerVertex s i) := by
  rw [List.getLast?_eq_some_getLast (rail_ne_nil s i)]
  exact congrArg some (List.getLast_ofFn_succ (fun j : Fin (s + 2) => toLex (j, i)))

private theorem bump_of_chord {s : ℕ} {i j : Fin 10} (hij : i ≠ j)
    (hc : (reversedDoublecrossGraph s).Adj (toLex (0, i)) (toLex (0, j))) :
    ∃ P, IsBump (reversedDoublecrossSociety s) P (outerVertex s i) (outerVertex s j) ∧
      V(P) = {x | (ofLex x).2 ∈ ({i, j} : Set (Fin 10))} := by
  let l := (railVertices s i).reverse ++ railVertices s j
  have hn : l ≠ [] := by simp [l, rail_ne_nil]
  have hl : l.IsChain (reversedDoublecrossGraph s).Adj := by
    apply List.isChain_append.mpr
    refine ⟨List.isChain_reverse.mpr ((rail_chain s i).imp (fun _ _ h => h.symm)), rail_chain s j, ?_⟩
    rw [← List.head?_reverse, List.reverse_reverse, rail_head, rail_head]
    rintro a ha b hb
    rcases Option.mem_some_iff.mp ha with rfl
    rcases Option.mem_some_iff.mp hb with rfl
    exact hc
  have hnd : l.Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.nodup_reverse.mpr (rail_nodup s i), rail_nodup s j, ?_⟩
    intro x hx y hy h
    subst y
    exact hij ((mem_railVertices.mp (List.mem_reverse.mp hx)).symm.trans (mem_railVertices.mp hy))
  have hhead : l.head hn = outerVertex s i := by
    apply Option.some.inj
    rw [← List.head?_eq_some_head hn]
    rw [List.head?_append_of_ne_nil _ (by simpa using rail_ne_nil s i), List.head?_reverse, rail_last]
  have hlast : l.getLast hn = outerVertex s j := by
    apply Option.some.inj
    rw [← List.getLast?_eq_some_getLast hn]
    rw [List.getLast?_append_of_ne_nil _ (rail_ne_nil s j), rail_last]
  obtain ⟨P, hP, hV⟩ := HP25.exists_graphPath (Walk.ofSupport l hn hl)
    (Walk.IsPath.mk' ((Walk.support_ofSupport hn hl).symm ▸ hnd))
  rw [hhead, hlast] at hP
  rw [Walk.support_ofSupport] at hV
  have hset : V(P) = {x | (ofLex x).2 ∈ ({i, j} : Set (Fin 10))} := by
    rw [hV]
    ext x
    simp [l, List.mem_append, mem_railVertices, mem_insert_iff, mem_singleton_iff]
  refine ⟨P, ⟨⟨hP, ?_, (mem_boundary _).mpr rfl, (mem_boundary _).mpr rfl⟩, ?_⟩, hset⟩
  · exact fun h => hij (congrArg (fun x => (ofLex x).2) h)
  · rintro x ⟨hx, hb⟩
    have hr := (mem_boundary x).mp hb
    rw [hset] at hx
    rcases hx with hx | hx
    · exact Or.inl (ofLex.injective (Prod.ext hr hx))
    · exact Or.inr (ofLex.injective (Prod.ext hr hx))

private def leftEnd : Fin 4 → Fin 10 := ![0, 1, 6, 7]
private def rightEnd : Fin 4 → Fin 10 := ![2, 5, 8, 9]

private theorem left_ne_right : ∀ i, leftEnd i ≠ rightEnd i := by decide

private theorem end_sets_disjoint : ∀ i j : Fin 4, i ≠ j → ∀ k : Fin 10,
    (k = leftEnd i ∨ k = rightEnd i) → (k = leftEnd j ∨ k = rightEnd j) → False := by decide

/-- The exact reversed-order predicate accepts the two consecutive
crosses and the single outer ring edge for every cylinder length. -/
theorem reversedDoublecrossSociety_hasSeparatedDoublecross (s : ℕ) :
    HasSeparatedDoublecross (reversedDoublecrossSociety s) := by
  have hchord (i : Fin 4) : (reversedDoublecrossGraph s).Adj (toLex (0, leftEnd i))
      (toLex (0, rightEnd i)) := by
    apply Or.inr
    rw [fromEdgeSet_adj]
    refine ⟨?_, fun e => left_ne_right i (congrArg (fun x => (ofLex x).2) e)⟩
    fin_cases i <;> simp [leftEnd, rightEnd]
  choose P hP hV using fun i => bump_of_chord (left_ne_right i) (hchord i)
  let a := outerVertex s 3
  let b := outerVertex s 4
  have hab : (reversedDoublecrossGraph s).Adj a b :=
    Or.inl (Or.inl ⟨rfl, show (railCycle 10).Adj 3 4 from ⟨by decide, Or.inl (Or.inl rfl)⟩⟩)
  have hpath : hab.toWalk.IsPath := by
    apply Walk.IsPath.mk'
    simpa [Adj.toWalk] using hab.ne
  obtain ⟨Q, hQ, hQV⟩ := HP25.exists_graphPath hab.toWalk hpath
  have hQi : V(Q) \ {a, b} = ∅ := by
    ext x
    simp [hQV, Adj.toWalk]
    tauto
  refine hasSeparatedDoublecross_of_reverse_gap
    (u := outerVertex s ∘ leftEnd) (v := outerVertex s ∘ rightEnd) (a := a) (b := b) ?_
    hP ?_ hQ (hQi ▸ empty_disjoint _)
  · convert outerOrder_clockwise s using 1
    rfl
  · intro i j hij
    rw [hV, hV]
    exact disjoint_left.mpr (fun x hx hy => end_sets_disjoint i j hij (ofLex x).2 hx hy)

/-- The first end of the regression connector is outside the corrected
interval in the reversed orientation. -/
theorem reversedDoublecross_connector_outside_oriented_gap (s : ℕ) :
    reversedDoublecrossOuterVertex s 3 ∉ closedSocietyInterval (reversedDoublecrossSociety s).Ω.reverse
      (reversedDoublecrossOuterVertex s 9) (reversedDoublecrossOuterVertex s 1) := by
  let Ω := (reversedDoublecrossSociety s).Ω
  have h : outerVertex s 3 ∈ Ω.interval (outerVertex s 9) (outerVertex s 1) := by
    exact Ω.mem_interval_of_lt (outerOrder_clockwise s) (i₁ := 0) (i₂ := 6) (i₃ := 8)
      (by decide) (by decide) (by simp [reversedDoublecrossOuterOrder])
  rintro (he | hi)
  · exact h.1.2 he
  · rw [interval_reverse_eq] at hi
    exact Set.disjoint_left.mp (Ω.disjoint_interval_swap _ _) h hi

end Paper2.ExtLinkages
