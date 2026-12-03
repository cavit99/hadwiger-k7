module

public import Paper2.Surfaces.Templates
public import GraphMinor.GM14.Defs
public import GraphMinor.Surface.DiscGrow
import Mathlib.Data.DFinsupp.WellFounded

/-! Drawings with crossings, disk renditions and nests as used in
Thilikos–Wiederrecht, *Killing a Vortex*, §§2.1–3.1. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor SimpleGraph Surface Set
open GraphMinor.GM09

/-- The data in Thilikos–Wiederrecht Definition 11 for a simple graph.
Distinct open edge arcs may intersect in finitely many points. -/
structure TWCrossingDrawing (S : Type) [TopologicalSpace S] {V : Type}
    (G : SimpleGraph V) where
  point : V ↪ S
  line : G.edgeSet → Set S
  ends : ∀ (e : G.edgeSet) {x y : V}, e.val = s(x, y) →
    IsLineWithEnds (line e) (point x) (point y)
  line_vertices : ∀ (e : G.edgeSet) (x : V), point x ∈ line e ↔ x ∈ e.val
  finite_crossings : Pairwise fun e f =>
    ((line e \ range point) ∩ (line f \ range point)).Finite

namespace TWCrossingDrawing

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}

def support (D : TWCrossingDrawing S G) : Set S := range D.point ∪ ⋃ e, D.line e

end TWCrossingDrawing

/-- Thilikos–Wiederrecht Definition 12. Cells are represented by their
closed discs, and the graph of a cell is determined by the drawing. -/
structure TWDecomposition (S : Type) [TopologicalSpace S] {V : Type}
    (G : SimpleGraph V) where
  drawing : TWCrossingDrawing S G
  cells : Set (Set S)
  closedDisc : ∀ Δ ∈ cells, IsClosedDisc Δ
  disjoint_interiors : ∀ ⦃Δ⦄, Δ ∈ cells → ∀ ⦃Γ⦄, Γ ∈ cells →
    Δ ≠ Γ → Disjoint (discInt Δ) (discInt Γ)
  boundary_vertices : ∀ Δ ∈ cells, discBd Δ ∩ drawing.support ⊆ range drawing.point
  meet_vertices : ∀ ⦃Δ⦄, Δ ∈ cells → ∀ ⦃Γ⦄, Γ ∈ cells →
    Δ ≠ Γ → Δ ∩ Γ ⊆ range drawing.point
  edges_in_cells : ∀ e, ∃ Δ ∈ cells, drawing.line e \ range drawing.point ⊆ discInt Δ

namespace TWDecomposition

variable {S V : Type} [TopologicalSpace S] {G : SimpleGraph V}
  (D : TWDecomposition S G)

def nodes : Set V := {v | ∀ Δ ∈ D.cells, D.drawing.point v ∉ discInt Δ}

def discVertices (Δ : Set S) : Set V := D.drawing.point ⁻¹' Δ

def boundary (Δ : Set S) : Set V := D.discVertices (discBd Δ)

def cellVertices (Δ : Set S) : Set V := D.discVertices Δ

def cellEdges (Δ : Set S) : Set G.edgeSet := {e | D.drawing.line e ⊆ Δ}

/-- Thilikos–Wiederrecht Definition 13. -/
def IsVortex (Δ : Set S) : Prop := 4 ≤ (D.boundary Δ).ncard

end TWDecomposition

/-- Thilikos–Wiederrecht Definition 14, using the natural order on a
circle from either orientation. -/
structure TWDiscRendition (S : Type) [TopologicalSpace S] {V : Type}
    (G : SimpleGraph V) (Ω : CyclicPerm V) where
  dec : TWDecomposition S G
  disk : Set S
  isDisc : IsClosedDisc disk
  drawing_le : dec.drawing.support ⊆ disk
  cells_le : ∀ Δ ∈ dec.cells, Δ ⊆ disk
  rim : Ω.bar = dec.boundary disk
  order : GM14.IsNaturalOrderFrom dec.drawing.point Ω (discBd disk)
  rim_nodes : Ω.bar ⊆ dec.nodes
  rim_drawing : discBd disk ∩ dec.drawing.support ⊆ dec.drawing.point '' Ω.bar

variable {V : Type}

/-- Segments and transactions in Thilikos–Wiederrecht §2.1. -/
def twSegment (Ω : CyclicPerm V) (A : Set V) : Prop :=
  A ⊆ Ω.bar ∧ ∀ ⦃a b c d : V⦄, a ∈ A → c ∈ A → b ∉ A → d ∉ A →
    ¬ Ω.IsClockwise4 a b c d

def twWalkVertices {G : SimpleGraph V} {x y : V} (p : G.Walk x y) : Set V :=
  {v | v ∈ p.support}

structure TWLinkage (G : SimpleGraph V) (A B : Set V) (m : ℕ) where
  first : Fin m → V
  last : Fin m → V
  path : ∀ i, G.Walk (first i) (last i)
  isPath : ∀ i, (path i).IsPath
  first_mem : ∀ i, first i ∈ A
  last_mem : ∀ i, last i ∈ B
  disjoint : Pairwise fun i j => Disjoint (twWalkVertices (path i)) (twWalkVertices (path j))

def twDepthAtMost (G : SimpleGraph V) (Ω : CyclicPerm V) (d : ℕ) : Prop :=
  ∀ (A B : Set V), twSegment Ω A → twSegment Ω B → Disjoint A B →
    ∀ (m : ℕ) (L : TWLinkage G A B m), (∀ i,
      twWalkVertices (L.path i) ∩ Ω.bar ⊆ {L.first i, L.last i}) → m ≤ d

namespace TWDecomposition

variable {S : Type} [TopologicalSpace S] {G : SimpleGraph V}
  (D : TWDecomposition S G)

/-- The vortex society in Definition 19, with its cell edges and
geometry-induced cyclic order. -/
def VortexDepthAtMost (Δ : Set S) (d : ℕ) : Prop :=
  ∃ Ω : CyclicPerm (D.cellVertices Δ),
    Ω.bar = Subtype.val ⁻¹' D.boundary Δ ∧
    GM14.IsNaturalOrderFrom (D.drawing.point ∘ Subtype.val) Ω (discBd Δ) ∧
    ∃ H : SimpleGraph (D.cellVertices Δ),
      (∀ x y, H.Adj x y ↔ ∃ e ∈ D.cellEdges Δ, e.val = s(x.val, y.val)) ∧
      twDepthAtMost H Ω d

end TWDecomposition

variable {S : Type} [TopologicalSpace S] {G : SimpleGraph V}

/-- Cylindrical renditions with a distinguished vortex, as in
Thilikos–Wiederrecht Definition 22. The tie-breaker chooses a component
of each two-contact cell boundary after deleting its contacts. -/
structure TWCylindricalRendition (G : SimpleGraph V) (Ω : CyclicPerm V) where
  rendition : TWDiscRendition S G Ω
  vortex : Set S
  vortex_mem : vortex ∈ rendition.dec.cells
  isVortex : rendition.dec.IsVortex vortex
  only_vortex : ∀ Δ ∈ rendition.dec.cells, rendition.dec.IsVortex Δ → Δ = vortex
  tieBreaker : Set S → Set S
  tieBreaker_component : ∀ Δ ∈ rendition.dec.cells,
    (rendition.dec.boundary Δ).ncard = 2 →
    ∃ p ∈ discBd Δ \ rendition.dec.drawing.point '' rendition.dec.boundary Δ,
      tieBreaker Δ = connectedComponentIn
        (discBd Δ \ rendition.dec.drawing.point '' rendition.dec.boundary Δ) p

namespace TWCylindricalRendition

variable {Ω : CyclicPerm V} (R : TWCylindricalRendition (S := S) G Ω)

def support : Set S := R.rendition.dec.drawing.support

def point : V ↪ S := R.rendition.dec.drawing.point

/-- The trace of a grounded cycle follows one side of each maximal
single-cell subpath, shifted away from the cells. -/
structure GroundedCycle where
  blocks : ℕ
  uses_multiple_cells : 2 ≤ blocks
  junction : Fin blocks → V
  next : Fin blocks → Fin blocks := fun i =>
    ⟨(i.val + 1) % blocks, Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩
  next_eq : ∀ i, (next i).val = (i.val + 1) % blocks
  path : ∀ i, G.Walk (junction i) (junction (next i))
  cell : Fin blocks → Set S
  cell_mem : ∀ i, cell i ∈ R.rendition.dec.cells
  cell_small : ∀ i, ¬ R.rendition.dec.IsVortex (cell i)
  junction_nodes : ∀ i, junction i ∈ R.rendition.dec.nodes
  path_nonempty : ∀ i, 0 < (path i).length
  path_in_cell : ∀ i e, e.val ∈ (path i).edges → e ∈ R.rendition.dec.cellEdges (cell i)
  consecutive_cells : ∀ i, cell i ≠ cell (next i)
  start : V
  cycle : G.Walk start start
  isCycle : cycle.IsCycle
  cycle_blocks : cycle.darts = (List.ofFn fun i => (path i).darts).flatten
  side : Fin blocks → Set S
  side_component : ∀ i, ∃ p ∈ discBd (cell i) \ {R.point (junction i),
      R.point (junction (next i))},
    side i = connectedComponentIn
      (discBd (cell i) \ {R.point (junction i), R.point (junction (next i))}) p
  side_two : ∀ i, (R.rendition.dec.boundary (cell i)).ncard = 2 →
    side i = R.tieBreaker (cell i)
  side_three : ∀ i, (R.rendition.dec.boundary (cell i)).ncard = 3 →
    Disjoint (side i) (R.point '' R.rendition.dec.boundary (cell i))
  arc : Fin blocks → Set S
  arc_ends : ∀ i, IsLineWithEnds (arc i) (R.point (junction i)) (R.point (junction (next i)))
  arc_off_cells : ∀ i Δ, Δ ∈ R.rendition.dec.cells →
    arc i ∩ Δ ⊆ {R.point (junction i), R.point (junction (next i))}
  shift : ∀ i, ∃ strip : Set S, IsClosedDisc strip ∧
    strip ⊆ R.rendition.disk ∧
    discBd strip = closure (side i) ∪ arc i ∧
    (∀ Δ ∈ R.rendition.dec.cells, strip ∩ Δ ⊆ closure (side i)) ∧
    strip ∩ range R.point ⊆ {R.point (junction i), R.point (junction (next i))}
  arc_intersections : Pairwise fun i j =>
    arc i ∩ arc j ⊆
      {R.point (junction i), R.point (junction (next i))} ∩
      {R.point (junction j), R.point (junction (next j))}

def GroundedCycle.trace (C : R.GroundedCycle) : Set S := ⋃ i, C.arc i

def GroundedCycle.vertices (C : R.GroundedCycle) : Set V := twWalkVertices C.cycle

variable {R} in
/-- Grounded traces are valid crop boundaries for the cell discs. -/
theorem GroundedCycle.trace_off_cell_interior (C : R.GroundedCycle)
    {Δ : Set S} (hΔ : Δ ∈ R.rendition.dec.cells) : Disjoint (discInt Δ) C.trace := by
  refine Set.disjoint_left.mpr ?_
  intro p hp htr
  obtain ⟨i,hi⟩ := mem_iUnion.mp htr
  rcases C.arc_off_cells i Δ hΔ ⟨hi,discInt_subset Δ hp⟩ with rfl | rfl
  · exact C.junction_nodes i Δ hΔ hp
  · exact C.junction_nodes (C.next i) Δ hΔ hp

variable {R} in
/-- Every point of a grounded trace on the drawing is a node. -/
theorem GroundedCycle.trace_drawn_nodes (C : R.GroundedCycle) :
    C.trace ∩ R.support ⊆ R.point '' R.rendition.dec.nodes := by
  rintro p ⟨hp,hs⟩
  have hn : ∀ Δ ∈ R.rendition.dec.cells, p ∉ discInt Δ :=
    fun Δ hΔ h => Set.disjoint_left.mp (C.trace_off_cell_interior hΔ) h hp
  have hv : p ∈ range R.point := by
    change p ∈ range R.point ∪ ⋃ e, R.rendition.dec.drawing.line e at hs
    rcases hs with hs | hs
    · exact hs
    · obtain ⟨e,he⟩ := mem_iUnion.mp hs
      by_contra h
      obtain ⟨Δ,hΔ,heΔ⟩ := R.rendition.dec.edges_in_cells e
      exact hn Δ hΔ (heΔ ⟨he,h⟩)
  obtain ⟨v,rfl⟩ := hv
  exact ⟨v,hn,rfl⟩

/-- A nest around the distinguished cell (Definition 23). -/
structure Nest (n : ℕ) where
  cycle : Fin n → R.GroundedCycle
  disk : Fin n → Set S
  disk_closed : ∀ i, IsClosedDisc (disk i)
  disk_le : ∀ i, disk i ⊆ R.rendition.disk
  surrounds : ∀ i, R.vortex ⊆ disk i
  trace : ∀ i, discBd (disk i) = (cycle i).trace
  disjoint : Pairwise fun i j => Disjoint (cycle i).vertices (cycle j).vertices
  nested : StrictMono disk

/-- In a rendition of a nest the last cycle has the entire society rim
as its vertex set (Definition 25). -/
def Nest.IsRendition {n : ℕ} (C : R.Nest n) : Prop :=
  ∃ hn : 0 < n, (C.cycle (Fin.last (n - 1) |>.cast (by omega))).vertices = Ω.bar

variable {R} in
noncomputable def Nest.nodeCount {n : ℕ} (C : R.Nest n) (i : Fin n) : ℕ :=
  (R.rendition.dec.nodes ∩ R.rendition.dec.discVertices (C.disk i)).ncard

variable {R} in
def Nest.Smaller {n : ℕ} (C D : R.Nest n) : Prop :=
  ∃ i : Fin n, C.nodeCount i < D.nodeCount i ∧ ∀ j < i, C.nodeCount j = D.nodeCount j

/-- Choose a least closed-node count vector among a nonempty collection
of nests in the same ambient rendition. -/
theorem Nest.exists_minimal {n : ℕ} {P : Set (R.Nest n)} (hP : P.Nonempty) :
    ∃ C ∈ P, ∀ D ∈ P, ¬ D.Smaller C := by
  let count : R.Nest n → Lex (Fin n → ℕ) := fun C => toLex (C.nodeCount)
  have hw : WellFounded (InvImage (· < ·) count) := InvImage.wf count wellFounded_lt
  obtain ⟨C,hC,hmin⟩ := hw.has_min P hP
  refine ⟨C,hC,fun D hD h => hmin D hD ?_⟩
  obtain ⟨i,hi,heq⟩ := h
  exact ⟨i,heq,hi⟩

/-- The alternatives of Definition 26. The second depth bound is for the
induced graph on the vertices of the cells contained in the inner disk. -/
def IsTight (θ : ℕ) : Prop :=
  (∃ Z : Set V, Z.ncard ≤ θ ∧ ∀ ⦃x y⦄,
    x ∈ Ω.bar → y ∈ R.rendition.dec.boundary R.vortex →
    ∀ p : G.Walk x y, p.IsPath → (twWalkVertices p ∩ Z).Nonempty) ∨
  ∃ Δ : Set S, IsClosedDisc Δ ∧ R.vortex ⊆ Δ ∧ Δ ⊆ R.rendition.disk ∧
    discBd Δ ∩ R.support ⊆ R.point '' R.rendition.dec.nodes ∧
    θ ≤ (R.rendition.dec.boundary Δ).ncard ∧
    Nonempty (TWLinkage G Ω.bar (R.rendition.dec.boundary R.vortex)
      (R.rendition.dec.boundary Δ).ncard) ∧
    let U := ⋃ Γ ∈ R.rendition.dec.cells, ⋃ (_ : Γ ⊆ Δ), R.rendition.dec.cellVertices Γ
    R.rendition.dec.boundary Δ ⊆ U ∧ ∃ Ω' : CyclicPerm U,
      Ω'.bar = Subtype.val ⁻¹' R.rendition.dec.boundary Δ ∧
      GM14.IsNaturalOrderFrom (R.point ∘ Subtype.val) Ω' (discBd Δ) ∧
      twDepthAtMost (G.induce U) Ω' (3 * θ)

end TWCylindricalRendition

/-- Thilikos–Wiederrecht, *Killing a Vortex*, J. ACM 71(4), Article 27
(2024), doi:10.1145/3664648. Lemma 28 in arXiv:2207.04923v4, p. 24,
for renditions with finitely many cells. -/
def TWLemma28 : Prop :=
  ∀ {S V : Type} [TopologicalSpace S] [Finite V] {G : SimpleGraph V}
    {Ω : CyclicPerm V} {θ n : ℕ} (R : TWCylindricalRendition (S := S) G Ω)
    (C : R.Nest n), R.rendition.dec.cells.Finite →
    2 ≤ θ → 0 < n → n ≤ θ / 2 → C.IsRendition →
    R.rendition.dec.VortexDepthAtMost R.vortex θ →
    R.IsTight θ ∨ ∃ D : R.Nest n, D.Smaller C

/-- Thilikos–Wiederrecht, *Killing a Vortex*, arXiv:2207.04923v4,
Lemma 31(i), p. 26. The cyclic order is restricted to the vertices of
the retained strict shore. -/
def TWVortexFreeSide (S : Type) [TopologicalSpace S] {V : Type}
    (G : SimpleGraph V) (Ω : CyclicPerm V) (k : ℕ) : Prop :=
  ∃ A B : Set V, A ∪ B = univ ∧ (A ∩ B).ncard ≤ k ∧
    (∀ ⦃x y⦄, x ∈ A \ B → y ∈ B \ A → ¬ G.Adj x y) ∧ Ω.bar ∩ B ⊆ A ∩ B ∧
    ∃ (Ω' : CyclicPerm V) (Ω₀ : CyclicPerm ↥(A \ B))
      (D : TWDiscRendition S (G.induce (A \ B)) Ω₀),
      Ω.IsRestriction (A \ B) Ω' ∧ Ω₀.bar = Subtype.val ⁻¹' Ω'.bar ∧
      (∀ x ∈ Ω₀.bar, (Ω₀ x).val = Ω' x.val) ∧
      ∀ Δ ∈ D.dec.cells, ¬ D.dec.IsVortex Δ

/-- Thilikos–Wiederrecht, *Killing a Vortex*, J. ACM 71(4), Article 27
(2024), doi:10.1145/3664648. Lemma 31 in arXiv:2207.04923v4, p. 26. -/
def TWLemma31 : Prop :=
  ∃ c : ℕ, 0 < c ∧ ∀ {S V : Type} [TopologicalSpace S] [Finite V]
    {G : SimpleGraph V} {Ω : CyclicPerm V} {θ t n : ℕ}
    (R : TWCylindricalRendition (S := S) G Ω) (C : R.Nest n),
    0 < t → t ≤ θ → 12 * t ^ 2 + c ≤ n → C.IsRendition → R.IsTight θ →
    R.rendition.dec.VortexDepthAtMost R.vortex θ →
    TWVortexFreeSide S G Ω (12 * θ * (t - 1)) ∨ IsMinor (shallowVortexGrid t) G

end Paper2.Surfaces
