module

public import Paper2.Surfaces.Certificates
import Mathlib.Data.Fin.VecNotation

/-! Finite graph certificates for the Klein-bottle and projective-plane templates. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph

/-- A triangular lattice quotient by horizontal translation and vertical glide
reflection. Rows have staggered horizontal coordinates. The glide at the
seam sends column `x` to `-x` on the even row numbered zero. -/
def kleinMeshRelation (j : ℕ) (u v : Fin j × Fin (2 * j)) : Prop :=
  (u.2 = v.2 ∧ (u.1.val + 1) % j = v.1.val) ∨
  ((u.2.val + 1) % (2 * j) = v.2.val ∧
    let column := if u.2.val + 1 = 2 * j then (j - v.1.val) % j else v.1.val
    column = (u.1.val + u.2.val % 2) % j ∨
      column = (u.1.val + u.2.val % 2 + j - 1) % j)

instance (j : ℕ) : DecidableRel (kleinMeshRelation j) := fun _ _ =>
  inferInstanceAs (Decidable (_ ∨ _))

def kleinMesh (j : ℕ) : SimpleGraph (Fin j × Fin (2 * j)) :=
  fromRel (kleinMeshRelation j)

instance (j : ℕ) : DecidableRel (kleinMesh j).Adj :=
  inferInstanceAs (DecidableRel (fromRel (kleinMeshRelation j)).Adj)

def meshVertex (i : Fin 32) : Fin 4 × Fin 8 :=
  (⟨i.val % 4, by omega⟩, ⟨i.val / 4, by omega⟩)

/-- The first eligible mesh, with one jump between nonadjacent vertices on
row zero. Labels are given in row-major order. -/
def kleinMeshJump : SimpleGraph (Fin 32) :=
  fromRel fun u v => (kleinMesh 4).Adj (meshVertex u) (meshVertex v) ∨ (u = 0 ∧ v = 2)

instance : DecidableRel kleinMeshJump.Adj :=
  inferInstanceAs (DecidableRel (fromRel
    (fun u v : Fin 32 => (kleinMesh 4).Adj (meshVertex u) (meshVertex v) ∨ (u = 0 ∧ v = 2))).Adj)

def meshOwner : Fin 32 → Fin 7 :=
  ![0, 1, 2, 3, 1, 4, 2, 3, 3, 4, 2, 5, 3, 4, 5, 5,
    0, 4, 5, 5, 0, 4, 5, 5, 0, 4, 4, 5, 0, 6, 6, 1]

def meshRank : Fin 32 → ℕ :=
  ![0, 0, 0, 0, 1, 0, 1, 1, 2, 1, 2, 0, 3, 2, 1, 1,
    4, 3, 2, 2, 3, 4, 3, 3, 2, 5, 5, 4, 1, 0, 1, 1]

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
/-- Explicit branch sets of a complete minor in the modified Klein-bottle grid. -/
def kleinMeshJumpModel : MinorModel (clique 7) kleinMeshJump :=
  MinorCertificate.model {
    owner := meshOwner
    root := ![0, 1, 2, 3, 5, 11, 29]
    rank := meshRank
    root_owned := by decide
    step := by decide
    contact := by decide }

/-- The other Koman template, with marked ends 0 and 1 of the omitted edge. -/
def kleinMissing : SimpleGraph (Fin 7) :=
  fromRel fun u v => u < v ∧ (u, v) ≠ (0, 1)

/-- The two rim edges reinstating the crossed edges in the cut-open Koman
template join terminal 7 to 9 and terminal 8 to 10. -/
def kleinCutRelation (u v : Fin 11) : Prop :=
  (u.val < 7 ∧ v.val < 7 ∧ u < v ∧ (u, v) ≠ (0, 1) ∧ (u, v) ≠ (2, 3)) ∨
    (u, v) ∈ [(0, 7), (2, 8), (1, 9), (3, 10)]

/-- The abstract graph of the cut-open one-crossing drawing, with the four
terminals labelled `7, 8, 9, 10` in cyclic order. -/
def kleinCut : SimpleGraph (Fin 11) := fromRel kleinCutRelation

def kleinCutCompleted : SimpleGraph (Fin 11) :=
  fromRel fun u v => kleinCutRelation u v ∨ (u, v) ∈ [(7, 9), (8, 10)]

instance : DecidableRel kleinCutCompleted.Adj := by
  letI : DecidableRel kleinCutRelation := fun _ _ => inferInstanceAs (Decidable (_ ∨ _))
  exact inferInstanceAs (DecidableRel (fromRel
    (fun u v => kleinCutRelation u v ∨ (u, v) ∈ [(7, 9), (8, 10)])).Adj)

/-- Contract each of the four terminal leads after reinstating the opposite pairs. -/
def kleinCutCompletedModel : MinorModel (clique 7) kleinCutCompleted :=
  MinorCertificate.model {
    owner := ![0, 1, 2, 3, 4, 5, 6, 0, 2, 1, 3]
    root := ![0, 1, 2, 3, 4, 5, 6]
    rank := fun v => if v.val < 7 then 0 else 1
    root_owned := by decide
    step := by decide
    contact := by decide }

/-- The ten faces of the six-vertex projective triangulation. Vertex 5 is
the cone point, the other vertices are indexed modulo five. -/
def projectiveFaces : List (Fin 6 × Fin 6 × Fin 6) :=
  [(5, 0, 1), (5, 1, 2), (5, 2, 3), (5, 3, 4), (5, 4, 0),
   (0, 1, 3), (1, 2, 4), (2, 3, 0), (3, 4, 1), (4, 0, 2)]

def faceVertices (f : Fin 6 × Fin 6 × Fin 6) : List (Fin 6) :=
  [f.1, f.2.1, f.2.2]

/-- Every edge has two incident faces in the displayed triangulation. -/
theorem projectiveFaces_edge_incidence :
    ∀ u v : Fin 6, u ≠ v →
      (projectiveFaces.filter fun f => decide (u ∈ faceVertices f ∧ v ∈ faceVertices f)).length =
        2 := by decide

/-- Neighbours around each vertex of the six-vertex triangulation. -/
def projectiveLink (v : Fin 6) : Fin 5 → Fin 6 :=
  ![![1, 3, 2, 4, 5], ![0, 3, 4, 2, 5], ![0, 3, 5, 1, 4],
    ![0, 1, 4, 5, 2], ![0, 2, 1, 3, 5], ![0, 1, 2, 3, 4]] v

/-- Each vertex link is a single five-cycle. Its edges are precisely the
pairs that form a facial triangle with the link vertex. -/
theorem projectiveFaces_vertex_links :
    (∀ v : Fin 6, Function.Injective (projectiveLink v)) ∧
    ∀ (v : Fin 6) (a b : Fin 6), a ≠ b → a ≠ v → b ≠ v →
      ((projectiveFaces.any fun f => decide (v ∈ faceVertices f ∧ a ∈ faceVertices f ∧
        b ∈ faceVertices f)) = true ↔
      (∃ i : Fin 5, (a, b) = (projectiveLink v i, projectiveLink v (i + 1)) ∨
        (b, a) = (projectiveLink v i, projectiveLink v (i + 1)))) := by
  constructor
  · exact (show ∀ (v : Fin 6) (i j : Fin 5), projectiveLink v i = projectiveLink v j → i = j by decide)
  · decide

/-- In the punctured projective plane the six retained core vertices are
labelled so the removed triangle is `0, 1, 2` and the collar has boundary
`0, 3, 1, 4, 2, 5`. Vertices 6–11 form the square of this boundary cycle
on fresh vertices, with a matching to the boundary. -/
def projectiveCuffRelation (u v : Fin 12) : Prop :=
  (u < v ∧ v.val < 6 ∧ 3 ≤ v.val) ∨
  (6 ≤ u.val ∧ 6 ≤ v.val ∧ ((u.val + 1 - 6) % 6 + 6 = v.val ∨
    (u.val + 2 - 6) % 6 + 6 = v.val)) ∨
  (u, v) ∈ [(0, 6), (3, 7), (1, 8), (4, 9), (2, 10), (5, 11)]

def projectiveCuff : SimpleGraph (Fin 12) := fromRel projectiveCuffRelation

instance : DecidableRel projectiveCuff.Adj := by
  letI : DecidableRel projectiveCuffRelation := fun _ _ =>
    inferInstanceAs (Decidable (_ ∨ _))
  exact inferInstanceAs (DecidableRel (fromRel projectiveCuffRelation).Adj)

/-- The projective cuff certificate, with three two-vertex bags, three
singleton bags, and one bag on alternating vertices of the inner cycle. -/
def projectiveCuffModel : MinorModel (clique 7) projectiveCuff :=
  MinorCertificate.model {
    owner := ![0, 1, 2, 3, 4, 5, 0, 6, 1, 6, 2, 6]
    root := ![0, 1, 2, 3, 4, 5, 7]
    rank := ![0, 0, 0, 0, 0, 0, 1, 0, 1, 1, 1, 1]
    root_owned := by decide
    step := by decide
    contact := by decide }

theorem kleinMeshJump_hasK7Minor : HasK7Minor kleinMeshJump := ⟨kleinMeshJumpModel⟩
theorem kleinCutCompleted_hasK7Minor : HasK7Minor kleinCutCompleted := ⟨kleinCutCompletedModel⟩
theorem projectiveCuff_hasK7Minor : HasK7Minor projectiveCuff := ⟨projectiveCuffModel⟩

/-- The shallow vortex grid of Thilikos–Wiederrecht Definition 1.
The first coordinate is the path coordinate, and the second runs around
the cycle. The two diagonals in each block of four are on row zero. -/
def shallowVortexGrid (r : ℕ) : SimpleGraph (Fin r × Fin (4 * r)) :=
  fromRel fun u v =>
    (u.2 = v.2 ∧ u.1.val + 1 = v.1.val) ∨
    (u.1 = v.1 ∧ (u.2.val + 1) % (4 * r) = v.2.val) ∨
    (u.1.val = 0 ∧ v.1.val = 0 ∧ u.2.val % 4 < 2 ∧ u.2.val + 2 = v.2.val)

end Paper2.Surfaces
