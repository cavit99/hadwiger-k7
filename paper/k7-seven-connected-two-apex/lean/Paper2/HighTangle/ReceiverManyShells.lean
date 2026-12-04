module

public import Paper2.HighTangle.ReceiverWallHoleDrawing
import Paper2.HighTangle.PlaneStar
import GraphMinor.GM16.RectangularGridDrawing

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.HP25 GraphMinor.Surface GM16 Topology

variable {n q : ℕ} {I : Type}

/-- The common wall retains the complement of all labelled hole interiors. -/
def receiverMultiOutside (hole : I → WallRectangle n) : Set (WallVertex n) :=
  {v | ∀ i, v ∉ (hole i).interior}

def receiverMultiShell (hole : I → WallRectangle n) : SimpleGraph ↥(receiverMultiOutside hole) :=
  (sphereWallSimpleGraph n).induce (receiverMultiOutside hole)

/-- Passing to the common shell preserves the vertices and edges in
the fixed coordinate drawing, and misses each open hole. -/
theorem receiverMultiShell_drawing (hole : I → WallRectangle n) :
    ∃ d : PlaneEmbedding (receiverMultiShell hole) univ,
      (∀ v, d.pt v = receiverComplexCoordinates (rectangularGridPoint v.val)) ∧
      (∀ u v, (receiverMultiShell hole).Adj u v →
        d.line u v = receiverComplexCoordinates '' rectangularGridLine s(u.val, v.val)) ∧
      ∀ i, Disjoint d.U (hole i).holePlane := by
  obtain ⟨Γ, _, hV, hE⟩ := exists_rectangularGrid_embedded_drawing
    (sphereWallSimpleGraph n) (sphereWallSimpleGraph_le_rectangular n)
    receiverComplexCoordinates receiverComplexCoordinates.isEmbedding
  let D := SurfaceGraphDrawing.ofGraphDrawing Γ
  obtain ⟨d, hpt, hline⟩ := D.plane_embedding_in_chart id IsEmbedding.id (by simp)
  let d' := induced_plane_drawing d (receiverMultiOutside hole)
  have hp (v : ↥(receiverMultiOutside hole)) :
      d'.pt v = receiverComplexCoordinates (rectangularGridPoint v.val) :=
    (hpt v.val).trans (hV ⟨v.val, mem_univ _⟩)
  have hL (u v : ↥(receiverMultiOutside hole)) (e : (receiverMultiShell hole).Adj u v) :
      d'.line u v = receiverComplexCoordinates '' rectangularGridLine s(u.val, v.val) := by
    change d.line u.val v.val = _
    rw [hline u.val v.val (show (sphereWallSimpleGraph n).Adj u.val v.val from e), Set.preimage_id]
    exact hE ⟨s(u.val, v.val), e⟩
  refine ⟨d', hp, hL, ?_⟩
  intro i
  refine disjoint_left.2 ?_
  intro p hpU hpH
  rcases hpU with ⟨v, _, rfl⟩ | hs
  · rw [hp] at hpH
    exact v.2 i (((hole i).lattice_in_hole_iff v.val).1
      (receiverComplexCoordinates.injective.mem_set_image.1 hpH))
  · obtain ⟨u, _, hs⟩ := mem_iUnion₂.1 hs
    obtain ⟨v, _, hs⟩ := mem_iUnion₂.1 hs
    obtain ⟨e, he⟩ := mem_iUnion.1 hs
    rw [hL u v e] at he
    obtain ⟨z, hz, rfl⟩ := he
    let x : ↥(hole i).interiorᶜ := ⟨u.val, u.2 i⟩
    let y : ↥(hole i).interiorᶜ := ⟨v.val, v.2 i⟩
    have edge : (hole i).receiverShell.Adj x y := e
    exact disjoint_left.1 ((hole i).receiverShell_line_avoids_hole edge) hz
      (receiverComplexCoordinates.injective.mem_set_image.1 hpH)

/-- Locate all gateway columns in a single common labelled wall.
Horizontal separation of holes makes the column labels injective. -/
theorem receiverMulti_column_injective (hole : I → WallRectangle n) (column : I → Fin q ↪ ℕ)
    (left : ∀ i j, (hole i).left + 1 < column i j) (right : ∀ i j, column i j < (hole i).right)
    (sep : Pairwise fun i j => (hole i).right < (hole j).left ∨ (hole j).right < (hole i).left) :
    Function.Injective (fun t : I × Fin q => column t.1 t.2) := by
  rintro ⟨i, a⟩ ⟨j, b⟩ he
  by_cases h : i = j
  · subst j
    exact Prod.ext rfl ((column i).injective he)
  · have hi := left i a
    have hj := left j b
    have hir := right i a
    have hjr := right j b
    change column i a = column j b at he
    rcases sep h with hab | hab <;> omega

def receiverMultiGateway (hole : I → WallRectangle n) (column : I → Fin q ↪ ℕ)
    (left : ∀ i j, (hole i).left + 1 < column i j) (right : ∀ i j, column i j < (hole i).right)
    (sep : Pairwise fun i j => (hole i).right < (hole j).left ∨ (hole j).right < (hole i).left) :
    I × Fin q ↪ ↥(receiverMultiOutside hole) where
  toFun t := by
    have h := (hole t.1).right_bound
    have h' := right t.1 t.2
    refine ⟨(⟨column t.1 t.2, by omega⟩, (hole t.1).top), ?_⟩
    intro j hj
    by_cases he : t.1 = j
    · subst j
      exact (lt_irrefl _) hj.2.2.2
    · have hl := left t.1 t.2
      have hr := right t.1 t.2
      have hlo : (hole j).left + 1 < column t.1 t.2 := hj.1
      have hhi : column t.1 t.2 < (hole j).right := hj.2.1
      rcases sep he with h₁ | h₂ <;> omega
  inj' t u h := receiverMulti_column_injective hole column left right sep
    (congrArg (fun v : ↥(receiverMultiOutside hole) => v.val.1.val) h)

end Paper2.HighTangle
