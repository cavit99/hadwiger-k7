module

public import Paper2.HighTangle.PlaneFaceCycles
public import Paper2.HighTangle.PlaneFaceEars
public import Paper2.HighTangle.PlaneStar
import Paper2.Join

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

/-- The faces of a two-connected graph in the plane are bounded by literal
cycles in the given drawing. -/
theorem plane_face_cycles_of_two_connected [Finite V] (d : PlaneEmbedding G univ)
    (hc : IsKConnected 2 G) :
    ∃ (F : Finset (Set ℂ)), (F : Set (Set ℂ)) = d.faces ∧
      ∀ q ∈ F, ∃ (a : V) (C : G.Walk a a), C.IsCycle ∧ frontier q = d.cycleImage C.support.dropLast := by
  obtain ⟨Γ, hv, he⟩ := sphere_drawing_of_plane_embedding d
  let D := SurfaceGraphDrawing.ofGraphDrawing Γ
  obtain ⟨_, hF⟩ := D.exists_faces_of_two_connected (show IsSphere (OnePoint EuclideanPlane) from
    ⟨Homeomorph.refl _⟩) hc
  exact plane_face_cycles_of_spherical_face_system d D hv he hF

/-- A cycle of an induced graph has exactly the same trace in the original plane drawing. -/
theorem induced_cycle_image (d : PlaneEmbedding G univ) (R : Set V)
    {L : List R} (hL : IsCycleList (G.induce R) L) :
    IsCycleList G (L.map Subtype.val) ∧
      (induced_plane_drawing d R).cycleImage L = d.cycleImage (L.map Subtype.val) := by
  let L' := L.map Subtype.val
  have hzip : L'.zip (L'.rotate 1) = (L.zip (L.rotate 1)).map (Prod.map Subtype.val Subtype.val) := by
    simp only [L', ← List.map_rotate, List.zip_map]
  constructor
  · refine ⟨by simpa [L'] using hL.1, (List.nodup_map_iff Subtype.val_injective).2 hL.2.1, ?_⟩
    intro p hp
    rw [hzip] at hp
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.1 hp
    exact hL.2.2 (u, v) huv
  · ext z
    simp only [PlaneEmbedding.cycleImage, mem_iUnion]
    rw [hzip]
    constructor
    · rintro ⟨⟨u, v⟩, huv, hz⟩
      exact ⟨(u.val, v.val), List.mem_map.2 ⟨(u, v), huv, rfl⟩, hz⟩
    · rintro ⟨p, hp, hz⟩
      obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.1 hp
      exact ⟨(u, v), huv, hz⟩

/-- Deleting the centre of a bounded star in a three-connected plane
drawing leaves its open disc as a face with a literal rim cycle. -/
theorem star_disc_with_cavity_of_three_connected [Finite V] (d : PlaneEmbedding G univ) (x : V)
    (hc : IsKConnected 3 G)
    (hbounded : ∀ q ∈ d.faces, d.pt x ∈ frontier q → Bornology.IsBounded q) :
    ∃ C : List V, IsCycleList G C ∧
      IsClosedDisc (⋃ q : {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}, closure q.val) ∧
      discBd (⋃ q : {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}, closure q.val) =
        d.cycleImage C ∧
      inner (d.cycleImage C) ∈ (induced_plane_drawing d ({x}ᶜ : Set V)).faces ∧
      d.pt x ∈ inner (d.cycleImage C) := by
  obtain ⟨F, hF, _⟩ := plane_face_cycles_of_three_connected d hc
  let R : Set V := {x}ᶜ
  let b := induced_plane_drawing d R
  have hconn : IsKConnected 2 (G.induce R) := by
    simpa only [Paper2.delete, ncard_singleton] using hc.delete (S := {x}) (by simp)
  obtain ⟨B, hB, hC⟩ := plane_face_cycles_of_two_connected b hconn
  have hn : 0 < (G.neighborSet x).ncard := by
    have := minDegree_of_connected hc x
    unfold Paper2.degree at this
    omega
  apply star_disc_with_cavity_of_deleted_facial_cycle d x (hF ▸ F.finite_toSet)
    ((ncard_pos (Set.toFinite _)).1 hn) hbounded
  intro p hp _
  have hpB : p ∈ (B : Set (Set ℂ)) := hB.symm ▸ hp
  obtain ⟨a, C, hcycle, hb⟩ := hC p hpB
  obtain ⟨hl, he⟩ := induced_cycle_image d R (cycle_list_of_walk C hcycle)
  exact ⟨_, hl, hb.trans he⟩

/-- In a three-connected plane drawing, a bounded closed star is a disc
whose rim is a literal cycle of the original graph. -/
theorem star_disc_of_three_connected [Finite V] (d : PlaneEmbedding G univ) (x : V)
    (hc : IsKConnected 3 G)
    (hbounded : ∀ q ∈ d.faces, d.pt x ∈ frontier q → Bornology.IsBounded q) :
    ∃ C : List V, IsCycleList G C ∧
      IsClosedDisc (⋃ q : {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}, closure q.val) ∧
      discBd (⋃ q : {q : Set ℂ // q ∈ d.faces ∧ d.pt x ∈ frontier q}, closure q.val) =
        d.cycleImage C := by
  obtain ⟨C, hC, hD, hbd, _, _⟩ := star_disc_with_cavity_of_three_connected d x hc hbounded
  exact ⟨C, hC, hD, hbd⟩

end Paper2.HighTangle
