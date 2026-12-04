module

public import Paper2.ExtHT2018.KleinNormalisation
public import Paper2.ExtHT2018.TripodCross
public import Paper2.Surfaces.KleinFacialDisks

/-! The extension alternative for the fixed Klein mesh. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

/-- The facial disk system of the fixed Klein drawing. -/
abbrev kleinFacialDisks (_ : 4 ≤ 4) : Disks (kleinMesh 4) :=
  range (facialDisk (j := 4))

/-- A weakly four-connected host containing the fixed Klein mesh as a
minor either has a locally planar extension of its facial disk system
or contains a complete minor of order seven. -/
theorem fixed_mesh_HT2018 :
    ∀ {V : Type} [Finite V] {G : SimpleGraph V},
      WeaklyFourConnected G → IsMinor (kleinMesh 4) G →
      HegdeThomas.HasLocallyPlanarExtension (kleinFacialDisks (by omega)) G ∨ HasK7Minor G := by
  intro V _ G hG hmesh
  classical
  by_cases hK : HasK7Minor G
  · exact Or.inr hK
  apply Or.inl
  change HasLocallyPlanarExtension (range (facialDisk (j := 4))) G
  rw [← triangular_disks_are_facial le_rfl]
  rcases fixed_mesh_locallyPlanar_or_expanded_tripod hG hmesh hK with h | ⟨A,hexp,hmax,hTripod⟩
  · exact h
  obtain ⟨hfinite,hCircuits⟩ := circuits_of_conforming_expansion hexp (triangular_disks (j := 4) le_rfl).1
  let _ : Finite A.Vertex := hfinite
  have hmin : MinDegree (kleinMesh 4) 3 :=
    fun a => Nat.le_trans (by decide) (minDegree_of_connected (kleinMesh_fourConnected le_rfl) a)
  have hdegree := (finite_minDegree_of_expansion hexp hmin).2
  obtain ⟨P⟩ := exists_expansionProjection hexp
  have hsize : 5 ≤ Nat.card A.Vertex :=
    (show 5 ≤ Nat.card (Vertex 4) by simp [Vertex]).trans (minor_card_le P.toMinorModel)
  have hAssign (M : Subdivision A.graph G) (B : G.Subgraph) (hB : IsBridge (M.image ⊤) B) :
      ∃ C ∈ A.disks, B.verts ∩ (M.image ⊤).verts ⊆ (M.image C).verts := by
    obtain ⟨assign,hA⟩ := fixed_mesh_expansion_bridge_assignment hG hK hexp M
    obtain ⟨C,hC,hEq⟩ := (hA ⟨B,hB⟩).1
    exact ⟨C,hC,hEq.symm ▸ (hA ⟨B,hB⟩).2⟩
  exfalso
  rcases Subdivision.Tripod.exists_weakly_free_cross_or_split hG hsize hdegree hCircuits
    (expansion_disks_induced rfl hexp) hAssign hTripod with h | ⟨v,hSplit | hTwin⟩
  · obtain ⟨M,C,hC,hWeak⟩ := h
    exact hK (fixed_mesh_K7_of_clean_weakly_free_cross hG hexp hmax M hC hWeak)
  · obtain ⟨S,hS⟩ := hSplit
    exact hmax v S hS
  · obtain ⟨B,hB,_,hCross⟩ := fixed_mesh_branch_cross_of_twin hexp hG hK hTwin.1 hTwin.2
    exact hK (fixed_mesh_K7_of_branch_cross hB hG hCross)

end Paper2.Surfaces.KleinSquareMesh
