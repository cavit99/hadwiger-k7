module

public import Paper2.Surfaces.VortexRimLens
public import Paper2.Surfaces.TWRendition
import GraphMinor.GM07.NetSwapBoundary
import GraphMinor.GM16.SmallBoundaryLines
import GraphMinor.GM11.RadialChord
import GraphMinor.GM12.Section2ArcComponents
import GraphMinor.GM14.WhitneyFaces
import GraphMinor.Surface.SurfaceGraph

/-! Place an edge cell strictly to one side of its designated trace. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set

/-- For each edge on a prescribed cycle, the cell can be placed on the
inside so that the original edge arc itself is the trace, touching the
cell only at the ends. The strip is the region swept by shifting the
cell's chosen boundary arc to the trace. -/
theorem exists_trace_rim_edge_cell {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {Δ L F : Set S} {u v : S}
    (hΔ : IsClosedDisc Δ) (hL : IsLineWithEnds L u v) (huv : u ≠ v)
    (hRim : L ⊆ discBd Δ) (hF : IsClosed F) (hAvoid : L ∩ F ⊆ {u,v}) :
    ∃ C T J R : Set S, IsClosedDisc C ∧ IsClosedDisc T ∧ IsClosedDisc (C ∪ T) ∧ C ∪ T ⊆ Δ ∧
      (C ∪ T) ∩ F ⊆ {u,v} ∧ C ∩ discBd Δ = {u,v} ∧
      IsLineWithEnds J u v ∧ C ∩ T = J ∧ J ⊆ discBd C ∧ discBd T = J ∪ L ∧
      (∃ p ∈ discBd C \ {u,v},
        closure (connectedComponentIn (discBd C \ {u,v}) p) = J) ∧
      IsLineWithEnds R u v ∧ R ⊆ C ∧ R ∩ discBd C = {u,v} := by
  obtain ⟨E,hE,hSub,hCap,hBd,hOff⟩ :=
    exists_inside_vortex_rim_lens hS hΔ hL huv hRim hF hAvoid
  have hEnds (A : Set S) (hA : IsLineWithEnds A u v) : ({u,v} : Set S) ⊆ A := by
    rintro p (rfl | rfl)
    · exact hA.left_mem
    · exact hA.right_mem
  have hPairE := (hEnds L hL).trans hBd
  obtain ⟨Jall,_,_,_,_,_,hJall,_⟩ :=
    GM16.exists_small_boundary_lines hE ((finite_singleton v).insert u)
      (by rw [ncard_pair huv]; decide) hPairE
      (fun _ : Unit => u) (fun _ => v) univ finite_univ
      (fun _ _ => ⟨mem_insert _ _,mem_insert_of_mem _ rfl,huv⟩)
  let J := Jall ()
  obtain ⟨hJ,hJE,_,hJBd,_⟩ := hJall () (mem_univ ())
  obtain ⟨a,ha,haRange,ha0,ha1⟩ := hL.exists_arc
  obtain ⟨b,hb,hb0,hb1,hCover,hTouch⟩ :=
    GM07.exists_complementary_disc_boundary_arc hE a ha (haRange.symm ▸ hBd)
  let B := range b
  have hB : IsLineWithEnds B u v := (hb0.trans ha0) ▸ (hb1.trans ha1) ▸ hb.isLineWithEnds
  have hBoundary : discBd E = L ∪ B := hCover.symm.trans (by rw [haRange])
  have hLB : L ∩ B = {u,v} := by
    refine subset_antisymm ?_ (subset_inter (hEnds L hL) (hEnds B hB))
    rintro p ⟨hp,hpB⟩
    obtain ⟨s,rfl⟩ := haRange.symm ▸ hp
    obtain ⟨t,ht⟩ := hpB
    rcases hTouch s t ht.symm with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact Or.inl ha0
    · exact Or.inr ha1
  have hJCap (K : Set S) (hK : IsLineWithEnds K u v) (hKb : K ⊆ discBd E) :
      J ∩ K = {u,v} := by
    rw [← hJBd]
    exact subset_antisymm (inter_subset_inter_right _ hKb)
      (by rw [hJBd]; exact subset_inter (hEnds J hJ) (hEnds K hK))
  obtain ⟨T,C,hT,hC,hUnion,hInter,hTBd,hCBd⟩ :=
    GM14.Whitney.disc_split hE hJ hL hB hLB (hJCap L hL hBd)
      (hJCap B hB (hBoundary ▸ subset_union_right)) hBoundary hJE huv
  change T ∩ C = J at hInter
  change discBd T = L ∪ J at hTBd
  change discBd C = B ∪ J at hCBd
  have hCE : C ⊆ E := hUnion ▸ subset_union_right
  have hJCBd : J ⊆ discBd C := hCBd ▸ subset_union_right
  have hCMeet : C ∩ discBd Δ = {u,v} := by
    refine subset_antisymm ?_ ?_
    · rintro p ⟨hpC,hpΔ⟩
      have hpL : p ∈ L := hCap ▸ ⟨hCE hpC,hpΔ⟩
      have hpTBd : p ∈ discBd T := by
        rw [hTBd]
        exact Or.inl hpL
      have hpT := discBd_subset T hpTBd
      have hpJ : p ∈ J := hInter ▸ ⟨hpT,hpC⟩
      exact hJCap L hL hBd ▸ ⟨hpJ,hpL⟩
    · exact subset_inter ((hEnds J hJ).trans (hJCBd.trans (discBd_subset C)))
        ((hEnds L hL).trans hRim)
  have hJB : J ∩ B = {u,v} := hJCap B hB (hBoundary ▸ subset_union_right)
  have hComp : componentsIn (discBd C \ {u,v}) = {J \ {u,v}, B \ {u,v}} := by
    rw [hCBd, union_comm]
    exact GM12.componentsIn_union_sdiff hJ.isCompact.isClosed hB.isCompact.isClosed hJB.subset
      (GM11.IsLineWithEnds.isPreconnected_sdiff_pair hJ)
      (GM11.IsLineWithEnds.isPreconnected_sdiff_pair hB)
      (GM14.Whitney.line_interior_nonempty hJ) (GM14.Whitney.line_interior_nonempty hB)
  have hChosen : J \ {u,v} ∈ componentsIn (discBd C \ {u,v}) := by
    rw [hComp]
    exact Or.inl rfl
  obtain ⟨p,hp,hpEq⟩ := hChosen
  obtain ⟨Rall,_,_,_,_,_,hRall,_⟩ :=
    GM16.exists_small_boundary_lines hC ((finite_singleton v).insert u)
      (by rw [ncard_pair huv]; decide) ((hEnds J hJ).trans hJCBd)
      (fun _ : Unit => u) (fun _ => v) univ finite_univ
      (fun _ _ => ⟨mem_insert _ _,mem_insert_of_mem _ rfl,huv⟩)
  obtain ⟨hR,hRC,_,hRBd,_⟩ := hRall () (mem_univ ())
  refine ⟨C,T,J,Rall (),hC,hT,?_,?_,?_,hCMeet,hJ,(inter_comm _ _).trans hInter,hJCBd,
    hTBd.trans (union_comm _ _),⟨p,hp,?_⟩,hR,hRC,hRBd⟩
  · rwa [union_comm,hUnion]
  · rwa [union_comm,hUnion]
  · rwa [union_comm,hUnion]
  · rw [hpEq,GM11.closure_sdiff_pair hJ]

end Paper2.Surfaces
