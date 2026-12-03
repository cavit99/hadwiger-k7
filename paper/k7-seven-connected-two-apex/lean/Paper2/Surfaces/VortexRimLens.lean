module

public import GraphMinor.Surface.DiscsInSurface
import GraphMinor.Surface.DiscGrow
import GraphMinor.Surface.EdgeLens
import GraphMinor.GM07.NetSwapBoundary
import GraphMinor.GM07.StarDisc
import GraphMinor.GM14.DiscSlope
import GraphMinor.GM14.Section3
import GraphMinor.GM14.WhitneyFaces

/-! A cell for a rim edge on the inside of its surgery disc. -/

@[expose] public section

namespace Paper2.Surfaces

open GraphMinor Surface Set

/-- A closed line in the rim of a disc is a whole side of a smaller disc
lying inside it. A closed forbidden set can meet the smaller disc only
at the two prescribed ends of the rim line. -/
theorem exists_inside_vortex_rim_lens {S : Type} [TopologicalSpace S] [T2Space S]
    (hS : IsClosedSurface S) {Δ L F : Set S} {u v : S}
    (hΔ : IsClosedDisc Δ) (hL : IsLineWithEnds L u v) (huv : u ≠ v)
    (hRim : L ⊆ discBd Δ) (hF : IsClosed F) (hAvoid : L ∩ F ⊆ {u,v}) :
    ∃ E : Set S, IsClosedDisc E ∧ E ⊆ Δ ∧ E ∩ discBd Δ = L ∧ L ⊆ discBd E ∧
      E ∩ F ⊆ {u,v} := by
  obtain ⟨a,ha,hRange,ha0,ha1⟩ := hL.exists_arc
  have hArcRim : range a ⊆ discBd Δ := hRange.symm ▸ hRim
  obtain ⟨b,hb,_,_,hRimCover,hTouch⟩ :=
    GM07.exists_complementary_disc_boundary_arc hΔ a ha hArcRim
  have hComplement : L ∩ range b ⊆ {u,v} := by
    rintro p ⟨hp,hpb⟩
    obtain ⟨s,rfl⟩ := hRange.symm ▸ hp
    obtain ⟨t,ht⟩ := hpb
    rcases hTouch s t ht.symm with ⟨rfl,_⟩ | ⟨rfl,_⟩
    · exact Or.inl ha0
    · exact Or.inr ha1
  have hAvoid' : L ∩ (F ∪ range b) ⊆ {u,v} := by
    rw [inter_union_distrib_left]
    exact union_subset hAvoid hComplement
  obtain ⟨M,_,_,hM,hLM,hDisj,hu,hv,hME,_⟩ :=
    exists_edge_lens_sides hS hL huv (hF.union (isCompact_range hb.1).isClosed) hAvoid'
  have hML : M ∩ discBd Δ = L := by
    rw [← hRimCover,hRange,inter_union_distrib_left,inter_eq_right.mpr hLM]
    refine union_eq_left.mpr (fun p hp => ?_)
    rcases hDisj ⟨hp.1,Or.inr hp.2⟩ with rfl | rfl
    · exact hL.left_mem
    · exact hL.right_mem
  have hCap : L ∩ discBd M = {u,v} :=
    subset_antisymm (fun _ hp => hME ⟨hp.2,hp.1⟩)
      (by rintro p (rfl | rfl); exacts [⟨hL.left_mem,hu⟩,⟨hL.right_mem,hv⟩])
  obtain ⟨A,B,C,D,_,_,_,_,hA,hB,hUnion,hInter,hABd,hBBd,hAConn,hBConn⟩ :=
    GM07.disc_split hM hLM huv hL hCap
  obtain ⟨p,hp,hEnd⟩ := GM14.Whitney.line_interior_nonempty hL
  have hpInt : p ∈ interior M := by
    by_contra hn
    have hpBd : p ∈ discBd M := (GM14.IsClosedDisc.frontier_eq_discBd hS hM) ▸
      (show p ∈ frontier M from ⟨subset_closure (hLM hp),hn⟩)
    exact hEnd (hCap ▸ ⟨hp,hpBd⟩)
  have hpCl : p ∈ closure (discInt Δ) :=
    hΔ.subset_closure_discInt (discBd_subset Δ (hRim hp))
  obtain ⟨x,hxM,hxΔ⟩ := mem_closure_iff.mp hpCl (interior M) isOpen_interior hpInt
  have hxNot : x ∉ L := fun h => hxΔ.2 (hRim h)
  have hPiece {E : Set S} (hE : IsClosedDisc E) (hEM : E ⊆ M) (hEL : L ⊆ E)
      (hBd : L ⊆ discBd E) (hConn : IsPreconnected (E \ L)) (hx : x ∈ E) :
      ∃ E : Set S, IsClosedDisc E ∧ E ⊆ Δ ∧ E ∩ discBd Δ = L ∧ L ⊆ discBd E ∧
        E ∩ F ⊆ {u,v} := by
    have hNo : Disjoint (E \ L) (frontier Δ) := by
      rw [GM14.IsClosedDisc.frontier_eq_discBd hS hΔ]
      exact Set.disjoint_left.mpr fun p hp hpBd => hp.2 (hML ▸ ⟨hEM hp.1,hpBd⟩)
    have hIn := GM14.subset_of_disjoint_frontier hConn hΔ.isClosed hNo ⟨hx,hxNot⟩ hxΔ.1
    refine ⟨E,hE,?_,subset_antisymm (fun p hp => hML ▸ ⟨hEM hp.1,hp.2⟩)
      (fun p hp => ⟨hEL hp,hRim hp⟩),hBd,fun p hp => hDisj ⟨hEM hp.1,Or.inl hp.2⟩⟩
    intro p hp
    by_cases hpL : p ∈ L
    · exact discBd_subset Δ (hRim hpL)
    · exact hIn ⟨hp,hpL⟩
  have hxL : x ∈ A ∪ B := hUnion.symm ▸ (interior_subset hxM : x ∈ M)
  rcases hxL with hx | hx
  · exact hPiece hA (fun p hp => hUnion ▸ Or.inl hp) (fun p hp => (hInter.symm ▸ hp).1)
      (fun p hp => hABd.symm ▸ Or.inr hp) hAConn hx
  · exact hPiece hB (fun p hp => hUnion ▸ Or.inr hp) (fun p hp => (hInter.symm ▸ hp).2)
      (fun p hp => hBBd.symm ▸ Or.inr hp) hBConn hx

end Paper2.Surfaces
