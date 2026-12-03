module

public import Paper2.Surfaces.TWFittedNest
import GraphMinor.Surface.ChartCells

/-! Refitting a rim does not transfer a chord from one side to the other. -/

public section

namespace Paper2.Surfaces.TWVortexCollar

open GraphMinor Surface Set

variable {S V : Type} [TopologicalSpace S] [T2Space S] {G : SimpleGraph V}
  {B : TWVortexCollar S V G}

private theorem line_open_nonempty {L : Set S} {u v : S} (hL : IsLineWithEnds L u v) :
    (L \ ({u,v} : Set S)).Nonempty := by
  obtain ⟨a,ha,hr,h0,h1⟩ := hL.exists_arc
  rw [IsLineWithEnds.diff_eq ha hr h0 h1]
  exact (nonempty_Ioo.mpr zero_lt_one).image _

/-- Every refitted edge territory lies in the chosen literal disc or
misses its interior. The latter case keeps both open arcs on the exterior
and excludes both full arcs from the crop. -/
theorem Refitted.edge_region_sides {cycleDisk : B.Edge → Option (Set S)}
    (F : B.Refitted cycleDisk) (hS : IsClosedSurface S) (C : B.LiteralCycle)
    (hChoice : ∀ i, cycleDisk (C.edgeAt i) = some C.disk) (e : B.Edge) :
    (F.edge e).region ⊆ C.disk ∨
      (Disjoint (F.edge e).region (discInt C.disk) ∧
        ¬ B.line e ⊆ C.disk ∧ ¬ (F.edge e).line ⊆ C.disk) := by
  by_cases he : ∃ i, C.edgeAt i = e
  · obtain ⟨i,rfl⟩ := he
    exact Or.inl (F.chosen _ _ (hChoice i)).2.1
  let ends : Set S := {B.point (B.first e),B.point (B.last e)}
  have hBd : (F.edge e).region ∩ discBd C.disk ⊆ ends := by
    rintro p ⟨hp,hpBd⟩
    rw [C.rim_eq_iUnion] at hpBd
    obtain ⟨i,hip⟩ := mem_iUnion.mp hpBd
    exact (F.region_meet (fun h => he ⟨i,h.symm⟩) ⟨hp,(F.regions _).2.1 hip⟩).1
  have hAway : Disjoint (discInt (F.edge e).region) (discBd C.disk) := by
    rw [Set.disjoint_left]
    intro p hp hpBd
    rw [C.rim_eq_iUnion] at hpBd
    obtain ⟨i,hip⟩ := mem_iUnion.mp hpBd
    let rimEnds : Set S :=
      {B.point (B.first (C.edgeAt i)),B.point (B.last (C.edgeAt i))}
    have hClosure : p ∈ closure (B.line (C.edgeAt i) \ rimEnds) :=
      (B.arc (C.edgeAt i)).subset_closure_diff hip
    obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp hClosure _
      ((F.edge e).region_closed.isOpen_discInt (fun x => (hS.2.2 x).isManifoldPoint)) hp
    exact hq'.2 ((F.region_meet (fun h => he ⟨i,h.symm⟩)
      ⟨hq.1,(F.regions _).2.1 hq'.1⟩).2)
  rcases C.disk_closed.side (fun x => (hS.2.2 x).isManifoldPoint)
      (F.edge e).region_closed.isPreconnected_discInt hAway with h | h
  · exact Or.inl ((F.edge e).region_closed.subset_closure_discInt.trans
      (closure_minimal (h.trans (discInt_subset _)) C.disk_closed.isClosed))
  · have hDisjoint : Disjoint (F.edge e).region (discInt C.disk) := by
      rw [Set.disjoint_left]
      intro p hp hpD
      have hc := (F.edge e).region_closed.subset_closure_discInt hp
      obtain ⟨q,hq,hq'⟩ := mem_closure_iff.mp hc _
        (C.disk_closed.isOpen_discInt (fun x => (hS.2.2 x).isManifoldPoint)) hpD
      exact Set.disjoint_left.mp h hq' hq.1
    have hAvoid (L : Set S) (hL : IsLineWithEnds L (B.point (B.first e)) (B.point (B.last e)))
        (hSub : L ⊆ (F.edge e).region) : ¬ L ⊆ C.disk := by
      intro hIn
      obtain ⟨p,hp,hEnds⟩ := line_open_nonempty hL
      exact Set.disjoint_left.mp hDisjoint (hSub hp)
        ⟨hIn hp,fun hB => hEnds (hBd ⟨hSub hp,hB⟩)⟩
    exact Or.inr ⟨hDisjoint,hAvoid _ (B.arc e) (F.regions e).2.1,
      hAvoid _ (F.edge e).line_arc ((F.edge e).line_in_cell.trans (F.edge e).cell_in_region)⟩

/-- A collar edge is owned by the crop exactly when its original full arc
is in the literal disc. The refitted arc and the original label survive
the same geometric edge test. -/
theorem Refitted.cropEdge_iff_literal {cycleDisk : B.Edge → Option (Set S)}
    (F : B.Refitted cycleDisk) (hS : IsClosedSurface S) (C : B.LiteralCycle)
    (hChoice : ∀ i, cycleDisk (C.edgeAt i) = some C.disk) (e : B.Edge) :
    e.val.val ∈ (F.cylindrical.rendition.dec.cropGraph C.disk).edgeSet ↔ B.line e ⊆ C.disk := by
  have hMem (q : Sym2 V) :
      q ∈ (F.cylindrical.rendition.dec.cropGraph C.disk).edgeSet ↔
      ∃ f : G.edgeSet, F.cylindrical.rendition.dec.drawing.line f ⊆ C.disk ∧ f.val = q := by
    obtain ⟨x,y⟩ := q
    rw [SimpleGraph.Subgraph.mem_edgeSet]
    rfl
  rw [hMem]
  have hLine : (∃ f : G.edgeSet, F.cylindrical.rendition.dec.drawing.line f ⊆ C.disk ∧
    f.val = e.val.val) ↔ (F.edge e).line ⊆ C.disk := by
    constructor
    · rintro ⟨f,h,hEq⟩
      rw [Subtype.ext hEq,F.edge_line_eq] at h
      exact h
    · intro h
      exact ⟨e.val,F.edge_line_eq e ▸ h,rfl⟩
  rw [hLine]
  rcases F.edge_region_sides hS C hChoice e with h | ⟨_,hL,hF⟩
  · exact iff_of_true (((F.edge e).line_in_cell.trans (F.edge e).cell_in_region).trans h)
      ((F.regions e).2.1.trans h)
  · exact iff_of_false hF hL

end Paper2.Surfaces.TWVortexCollar
