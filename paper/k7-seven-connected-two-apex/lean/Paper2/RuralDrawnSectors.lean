module

public import Paper2.RuralSectorWalls

/-! The seven marked strips are pairwise disjoint closed Jordan regions. -/

public section

namespace Paper2.RuralStrip.OrderedRimPair

open Set SimpleGraph GraphMinor DrawnPath

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}
variable {P : MarkedRimPair D} (R : OrderedRimPair P) (hom : D.Homogeneous)
variable (E : HP25.PlaneEmbedding G (range P.apices)ᶜ)

@[expose] def facialCurve : Set ℂ := lines E (R.rim 0) (R.rim 0).length

/-- The drawn arcs are the actual marked subwalks and the sectors are
the bounded sides of their outlines. -/
structure DrawnSectors where
  near : Fin 7 → unitInterval → ℂ
  far : Fin 7 → unitInterval → ℂ
  cross : Fin 7 → unitInterval → ℂ
  cut : ∀ i, Surface.IsCut (R.facialCurve E) (near i) (far i) (cross i)
  near_image : ∀ i, range (near i) = lines E (R.sideArc hom i 0) (R.sideArc hom i 0).length
  far_image : ∀ i, range (far i) = lines E (R.sideComplement i 0) (R.sideComplement i 0).length
  cross_image : ∀ i, range (cross i) = lines E (R.divider hom i) (R.divider hom i).length
  jordan : Surface.IsJordanParts (R.facialCurve E)
  disjoint : Pairwise fun i j => Disjoint
    (Surface.closedInner (Surface.side (near i) (cross i)))
    (Surface.closedInner (Surface.side (near j) (cross j)))

theorem exists_drawn_sectors (inside : E.U ⊆ Surface.closedInner (R.facialCurve E)) :
    Nonempty (DrawnSectors R hom E) := by
  classical
  have local_cut (k : Fin 7) := R.drawn_rim_cut hom k E inside
  obtain ⟨jordan⟩ := (local_cut 0).1
  choose a b e hcut ha hb he using fun k => (local_cut k).2
  let F (i : Fin 7) := Surface.side (a i) (e i)
  have support (i : Fin 7) : walkVertices ((R.sideArc hom i 0).append (R.divider hom i).reverse)
      ⊆ (range P.apices)ᶜ := by
    intro x hx
    change x ∈ ((R.sideArc hom i 0).append (R.divider hom i).reverse).support at hx
    simp only [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hx
    exact hx.elim
      (fun h => Set.disjoint_left.mp (R.avoids_apices 0) (R.sideArc_le hom i 0 h))
      (fun h => R.divider_retained hom i h)
  have edgeImage (i : Fin 7) : F i = lines E ((R.sideArc hom i 0).append (R.divider hom i).reverse)
      (((R.sideArc hom i 0).append (R.divider hom i).reverse).length) := by
    change range (a i) ∪ range (e i) = _
    rw [ha, he, lines_append, lines_reverse]
  have apart : Pairwise fun i j => Disjoint (F i) (F j) := by
    intro i j hij
    rw [edgeImage, edgeImage]
    exact lines_disjoint E _ _ (support i) (support j) (R.sector_outlines_disjoint hom hij)
  have outer_point {i j : Fin 7} (hij : i ≠ j) :
      (F i \ Surface.closedInner (F j)).Nonempty := by
    refine ⟨a i 0, Or.inl (mem_range_self _), ?_⟩
    intro h
    have hm : a i 0 ∈ R.facialCurve E := by
      change a i 0 ∈ lines E (R.rim 0) (R.rim 0).length
      rw [← (hcut i).union]
      exact Or.inl (mem_range_self _)
    have h' := ((hcut j).closedInner_facts (Surface.isJordanParts jordan)).2.2.2.2.1 ⟨h, hm⟩
    exact Set.disjoint_left.mp (apart hij) (Or.inl (mem_range_self _)) (Or.inl h')
  refine ⟨⟨a, b, e, hcut, ha, ?_, he, Surface.isJordanParts jordan, ?_⟩⟩
  · intro i
    rw [hb, lines_reverse]
  · intro i j hij
    have c : IsPreconnected (F j) :=
      IsPreconnected.union' ⟨a j 0, mem_range_self _, ⟨0, (hcut j).a_zero.symm⟩⟩
        (isPreconnected_range (hcut j).arc_a.1) (isPreconnected_range (hcut j).arc_e.1)
    exact closed_sectors_disjoint (hcut i).oArc_side (hcut j).oArc_side c
      (apart hij) (outer_point hij) (outer_point hij.symm)

end Paper2.RuralStrip.OrderedRimPair
