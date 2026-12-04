module

public import Paper2.WhitneyFaceExtraction
public import Paper2.RuralFacialPath
public import Paper2.RuralFaceOrientation
public import Paper2.RuralFacialConnectivity

@[expose] public section

namespace Paper2.RuralStrip.MarkedRimPair

open Set SimpleGraph GraphMinor Surface DrawnPath WhitneyFaceExtraction

variable {V : Type} {G : SimpleGraph V} {q n : ℕ} {D : RailDecomp G q (n + 1)}
variable (M : MarkedRimPair D)

/-- The face of the exposed marked rail gives the actual closed
facial disc. Its boundary contains the entire marked rail in order;
the returned inner rim and all marked rungs have their required
contacts on its complementary side. -/
theorem facial_rims_of_exposed [Finite V] (hom : D.Homogeneous) (euler : BipartiteEulerBound)
    (conn : IsKConnected 4 (delete G (range M.apices)))
    (E : HP25.PlaneEmbedding G (range M.apices)ᶜ) {f : Set ℂ} (hf : f ∈ E.faces)
    (exposed : let p := D.route M.F.middleOrder (M.rails 0)
      lines E p p.length ⊆ frontier f) :
    ∃ (R : OrderedRimPair M) (P : HP25.PlaneEmbedding G (range M.apices)ᶜ),
      P.U ⊆ closedInner (R.facialCurve P) := by
  let A := range M.apices
  let p := D.route M.F.middleOrder (M.rails 0)
  have pX : walkVertices p ⊆ Aᶜ := fun _ hx hA =>
    Set.disjoint_left.mp (D.route_avoids_stationary M.F.middleOrder (M.moving 0))
      hx (M.apices_stationary hA)
  obtain ⟨Δ, C, disc, circuit, sub, boundary, free, insideFace⟩ := exists_facial_circuit E conn hf
  obtain ⟨u, c, cycle, cX, image_c⟩ := cycle_of_sphere_circuit E C circuit sub
  have capture : toSphere '' (frontier f ∩ E.U) ⊆ toSphere '' lines E c c.length := by
    rw [image_c, boundary]
    exact image_frontier_subset_discBd E disc free insideFace
  have contained : lines E p p.length ⊆ lines E c c.length := by
    intro z hz
    have hs := capture (mem_image_of_mem toSphere ⟨exposed hz, lines_subset_drawing E p pX hz⟩)
    obtain ⟨z', hz', h⟩ := hs
    exact toSphere_injective h ▸ hz'
  obtain ⟨back, cyc, supports, curve⟩ := drawn_cycle_append_of_path_edges E cycle
    (D.route_isPath M.F.middleOrder (M.rails 0)) (fun hp => M.middleRail_advances hom 0 hp.eq)
    (edges_of_lines_subset E p c pX cX contained)
  let c' := p.append back
  have c'X : walkVertices c' ⊆ Aᶜ := supports.symm ▸ cX
  have jordan : IsOArc (lines E c' c'.length) :=
    (cycle_append_geometry E p back cyc (M.middleRail_advances hom 0)
      (M.middleRail_length hom 0) c'X).1
  have frontier : frontier f = lines E c' c'.length := by
    refine frontier_of_disc E hf disc jordan ?_ (lines_subset_drawing E c' c'X) free insideFace
    rw [curve, image_c, boundary]
  obtain ⟨E', _, _, _, _, _, inside⟩ := orient_facial_cycle E c' c'X jordan hf frontier
  let incl (x : ↥(univ : Set ↥Aᶜ)) := x.val.val
  have planar : IsPlanar (delete G A) :=
    ⟨PlaneEmbeddingTransport.onSupport E' incl (fun _ _ h => Subtype.ext (Subtype.ext h))
      (fun x => x.val.property) (fun _ _ h => h)⟩
  obtain ⟨apart, contacts⟩ :=
    M.facial_nesting hom (M.returns_straight hom euler planar) E' back cyc c'X inside
  obtain ⟨R, rim, _⟩ := M.ordered_rims_of_facial_cycle hom euler planar back cyc
    (Set.disjoint_left.mpr c'X) apart contacts
  refine ⟨R, E', ?_⟩
  rw [OrderedRimPair.facialCurve, rim]
  exact inside

end Paper2.RuralStrip.MarkedRimPair
