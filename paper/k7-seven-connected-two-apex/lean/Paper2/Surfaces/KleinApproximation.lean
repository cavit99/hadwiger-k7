module

public import Paper2.Surfaces.KleinClosedMesh
public import Paper2.Surfaces.PolygonMetric
public import Paper2.Surfaces.RobustMesh
public import Paper2.Surfaces.TemplateCompletion
public import Paper2.Surfaces.HegdeThomas
public import Paper2.Surfaces.DrawingTemplates
public import Paper2.Surfaces.External

/-! Uniform approximation by the concrete Klein-bottle triangulations. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set Topology Filter

noncomputable section

local instance : MetricSpace SurfaceKind.klein.Space := kleinMetric

abbrev MeshSize := {j : ℕ // 4 ≤ j}

def meshSizeFilter : Filter MeshSize := comap Subtype.val atTop

private theorem eventually_large_enough (n : ℕ) : ∀ᶠ j in meshSizeFilter, n ≤ j.val :=
  (eventually_ge_atTop n).comap Subtype.val

/-- A common upper bound on the metric diameters of the closed faces. -/
def meshDiameter (j : MeshSize) : ℝ :=
  (↑((Finset.univ : Finset (Cell j.val)).sup fun c => (Metric.diam (closure (face c))).toNNReal) : ℝ)

theorem dist_le_meshDiameter (j : MeshSize) (c : Cell j.val) {x y : SurfaceKind.klein.Space}
    (hx : x ∈ closure (face c)) (hy : y ∈ closure (face c)) : Dist.dist x y ≤ meshDiameter j := by
  have hb : Bornology.IsBounded (closure (face c)) :=
    (isClosed_closure.isCompact : IsCompact (closure (face c))).isBounded
  apply (Metric.dist_le_diam_of_mem hb hx hy).trans
  have hs : (Metric.diam (closure (face c))).toNNReal ≤
      (Finset.univ : Finset (Cell j.val)).sup (fun d => (Metric.diam (closure (face d))).toNNReal) :=
    Finset.le_sup (f := fun d : Cell j.val => (Metric.diam (closure (face d))).toNNReal)
      (Finset.mem_univ c)
  have hnon : 0 ≤ Metric.diam (closure (face c)) := Metric.diam_nonneg
  rw [← Real.coe_toNNReal _ hnon]
  exact NNReal.coe_le_coe.mpr hs

theorem meshDiameter_tendsto : Tendsto meshDiameter meshSizeFilter (nhds 0) := by
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro a ha
    exact Eventually.of_forall fun j => ha.trans_le (NNReal.coe_nonneg _)
  · intro a ha
    obtain ⟨n, hn⟩ := closedFaces_eventually_small id continuous_id (half_pos ha)
    filter_upwards [eventually_large_enough n] with j hj
    have h₀ : 0 ≤ a / 2 := (half_pos ha).le
    have hdiam (c : Cell j.val) : Metric.diam (closure (face c)) ≤ a / 2 :=
      Metric.diam_le_of_forall_dist_le h₀ (fun x hx y hy => (hn _ hj c x hx y hy).le)
    have hb : meshDiameter j ≤ a / 2 := by
      change (↑((Finset.univ : Finset (Cell j.val)).sup
        fun c => (Metric.diam (closure (face c))).toNNReal) : ℝ) ≤ a / 2
      rw [← Real.coe_toNNReal _ h₀, NNReal.coe_le_coe]
      exact Finset.sup_le (fun c _ => Real.toNNReal_mono (hdiam c))
    exact hb.trans_lt (half_lt_self ha)

/-- Every compact template on the Klein bottle is realised in all
sufficiently fine concrete quotient meshes, with both the marked patches
and the carrier bound retained. -/
theorem eventually_template_minor {U : Type} [LinearOrder U] [Finite U] {H : SimpleGraph U}
    (T : CompactTemplate H SurfaceKind.klein.Space) :
    ∀ᶠ j in meshSizeFilter, ∃ N : MinorModel H (kleinMesh j.val),
      ∀ i, (closedMesh j.property).patch (T.disc i) ⊆ N.bag i ∧
        N.bag i ⊆ (closedMesh j.property).patch T.support :=
  ClosedMesh.eventually_minor_of_compact_within
    (fun j : MeshSize => closedMesh j.property) (fun j => vertexPoint (by have := j.property; omega))
    meshDiameter_tendsto (fun j c _ h => corner_on_closedFace j.property c h)
    (fun j c _ hx _ hy => dist_le_meshDiameter j c hx hy)
    (fun j => closedFaces_cover (by have := j.property; omega))
    T.disc T.lead T.disc_connected T.lead_connected T.disc_disjoint T.lead_clean
    T.leads_disjoint T.disc_in_support T.lead_in_support

/-- One integer mesh threshold realises a fixed template in every later
Klein triangulation. -/
theorem template_minor_for_large_meshes {U : Type} [LinearOrder U] [Finite U] {H : SimpleGraph U}
    (T : CompactTemplate H SurfaceKind.klein.Space) :
    ∃ n : ℕ, 4 ≤ n ∧ ∀ j : MeshSize, n ≤ j.val → ∃ N : MinorModel H (kleinMesh j.val),
      ∀ i, (closedMesh j.property).patch (T.disc i) ⊆ N.bag i ∧
        N.bag i ⊆ (closedMesh j.property).patch T.support := by
  have h := eventually_template_minor T
  unfold meshSizeFilter at h
  rw [eventually_comap, eventually_atTop] at h
  obtain ⟨n, hn⟩ := h
  exact ⟨max 4 n, le_max_left _ _, fun j hj => hn j.val (le_trans (le_max_right _ _) hj) j rfl⟩

/-- A mesh vertex lying in a test set is included in the corresponding patch. -/
theorem vertex_mem_patch (j : MeshSize) (u : Vertex j.val) {B : Set SurfaceKind.klein.Space}
    (h : vertexPoint (by have := j.property; omega) u ∈ B) : u ∈ (closedMesh j.property).patch B := by
  let c : Cell j.val := (u, false)
  let hp : 0 < j.val := by have := j.property; omega
  have hc : canonicalVertex hp u.1.val u.2.val = u := by
    have hn := u.2.isLt.ne
    exact Prod.ext
      (Fin.ext (by simp [canonicalVertex, hn, Nat.mod_eq_of_lt u.1.isLt]))
      (Fin.ext (Nat.mod_eq_of_lt u.2.isLt))
  have hu : u ∈ corners c := by
    by_cases he : u.2.val % 2 = 0
    · have heq : corner c false false = u := by
        simpa only [corner, c, reversedX, he, ite_true, Bool.false_xor, bitNat, Bool.false_eq_true,
          ite_false, Nat.add_zero] using hc
      exact Or.inl heq.symm
    · have heq : corner c true false = u := by
        simpa only [corner, c, reversedX, he, ite_false, Bool.false_eq_true, Bool.not_false,
          Bool.true_xor, Bool.not_true, Bool.false_xor, bitNat, Nat.add_zero] using hc
      exact Or.inr (Or.inl heq.symm)
  exact ⟨c, ⟨vertexPoint hp u, h, corner_on_closedFace j.property c hu⟩, hu⟩

/-- Once the marked Koman template has been placed, a jump between its
marked pieces forces the complete minor uniformly in the mesh size. -/
theorem jump_minor_for_large_meshes
    (T : CompactTemplate kleinMissing SurfaceKind.klein.Space) :
    ∃ n : ℕ, 4 ≤ n ∧ ∀ j : MeshSize, n ≤ j.val → ∀ (G : SimpleGraph (Vertex j.val)),
      kleinMesh j.val ≤ G → ∀ u v, vertexPoint (by have := j.property; omega) u ∈ T.disc 0 →
        vertexPoint (by have := j.property; omega) v ∈ T.disc 1 → G.Adj u v → HasK7Minor G := by
  obtain ⟨n, hn, transfer⟩ := template_minor_for_large_meshes T
  refine ⟨n, hn, ?_⟩
  intro j hj G hG u v hu hv huv
  obtain ⟨N, hN⟩ := transfer j hj
  let inc : kleinMesh j.val →g G := ⟨id, fun h => hG h⟩
  let N' := N.comp (MinorModel.ofHom inc Function.injective_id)
  exact k7_of_klein_jump N' u v
    ⟨u, (hN 0).1 (vertex_mem_patch j u hu), rfl⟩
    ⟨v, (hN 1).1 (vertex_mem_patch j v hv), rfl⟩ huv

/-- The distant-jump threshold is uniform over all pairs at separation
`δ`. The marked template can be chosen separately at each test pair. -/
theorem far_jumps_for_large_meshes {δ : ℝ} (hδ : 0 < δ)
    (hPlace : ∀ x y : SurfaceKind.klein.Space, x ≠ y →
      ∃ T : CompactTemplate kleinMissing SurfaceKind.klein.Space,
        x ∈ interior (T.disc 0) ∧ y ∈ interior (T.disc 1)) :
    ∃ n : ℕ, 4 ≤ n ∧ ∀ j : MeshSize, n ≤ j.val →
      ∀ u v : Vertex j.val, δ ≤ dist (vertexPoint (by have := j.property; omega) u)
        (vertexPoint (by have := j.property; omega) v) →
        HasK7Minor (HegdeThomas.addEdge (kleinMesh j.val) u v) := by
  classical
  let X := SurfaceKind.klein.Space × SurfaceKind.klein.Space
  let K : Set X := {p | δ ≤ dist p.1 p.2}
  have hK : IsCompact K := (isClosed_le continuous_const
    (continuous_fst.dist continuous_snd)).isCompact
  have hne (p : K) : p.val.1 ≠ p.val.2 := by
    intro h
    have hp := p.property
    change δ ≤ dist p.val.1 p.val.2 at hp
    rw [h, _root_.dist_self] at hp
    exact hδ.not_ge hp
  choose T hT₁ hT₂ using fun p : K => hPlace p.val.1 p.val.2 (hne p)
  let O (p : K) : Set X := interior ((T p).disc 0) ×ˢ interior ((T p).disc 1)
  have hO (p : K) : IsOpen (O p) := isOpen_interior.prod isOpen_interior
  have cover : K ⊆ ⋃ p, O p := fun p hp =>
    mem_iUnion.mpr ⟨⟨p,hp⟩, hT₁ ⟨p,hp⟩, hT₂ ⟨p,hp⟩⟩
  obtain ⟨C, hC⟩ := hK.elim_finite_subcover O hO cover
  choose n _ hn using fun p : K => jump_minor_for_large_meshes (T p)
  refine ⟨max 4 (C.sup n), le_max_left _ _, ?_⟩
  intro j hj u v huv
  let pt := vertexPoint (show 0 < j.val by have := j.property; omega)
  obtain ⟨p, hp, hmarks⟩ := mem_iUnion₂.mp (hC (show (pt u, pt v) ∈ K from huv))
  have hlarge := (Finset.le_sup hp : n p ≤ C.sup n).trans ((le_max_right _ _).trans hj)
  have huv' : u ≠ v := fun h => hδ.not_ge (by simpa [h] using huv)
  exact hn p j hlarge _ le_sup_left u v (interior_subset hmarks.1) (interior_subset hmarks.2)
    (Or.inr ⟨huv', Or.inl ⟨rfl,rfl⟩⟩)

/-- The published cut-open drawing yields a compact template whose support
meets the cut disc at exactly the four original terminals. -/
theorem koman_cut_compact_template (ext : SurfaceExternalInputs) :
    ∃ (T : CompactTemplate kleinCut SurfaceKind.klein.Space) (Δ : Set SurfaceKind.klein.Space)
      (rim : Circle ≃ₜ frontier Δ) (angle : Fin 4 → ℝ),
      GraphMinor.Surface.IsClosedDisc Δ ∧ StrictMono angle ∧
      (∀ i, angle i < angle 0 + 2 * Real.pi) ∧
      Δ ∩ T.support = range (fun i : Fin 4 => (rim (Circle.exp (angle i))).val) ∧
      ∀ i : Fin 4, (rim (Circle.exp (angle i))).val ∈ T.disc (Fin.natAdd 7 i) := by
  obtain ⟨D, Δ, hΔ, hinter, rim, angle, hmono, hangle, hmarks⟩ := ext.Koman1969.2
  obtain ⟨T, hT, hvertices⟩ := D.exists_compactTemplate
  have hM i : (rim (Circle.exp (angle i))).val ∈ T.disc (Fin.natAdd 7 i) := by
    rw [hmarks i]
    exact hvertices (Fin.natAdd 7 i)
  refine ⟨T, Δ, rim, angle, hΔ, hmono, hangle, ?_, hM⟩
  have he : range (fun i : Fin 4 => (D.vertex (Fin.natAdd 7 i)).val) =
      range (fun i => (rim (Circle.exp (angle i))).val) :=
    congrArg range (funext fun i => (hmarks i).symm)
  rw [← he, ← hinter]
  refine inter_subset_inter_right _ hT |>.antisymm ?_
  intro x hx
  have hm := hinter ▸ hx
  obtain ⟨i, rfl⟩ := hm
  exact ⟨hx.1, T.disc_in_support _ (hvertices _)⟩

/-- Both of Koman's embedded templates occur as minors of every
sufficiently fine concrete Klein mesh. -/
theorem koman_models_in_large_meshes (ext : SurfaceExternalInputs) :
    ∃ n : ℕ, 4 ≤ n ∧ ∀ j : MeshSize, n ≤ j.val →
      IsMinor kleinMissing (kleinMesh j.val) ∧ IsMinor kleinCut (kleinMesh j.val) := by
  obtain ⟨D⟩ := ext.Koman1969.1
  obtain ⟨T, _, _⟩ := D.exists_compactTemplate
  obtain ⟨T', _, _, _, _, _, _, _, _⟩ := koman_cut_compact_template ext
  obtain ⟨n, hn, h⟩ := template_minor_for_large_meshes T
  obtain ⟨n', _, h'⟩ := template_minor_for_large_meshes T'
  refine ⟨max n n', hn.trans (le_max_left _ _), fun j hj => ?_⟩
  obtain ⟨M, _⟩ := h j ((le_max_left _ _).trans hj)
  obtain ⟨M', _⟩ := h' j ((le_max_right _ _).trans hj)
  exact ⟨⟨M⟩,⟨M'⟩⟩

end

end Paper2.Surfaces.KleinSquareMesh
