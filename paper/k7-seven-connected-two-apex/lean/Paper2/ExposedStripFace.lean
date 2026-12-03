module

public import Paper2.StripGluing

@[expose] public section

namespace Paper2

open Set GraphMinor SimpleGraph Topology Metric

/-- The open side of a drawn boundary arc belongs to a single face.
The exterior may meet the arc at its endpoints. All interior points
have a positive clearance from the part of the drawing outside the disc. -/
theorem exposed_arc_in_face {V : Type} {G : SimpleGraph V} {R : Set V}
    (E : HP25.PlaneEmbedding G R) (A : unitInterval → ℂ) (hA : Continuous A)
    (circle : ∀ s, ‖A s‖ = 1) (arc : range A ⊆ E.U)
    {outside : Set ℂ} (ho : IsClosed outside) (hne : outside.Nonempty)
    (cover : E.U ⊆ {z | ‖z‖ ≤ 1} ∪ outside)
    (clear : ∀ s ∈ Ioo (0 : unitInterval) 1, A s ∉ outside) :
    ∃ f ∈ E.faces, range A ⊆ frontier f := by
  let I := Ioo (0 : unitInterval) 1
  let f (s : unitInterval × unitInterval) : ℂ :=
    ((1 + s.2.val * (infDist (A s.1) outside / 2) : ℝ) : ℂ) * A s.1
  have hf : Continuous f := by
    unfold f
    have hδ : Continuous fun s : unitInterval × unitInterval => infDist (A s.1) outside / 2 :=
      ((continuous_infDist_pt outside).comp (hA.comp continuous_fst)).div_const 2
    exact (Complex.continuous_ofReal.comp
      (continuous_const.add ((continuous_subtype_val.comp continuous_snd).mul hδ))).mul
        (hA.comp continuous_fst)
  let collar := f '' (I ×ˢ I)
  have pre : IsPreconnected collar := (isPreconnected_Ioo.prod isPreconnected_Ioo).image _ hf.continuousOn
  have avoid : collar ⊆ univ \ E.U := by
    rintro z ⟨⟨s, t⟩, ⟨hs, ht⟩, rfl⟩
    refine ⟨mem_univ _, ?_⟩
    have hd : 0 < infDist (A s) outside := (ho.notMem_iff_infDist_pos hne).mp (clear s hs)
    have ht₀ : 0 < t.val := ht.1
    have ht₁ : t.val ≤ 1 := t.property.2
    have hp : 0 < t.val * (infDist (A s) outside / 2) := mul_pos ht₀ (by linarith)
    have norm_eq : ‖f (s, t)‖ = 1 + t.val * (infDist (A s) outside / 2) := by
      unfold f
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by dsimp; linarith), circle, mul_one]
    have dist_eq : dist (f (s, t)) (A s) = t.val * (infDist (A s) outside / 2) := by
      rw [dist_eq_norm]
      change ‖((1 + t.val * (infDist (A s) outside / 2) : ℝ) : ℂ) * A s - A s‖ = _
      have he : ((1 + t.val * (infDist (A s) outside / 2) : ℝ) : ℂ) * A s - A s =
          ((t.val * (infDist (A s) outside / 2) : ℝ) : ℂ) * A s := by
        push_cast
        ring
      rw [he, norm_mul, Complex.norm_real, Real.norm_of_nonneg hp.le, circle, mul_one]
    intro hu
    rcases cover hu with h | h
    · change ‖f (s, t)‖ ≤ 1 at h
      rw [norm_eq] at h
      linarith
    · have hle := infDist_le_dist_of_mem (x := A s) h
      rw [_root_.dist_comm (A s) (f (s, t)), dist_eq] at hle
      have h := mul_le_mul_of_nonneg_right ht₁ (show 0 ≤ infDist (A s) outside / 2 by linarith)
      linarith
  have pointI : PathFan.middle ∈ I := by
    change (0 : ℝ) < 1 / 2 ∧ (1 / 2 : ℝ) < 1
    norm_num
  let z := f (PathFan.middle, PathFan.middle)
  have hz : z ∈ collar := ⟨_, ⟨pointI, pointI⟩, rfl⟩
  let face := connectedComponentIn (univ \ E.U) z
  have hfMem : face ∈ E.faces := ⟨z, avoid hz, rfl⟩
  have into : collar ⊆ face := pre.subset_connectedComponentIn hz avoid
  have closureI : closure I = (univ : Set unitInterval) := by
    rw [show I = Ioo (0 : unitInterval) 1 from rfl, closure_Ioo]
    · exact Set.eq_univ_of_forall (fun x => ⟨unitInterval.nonneg x, unitInterval.le_one x⟩)
    · exact fun h => zero_ne_one (congrArg (fun x : unitInterval => x.val) h)
  have hProd : closure (I ×ˢ I) = (univ : Set (unitInterval × unitInterval)) := by
    rw [closure_prod_eq, closureI, univ_prod_univ]
  refine ⟨face, hfMem, ?_⟩
  rintro _ ⟨s, rfl⟩
  have hs : (s, (0 : unitInterval)) ∈ closure (I ×ˢ I) := hProd ▸ mem_univ _
  have hs' : f (s, 0) ∈ closure collar :=
    image_closure_subset_closure_image hf ⟨_, hs, rfl⟩
  have e : f (s, 0) = A s := by simp [f]
  exact ⟨closure_mono into (e ▸ hs'), fun h =>
    ((connectedComponentIn_subset (univ \ E.U) z (interior_subset h)).2 (arc (mem_range_self s)))⟩

namespace RailDecomp

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ} {D : RailDecomp G q (n + 1)}
variable {a b : Fin (n + 1)} {hab : a ≤ b}

/-- A circular arc made of strip edges stays exposed after gluing,
provided any of its edge endpoints in the exterior are arc ends. -/
theorem strip_glue_rural_exposes_arc [Finite V] (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices)
    (closed : ∀ i r, D.BridgeAdjacent hab (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    (rural : (D.stripSociety hab ρ A moving advances hA).Rural)
    (E : HP25.PlaneEmbedding (delete G A) (D.stripSupport hab ρ A))
    (inside : E.U ⊆ {z : ℂ | ‖z‖ ≤ 1})
    (order : ClockwiseCircleOrder 1
      (fun i => E.pt ((D.stripSociety hab ρ A moving advances hA).boundary i).val))
    (p : unitInterval → ℂ) (pCont : Continuous p) (pInj : Function.Injective p)
    (circle : ∀ s, ‖p s‖ = 1)
    (drawn : ∀ s, ∃ u ∈ D.stripSupport hab ρ A, ∃ v ∈ D.stripSupport hab ρ A,
      (delete G A).Adj u v ∧ p s ∈ E.line u v ∧
      (u ∉ D.stripOutside hab ρ A ∨ v ∉ D.stripOutside hab ρ A) ∧
      ∀ x, (x = u ∨ x = v) → x ∈ D.stripOutside hab ρ A → E.pt x = p 0 ∨ E.pt x = p 1) :
    ∃ F : HP25.PlaneEmbedding (delete G A) univ, ∃ f ∈ F.faces,
      range p ⊆ frontier f := by
  obtain ⟨F, outside, _, line, ho, hne, cover, cuff⟩ :=
    D.strip_glue_rural_with_boundary ρ ht A moving advances hA closed rural E inside order
  refine ⟨F, exposed_arc_in_face F p pCont circle ?_ ho hne cover ?_⟩
  · rintro _ ⟨s, rfl⟩
    obtain ⟨u, hu, v, hv, e, on, localEdge, _⟩ := drawn s
    exact Or.inr (mem_iUnion.2 ⟨u, mem_iUnion.2 ⟨mem_univ _, mem_iUnion.2
      ⟨v, mem_iUnion.2 ⟨mem_univ _, mem_iUnion.2 ⟨e, line u hu v hv e localEdge ▸ on⟩⟩⟩⟩⟩)
  · intro s hs outside_s
    obtain ⟨i, hi⟩ : p s ∈ range (fun i =>
        E.pt ((D.stripSociety hab ρ A moving advances hA).boundary i).val) :=
      cuff ▸ And.intro outside_s (circle s)
    let z := (D.stripSociety hab ρ A moving advances hA).boundary i
    have hz := (D.strip_inter_exterior ρ A moving advances hA z).mpr (mem_range_self i)
    obtain ⟨u, hu, v, hv, e, on, _, ends⟩ := drawn s
    have point : E.pt z.val = p s := hi
    have on' : E.pt z.val ∈ E.line u v := point.symm ▸ on
    have endVertex := E.avoid u hu v hv e z.val hz on'
    rcases ends z.val endVertex z.property with left | right
    · exact hs.1.ne' (pInj (hi.symm.trans left))
    · exact hs.2.ne (pInj (hi.symm.trans right))

end RailDecomp

end Paper2
