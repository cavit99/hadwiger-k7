module

public import Paper2.PathFanDrawing
public import Paper2.StripFanGeometry
public import Paper2.PlaneEmbeddingTransport

@[expose] public section

namespace Paper2.SectionRailBoundary

open Set SimpleGraph GraphMinor Topology AnnulusCleanup

variable {V : Type} {G : SimpleGraph V} {t : ℕ} (R : SectionRailBoundary G t)

def oneFanEmbedding (s : Fin 2) : R.vertices ⊕ Unit ↪ R.vertices ⊕ Fin 2 :=
  ⟨Sum.map id (fun _ => s), by
    intro u v h
    rcases u with u | u <;> rcases v with v | v
    · exact congrArg Sum.inl (Sum.inl.inj h)
    · cases h
    · cases h
    · exact congrArg Sum.inr (Subsingleton.elim _ _)⟩

def oneFanGraph (ht : 2 ≤ t) (s : Fin 2) : SimpleGraph (R.vertices ⊕ Unit) :=
  (R.fanAugment ht).comap (R.oneFanEmbedding s)

/-- Restore a single far-side fan. The resulting graph fits into the
unit disc with the opposite long side still drawn on the circle. -/
theorem one_fan_disc_drawing [Finite V] (ht : 2 ≤ t) (D : R.DiscDrawing) (far : Fin 2) :
    ∃ (A : PathFan.SideArc (D.embedding.pt ∘ R.discBoundary))
      (E : HP25.PlaneEmbedding (R.oneFanGraph ht far) univ),
      E.U ⊆ {z : ℂ | ‖z‖ ≤ 1} ∧
      (∀ x : R.vertices, x.val ∈ R.portals ∨ x.val ∈ R.rail (sideRail ht far.rev) →
        E.pt (.inl x) = D.embedding.pt x.val) ∧
      (∀ x y : R.vertices,
        D.embedding.line x.val y.val ⊆ DrawnPath.lines D.embedding
          (R.walk (sideRail ht far.rev)) (R.walk (sideRail ht far.rev)).length →
        E.line (.inl x) (.inl y) = D.embedding.line x.val y.val) ∧
      E.pt (.inr ()) = A.point PathFan.middle ∧
      A.point 0 = D.embedding.pt (R.left (sideRail ht far)) ∧
      A.point 1 = D.embedding.pt (R.right (sideRail ht far)) := by
  classical
  obtain ⟨A, F, hPoint, hTip, hLine, hRay, hImage, hEnds, disjoint, _⟩ := R.fan_exterior_drawing ht D
  let near := A far.rev
  let remote := A far
  have hfar : far.rev ≠ far := by fin_cases far <;> decide
  have hd : Disjoint (range near.point) (range remote.point) := disjoint hfar
  let graph := R.oneFanGraph ht far
  let f (x : (Set.univ : Set (R.vertices ⊕ Unit))) := R.oneFanEmbedding far x.val
  have hf : Function.Injective f := (R.oneFanEmbedding far).injective.comp Subtype.val_injective
  let E : HP25.PlaneEmbedding graph univ :=
    PlaneEmbeddingTransport.onSupport F f hf (fun _ => mem_univ _) (fun _ _ h => h)
  have point_left (x : R.vertices) : E.pt (.inl x) = D.embedding.pt x.val :=
    (PlaneEmbeddingTransport.point_eq F f (.inl x) (mem_univ _)).trans (hPoint x)
  have point_right (u : Unit) : E.pt (.inr u) = remote.tip :=
    (PlaneEmbeddingTransport.point_eq F f (.inr u) (mem_univ _)).trans (hTip far)
  have line_left (x y : R.vertices) : E.line (.inl x) (.inl y) = D.embedding.line x.val y.val :=
    (PlaneEmbeddingTransport.line_eq F f _ _ (mem_univ _) (mem_univ _)).trans (hLine x y)
  have line_fan (x : R.vertices) (u : Unit) : ∃ v, E.line (.inl x) (.inr u) = range (remote.ray v) := by
    obtain ⟨v, hv⟩ := hRay x far
    exact ⟨v, (PlaneEmbeddingTransport.line_eq F f _ _ (mem_univ _) (mem_univ _)).trans hv⟩
  let squeeze := PathFan.squeezeOneSide near remote
  have hc : Continuous squeeze := PathFan.squeezeOneSide_continuous near remote hd
  have hi : Function.Injective squeeze := PathFan.squeezeOneSide_injective near remote
  let P := AnnulusCleanup.mapEmbedding E hc.continuousOn hi.injOn (subset_univ E.U)
  have hU : P.U = squeeze '' E.U := AnnulusCleanup.mapEmbedding_U _ _ _ _
  have hnear {z : ℂ} (hz : z ∈ range near.point) : squeeze z = z := by
    obtain ⟨v, rfl⟩ := hz
    exact PathFan.squeezeOneSide_fix_near near remote v
  have hray (v s : unitInterval) : ‖squeeze (remote.ray v s)‖ ≤ 1 := by
    rw [show squeeze (remote.ray v s) = _ from PathFan.squeezeOneSide_far_ray near remote hd v s]
    exact PathFan.squeeze_ray_le remote v s
  refine ⟨remote, P, ?_, ?_, ?_, ?_, (hEnds far).1, (hEnds far).2⟩
  · rw [hU]
    rintro _ ⟨z, hz, rfl⟩
    rcases hz with ⟨u, _, rfl⟩ | hz
    · cases u with
      | inl u =>
        rw [point_left]
        exact (PathFan.squeezeOneSide_norm_le near remote _).trans
          (D.contained (Or.inl ⟨u.val, u.property, rfl⟩))
      | inr u =>
        rw [point_right]
        exact hray 0 1
    · obtain ⟨u, hu⟩ := mem_iUnion.1 hz
      obtain ⟨_, hu⟩ := mem_iUnion.1 hu
      obtain ⟨v, hv⟩ := mem_iUnion.1 hu
      obtain ⟨_, hv⟩ := mem_iUnion.1 hv
      obtain ⟨hadj, hz⟩ := mem_iUnion.1 hv
      cases u with
      | inl x =>
        cases v with
        | inl y =>
          rw [line_left] at hz
          exact (PathFan.squeezeOneSide_norm_le near remote _).trans
            (D.contained (Or.inr (mem_iUnion.2 ⟨x.val, mem_iUnion.2 ⟨x.property,
              mem_iUnion.2 ⟨y.val, mem_iUnion.2 ⟨y.property, mem_iUnion.2 ⟨hadj, hz⟩⟩⟩⟩⟩)))
        | inr u =>
          obtain ⟨v, h⟩ := line_fan x u
          rw [h] at hz
          obtain ⟨s, rfl⟩ := hz
          exact hray v s
      | inr u =>
        cases v with
        | inl x =>
          rw [E.line_comm] at hz
          obtain ⟨v, h⟩ := line_fan x u
          rw [h] at hz
          obtain ⟨s, rfl⟩ := hz
          exact hray v s
        | inr v => exact hadj.elim
  · intro x hx
    change squeeze (E.pt (.inl x)) = _
    rw [point_left]
    rcases hx with hx | hx
    · obtain ⟨i, eq⟩ := (R.range_discBoundary ▸ hx : x.val ∈ range R.discBoundary)
      rw [← eq]
      exact PathFan.squeezeOneSide_fix_portal near remote
        (fun i => norm_of_clockwise D.boundary_order zero_le_one i) i
    · apply hnear
      rw [show range near.point = _ from hImage far.rev]
      exact DrawnPath.pt_mem_lines D.embedding _
        (Walk.not_nil_iff_lt_length.mp (fun hn => R.advances _ hn.eq)) (R.within _) hx
  · intro x y h
    change squeeze '' E.line (.inl x) (.inl y) = _
    rw [line_left, Set.image_congr (fun _ hz => hnear ((hImage far.rev).symm ▸ h hz))]
    exact Set.image_id _
  · change squeeze (E.pt (.inr ())) = _
    rw [point_right]
    have hradius : ‖squeeze remote.tip‖ = 1 := by
      rw [show squeeze remote.tip = _ from PathFan.squeezeOneSide_far_ray near remote hd 0 1]
      exact PathFan.squeeze_tip_norm remote
    have ht : remote.tip ≠ 0 := fun he => by
      have hnorm := remote.norm_ray_gt_one 0 1
        (fun h => one_ne_zero (congrArg (fun z : unitInterval => z.val) h))
      change 1 < ‖remote.tip‖ at hnorm
      rw [he, norm_zero] at hnorm
      exact (not_lt_of_ge (zero_le_one : (0 : ℝ) ≤ 1)) hnorm
    have he : direction (squeeze remote.tip) = remote.point PathFan.middle := by
      rw [PathFan.squeezeOneSide_direction near remote ht]
      exact (remote.ray_direction 0 1).trans (congrArg remote.point (PathFan.slide_one 0))
    have hne : squeeze remote.tip ≠ 0 := norm_ne_zero_iff.mp (hradius.symm ▸ one_ne_zero)
    rw [← norm_mul_direction hne, hradius, he, Complex.ofReal_one, one_mul]

end Paper2.SectionRailBoundary
