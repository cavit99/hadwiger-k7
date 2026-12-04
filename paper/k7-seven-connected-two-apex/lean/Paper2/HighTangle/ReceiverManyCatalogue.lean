module

public import Paper2.HighTangle.ReceiverManyShellPlacement
import Paper2.HighTangle.AnnularCross

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25

variable {n q : ℕ} {I U : Type}

/-- Create all registered catalogue copies by translating a single drawing
to congruent holes. Labels remain the same in every copy. -/
theorem receiver_catalogue_at_translated_holes (base : WallRectangle n) (hole : I → WallRectangle n)
    (a : Fin q ↪ ℕ) (column : I → Fin q ↪ ℕ) (shift : I → ℂ)
    (atLeft : ∀ i, ((hole i).left : ℝ) = (base.left : ℝ) + (shift i).re)
    (atRight : ∀ i, ((hole i).right : ℝ) = (base.right : ℝ) + (shift i).re)
    (atBottom : ∀ i, ((hole i).bottom.val : ℝ) = (base.bottom.val : ℝ) + (shift i).im)
    (atTop : ∀ i, ((hole i).top.val : ℝ) = (base.top.val : ℝ) + (shift i).im)
    (atColumn : ∀ i j, (column i j : ℝ) = (a j : ℝ) + (shift i).re)
    {K : SimpleGraph U} (d : PlaneEmbedding K univ) (slot : Fin q ↪ U)
    (below : ∀ z ∈ d.U, z ∈ base.holePlane ∧ z.im ≤ (base.top.val : ℝ) - 1 / 2)
    (atSlot : ∀ j, d.pt (slot j) = ⟨a j, (base.top.val : ℝ) - 1 / 2⟩) :
    ∃ catalogue : I → PlaneEmbedding K univ,
      (∀ i v, (catalogue i).pt v = d.pt v + shift i) ∧
      (∀ i z, z ∈ (catalogue i).U →
        z ∈ (hole i).holePlane ∧ z.im ≤ ((hole i).top.val : ℝ) - 1 / 2) ∧
      ∀ i j, (catalogue i).pt (slot j) = ⟨column i j, ((hole i).top.val : ℝ) - 1 / 2⟩ := by
  let f (i : I) (z : ℂ) := z + shift i
  have hc (i : I) : Continuous (f i) := continuous_id.add continuous_const
  have hi (i : I) : Function.Injective (f i) := fun _ _ h => add_right_cancel h
  choose catalogue hP hU using fun i => plane_drawing_image d (f i) (hc i).continuousOn (hi i).injOn
  refine ⟨catalogue, fun i v => congrFun (hP i) v, ?_, ?_⟩
  · intro i z hz
    rw [hU i] at hz
    obtain ⟨w, hw, rfl⟩ := hz
    have h := below w hw
    obtain ⟨⟨hl, hr⟩, hb, ht⟩ := (base.holePlane_coordinates w).1 h.1
    constructor
    · apply ((hole i).holePlane_coordinates (f i w)).2
      dsimp only [f, Complex.add_re, Complex.add_im]
      rw [atLeft i, atRight i, atBottom i, atTop i]
      exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
    · dsimp only [f, Complex.add_im]
      rw [atTop i]
      linarith [h.2]
  · intro i j
    rw [congrFun (hP i) (slot j), Function.comp_apply, atSlot j]
    apply Complex.ext
    · change (a j : ℝ) + (shift i).re = (column i j : ℝ)
      exact (atColumn i j).symm
    · change (base.top.val : ℝ) - 1 / 2 + (shift i).im = ((hole i).top.val : ℝ) - 1 / 2
      rw [atTop i]
      ring

end Paper2.HighTangle
