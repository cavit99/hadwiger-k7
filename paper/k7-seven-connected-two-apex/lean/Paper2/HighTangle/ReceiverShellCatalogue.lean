module

public import Paper2.HighTangle.ReceiverConnectedCatalogue
public import Paper2.HighTangle.ReceiverShellPlacement
import GraphMinor.Surface.Cap

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {n q : ℕ}

/-- Choose a closed rectangle strictly inside the wall hole, with all the
receiver slots on its top side. -/
noncomputable def WallRectangle.receiverBox (R : WallRectangle n) : Set ℂ :=
  Icc ((R.left : ℝ) + 3 / 2) ((R.right : ℝ) - 1 / 2) ×ℂ
    Icc ((R.top.val : ℝ) - 1) ((R.top.val : ℝ) - 1 / 2)

noncomputable def WallRectangle.receiverSlotPoints (R : WallRectangle n) (a : Fin q ↪ ℕ) : Fin q ↪ ℂ :=
  ⟨fun i => ⟨a i, (R.top.val : ℝ) - 1 / 2⟩, fun i j h => a.injective (by
    have eq : (a i : ℝ) = (a j : ℝ) := congrArg Complex.re h
    exact_mod_cast eq)⟩

/-- The bounded disc catalogue can be constructed directly in the wall
hole, at the prescribed slots on the top edge of its receiver box. -/
theorem WallRectangle.receiverCatalogue_in_hole (R : WallRectangle n) (a : Fin q ↪ ℕ)
    (left : ∀ i, R.left + 1 < a i) (right : ∀ i, a i < R.right) (N : ℕ) :
    let A := _root_.interior R.receiverBox ∪ range (R.receiverSlotPoints a)
    ∃ (U : Type) (_ : Finite U) (K : SimpleGraph U) (d : PlaneEmbedding K univ)
      (slot : Fin q ↪ U),
      K.Connected ∧
      (∀ z ∈ d.U, z ∈ R.holePlane ∧ z.im ≤ (R.top.val : ℝ) - 1 / 2) ∧
      (∀ i, d.pt (slot i) = R.receiverSlotPoints a i) ∧
      ∀ m ≤ N, ∀ (G : SimpleGraph (Fin m)) (ports : Fin q → Option (Fin m)),
        HasPolygonalRegistration A (R.receiverSlotPoints a) G ports →
        ∃ S : TemplateSubdivision G K, ∀ i v, ports i = some v → S.vertex v = slot i := by
  intro A
  let b := R.receiverSlotPoints a
  let B := R.receiverBox
  let t : ℝ := R.top.val
  have hwidth : (R.left : ℝ) + 8 < (R.right : ℝ) := by exact_mod_cast R.width
  have hheight : (R.bottom.val : ℝ) + 1 < t := by
    change (R.bottom.val : ℝ) + 1 < (R.top.val : ℝ)
    exact_mod_cast R.inside_height
  have convex : Convex ℝ B :=
    ((convex_Icc _ _).is_linear_preimage (f := Complex.reLm) Complex.reLm.isLinear).inter
      ((convex_Icc _ _).is_linear_preimage (f := Complex.imLm) Complex.imLm.isLinear)
  have bIn (i : Fin q) : b i ∈ B := by
    have hL : R.left + 2 ≤ a i := left i
    have hR : a i + 1 ≤ R.right := right i
    have hL' : (R.left : ℝ) + 2 ≤ (a i : ℝ) := by exact_mod_cast hL
    have hR' : (a i : ℝ) + 1 ≤ R.right := by exact_mod_cast hR
    exact Complex.mem_reProdIm.2 ⟨⟨by change (R.left : ℝ) + 3 / 2 ≤ (a i : ℝ); linarith,
      by change (a i : ℝ) ≤ (R.right : ℝ) - 1 / 2; linarith⟩,
      by change t - 1 ≤ t - 1 / 2 ∧ t - 1 / 2 ≤ t - 1 / 2; constructor <;> linarith⟩
  have Ain : A ⊆ B := union_subset interior_subset (range_subset_iff.2 bIn)
  have hb (z : ℂ) (hz : z ∈ B) : z ∈ R.holePlane ∧ z.im ≤ t - 1 / 2 := by
    have hz' := Complex.mem_reProdIm.1 hz
    change ((R.left : ℝ) + 3 / 2 ≤ z.re ∧ z.re ≤ (R.right : ℝ) - 1 / 2) ∧
      (t - 1 ≤ z.im ∧ z.im ≤ t - 1 / 2) at hz'
    have he : receiverComplexCoordinates (z.re, z.im) = z := Complex.ext rfl rfl
    refine ⟨⟨(z.re, z.im), ?_, he⟩, hz'.2.2⟩
    change ((R.left : ℝ) + 1 < z.re ∧ z.re < (R.right : ℝ)) ∧ ((R.bottom.val : ℝ) < z.im ∧ z.im < t)
    exact ⟨⟨by linarith [hz'.1.1], by linarith [hz'.1.2]⟩,
      ⟨by linarith [hz'.2.1], by linarith [hz'.2.2]⟩⟩
  let c : ℂ := ⟨((R.left : ℝ) + (R.right : ℝ)) / 2, t - 3 / 4⟩
  have centre : c ∈ _root_.interior B := by
    apply mem_interior.2
    refine ⟨Ioo ((R.left : ℝ) + 3 / 2) ((R.right : ℝ) - 1 / 2) ×ℂ Ioo (t - 1) (t - 1 / 2), ?_, ?_, ?_⟩
    · intro x hx
      exact Complex.mem_reProdIm.2 ⟨Ioo_subset_Icc_self (Complex.mem_reProdIm.1 hx).1,
        Ioo_subset_Icc_self (Complex.mem_reProdIm.1 hx).2⟩
    · exact (isOpen_Ioo.preimage Complex.continuous_re).inter (isOpen_Ioo.preimage Complex.continuous_im)
    · refine Complex.mem_reProdIm.2 ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
      all_goals dsimp [c]; linarith
  have ray (z : ℂ) (hz : z ∈ A) : segment ℝ c z ⊆ A := by
    rintro w ⟨α, β, hα, hβ, hsum, rfl⟩
    rcases eq_or_lt_of_le hα with h | h
    · have he : β = 1 := by linarith
      simpa only [← h, he, zero_smul, one_smul, zero_add] using hz
    · exact Or.inl (by
        rw [add_comm]
        exact convex.combo_self_interior_mem_interior (Ain hz) centre hβ h
          (by rw [add_comm]; exact hsum))
  obtain ⟨U, hU, K, d, slot, connected, hD, hs, realize⟩ :=
    connected_receiver_for_bounded_polygonal_templates N A b (fun i => Or.inr (mem_range_self i))
      c (Or.inl centre) ray
  exact ⟨U, hU, K, d, slot, connected, fun z hz => hb z (Ain (hD hz)), hs, realize⟩

end Paper2.HighTangle
