module

public import Paper2.HighTangle.ReceiverWallHoleDrawing
public import Paper2.HighTangle.ReceiverMatchingDrawing
import GraphMinor.Surface.Lunes

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.GM16 GraphMinor.Surface

variable {n q : ℕ}

/-- The lattice vertex immediately above each vertical inward spoke. -/
def WallRectangle.receiverGatewayEmbedding (R : WallRectangle n) (a : Fin q ↪ ℕ)
    (right : ∀ i, a i < R.right) : Fin q ↪ ↥R.interiorᶜ :=
  ⟨fun i => R.receiverGateway (a i) (by have := right i; have := R.right_bound; omega),
    fun i j h => a.injective (congrArg (fun v : ↥R.interiorᶜ => v.val.1.val) h)⟩

private noncomputable def receiverLeafPoint (R : WallRectangle n) (a : Fin q ↪ ℕ) (i : Fin q) : ℂ :=
  ⟨a i, (R.top.val : ℝ) - 1 / 4⟩

private noncomputable def receiverLeafDrawing (R : WallRectangle n) (a : Fin q ↪ ℕ) :
    PlaneEmbedding (⊥ : SimpleGraph (Fin q)) univ where
  pt := receiverLeafPoint R a
  line := fun _ _ => ∅
  finite := Set.toFinite _
  injOn := by
    intro i _ j _ h
    apply a.injective
    have he : (a i : ℝ) = (a j : ℝ) := congrArg Complex.re h
    exact_mod_cast he
  line_comm := fun _ _ => rfl
  isLine := fun _ _ _ _ h => h.elim
  inter := fun _ _ _ _ _ _ _ _ h => h.elim
  avoid := fun _ _ _ _ h => h.elim

private theorem receiverLeafDrawing_support (R : WallRectangle n) (a : Fin q ↪ ℕ) :
    (receiverLeafDrawing R a).U = range (receiverLeafPoint R a) := by
  ext z
  constructor
  · rintro (⟨i, _, rfl⟩ | hz)
    · exact mem_range_self i
    · obtain ⟨_, _, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨_, _, hz⟩ := mem_iUnion₂.1 hz
      obtain ⟨f, _⟩ := mem_iUnion.1 hz
      exact f.elim
  · rintro ⟨i, rfl⟩
    exact Or.inl ⟨i, mem_univ _, rfl⟩

/-- A vertical segment stays in its fixed column between the two
endpoint heights. -/
theorem receiver_vertical_segment_coordinates {x h k : ℝ} (hk : k ≤ h) {z : ℂ}
    (hz : z ∈ segment ℝ (⟨x, h⟩ : ℂ) ⟨x, k⟩) : z.re = x ∧ k ≤ z.im ∧ z.im ≤ h := by
  obtain ⟨α, β, hα, hβ, hs, rfl⟩ := hz
  simp only [Complex.add_re, Complex.add_im, Complex.smul_re, Complex.smul_im, smul_eq_mul,
    ← add_mul, hs, one_mul]
  constructor
  · trivial
  · constructor
    · calc
        k = (α + β) * k := by rw [hs, one_mul]
        _ ≤ α * h + β * k := by
          rw [add_mul]
          exact add_le_add (mul_le_mul_of_nonneg_left hk hα) le_rfl
    · calc
        α * h + β * k ≤ (α + β) * h := by
          rw [add_mul]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hk hβ)
        _ = h := by rw [hs, one_mul]

/-- Membership of the plane hole in terms of the real and imaginary
coordinates. -/
theorem WallRectangle.holePlane_coordinates (R : WallRectangle n) (z : ℂ) :
    z ∈ R.holePlane ↔ ((R.left : ℝ) + 1 < z.re ∧ z.re < R.right) ∧
      ((R.bottom.val : ℝ) < z.im ∧ z.im < R.top.val) := by
  have hz : receiverComplexCoordinates (z.re, z.im) = z := by
    apply Complex.ext <;> rfl
  rw [← hz, WallRectangle.holePlane, receiverComplexCoordinates.injective.mem_set_image]
  exact Iff.rfl

/-- Place the receiver in the open wall hole, attach one leaf to each
gateway, and join those leaves to their specified receiver slots. -/
theorem WallRectangle.receiverShell_place (R : WallRectangle n) (a : Fin q ↪ ℕ)
    (left : ∀ i, R.left + 1 < a i) (right : ∀ i, a i < R.right)
    {U : Type} [Finite U] {K : SimpleGraph U} (catalogue : PlaneEmbedding K univ)
    (slot : Fin q ↪ U)
    (below : ∀ z ∈ catalogue.U, z ∈ R.holePlane ∧ z.im ≤ (R.top.val : ℝ) - 1 / 2)
    (atSlot : ∀ i, catalogue.pt (slot i) = ⟨a i, (R.top.val : ℝ) - 1 / 2⟩) :
    let gateway := R.receiverGatewayEmbedding a right
    let collar := receiverMatchedSum R.receiverShell (⊥ : SimpleGraph (Fin q)) gateway (Equiv.refl _).toEmbedding
    let leaf : Fin q ↪ (↥R.interiorᶜ ⊕ Fin q) := ⟨Sum.inr, Sum.inr_injective⟩
    ∃ D : PlaneEmbedding (receiverMatchedSum collar K leaf slot) univ,
      (∀ v, D.pt (Sum.inl (Sum.inl v)) = receiverComplexCoordinates (rectangularGridPoint v.val)) ∧
      (∀ v, D.pt (Sum.inr v) = catalogue.pt v) ∧
      (∀ u v, R.receiverShell.Adj u v →
        D.line (Sum.inl (Sum.inl u)) (Sum.inl (Sum.inl v)) =
          receiverComplexCoordinates '' rectangularGridLine s(u.val, v.val)) := by
  intro gateway collar leaf
  obtain ⟨d, hd, hline, avoidHole⟩ := R.receiverShell_drawing
  let t : ℝ := R.top.val
  let s := receiverLeafDrawing R a
  have leafPoint (i : Fin q) : s.pt i = ⟨a i, t - 1 / 4⟩ := rfl
  have gatePoint (i : Fin q) : d.pt (gateway i) = ⟨a i, t⟩ := by
    rw [hd]
    apply Complex.ext <;> rfl
  have hB : (R.bottom.val : ℝ) + 1 < t := by
    change (R.bottom.val : ℝ) + 1 < (R.top.val : ℝ)
    exact_mod_cast R.inside_height
  have hX (i : Fin q) : (R.left : ℝ) + 1 < (a i : ℝ) ∧ (a i : ℝ) < R.right := by
    exact ⟨by exact_mod_cast left i, by exact_mod_cast right i⟩
  have distinctColumn {i j : Fin q} (h : i ≠ j) : (a i : ℝ) ≠ (a j : ℝ) :=
    fun he => h (a.injective (by exact_mod_cast he))
  have insideUpper (i : Fin q) {z : ℂ} (hXz : z.re = (a i : ℝ))
      (hlo : t - 1 / 2 ≤ z.im) (hhi : z.im < t) : z ∈ R.holePlane :=
    (R.holePlane_coordinates z).2 ⟨hXz ▸ hX i, by linarith, hhi⟩
  have onUpper {i : Fin q} {z : ℂ} (h : z ∈ segment ℝ (d.pt (gateway i)) (s.pt i)) :
      z.re = (a i : ℝ) ∧ t - 1 / 4 ≤ z.im ∧ z.im ≤ t := by
    rw [gatePoint, leafPoint] at h
    exact receiver_vertical_segment_coordinates (by linarith) h
  have onLower {i : Fin q} {z : ℂ} (h : z ∈ segment ℝ (s.pt i) (catalogue.pt (slot i))) :
      z.re = (a i : ℝ) ∧ t - 1 / 2 ≤ z.im ∧ z.im ≤ t - 1 / 4 := by
    rw [leafPoint, atSlot] at h
    exact receiver_vertical_segment_coordinates (by linarith) h
  have leavesAvoid : Disjoint d.U s.U := by
    refine disjoint_left.2 ?_
    intro z hz hs
    rw [show s.U = range (receiverLeafPoint R a) from receiverLeafDrawing_support R a] at hs
    obtain ⟨i, rfl⟩ := hs
    exact disjoint_left.1 avoidHole hz (insideUpper i rfl (by change t - 1 / 2 ≤ t - 1 / 4; linarith)
      (by change t - 1 / 4 < t; linarith))
  have upperEnd (i : Fin q) :
      segment ℝ (d.pt (gateway i)) (s.pt i) ∩ d.U ⊆ {d.pt (gateway i)} := by
    intro z hz
    obtain ⟨hr, hlo, hhi⟩ := onUpper hz.1
    have he : z.im = t := le_antisymm hhi (le_of_not_gt (fun h =>
      disjoint_left.1 avoidHole hz.2 (insideUpper i hr (by linarith) h)))
    rw [mem_singleton_iff, gatePoint]
    exact Complex.ext hr he
  have lowerEnd (i : Fin q) : segment ℝ (d.pt (gateway i)) (s.pt i) ∩ s.U ⊆ {s.pt i} := by
    intro z hz
    have hr := (onUpper hz.1).1
    obtain ⟨j, rfl⟩ := (receiverLeafDrawing_support R a) ▸ hz.2
    change (a j : ℝ) = (a i : ℝ) at hr
    have hji : j = i := a.injective (by exact_mod_cast hr)
    subst j
    exact mem_singleton _
  have upperApart : Pairwise (fun i j => Disjoint
      (segment ℝ (d.pt (gateway i)) (s.pt i)) (segment ℝ (d.pt (gateway j)) (s.pt j))) := by
    intro i j h
    exact disjoint_left.2 fun z hi hj => distinctColumn h ((onUpper hi).1.symm.trans (onUpper hj).1)
  obtain ⟨c, cg, cl, ch, _, _, ctop⟩ :=
    receiver_matched_sum_drawing d s gateway (Equiv.refl _).toEmbedding leavesAvoid upperEnd lowerEnd upperApart
  have catalogueAvoid : Disjoint c.U catalogue.U := by
    refine disjoint_left.2 ?_
    intro z hz hc
    rcases ctop hz with (hz | hz) | hz
    · exact disjoint_left.1 avoidHole hz (below z hc).1
    · obtain ⟨i, rfl⟩ := (receiverLeafDrawing_support R a) ▸ hz
      have ht := (below _ hc).2
      change t - 1 / 4 ≤ t - 1 / 2 at ht
      linarith
    · obtain ⟨i, hz⟩ := mem_iUnion.1 hz
      have hz₀ := (onUpper hz).2.1
      have hz₁ := (below _ hc).2
      change z.im ≤ t - 1 / 2 at hz₁
      linarith
  have onLower' {i : Fin q} {z : ℂ} (h : z ∈ segment ℝ (c.pt (leaf i)) (catalogue.pt (slot i))) :
      z.re = (a i : ℝ) ∧ t - 1 / 2 ≤ z.im ∧ z.im ≤ t - 1 / 4 := by
    change z ∈ segment ℝ (c.pt (Sum.inr i)) (catalogue.pt (slot i)) at h
    rw [cl] at h
    exact onLower h
  have atLeaf (i : Fin q) : segment ℝ (c.pt (leaf i)) (catalogue.pt (slot i)) ∩ c.U ⊆ {c.pt (leaf i)} := by
    intro z hz
    have hi := onLower' hz.1
    rcases ctop hz.2 with (hz | hz) | hz
    · exact (disjoint_left.1 avoidHole hz (insideUpper i hi.1 hi.2.1 (by linarith [hi.2.2]))).elim
    · obtain ⟨j, rfl⟩ := (receiverLeafDrawing_support R a) ▸ hz
      have hre : (a j : ℝ) = (a i : ℝ) := hi.1
      have hji : j = i := a.injective (by exact_mod_cast hre)
      subst j
      change receiverLeafPoint R a i = c.pt (Sum.inr i)
      exact (cl i).symm
    · obtain ⟨j, hz⟩ := mem_iUnion.1 hz
      have hj := onUpper hz
      change z = c.pt (Sum.inr i)
      rw [cl, leafPoint]
      exact Complex.ext hi.1 (le_antisymm hi.2.2 hj.2.1)
  have atCatalogue (i : Fin q) :
      segment ℝ (c.pt (leaf i)) (catalogue.pt (slot i)) ∩ catalogue.U ⊆ {catalogue.pt (slot i)} := by
    intro z hz
    have hh := onLower' hz.1
    rw [mem_singleton_iff, atSlot]
    exact Complex.ext hh.1 (le_antisymm (below z hz.2).2 hh.2.1)
  have lowerApart : Pairwise (fun i j => Disjoint
      (segment ℝ (c.pt (leaf i)) (catalogue.pt (slot i)))
      (segment ℝ (c.pt (leaf j)) (catalogue.pt (slot j)))) := by
    intro i j h
    exact disjoint_left.2 fun z hi hj => distinctColumn h ((onLower' hi).1.symm.trans (onLower' hj).1)
  obtain ⟨D, hD₁, hD₂, hD₃, _, _, _⟩ :=
    receiver_matched_sum_drawing c catalogue leaf slot catalogueAvoid atLeaf atCatalogue lowerApart
  exact ⟨D, fun v => (hD₁ _).trans ((cg v).trans (hd v)), hD₂,
    fun u v h => (hD₃ _ _).trans ((ch u v).trans (hline u v h))⟩

end Paper2.HighTangle
