module

public import Paper2.Surfaces.Drawings

/-! Equality in the two polygon models, including at the corners. -/

@[expose] public section

namespace Paper2.Surfaces

open Set Topology

abbrev Interval := unitInterval

def OnSide (x : Interval) : Prop := x = 0 ∨ x = 1

def SquareBoundary (p : Square) : Prop := OnSide p.1 ∨ OnSide p.2

def intervalFlip (b : Bool) (x : Interval) : Interval :=
  if b then unitInterval.symm x else x

@[simp] theorem intervalFlip_false (x : Interval) : intervalFlip false x = x := rfl
@[simp] theorem intervalFlip_true (x : Interval) : intervalFlip true x = unitInterval.symm x := rfl

private theorem flip_onSide (b : Bool) (x : Interval) :
    OnSide (intervalFlip b x) ↔ OnSide x := by
  cases b
  · rfl
  · change (unitInterval.symm x = 0 ∨ unitInterval.symm x = 1) ↔ (x = 0 ∨ x = 1)
    rw [unitInterval.symm_eq_zero, unitInterval.symm_eq_one, or_comm]

/-- The horizontal generator flips the first coordinate; the vertical
generator flips both. They commute, including at the four corners. -/
def kleinFlip (h v : Bool) (p : Square) : Square :=
  (intervalFlip (h ^^ v) p.1, intervalFlip v p.2)

theorem kleinFlip_comp (a b h v : Bool) (p : Square) :
    kleinFlip a b (kleinFlip h v p) = kleinFlip (a ^^ h) (b ^^ v) p := by
  cases a <;> cases b <;> cases h <;> cases v <;>
    simp [kleinFlip]

private theorem kleinFlip_sides (h v : Bool) (p : Square) :
    (OnSide (kleinFlip h v p).1 ↔ OnSide p.1) ∧
    (OnSide (kleinFlip h v p).2 ↔ OnSide p.2) :=
  ⟨flip_onSide _ _, flip_onSide _ _⟩

private theorem klein_eqv_horizontal {p : Square} (h : OnSide p.1) :
    Relation.EqvGen kleinSide p (kleinFlip true false p) := by
  rcases h with h | h
  · exact .rel _ _ (Or.inl ⟨h, by simp [kleinFlip, h], rfl⟩)
  · exact .symm _ _ (.rel _ _ (Or.inl ⟨by simp [kleinFlip, h], h, rfl⟩))

private theorem klein_eqv_vertical {p : Square} (h : OnSide p.2) :
    Relation.EqvGen kleinSide p (kleinFlip false true p) := by
  rcases h with h | h
  · exact .rel _ _ (Or.inr ⟨h, by simp [kleinFlip, h], rfl⟩)
  · exact .symm _ _ (.rel _ _ (Or.inr ⟨by simp [kleinFlip, h], h,
      by simp [kleinFlip]⟩))

/-- Explicit equality test for the Klein quotient. An active bit requires
the point to lie on the corresponding pair of sides of the square. -/
theorem klein_eqv_iff (p q : Square) :
    Relation.EqvGen kleinSide p q ↔ ∃ h v : Bool,
      (h = true → OnSide p.1) ∧ (v = true → OnSide p.2) ∧ q = kleinFlip h v p := by
  constructor
  · intro he
    induction he with
    | rel p q he =>
      rcases he with ⟨hp, hq, hy⟩ | ⟨hp, hq, hx⟩
      · refine ⟨true, false, fun _ => Or.inl hp, by simp, Prod.ext ?_ hy.symm⟩
        simp [kleinFlip, hp, hq]
      · refine ⟨false, true, by simp, fun _ => Or.inl hp, Prod.ext hx ?_⟩
        simp [kleinFlip, hp, hq]
    | refl p => exact ⟨false, false, by simp, by simp, rfl⟩
    | symm p q _ ih =>
      obtain ⟨h, v, hh, hv, rfl⟩ := ih
      refine ⟨h, v, fun ht => (kleinFlip_sides h v p).1.mpr (hh ht),
        fun vt => (kleinFlip_sides h v p).2.mpr (hv vt), ?_⟩
      rw [kleinFlip_comp]
      cases h <;> cases v <;> rfl
    | trans p q r _ _ ih ih' =>
      obtain ⟨a, b, ha, hb, rfl⟩ := ih
      obtain ⟨h, v, hh, hv, rfl⟩ := ih'
      refine ⟨h ^^ a, v ^^ b, ?_, ?_, kleinFlip_comp h v a b p⟩
      · cases h
        · simpa using ha
        · exact fun _ => (kleinFlip_sides a b p).1.mp (hh rfl)
      · cases v
        · simpa using hb
        · exact fun _ => (kleinFlip_sides a b p).2.mp (hv rfl)
  · rintro ⟨h, v, hh, hv, rfl⟩
    cases h <;> cases v
    · exact .refl _
    · exact klein_eqv_vertical (hv rfl)
    · exact klein_eqv_horizontal (hh rfl)
    · have h₁ := klein_eqv_horizontal (hh rfl)
      have h₂ := klein_eqv_vertical ((kleinFlip_sides true false p).2.mpr (hv rfl))
      rw [kleinFlip_comp] at h₂
      exact h₁.trans _ _ _ h₂

def squareAntipode (p : Square) : Square := (unitInterval.symm p.1, unitInterval.symm p.2)

@[simp] theorem squareAntipode_antipode (p : Square) : squareAntipode (squareAntipode p) = p := by
  simp [squareAntipode]

private theorem boundary_antipode (p : Square) :
    SquareBoundary (squareAntipode p) ↔ SquareBoundary p := by
  exact or_congr (flip_onSide true p.1) (flip_onSide true p.2)

/-- Antipodal boundary pairs are the only nontrivial projective identifications. -/
theorem projective_eqv_iff (p q : Square) :
    Relation.EqvGen projectiveSide p q ↔ p = q ∨ (SquareBoundary p ∧ q = squareAntipode p) := by
  constructor
  · intro h
    induction h with
    | rel p q h =>
      exact Or.inr (by simpa [projectiveSide, SquareBoundary, OnSide, squareAntipode, or_assoc] using h)
    | refl p => exact Or.inl rfl
    | symm p q _ ih =>
      rcases ih with rfl | ⟨h, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨(boundary_antipode p).mpr h, (squareAntipode_antipode p).symm⟩
    | trans p q r _ _ ih ih' =>
      rcases ih with rfl | ⟨h, rfl⟩
      · exact ih'
      rcases ih' with rfl | ⟨h', rfl⟩
      · exact Or.inr ⟨h, rfl⟩
      · exact Or.inl (squareAntipode_antipode p).symm
  · rintro (rfl | h)
    · exact .refl _
    · exact .rel _ _ (by simpa [projectiveSide, SquareBoundary, OnSide, squareAntipode, or_assoc] using h)

abbrev kleinPoint (p : Square) : SurfaceKind.klein.Space :=
  Quotient.mk (Relation.EqvGen.setoid kleinSide) p

abbrev projectivePoint (p : Square) : SurfaceKind.projective.Space :=
  Quotient.mk (Relation.EqvGen.setoid projectiveSide) p

theorem continuous_kleinPoint : Continuous kleinPoint := continuous_quotient_mk'

theorem continuous_projectivePoint : Continuous projectivePoint := continuous_quotient_mk'

theorem kleinPoint_eq_iff (p q : Square) :
    kleinPoint p = kleinPoint q ↔ ∃ h v : Bool,
      (h = true → OnSide p.1) ∧ (v = true → OnSide p.2) ∧ q = kleinFlip h v p :=
  Quotient.eq.trans (klein_eqv_iff p q)

theorem projectivePoint_eq_iff (p q : Square) :
    projectivePoint p = projectivePoint q ↔ p = q ∨ (SquareBoundary p ∧ q = squareAntipode p) :=
  Quotient.eq.trans (projective_eqv_iff p q)

/-- The half-open square contains a unique representative of each point. -/
theorem kleinPoint_injOn_halfOpen :
    InjOn kleinPoint {p : Square | p.1 ≠ 1 ∧ p.2 ≠ 1} := by
  intro p hp q hq he
  obtain ⟨h, v, hh, hv, rfl⟩ := (kleinPoint_eq_iff p q).1 he
  clear he
  cases v
  · cases h
    · rfl
    · have hx := (hh rfl).resolve_right hp.1
      exact (hq.1 (by simp [kleinFlip, hx])).elim
  · have hy := (hv rfl).resolve_right hp.2
    exact (hq.2 (by simp [kleinFlip, hy])).elim

theorem kleinPoint_wrap_right (y : Interval) : kleinPoint (1, y) = kleinPoint (0, y) :=
  (Quotient.sound (.rel _ _ (Or.inl ⟨rfl, rfl, rfl⟩)) :
    kleinPoint (0, y) = kleinPoint (1, y)).symm

theorem kleinPoint_reflect_top (x : Interval) :
    kleinPoint (x, 1) = kleinPoint (unitInterval.symm x, 0) :=
  (Quotient.sound (.rel _ _ (Or.inr ⟨rfl, rfl, by simp⟩)) :
    kleinPoint (unitInterval.symm x, 0) = kleinPoint (x, 1)).symm

theorem kleinPoint_exists_halfOpen (z : SurfaceKind.klein.Space) :
    ∃ p : Square, p.1 ≠ 1 ∧ p.2 ≠ 1 ∧ kleinPoint p = z := by
  obtain ⟨⟨x, y⟩, rfl⟩ := Quotient.exists_rep z
  by_cases hy : y = 1
  · subst y
    by_cases h : unitInterval.symm x = 1
    · exact ⟨(0, 0), zero_ne_one, zero_ne_one,
        (kleinPoint_wrap_right 0).symm.trans (h ▸ (kleinPoint_reflect_top x).symm)⟩
    · exact ⟨_, h, zero_ne_one, (kleinPoint_reflect_top x).symm⟩
  · by_cases hx : x = 1
    · subst x
      exact ⟨(0, y), zero_ne_one, hy, (kleinPoint_wrap_right y).symm⟩
    · exact ⟨(x, y), hx, hy, rfl⟩

theorem kleinPoint_eq_of_interior {p q : Square}
    (hx : ¬ OnSide p.1) (hy : ¬ OnSide p.2) (he : kleinPoint p = kleinPoint q) : p = q := by
  obtain ⟨h, v, hh, hv, rfl⟩ := (kleinPoint_eq_iff p q).mp he
  cases h <;> cases v
  · rfl
  · exact (hy (hv rfl)).elim
  · exact (hx (hh rfl)).elim
  · exact (hx (hh rfl)).elim

/-- Open sets away from the seams are open in the quotient, with no other
preimages under the projection. -/
theorem kleinPoint_image_preimage_interior {A : Set Square}
    (hA : ∀ p ∈ A, ¬ OnSide p.1 ∧ ¬ OnSide p.2) :
    kleinPoint ⁻¹' (kleinPoint '' A) = A := by
  refine subset_antisymm ?_ (subset_preimage_image _ _)
  intro q h
  obtain ⟨p, hp, he⟩ := h
  exact (kleinPoint_eq_of_interior (hA p hp).1 (hA p hp).2 he) ▸ hp

theorem isOpen_kleinPoint_image_interior {A : Set Square}
    (hA : ∀ p ∈ A, ¬ OnSide p.1 ∧ ¬ OnSide p.2) (ho : IsOpen A) :
    IsOpen (kleinPoint '' A) := by
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (kleinPoint ⁻¹' (kleinPoint '' A))
  rwa [kleinPoint_image_preimage_interior hA]

/-- An open part of the interior of the polygon is a chart in the Klein bottle. -/
noncomputable def kleinPoint_interiorChart {A : Set Square}
    (hA : ∀ p ∈ A, ¬ OnSide p.1 ∧ ¬ OnSide p.2) (ho : IsOpen A) :
    A ≃ₜ kleinPoint '' A := by
  let f : A → SurfaceKind.klein.Space := kleinPoint ∘ Subtype.val
  have hf : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (continuous_kleinPoint.comp continuous_subtype_val)
    (fun p q he => Subtype.ext (kleinPoint_eq_of_interior (hA p p.property).1 (hA p p.property).2 he))
    (fun T hT => by
      rw [show f '' T = kleinPoint '' (Subtype.val '' T) from
        (Set.image_image kleinPoint (Subtype.val : A → Square) T).symm]
      exact isOpen_kleinPoint_image_interior
        (fun p ⟨q, _, he⟩ => he ▸ hA q q.property) (ho.isOpenMap_subtype_val _ hT))
  exact hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by
    simp [f, Set.range_comp]))

theorem projectivePoint_eq_of_interior {p q : Square}
    (hp : ¬ SquareBoundary p) (he : projectivePoint p = projectivePoint q) : p = q :=
  ((projectivePoint_eq_iff p q).mp he).resolve_right (fun h => hp h.1)

theorem projectivePoint_image_preimage_interior {A : Set Square}
    (hA : ∀ p ∈ A, ¬ SquareBoundary p) :
    projectivePoint ⁻¹' (projectivePoint '' A) = A := by
  refine subset_antisymm ?_ (subset_preimage_image _ _)
  rintro _ ⟨p,hp,he⟩
  exact projectivePoint_eq_of_interior (hA p hp) he ▸ hp

theorem isOpen_projectivePoint_image_interior {A : Set Square}
    (hA : ∀ p ∈ A, ¬ SquareBoundary p) (ho : IsOpen A) : IsOpen (projectivePoint '' A) := by
  apply isQuotientMap_quotient_mk'.isOpen_preimage.mp
  change IsOpen (projectivePoint ⁻¹' (projectivePoint '' A))
  rwa [projectivePoint_image_preimage_interior hA]

/-- Open regions of the polygon away from the seam retain their topology
in the projective quotient. -/
noncomputable def projectivePoint_interiorChart {A : Set Square}
    (hA : ∀ p ∈ A, ¬ SquareBoundary p) (ho : IsOpen A) : A ≃ₜ projectivePoint '' A := by
  let f : A → SurfaceKind.projective.Space := projectivePoint ∘ Subtype.val
  have hf : Topology.IsOpenEmbedding f := .of_continuous_injective_isOpenMap
    (continuous_projectivePoint.comp continuous_subtype_val)
    (fun p q he => Subtype.ext (projectivePoint_eq_of_interior (hA p p.property) he))
    (fun T hT => by
      rw [show f '' T = projectivePoint '' (Subtype.val '' T) from
        (Set.image_image projectivePoint (Subtype.val : A → Square) T).symm]
      exact isOpen_projectivePoint_image_interior
        (fun p ⟨q,_,he⟩ => he ▸ hA q q.property) (ho.isOpenMap_subtype_val _ hT))
  exact hf.isEmbedding.toHomeomorph.trans (Homeomorph.setCongr (by simp [f,Set.range_comp]))

private theorem isClosed_side : IsClosed {x : Interval | OnSide x} := by
  exact isClosed_singleton.union isClosed_singleton

private theorem continuous_flip (b : Bool) : Continuous (intervalFlip b) := by
  cases b
  · exact continuous_id
  · exact unitInterval.continuous_symm

private theorem continuous_kleinFlip (h v : Bool) : Continuous (kleinFlip h v) :=
  ((continuous_flip (h ^^ v)).comp continuous_fst).prodMk
    ((continuous_flip v).comp continuous_snd)

/-- The rectangular presentation has a closed equivalence relation. -/
theorem isClosed_kleinRelation :
    IsClosed {p : Square × Square | Relation.EqvGen kleinSide p.1 p.2} := by
  let part (h v : Bool) : Set (Square × Square) :=
    {p | (h = true → OnSide p.1.1) ∧ (v = true → OnSide p.1.2) ∧ p.2 = kleinFlip h v p.1}
  have he : {p : Square × Square | Relation.EqvGen kleinSide p.1 p.2} = ⋃ h, ⋃ v, part h v := by
    ext p
    simpa only [part, mem_ofPred_eq, mem_iUnion] using klein_eqv_iff p.1 p.2
  rw [he]
  apply isClosed_iUnion_of_finite
  intro h
  apply isClosed_iUnion_of_finite
  intro v
  have h₁ : IsClosed {p : Square × Square | h = true → OnSide p.1.1} := by
    cases h
    · simp
    · convert isClosed_side.preimage
        (show Continuous (fun p : Square × Square => p.1.1) from continuous_fst.comp continuous_fst) using 1
      ext p
      simp
  have h₂ : IsClosed {p : Square × Square | v = true → OnSide p.1.2} := by
    cases v
    · simp
    · convert isClosed_side.preimage
        (show Continuous (fun p : Square × Square => p.1.2) from continuous_snd.comp continuous_fst) using 1
      ext p
      simp
  exact h₁.inter (h₂.inter (isClosed_eq continuous_snd ((continuous_kleinFlip h v).comp continuous_fst)))

theorem isClosed_projectiveRelation :
    IsClosed {p : Square × Square | Relation.EqvGen projectiveSide p.1 p.2} := by
  have hBoundary : IsClosed {p : Square | SquareBoundary p} :=
    (isClosed_side.preimage continuous_fst).union (isClosed_side.preimage continuous_snd)
  have hAntipode : Continuous squareAntipode :=
    (unitInterval.continuous_symm.comp continuous_fst).prodMk (unitInterval.continuous_symm.comp continuous_snd)
  have he : {p : Square × Square | Relation.EqvGen projectiveSide p.1 p.2} =
      {p | p.1 = p.2} ∪ ({p | SquareBoundary p.1} ∩ {p | p.2 = squareAntipode p.1}) :=
    Set.ext (fun p => projective_eqv_iff p.1 p.2)
  rw [he]
  exact (isClosed_eq continuous_fst continuous_snd).union
    ((hBoundary.preimage continuous_fst).inter (isClosed_eq continuous_snd (hAntipode.comp continuous_fst)))

/- The closed-map proof also appears in GraphMinor.Surface.Gluing. Using it
here keeps the polygon construction independent of the later surface lemmas. -/
private theorem hausdorff_polygon_quotient (r : Setoid Square)
    (hr : IsClosed {p : Square × Square | r p.1 p.2}) : T2Space (Quotient r) := by
  let q : Square → Quotient r := Quotient.mk r
  have hsat (A : Set Square) (hA : IsClosed A) : IsClosed (q ⁻¹' (q '' A)) := by
    have he : q ⁻¹' (q '' A) = Prod.snd '' ({p : Square × Square | r p.1 p.2} ∩ (A ×ˢ univ)) := by
      ext x
      constructor
      · rintro ⟨a, ha, he⟩
        exact ⟨(a, x), ⟨Quotient.exact he, ha, mem_univ _⟩, rfl⟩
      · rintro ⟨⟨a, x⟩, ⟨he, ha, _⟩, rfl⟩
        exact ⟨a, ha, Quotient.sound he⟩
    rw [he]
    exact (((hr.inter (hA.prod isClosed_univ)).isCompact).image continuous_snd).isClosed
  have hcl : IsClosedMap q := fun A hA =>
    (isQuotientMap_quotient_mk').isClosed_preimage.mp (hsat A hA)
  refine ⟨fun y z hne => ?_⟩
  obtain ⟨a, rfl⟩ := Quotient.exists_rep y
  obtain ⟨b, rfl⟩ := Quotient.exists_rep z
  have hclosed (a : Square) : IsClosed (q ⁻¹' {q a}) := by
    rw [← image_singleton]
    exact hsat {a} isClosed_singleton
  obtain ⟨U, V, hU, hV, ha, hb, hUV⟩ := normal_separation (hclosed a) (hclosed b)
    (Set.disjoint_left.mpr fun _ hy hz => hne (hy.symm.trans hz))
  refine ⟨(q '' Uᶜ)ᶜ, (q '' Vᶜ)ᶜ, (hcl _ hU.isClosed_compl).isOpen_compl,
    (hcl _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
  · rintro ⟨x, hx, he⟩
    exact hx (ha he)
  · rintro ⟨x, hx, he⟩
    exact hx (hb he)
  · refine Set.disjoint_left.mpr ?_
    intro y hy hz
    obtain ⟨x, rfl⟩ := Quotient.exists_rep y
    exact Set.disjoint_left.mp hUV
      (not_not.mp fun hx => hy ⟨x, hx, rfl⟩) (not_not.mp fun hx => hz ⟨x, hx, rfl⟩)

instance kleinSpace_t2 : T2Space SurfaceKind.klein.Space :=
  hausdorff_polygon_quotient _ isClosed_kleinRelation

instance projectiveSpace_t2 : T2Space SurfaceKind.projective.Space :=
  hausdorff_polygon_quotient _ isClosed_projectiveRelation

end Paper2.Surfaces
