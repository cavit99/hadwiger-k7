module

public import Paper2.StripGluing
public import Paper2.CircleOrderTransforms

@[expose] public section

namespace Paper2.RailDecomp

open Set GraphMinor SimpleGraph SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ} {D : RailDecomp G q (n + 1)}
variable {a b : Fin (n + 1)} {hab : a ≤ b}

/-- The actual strip with no fourth stationary attachment has a
reflected drawing with its exterior boundary order. -/
theorem draw_reflected_strip_without_extra_stationary [Finite V] (ρ : Fin t ↪ Fin q)
    (ht : 2 ≤ t) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices)
    (extra : D.advancingSectionStationary hab ρ \ A = ∅)
    (E : (D.asSectionRailBoundary hab ρ ρ.injective advances).DiscDrawing) :
    ∃ F : HP25.PlaneEmbedding (delete G A) (D.stripSupport hab ρ A),
      F.U ⊆ {z : ℂ | ‖z‖ ≤ 1} ∧
      ClockwiseCircleOrder 1
        (fun i => F.pt ((D.stripSociety hab ρ A moving advances hA).boundary i).val) ∧
      (∀ x ∈ D.stripSupport hab ρ A, F.pt x = star (E.embedding.pt x.val)) ∧
      ∀ x ∈ D.stripSupport hab ρ A, ∀ y ∈ D.stripSupport hab ρ A,
        F.line x y = (starRingEnd ℂ) '' E.embedding.line x.val y.val := by
  classical
  let R := D.asSectionRailBoundary hab ρ ρ.injective advances
  let support := D.stripSupport hab ρ A
  let weight := (D.advancingSectionStationary hab ρ \ A).ncard
  have weight_zero : weight = 0 := by
    change (D.advancingSectionStationary hab ρ \ A).ncard = 0
    rw [extra, ncard_empty]
  have hs (x : ↥Aᶜ) : x ∈ support ↔ x.val ∈ R.vertices := by
    change x.val ∈ (R.vertices ∪ (D.advancingSectionStationary hab ρ \ A)) ↔ x.val ∈ R.vertices
    rw [extra, union_empty]
  have complex_star_inj : Function.Injective (starRingEnd ℂ) := star_injective
  let F₀ := AnnulusCleanup.mapEmbedding E.embedding Complex.continuous_conj.continuousOn
    complex_star_inj.injOn (subset_univ _)
  have F₀image : F₀.U = (starRingEnd ℂ) '' E.embedding.U :=
    AnnulusCleanup.mapEmbedding_U E.embedding _ _ _
  let f (x : support) := x.val.val
  have fp (x : support) : f x ∈ R.vertices := (hs x.val).mp x.property
  let F : HP25.PlaneEmbedding (delete G A) support :=
    PlaneEmbeddingTransport.onSupport F₀ f (fun _ _ he => Subtype.ext (Subtype.ext he))
      fp (fun _ _ h => h)
  have Fpt (x : ↥Aᶜ) (hx : x ∈ support) : F.pt x = star (E.embedding.pt x.val) :=
    PlaneEmbeddingTransport.point_eq F₀ f x hx
  have hFU : F.U = F₀.U :=
    PlaneEmbeddingTransport.onSupport_U _ _ _ _ _
      (fun x hx => by
        have hm : x ∉ A :=
          fun h => Set.disjoint_left.1 (D.advancingSectionVertices_avoids_stationary hab ρ moving) hx (hA h)
        exact ⟨⟨⟨x, hm⟩, (hs ⟨x, hm⟩).mpr hx⟩, rfl⟩)
      (fun _ _ h => h)
  have inside : F.U ⊆ {z : ℂ | ‖z‖ ≤ 1} := by
    rw [hFU, F₀image]
    rintro z ⟨u, hu, rfl⟩
    simpa using E.contained hu
  let S := D.stripSociety hab ρ A moving advances hA
  let hcast : t + t + weight = t + t := by simp [weight_zero]
  let p (i : Fin (t + t + weight)) := F.pt (S.boundary i).val
  have hP (i : Fin (t + t)) :
      p (finSumFinEquiv (.inl i)) = star (E.embedding.pt (R.exteriorBoundary i)) := by
    have hcov : (S.boundary (finSumFinEquiv (.inl i))).val ∈ support :=
      (D.strip_inter_exterior ρ A moving advances hA _).mpr (mem_range_self _)
    change F.pt (S.boundary (finSumFinEquiv (.inl i))).val = _
    rw [Fpt _ hcov,
      show (S.boundary (finSumFinEquiv (.inl i))).val.val = _ from
        D.stripSociety_portal_point ρ A moving advances hA i]
    congr 2
    unfold exteriorBoundary
    cases finSumFinEquiv.symm i <;> rfl
  have eqP : p = (fun i => star (E.embedding.pt (R.exteriorBoundary (Fin.cast hcast i)))) := by
    funext i
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl s =>
      have eq : Fin.cast hcast (finSumFinEquiv (.inl s)) = s := Fin.ext (by simp)
      simpa only [eq] using hP s
    | inr s => exact (Nat.not_lt_zero s.val (weight_zero ▸ s.isLt)).elim
  have horder : ClockwiseCircleOrder 1 p := by
    rw [eqP]
    obtain ⟨θ, inc, span, hθ⟩ := R.exteriorBoundary_clockwise (by omega) E
    exact ⟨θ ∘ Fin.cast hcast, fun _ _ h => inc h, fun a b => span _ _, fun a => hθ _⟩
  exact ⟨F, inside, horder, Fpt, fun x hx y hy =>
    PlaneEmbeddingTransport.line_eq F₀ f x y hx hy⟩

/-- With no fourth stationary attachment, the exterior glues
directly to the reflected strip disc. -/
theorem strip_glue_without_extra_stationary [Finite V] (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices)
    (closed : ∀ i r, D.BridgeAdjacent hab (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    (extra : D.advancingSectionStationary hab ρ \ A = ∅)
    (rural : (D.stripSociety hab ρ A moving advances hA).Rural)
    (E : (D.asSectionRailBoundary hab ρ ρ.injective advances).DiscDrawing) :
    ∃ P : HP25.PlaneEmbedding (delete G A) univ,
      ∀ x ∈ D.stripSupport hab ρ A, P.pt x = star (E.embedding.pt x.val) := by
  obtain ⟨F, inside, order, point, _⟩ :=
    D.draw_reflected_strip_without_extra_stationary ρ ht A moving advances hA extra E
  obtain ⟨P, same⟩ := D.strip_glue_rural ρ ht A moving advances hA closed rural F inside order
  exact ⟨P, fun x hx => (same x hx).trans (point x hx)⟩

end Paper2.RailDecomp

namespace Paper2.GroupedRailSections.RepeatedExtremeTriple

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V} {q n groups g w : ℕ}
variable {D : GroupedRailSections G q n groups g} {j : Fin n}
variable (T : RepeatedExtremeTriple D j w)

theorem planar_without_extra_stationary [Finite V] (input : BoundedTwExternalInputs)
    (hq : 7 ≤ q) (hm : 11 ≤ n) (hg : 7 ≤ g) (hlen : 1000 * (q + 2) < groups)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G)
    (rural : T.society.Rural)
    (extra : D.grouped.advancingSectionStationary T.first_lt_last.le T.rail \ T.triple = ∅) :
    IsPlanar (delete G T.triple) := by
  obtain ⟨E⟩ := T.draw_strip input hq hm hg hlen hG hfree
  obtain ⟨F, _⟩ := D.grouped.strip_glue_without_extra_stationary T.rail T.width T.triple
    T.moving T.advances T.triple_actual.2.1 T.closed_grouped extra rural E
  exact ⟨F⟩

end Paper2.GroupedRailSections.RepeatedExtremeTriple
