module

public import Paper2.OrdinaryRuralStrip
public import Paper2.FanTipOrder

@[expose] public section

namespace Paper2.RailDecomp

open Set SimpleGraph GraphMinor SectionRailBoundary

variable {V : Type} {G : SimpleGraph V} {q n t : ℕ} {D : RailDecomp G q (n + 1)}
variable {a b : Fin (n + 1)} {hab : a ≤ b}

/-- Restore a single stationary attachment on the far side of the disc
strip, using only its actual edges. The opposite rail and all portals
keep their original points, and the restored vertex is on the circle. -/
theorem draw_restored_strip_fan [Finite V] (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (far : Fin 2) (d : V) (extra : D.advancingSectionStationary hab ρ \ A = {d})
    (onlyFar : ∀ x ∈ D.advancingSectionVertices hab ρ, G.Adj d x →
      x ∈ (D.route hab (ρ (sideRail ht far))).support)
    (E : (D.asSectionRailBoundary hab ρ ρ.injective advances).DiscDrawing) :
    let R := D.asSectionRailBoundary hab ρ ρ.injective advances
    ∃ (arc : PathFan.SideArc (E.embedding.pt ∘ R.discBoundary))
      (F : HP25.PlaneEmbedding (delete G A) (D.stripSupport hab ρ A)),
      F.U ⊆ {z : ℂ | ‖z‖ ≤ 1} ∧
      (∀ x : ↥Aᶜ, x.val ∈ range (D.stripEnd a b ρ) ∨
        x.val ∈ (D.route hab (ρ (sideRail ht far.rev))).support →
        F.pt x = E.embedding.pt x.val) ∧
      (∀ x y : ↥Aᶜ, s(x.val, y.val) ∈ (D.route hab (ρ (sideRail ht far.rev))).edgeSet →
        F.line x y = E.embedding.line x.val y.val) ∧
      (∀ x : ↥Aᶜ, x.val = d → F.pt x = arc.point PathFan.middle) ∧
      arc.point 0 = E.embedding.pt (R.left (sideRail ht far)) ∧
      arc.point 1 = E.embedding.pt (R.right (sideRail ht far)) := by
  classical
  let R := D.asSectionRailBoundary hab ρ ρ.injective advances
  let core := D.stripSupport hab ρ A
  have ds : d ∈ D.stationaryVertices := D.advancingSectionStationary_subset hab ρ
    (show d ∈ D.advancingSectionStationary hab ρ \ A from extra.symm ▸ mem_singleton d).1
  have hd : d ∉ R.vertices := fun hv =>
    Set.disjoint_left.1 (D.advancingSectionVertices_avoids_stationary hab ρ moving) hv ds
  obtain ⟨arc, F, hF, keep, keepLine, tip, left, right⟩ := R.one_fan_disc_drawing ht E far
  let select (x : core) : R.vertices ⊕ Unit :=
    if hx : x.val.val ∈ R.vertices then .inl ⟨x.val.val, hx⟩ else .inr ()
  have old (x : core) {hx : x.val.val ∈ R.vertices} :
      select x = .inl ⟨x.val.val, hx⟩ := dite_eq_left hx
  have ex (x : core) (hx : x.val.val ∉ R.vertices) : x.val.val = d := by
    have hm : x.val.val ∈ R.vertices ∪ (D.advancingSectionStationary hab ρ \ A) := x.property
    exact mem_singleton_iff.1 (extra ▸ hm.resolve_left hx)
  have inj : Function.Injective select := by
    intro x y he
    by_cases hx : x.val.val ∈ R.vertices <;> by_cases hy : y.val.val ∈ R.vertices
    · rw [old x (hx := hx), old y (hx := hy)] at he
      exact Subtype.ext (Subtype.ext (congrArg (fun z : R.vertices => z.val) (Sum.inl.inj he)))
    · rw [old x (hx := hx), show select y = .inr () from dite_eq_right hy] at he
      cases he
    · rw [show select x = .inr () from dite_eq_right hx, old y (hx := hy)] at he
      cases he
    · exact Subtype.ext (Subtype.ext ((ex x hx).trans (ex y hy).symm))
  have edge (x y : core) (hxy : (delete G A).Adj x.val y.val) :
      (R.oneFanGraph ht far).Adj (select x) (select y) := by
    by_cases hx : x.val.val ∈ R.vertices <;> by_cases hy : y.val.val ∈ R.vertices
    · rw [old x (hx := hx), old y (hx := hy)]
      exact hxy
    · rw [old x (hx := hx), show select y = .inr () from dite_eq_right hy]
      exact onlyFar x.val.val hx ((ex y hy) ▸ hxy.symm)
    · rw [show select x = .inr () from dite_eq_right hx, old y (hx := hy)]
      exact onlyFar y.val.val hy ((ex x hx) ▸ hxy)
    · have he : x.val = y.val := Subtype.ext ((ex x hx).trans (ex y hy).symm)
      exact (hxy.ne he).elim
  let P := PlaneEmbeddingTransport.onSupport F select inj (fun _ => mem_univ _) edge
  have scope := PlaneEmbeddingTransport.onSupport_U_subset F select inj (fun _ => mem_univ _) edge
  refine ⟨arc, P, scope.trans hF, ?_, ?_, ?_, left, right⟩
  · intro x hx
    have hxR : x.val ∈ R.vertices := hx.elim
      (fun h => (D.stripEnd_range ρ ρ.injective advances) ▸ h |> R.portals_subset_vertices)
      (fun h => R.within _ h)
    have hp : x ∈ core := Or.inl hxR
    change PlaneEmbeddingTransport.point F select x = _
    rw [PlaneEmbeddingTransport.point_eq F select x hp, old ⟨x, hp⟩ (hx := hxR)]
    exact keep _ (hx.imp_left (fun h => D.stripEnd_range ρ ρ.injective advances ▸ h))
  · intro x y he
    let i := sideRail ht far.rev
    let p := R.walk i
    have hx := R.within i (p.fst_mem_support_of_mem_edges he)
    have hy := R.within i (p.snd_mem_support_of_mem_edges he)
    change PlaneEmbeddingTransport.line F select x y = _
    rw [PlaneEmbeddingTransport.line_eq F select x y (Or.inl hx) (Or.inl hy),
      old _ (hx := hx), old _ (hx := hy)]
    apply keepLine
    intro z hz
    obtain ⟨j, hj, e⟩ := p.mk_mem_edges_iff_exists.mp he
    refine mem_iUnion.2 ⟨⟨j, hj⟩, ?_⟩
    change z ∈ E.embedding.line (p.getVert j) (p.getVert (j + 1))
    rcases Sym2.eq_iff.mp e with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · rwa [hx, hy]
    · rwa [hx, hy, E.embedding.line_comm]
  · intro x hx
    have hd' : d ∈ D.advancingSectionStationary hab ρ \ A := extra.symm ▸ mem_singleton d
    have hp : x ∈ core := Or.inr (hx.symm ▸ hd')
    have hxR : x.val ∉ R.vertices := hx.symm ▸ hd
    change PlaneEmbeddingTransport.point F select x = arc.point PathFan.middle
    rw [PlaneEmbeddingTransport.point_eq F select x hp,
      show select ⟨x, hp⟩ = .inr () from dite_eq_right hxR, tip]

/-- The reflected strip restores its one surviving attachment in
the far-side gap of the exterior boundary order. -/
theorem draw_reflected_strip_with_extra_stationary [Finite V] (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices)
    (d : V) (extra : D.advancingSectionStationary hab ρ \ A = {d})
    (onlyFar : ∀ x ∈ D.advancingSectionVertices hab ρ, G.Adj d x →
      x ∈ (D.route hab (ρ (sideRail ht 1))).support)
    (E : (D.asSectionRailBoundary hab ρ ρ.injective advances).DiscDrawing) :
    ∃ F : HP25.PlaneEmbedding (delete G A) (D.stripSupport hab ρ A),
      F.U ⊆ {z : ℂ | ‖z‖ ≤ 1} ∧
      ClockwiseCircleOrder 1
        (fun i => F.pt ((D.stripSociety hab ρ A moving advances hA).boundary i).val) ∧
      (∀ x : ↥Aᶜ, x.val ∈ (D.route hab (ρ (sideRail ht 0))).support →
        F.pt x = star (E.embedding.pt x.val)) ∧
      ∀ x y : ↥Aᶜ, s(x.val, y.val) ∈ (D.route hab (ρ (sideRail ht 0))).edgeSet →
        F.line x y = (starRingEnd ℂ) '' E.embedding.line x.val y.val := by
  classical
  let R := D.asSectionRailBoundary hab ρ ρ.injective advances
  let S := D.stripSociety hab ρ A moving advances hA
  obtain ⟨arc, F, inside, keep, keepLine, tip, left, right⟩ :=
    D.draw_restored_strip_fan ρ ht A moving advances 1 d extra onlyFar E
  let F' := AnnulusCleanup.mapEmbedding F Complex.continuous_conj.continuousOn
    (show Function.Injective (starRingEnd ℂ) from star_injective).injOn (subset_univ _)
  have inside' : F'.U ⊆ {z : ℂ | ‖z‖ ≤ 1} := by
    rw [AnnulusCleanup.mapEmbedding_U F _ _ _]
    rintro z ⟨u, hu, rfl⟩
    simpa using inside hu
  let weight := (D.advancingSectionStationary hab ρ \ A).ncard
  have weight_one : weight = 1 := by
    change (D.advancingSectionStationary hab ρ \ A).ncard = 1
    rw [extra, ncard_singleton]
  let hcast : t + t + weight = t + t + 1 := by rw [weight_one]
  let points : Fin (t + t + 1) → ℂ := Fin.lastCases (star (arc.point PathFan.middle))
    (fun i => star (E.embedding.pt (R.exteriorBoundary i)))
  have boundary (i : Fin (t + t + weight)) : F'.pt (S.boundary i).val = points (Fin.cast hcast i) := by
    obtain ⟨s, rfl⟩ := finSumFinEquiv.surjective i
    cases s with
    | inl s =>
      have idx : Fin.cast hcast (finSumFinEquiv (Sum.inl s : Fin (t + t) ⊕ Fin weight)) = s.castSucc :=
        Fin.ext (by simp)
      have val := D.stripSociety_portal_point (hab := hab) ρ A moving advances hA s
      have hv : (S.boundary (finSumFinEquiv (.inl s))).val.val ∈ range (D.stripEnd a b ρ) :=
        ⟨_, val.symm⟩
      change star (F.pt (S.boundary (finSumFinEquiv (.inl s))).val) = _
      rw [idx]
      simp only [points, Fin.lastCases_castSucc]
      rw [keep _ (Or.inl hv), val]
      congr 2
      unfold exteriorBoundary
      cases finSumFinEquiv.symm s <;> rfl
    | inr s =>
      have idx : Fin.cast hcast (finSumFinEquiv (Sum.inr s : Fin (t + t) ⊕ Fin weight)) =
          Fin.last (t + t) := by
        apply Fin.ext
        have hs : s.val < 1 := weight_one ▸ s.isLt
        simp only [finSumFinEquiv_apply_right, Fin.val_cast, Fin.val_natAdd, Fin.val_last]
        omega
      have hv : (S.boundary (finSumFinEquiv (.inr s))).val.val = d :=
        mem_singleton_iff.1 (extra ▸ D.stripSociety_extra_point ρ A moving advances hA s)
      change star (F.pt (S.boundary (finSumFinEquiv (.inr s))).val) = _
      rw [idx]
      simp only [points, Fin.lastCases_last]
      rw [tip _ hv]
  have horder : ClockwiseCircleOrder 1 (fun i => F'.pt (S.boundary i).val) := by
    obtain ⟨θ, inc, span, angle⟩ : ClockwiseCircleOrder 1 points :=
      R.far_fan_tip_clockwise ht E arc left right
    exact ⟨θ ∘ Fin.cast hcast, fun _ _ h => inc h, fun _ _ => span _ _,
      fun i => (boundary i).trans (angle _)⟩
  exact ⟨F', inside', horder, fun x hx => congrArg star (keep x (Or.inr hx)),
    fun x y he => congrArg (Set.image (starRingEnd ℂ)) (keepLine x y he)⟩

/-- Glue the exterior to the reflected strip with its one restored
stationary attachment, keeping the drawing on the marked rail. -/
theorem strip_glue_with_extra_stationary [Finite V] (ρ : Fin t ↪ Fin q) (ht : 2 ≤ t) (A : Set V)
    (moving : ∀ i, ¬ D.Stationary (ρ i)) (advances : ∀ i, D.contact a (ρ i) ≠ D.contact b (ρ i))
    (hA : A ⊆ D.stationaryVertices)
    (closed : ∀ i r, D.BridgeAdjacent hab (ρ i) r → r ∈ range ρ ∨ D.Stationary r)
    (d : V) (extra : D.advancingSectionStationary hab ρ \ A = {d})
    (onlyFar : ∀ x ∈ D.advancingSectionVertices hab ρ, G.Adj d x →
      x ∈ (D.route hab (ρ (sideRail ht 1))).support)
    (rural : (D.stripSociety hab ρ A moving advances hA).Rural)
    (E : (D.asSectionRailBoundary hab ρ ρ.injective advances).DiscDrawing) :
    ∃ P : HP25.PlaneEmbedding (delete G A) univ,
      ∀ x : ↥Aᶜ, x.val ∈ (D.route hab (ρ (sideRail ht 0))).support →
        P.pt x = star (E.embedding.pt x.val) := by
  let R := D.asSectionRailBoundary hab ρ ρ.injective advances
  obtain ⟨F, inside, order, keep, _⟩ :=
    D.draw_reflected_strip_with_extra_stationary ρ ht A moving advances hA d extra onlyFar E
  obtain ⟨P, same⟩ := D.strip_glue_rural ρ ht A moving advances hA closed rural F inside order
  refine ⟨P, fun x hx => ?_⟩
  exact (same x (Or.inl (R.within _ hx))).trans (keep x hx)

end Paper2.RailDecomp
