module

public import Paper2.HighTangle.CleanDiscWallNest

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 Surface Set SimpleGraph

attribute [local instance] wallVertexOrder

variable {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

/-- A literal concentric system in the cleared core, with its outer disc
clean and pairwise disjoint guards enclosing the requested subwalls. -/
structure SphericalCut.CleanWallSystem (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
    {b : ℕ} (C : TrackedClearing cut.coreDrawing.drawing cut.designated b) (rings guards width : ℕ) where
  size : ℕ
  subdivision : TemplateSubdivision (sphereWallSimpleGraph size) (cut.coreDrawing.restrictGraph C.drawing)
  working : Fin (rings + 1) → WallRectangle size
  guard : Fin guards → WallRectangle size
  workingDisc : ∀ i, (working i).Enclosure subdivision (cut.coreDrawing.restrictDrawing C.subdrawing)
  guardDisc : ∀ j, (guard j).Enclosure subdivision (cut.coreDrawing.restrictDrawing C.subdrawing)
  ordered : ∀ ⦃i j⦄, i < j → (workingDisc j).disc ⊆ interior (workingDisc i).disc
  guardInside : ∀ i j, (guardDisc j).disc ⊆ interior (workingDisc i).disc
  guardsDisjoint : Pairwise fun i j => Disjoint (guardDisc i).disc (guardDisc j).disc
  subwall : ∀ j, ∃ f : sphereWallSimpleGraph width ↪g sphereWallSimpleGraph size,
    range f ⊆ (guard j).interior
  noDesignated : ∀ f ∈ C.designated, Disjoint (workingDisc 0).disc f
  unlabelled : ∀ x : cut.vertices, (cut.drawing.vertex x).val ∈ interior (workingDisc 0).disc →
    ∀ a ∈ cut.apices, ¬ G.Adj x.val a

/-- The drawn image of every walk of an enclosed subwall lies strictly
inside its guard disc, including the replacement paths of its edges. -/
theorem SphericalCut.CleanWallSystem.subwall_inside {cut : SphericalCut T A₀ a₁ u₁ b₁ h}
    {b rings guards width : ℕ} {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
    (W : cut.CleanWallSystem C rings guards width) (j : Fin guards) :
    ∃ f : sphereWallSimpleGraph width ↪g sphereWallSimpleGraph W.size,
      ∀ {x y : WallVertex width} (P : (sphereWallSimpleGraph width).Walk x y),
        (W.subdivision.drawnWalk (cut.coreDrawing.restrictDrawing C.subdrawing) (P.map f.toHom)).U ⊆
          interior (W.guardDisc j).disc := by
  obtain ⟨f, hf⟩ := W.subwall j
  refine ⟨f, fun P => (W.guardDisc j).inside _ ?_⟩
  intro v hv
  have hv' : v ∈ (P.map f.toHom).support := hv
  rw [Walk.support_map] at hv'
  obtain ⟨z, _, rfl⟩ := List.mem_map.1 hv'
  exact hf ⟨z, rfl⟩

private theorem wall_circuit_isCircuit {m : ℕ} {V : Type} {L : SimpleGraph V}
    (S : TemplateSubdivision (sphereWallSimpleGraph m) L) (D : SurfaceGraphDrawing SphereSpace L)
    {x : WallVertex m} (P : (sphereWallSimpleGraph m).Walk x x) (hP : P.IsCycle) :
    (S.drawnWalk D P).IsCircuit := by
  obtain ⟨J, _, hJ, hJV, hJE⟩ := D.circuit_subdrawing (S.liftWalk_isCycle hP)
  have heq : J = S.drawnWalk D P := by
    apply Surface.Drawing.ext_of_V_E
    · rw [hJV]
      change _ = (GM11.walkDrawing D.drawing (D.walk (S.liftWalk P))).V
      rw [GM11.walkDrawing_V, D.walk_support]
      ext z
      exact List.mem_map.symm
    · rw [hJE]
      change _ = (GM11.walkDrawing D.drawing (D.walk (S.liftWalk P))).E
      rw [GM11.walkDrawing_E, D.walk_edges]
      ext e
      exact List.mem_map.symm
  exact heq ▸ hJ

/-- A sufficiently large respectful order plants the entire working and
guard system after clearing all major-apex neighbours. -/
theorem SphericalCut.plant_clean_wall_system (dt : DT2014_27) (b rings guards width : ℕ) :
    ∃ d : ℕ, 1 ≤ d ∧ ∀ {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)}
      {T : HostTangle G} {A₀ : Set (Fin n)} (cut : SphericalCut T A₀ a₁ u₁ b₁ h)
      (C : TrackedClearing cut.coreDrawing.drawing cut.designated b)
      (_ : ∀ a ∈ cut.major, cut.apexNeighbours C.drawing a = ∅)
      {θ : ℕ} {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
      {δ : Set SphereSpace → Set SphereSpace → ℕ}, GM14.HasTangleMetric C.drawing θ t δ → d ≤ θ →
      Nonempty (cut.CleanWallSystem C rings guards width) := by
  classical
  obtain ⟨m, working, guard, hwork, hguards, hguardSep, hcopySep, hsubwall⟩ :=
    exists_wall_enclosure_layout (b + 1) (rings + 1) guards width
  obtain ⟨d, hd, plant⟩ := plant_wall_in_subdrawing dt sphereSpace_isClosedSurface sphereSpace_isSphere m
  refine ⟨d, hd, ?_⟩
  intro n a₁ u₁ b₁ h G T A₀ cut C hclear θ t δ hMetric hθ
  obtain ⟨S⟩ := plant cut.coreDrawing C.subdrawing hMetric hθ
  let D := cut.coreDrawing.restrictDrawing C.subdrawing
  let E (i : Fin (b + 1)) (j : Fin (rings + 1)) := ((working i j).drawn_enclosure S D).some
  let F (i : Fin (b + 1)) (j : Fin guards) := ((guard i j).drawn_enclosure S D).some
  let R (i : Fin (b + 1)) := S.drawnWalk D (E i 0).circuit
  let Δ (i : Fin (b + 1)) := (E i 0).disc
  have hR (i : Fin (b + 1)) : (R i).IsCircuit ∧ (R i).IsSubdrawing C.drawing :=
    ⟨wall_circuit_isCircuit S D _ (E i 0).isCycle, GM11.walkDrawing_isSubdrawing _ _⟩
  have hSep : Pairwise fun i j => Disjoint (Δ i) (Δ j) := by
    intro i j hij
    rcases lt_or_gt_of_ne hij with hij | hji
    · exact (E i 0).disjoint (E j 0) (hcopySep hij 0 0)
    · exact ((E j 0).disjoint (E i 0) (hcopySep hji 0 0)).symm
  obtain ⟨i, hfaces, hclean⟩ := cut.some_unlabelled_circuit_copy C hclear R hR Δ
    (fun i => (E i 0).isClosedDisc) (fun i => (E i 0).frontier_eq) hSep
  refine ⟨⟨m, S, working i, guard i, E i, F i, ?_, ?_, ?_, hsubwall i, hfaces, hclean⟩⟩
  · intro j k hjk
    exact (E i j).nested (E i k) (hwork i hjk)
  · intro j k
    exact (E i j).nested (F i k) (hguards i j k)
  · intro j k hjk
    rcases lt_or_gt_of_ne hjk with h | h
    · exact (F i j).disjoint (F i k) (hguardSep i h)
    · exact ((F i k).disjoint (F i j) (hguardSep i h)).symm

/-- Lemma 4.4 with the two preceding dispersion implications exposed at
their initial and surviving core drawings. Its threshold is uniform in the
host, the tangle and the Section 3 cut. -/
theorem SphericalCut.clean_wall_system_or_two_apex (dt : DT2014_27)
    (zone : DT2014_zone) (clear : DT2014_clear) (faceBound rings guards width r₁ m₁ r₂ m₂ : ℕ) :
    ∃ reserve : ℕ, 1 ≤ reserve ∧
      ∀ {n a₁ u₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
        (cut : SphericalCut T A₀ a₁ u₁ faceBound h),
        r₁ ≤ cut.respectfulOrder →
        apexClearingCost r₁ m₁ + max r₂ (apexClearingCost r₂ m₂ + reserve) ≤ cut.respectfulOrder →
        (∀ {d : Set SphereSpace → Set SphereSpace → ℕ},
          GM14.HasTangleMetric cut.coreDrawing.drawing cut.respectfulOrder cut.orientation d →
          ∀ a ∈ cut.major, ∀ c ∈ cut.major, a ≠ c → r₁ ≤ cut.respectfulOrder →
          cut.ApexDispersed cut.coreDrawing.drawing d r₁ m₁ a →
          cut.ApexDispersed cut.coreDrawing.drawing d r₁ m₁ c → IsTwoApex G) →
        (∀ (C : TrackedClearing cut.coreDrawing.drawing cut.designated (faceBound + (m₁ - 1)))
          {θ : ℕ} {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
          {d' : Set SphereSpace → Set SphereSpace → ℕ}, GM14.HasTangleMetric C.drawing θ t d' →
          r₂ ≤ θ → ∀ a ∈ cut.major, (∀ c ∈ cut.major, c ≠ a → cut.apexNeighbours C.drawing c = ∅) →
          cut.ApexDispersed C.drawing d' r₂ m₂ a → IsTwoApex G) →
        IsTwoApex G ∨ ∃ C : TrackedClearing cut.coreDrawing.drawing cut.designated
          (faceBound + (m₁ - 1) + (m₂ - 1)), Nonempty (cut.CleanWallSystem C rings guards width) := by
  obtain ⟨reserve, hreserve, plant⟩ := SphericalCut.plant_clean_wall_system dt
    (faceBound + (m₁ - 1) + (m₂ - 1)) rings guards width
  refine ⟨reserve, hreserve, ?_⟩
  intro n a₁ u₁ h G T A₀ cut hr hBudget two one
  obtain ⟨d, hMetric⟩ := cut.exists_tangle_metric
  rcases cut.clear_major_apices zone clear sphereSpace_isClosedSurface hMetric
      r₁ m₁ r₂ m₂ reserve hreserve hr hBudget (two hMetric) one with
    htwo | ⟨C, _, _, _, hOrder, hSphereMetric, hClear⟩
  · exact Or.inl htwo
  · exact Or.inr ⟨C, plant cut C hClear hSphereMetric hOrder⟩

end Paper2.HighTangle
