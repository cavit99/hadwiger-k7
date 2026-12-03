module

public import Paper2.Surfaces.MeshTangle
public import Paper2.Surfaces.RobustMesh

/-! Select the unique non-planar component surviving a bounded deletion,
and verify the compatibility of this selection with enlarging a separator. -/

@[expose] public section

namespace Paper2.Surfaces

open Set SimpleGraph Topology Filter

variable {V : Type} {F : SimpleGraph V}

/-- The vertices of a component of a deletion, viewed in the original graph. -/
def componentRegion (Z : Set V) (c : (delete F Z).ConnectedComponent) : Set V :=
  Subtype.val '' c.supp

theorem componentRegion_connected {Z : Set V} (c : (delete F Z).ConnectedComponent) :
    (F.induce (componentRegion Z c)).Connected := by
  let f : c.toSimpleGraph →g F.induce (componentRegion Z c) :=
    ⟨fun v => ⟨v.val.val, v.val, v.property, rfl⟩, fun h => h⟩
  apply c.connected_toSimpleGraph.map f
  rintro ⟨_, v, hv, rfl⟩
  exact ⟨⟨v, hv⟩, rfl⟩

theorem componentRegion_avoids {Z : Set V} (c : (delete F Z).ConnectedComponent) :
    Disjoint (componentRegion Z c) Z := by
  refine Set.disjoint_left.mpr ?_
  rintro _ ⟨v, _, rfl⟩ hv
  exact v.property hv

/-- A connected set avoiding the deletion lies in one component. -/
theorem subset_componentRegion {Z S : Set V} (hS : (F.induce S).Connected) (hZ : Disjoint S Z) :
    ∃ c : (delete F Z).ConnectedComponent, S ⊆ componentRegion Z c := by
  let f : F.induce S →g delete F Z :=
    ⟨fun v => ⟨v.val, fun h => Set.disjoint_left.mp hZ v.property h⟩, fun h => h⟩
  obtain ⟨x⟩ := hS.nonempty
  refine ⟨(delete F Z).connectedComponentMk (f x), ?_⟩
  intro y hy
  let y' : S := ⟨y, hy⟩
  have hr := (hS.preconnected y' x).map f
  exact ⟨f y', ConnectedComponent.sound hr, rfl⟩

private theorem nonplanar_of_containment {S S' : Set V} (h : S ⊆ S')
    (hn : ¬ IsPlanar (F.induce S)) : ¬ IsPlanar (F.induce S') :=
  fun hp => hn (hp.ofEmbedding (F.induceHomOfLE h))

/-- The projective mesh property used in the construction is precisely
existence and uniqueness of a non-planar component after each small deletion. -/
def UniqueNonplanarAfter (F : SimpleGraph V) (b : ℕ) : Prop :=
  ∀ Z : Set V, Z.ncard ≤ b → ∃! c : (delete F Z).ConnectedComponent,
    ¬ IsPlanar (F.induce (componentRegion Z c))

/-- A connected minor surviving a deletion is already present in one
component of the deletion. -/
theorem surviving_minor_in_component {U : Type} [LinearOrder U] {H : SimpleGraph U}
    (hConn : H.Connected) {Z : Set V} (hMinor : IsMinor H (delete F Z)) :
    ∃ c : (delete F Z).ConnectedComponent, IsMinor H (F.induce (componentRegion Z c)) := by
  obtain ⟨M⟩ := hMinor
  let inc : delete F Z →g F := ⟨Subtype.val, fun h => h⟩
  let N := M.comp (MinorModel.ofHom inc Subtype.val_injective)
  let S := N.liftSet univ
  have hH : (H.induce (univ : Set U)).Connected := by
    let f : H →g H.induce (univ : Set U) := ⟨fun v => ⟨v, trivial⟩, fun h => h⟩
    exact hConn.map f fun v => ⟨v.val, rfl⟩
  let K : MinorModel (⊥ : SimpleGraph Unit) H :=
    { bag := fun _ => univ
      connected := fun _ => hH
      disjoint := fun _ _ h => (h rfl).elim
      contact := by intro _ _ h; exact (h : False).elim }
  have hS : (F.induce S).Connected := (K.comp N).connected ()
  have hAvoid : Disjoint S Z := by
    refine Set.disjoint_left.mpr ?_
    rintro x ⟨i, _, y, _, he⟩ hx
    change x = y.val at he
    exact y.property (he ▸ hx)
  obtain ⟨C, hC⟩ := subset_componentRegion hS hAvoid
  exact ⟨C, ⟨restrictHostModel N (fun i x hx => hC ⟨i, trivial, hx⟩)⟩⟩

/-- The remaining topological uniqueness condition is that two disjoint
connected subgraphs of the embedded graph cannot both be non-planar.
Survival of a complete minor of order five supplies existence. -/
theorem uniqueNonplanarAfter_of_clique_survival {b : ℕ}
    (hK : ∀ Z : Set V, Z.ncard ≤ b → IsMinor (clique 5) (delete F Z))
    (hNonplanar : ∀ S : Set V, IsMinor (clique 5) (F.induce S) → ¬ IsPlanar (F.induce S))
    (hTwo : ∀ A B : Set V, Disjoint A B → (F.induce A).Connected → (F.induce B).Connected →
      IsPlanar (F.induce A) ∨ IsPlanar (F.induce B)) : UniqueNonplanarAfter F b := by
  intro Z hZ
  have hc : (clique 5).Connected := SimpleGraph.connected_top
  obtain ⟨c, hm⟩ := surviving_minor_in_component hc (hK Z hZ)
  have hcn := hNonplanar _ hm
  refine ⟨c, hcn, fun d hdn => ?_⟩
  by_contra h
  have hdisj : Disjoint (componentRegion Z c) (componentRegion Z d) := by
    refine Set.disjoint_left.mpr ?_
    rintro v ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    have hxy : y = x := Subtype.ext he
    subst y
    rw [ConnectedComponent.mem_supp_iff] at hx hy
    exact h (hy.symm.trans hx)
  exact (hTwo _ _ hdisj (componentRegion_connected c) (componentRegion_connected d)).elim hcn hdn

/-- The mesh used by Theorem 3.7 follows from a refining family of cellular
triangulations, point avoidance for a complete graph of order five, and
the topological uniqueness property on the projective plane. -/
theorem projective_mesh_of_fine_triangulations {X J : Type}
    [MetricSpace X] [CompactSpace X] [Nonempty X] {f : Filter J} [NeBot f]
    {I : J → Type} [∀ j, Finite (I j)]
    (n : J → ℕ) (G : ∀ j, SimpleGraph (Fin (n j)))
    (D : ∀ j, SimpleDrawing .projective (G j)) (hTri : ∀ j, Triangulates (D j))
    (M : ∀ j, ClosedMesh (X := X) (I := I j) (G j)) (pt : ∀ j, Fin (n j) → X)
    {ε : J → ℝ} (hε : Tendsto ε f (nhds 0))
    (hpt : ∀ j i v, v ∈ (M j).vertices i → pt j v ∈ (M j).carrier i)
    (hd : ∀ j i, ∀ x ∈ (M j).carrier i, ∀ y ∈ (M j).carrier i, dist x y ≤ ε j)
    (hcover : ∀ j, (⋃ i, (M j).carrier i) = univ)
    (hPlace : ∀ (b : ℕ) (p : Fin b → X),
      ∃ T : CompactTemplate (clique 5) X, Disjoint (range p) T.support)
    (hNonplanar : ∀ j (S : Set (Fin (n j))), IsMinor (clique 5) ((G j).induce S) →
      ¬ IsPlanar ((G j).induce S))
    (hTwo : ∀ j (A B : Set (Fin (n j))), Disjoint A B →
      ((G j).induce A).Connected → ((G j).induce B).Connected →
      IsPlanar ((G j).induce A) ∨ IsPlanar ((G j).induce B)) :
    ∀ b, ∃ (m : ℕ) (F : SimpleGraph (Fin m)) (draw : SimpleDrawing .projective F),
      Triangulates draw ∧ UniqueNonplanarAfter F b := by
  intro b
  obtain ⟨j, hj⟩ := (ClosedMesh.eventually_minor_after_deletion b M pt hε hpt hd hcover (hPlace b)).exists
  exact ⟨n j, G j, D j, hTri j, uniqueNonplanarAfter_of_clique_survival hj (hNonplanar j) (hTwo j)⟩

noncomputable def chosenComponent {b : ℕ} (hf : UniqueNonplanarAfter F b)
    (Z : Set V) (hZ : Z.ncard ≤ b) : (delete F Z).ConnectedComponent :=
  Classical.choose (hf Z hZ)

private theorem chosenComponent_property {b : ℕ} (hf : UniqueNonplanarAfter F b)
    (Z : Set V) (hZ : Z.ncard ≤ b) :
    ¬ IsPlanar (F.induce (componentRegion Z (chosenComponent hf Z hZ))) :=
  (Classical.choose_spec (hf Z hZ)).1

/-- Uniqueness and hereditary planarity force the surviving non-planar
components to be nested. -/
noncomputable def persistentNonplanarRegions [Finite V] {b : ℕ} (hf : UniqueNonplanarAfter F b) :
    PersistentRegions F b where
  region Z := by
    classical
    exact if hZ : Z.ncard ≤ b then componentRegion Z (chosenComponent hf Z hZ) else ∅
  connected := by
    classical
    intro Z hZ
    rw [dite_eq_left hZ]
    exact componentRegion_connected _
  avoids := by
    classical
    intro Z
    split
    · exact componentRegion_avoids _
    · exact Set.empty_disjoint Z
  nested := by
    classical
    intro Z Z' hs hZ'
    have hZ := (Set.ncard_le_ncard hs).trans hZ'
    rw [dite_eq_left hZ, dite_eq_left hZ']
    let R := componentRegion Z' (chosenComponent hf Z' hZ')
    have hR : (F.induce R).Connected := componentRegion_connected _
    have hD : Disjoint R Z := (componentRegion_avoids _).mono_right hs
    obtain ⟨c, hc⟩ := subset_componentRegion hR hD
    have hn := nonplanar_of_containment hc (chosenComponent_property hf Z' hZ')
    have he := (Classical.choose_spec (hf Z hZ)).2 c hn
    rwa [he] at hc

theorem persistentNonplanarRegions_not_planar [Finite V] {b : ℕ} (hf : UniqueNonplanarAfter F b)
    (Z : Set V) (hZ : Z.ncard ≤ b) :
    ¬ IsPlanar (F.induce ((persistentNonplanarRegions hf).region Z)) := by
  classical
  change ¬ IsPlanar (F.induce
    (if hz : Z.ncard ≤ b then componentRegion Z (chosenComponent hf Z hz) else ∅))
  rw [dite_eq_left hZ]
  exact chosenComponent_property hf Z hZ

end Paper2.Surfaces
