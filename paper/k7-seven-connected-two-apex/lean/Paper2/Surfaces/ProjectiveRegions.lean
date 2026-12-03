module

public import Paper2.Surfaces.MeshTangle

/-! Select the unique non-planar component surviving a bounded deletion,
and verify the compatibility of this selection with enlarging a separator. -/

@[expose] public section

namespace Paper2.Surfaces

open Set SimpleGraph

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
