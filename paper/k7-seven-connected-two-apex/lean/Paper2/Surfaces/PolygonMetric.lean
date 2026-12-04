module

public import Paper2.Surfaces.SquareQuotients
public import Mathlib.Topology.Metrizable.Uniformity
public import Mathlib.Topology.Metrizable.Urysohn

/-! Compatible metrics for the two compact polygon quotients. -/

@[expose] public section

namespace Paper2.Surfaces

open Set Topology TopologicalSpace

/-- For a closed surjection from a compact second-countable space, finite
unions of basic neighbourhoods of each fibre yield a countable basis in
the target. -/
theorem secondCountable_of_compact_closed_surjection {X Y : Type}
    [TopologicalSpace X] [CompactSpace X] [SecondCountableTopology X]
    [TopologicalSpace Y] [T2Space Y] {q : X → Y}
    (hq : Continuous q) (hs : Function.Surjective q) : SecondCountableTopology Y := by
  classical
  let B := countableBasis X
  let : Countable B := (countable_countableBasis X).to_subtype
  let V (s : Finset B) : Set X := ⋃ b ∈ s, (b.val : Set X)
  let N (s : Finset B) : Set Y := (q '' (V s)ᶜ)ᶜ
  have basis := isBasis_countableBasis X
  have ho (s : Finset B) : IsOpen (V s) :=
    isOpen_iUnion fun b => isOpen_iUnion fun _ => basis.isOpen b.property
  have hN (s : Finset B) : IsOpen (N s) :=
    (hq.isClosedMap _ (ho s).isClosed_compl).isOpen_compl
  have hBasis : IsTopologicalBasis (range N) := by
    refine isTopologicalBasis_of_isOpen_of_nhds (fun _ ⟨s, he⟩ => he ▸ hN s) ?_
    intro y U hy hU
    let K := q ⁻¹' {y}
    have hK : IsCompact K := (isClosed_singleton.preimage hq).isCompact
    let C := {b : B // b.val ⊆ q ⁻¹' U}
    have hCov : K ⊆ ⋃ b : C, b.val.val := by
      intro x hx
      have hxu : x ∈ q ⁻¹' U := by
        change q x ∈ U
        rwa [mem_singleton_iff.mp hx]
      obtain ⟨b, hb, hxb, hbU⟩ := basis.exists_subset_of_mem_open hxu (hU.preimage hq)
      exact mem_iUnion.mpr ⟨⟨⟨b, hb⟩, hbU⟩, hxb⟩
    obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun b : C => b.val.val)
      (fun b => basis.isOpen b.val.property) hCov
    let s := t.image Subtype.val
    have hks : K ⊆ V s := by
      intro x hx
      obtain ⟨b, hbt, hxb⟩ := mem_iUnion₂.mp (ht hx)
      exact mem_iUnion₂.mpr ⟨b.val, Finset.mem_image_of_mem _ hbt, hxb⟩
    have hsU : V s ⊆ q ⁻¹' U := by
      intro x hx
      obtain ⟨b, hb, hxb⟩ := mem_iUnion₂.mp hx
      obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hb
      exact c.property hxb
    refine ⟨N s, mem_range_self s, ?_, ?_⟩
    · rintro ⟨x, hx, hxy⟩
      exact hx (hks hxy)
    · intro z hz
      obtain ⟨x, rfl⟩ := hs z
      exact hsU (not_not.mp fun h => hz ⟨x, h, rfl⟩)
  exact ⟨⟨range N, countable_range N, hBasis.eq_generateFrom⟩⟩

instance kleinSpace_compact : CompactSpace SurfaceKind.klein.Space :=
  inferInstanceAs (CompactSpace (Quotient (Relation.EqvGen.setoid kleinSide)))

instance projectiveSpace_compact : CompactSpace SurfaceKind.projective.Space :=
  inferInstanceAs (CompactSpace (Quotient (Relation.EqvGen.setoid projectiveSide)))

instance kleinSpace_secondCountable : SecondCountableTopology SurfaceKind.klein.Space :=
  secondCountable_of_compact_closed_surjection continuous_kleinPoint (fun z => Quotient.exists_rep z)

instance projectiveSpace_secondCountable : SecondCountableTopology SurfaceKind.projective.Space :=
  secondCountable_of_compact_closed_surjection continuous_projectivePoint (fun z => Quotient.exists_rep z)

noncomputable abbrev kleinMetric : MetricSpace SurfaceKind.klein.Space :=
  TopologicalSpace.metrizableSpaceMetric _

noncomputable abbrev projectiveMetric : MetricSpace SurfaceKind.projective.Space :=
  TopologicalSpace.metrizableSpaceMetric _

end Paper2.Surfaces
