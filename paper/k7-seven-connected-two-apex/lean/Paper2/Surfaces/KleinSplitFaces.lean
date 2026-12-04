module

public import Paper2.Surfaces.Drawings
public import Paper2.Surfaces.KleinSplitEdges
import GraphMinor.Surface.HoleDisc

/-! Face transport off the split segment and recovery of the closed facial
discs from their lifted frontiers. -/

public section

namespace Paper2.Surfaces

open Set Topology GraphMinor.Surface

/-- Off the segment, the frontier of a lifted face is the lift of its
original frontier. -/
theorem frontier_preimage_off_segment {X : Type} [TopologicalSpace X] [T1Space X]
    {A R : Set X} (hA : IsClosed A) {c : X} {f : X → X}
    (e : ↥(Aᶜ) ≃ₜ ↥(({c} : Set X)ᶜ)) (he : ∀ x : ↥(Aᶜ), (e x).val = f x.val) :
    frontier (f ⁻¹' R) \ A = f ⁻¹' frontier R \ A := by
  let i : ↥(Aᶜ) → X := Subtype.val
  let g : ↥(Aᶜ) → X := Subtype.val ∘ e
  have hg : g = f ∘ i := funext he
  have hOpen : IsOpenMap g := isClosed_singleton.isOpen_compl.isOpenMap_subtype_val.comp
    e.isOpenMap
  have h : i ⁻¹' frontier (f ⁻¹' R) = i ⁻¹' (f ⁻¹' frontier R) := calc
    _ = frontier (i ⁻¹' (f ⁻¹' R)) :=
      hA.isOpen_compl.isOpenMap_subtype_val.preimage_frontier_eq_frontier_preimage
        continuous_subtype_val _
    _ = frontier (g ⁻¹' R) := by rw [hg, preimage_comp]
    _ = g ⁻¹' frontier R := (hOpen.preimage_frontier_eq_frontier_preimage
      (continuous_subtype_val.comp e.continuous) R).symm
    _ = _ := by rw [hg, preimage_comp]
  ext x
  refine ⟨fun ⟨hx, hxA⟩ => ⟨?_,hxA⟩, fun ⟨hx, hxA⟩ => ⟨?_,hxA⟩⟩
  · exact h.subset (show (⟨x, hxA⟩ : ↥(Aᶜ)) ∈ i ⁻¹' frontier (f ⁻¹' R) from hx)
  · exact h.symm.subset (show (⟨x, hxA⟩ : ↥(Aᶜ)) ∈ i ⁻¹' (f ⁻¹' frontier R) from hx)

/-- The preimage of an open face avoiding the collapsed vertex is an
open disc. -/
theorem isOpenDisc_preimage_of_collapse {X : Type} [TopologicalSpace X]
    {A R : Set X} {c : X} {f : X → X} (hf : Continuous f)
    (hFibre : f ⁻¹' ({c} : Set X) = A) (hc : c ∉ R) (hR : IsOpenDisc R)
    (e : ↥(Aᶜ) ≃ₜ ↥(({c} : Set X)ᶜ)) (he : ∀ x : ↥(Aᶜ), (e x).val = f x.val) :
    IsOpenDisc (f ⁻¹' R) := by
  let g : ↥(Aᶜ) → X := Subtype.val ∘ e
  have hg : IsEmbedding g := IsEmbedding.subtypeVal.comp e.isEmbedding
  have hr : R ⊆ range g := by
    intro x hx
    let y : ↥(({c} : Set X)ᶜ) := ⟨x, fun h => hc ((mem_singleton_iff.mp h) ▸ hx)⟩
    exact ⟨e.symm y, congrArg Subtype.val (e.apply_symm_apply y)⟩
  have hImage : Subtype.val '' (g ⁻¹' R) = f ⁻¹' R := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      change f (y : X) ∈ R
      rw [← he y]
      exact hy
    · intro hx
      have hxA : x ∉ A := by
        intro hxA
        exact hc ((mem_singleton_iff.mp (hFibre.symm.subset hxA)) ▸ hx)
      let y : ↥(Aᶜ) := ⟨x, hxA⟩
      refine ⟨y, ?_, rfl⟩
      change (e y).val ∈ R
      rw [he y]
      exact hx
  let toR := hg.homeomorphOfSubsetRange hr
  let toLift := (IsEmbedding.subtypeVal.homeomorphImage (g ⁻¹' R)).trans
    (Homeomorph.setCongr hImage)
  obtain ⟨a⟩ := hR.2
  exact ⟨hR.1.preimage hf, ⟨a.trans (toR.symm.trans toLift)⟩⟩

/-- Open facial regions have closed-disc closures when their frontiers
are circuits and each frontier point also adjoins a different face. -/
theorem closedDisc_of_facial_frontier {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (hX : IsClosedSurface X) {R : Set X} (hR : IsOpenDisc R) (hF : IsOArc (frontier R))
    (hNeighbour : ∀ x ∈ frontier R,
      ∃ U : Set X, IsOpen U ∧ x ∈ closure U ∧ Disjoint R U) :
    IsClosedDisc (closure R) ∧ discBd (closure R) = frontier R := by
  have hSurface : IsSurface X := ⟨hX.1,hX.2.1,fun x => (hX.2.2 x).isManifoldPoint⟩
  have hBd : bd X = ∅ := eq_empty_iff_forall_notMem.mpr fun x h => h (hX.2.2 x)
  have hFr : frontier R = closure R \ R := by rw [frontier, hR.1.interior_eq]
  rw [hFr] at hF hNeighbour ⊢
  apply closure_disc hSurface hR (hBd.symm ▸ disjoint_empty _) hF
  intro x hx
  obtain ⟨U, hU, hxU, hDisj⟩ := hNeighbour x hx
  exact closure_mono (disjoint_left.mp (hDisj.closure_left hU).symm) hxU

end Paper2.Surfaces

namespace Paper2.Surfaces.HegdeThomas

open Set SimpleGraph

/-- A conforming split retains both incident faces of every original edge.
The new edge belongs to the two crossed faces. -/
theorem Split.two_lifted_faces {V : Type} [Finite V] {G : SimpleGraph V}
    {v : V} {S : Split G v} {D : Disks G} (hS : S.Conforming D)
    (hCircuit : ∀ C ∈ D, IsCircuit C)
    (hTwo : ∀ e : G.edgeSet, {C ∈ D | e.val ∈ C.edgeSet}.ncard = 2)
    (f : S.graph.edgeSet) :
    {C ∈ S.disks D | f.val ∈ C.edgeSet}.ncard = 2 := by
  classical
  obtain ⟨e, rfl⟩ := S.labelledEdge_bijective.2 f
  have hInj : InjOn S.lift D :=
    S.lift_injOn_circuits.mono (fun C hC => hCircuit C hC)
  cases e with
  | none =>
    obtain ⟨C, hC, C', hC', hn, hCross, hCross', hOnly, _⟩ := hS
    have heq : {A ∈ S.disks D | (S.labelledEdge none).val ∈ A.edgeSet} =
        {S.lift C, S.lift C'} := by
      ext A
      constructor
      · rintro ⟨⟨P, hP, rfl⟩, hEdge⟩
        rcases hOnly P hP ((S.labelledEdge_none_mem_lift P).mp hEdge) with rfl | rfl
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ rfl
      · intro hA
        rcases mem_insert_iff.mp hA with rfl | hA
        · exact ⟨⟨C, hC, rfl⟩, (S.labelledEdge_none_mem_lift C).mpr hCross⟩
        · obtain rfl := mem_singleton_iff.mp hA
          exact ⟨⟨C', hC', rfl⟩, (S.labelledEdge_none_mem_lift C').mpr hCross'⟩
    rw [heq]
    exact ncard_pair (fun h => hn (hInj hC hC' h))
  | some e =>
    have heq : {A ∈ S.disks D | (S.labelledEdge (some e)).val ∈ A.edgeSet} =
        S.lift '' {C ∈ D | e.val ∈ C.edgeSet} := by
      ext A
      constructor
      · rintro ⟨⟨P, hP, rfl⟩, hEdge⟩
        exact ⟨P, ⟨hP, (S.labelledEdge_some_mem_lift P e).mp hEdge⟩, rfl⟩
      · rintro ⟨P, ⟨hP, hEdge⟩, rfl⟩
        exact ⟨⟨P, hP, rfl⟩, (S.labelledEdge_some_mem_lift P e).mpr hEdge⟩
    rw [heq, (hInj.mono fun _ h => h.1).ncard_image]
    exact hTwo e

end Paper2.Surfaces.HegdeThomas
