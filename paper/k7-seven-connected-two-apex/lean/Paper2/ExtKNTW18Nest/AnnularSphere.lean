module

public import Paper2.ExtKNTW18Nest.AnnularOpening
public import Paper2.ExtKNTW18Leaps
import Paper2.ExtKNTW18Nest.AnnularShell
import GraphMinor.GM07.CuffLayers
import GraphMinor.GM09.DiscDrawing

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18Leaps

variable {V E : Type} {G B : Graph V E}

/-- Transport the stripped shell to the one-point compactification,
with its labelled vertices and both bank normality conditions. -/
theorem annular_shell_on_sphere (Γ : GraphDrawing G EuclideanPlane) (hB : B ≤ G)
    {D R : Set EuclideanPlane} (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hband : graphDrawingSubgraphU Γ B ⊆ R \ interior D)
    (hopen : ∀ e ∈ E(B), Disjoint (graphDrawingEdgeSet Γ e) (frontier D ∪ frontier R)) :
    let ι : EuclideanPlane → OnePoint EuclideanPlane := OnePoint.some
    ∃ M : GraphDrawing B (OnePoint EuclideanPlane),
      M.drawing.U = ι '' graphDrawingSubgraphU Γ B ∧
      (∀ v : V(B), (M.iso.vertexEquiv v).1 = ι (vertexPt Γ v.1)) ∧
      IsClosedDisc (ι '' D) ∧ discBd (ι '' D) = ι '' discBd D ∧
      IsClosedDisc (ι '' R) ∧ discBd (ι '' R) = ι '' discBd R ∧
      Disjoint (discInt (ι '' D)) M.drawing.U ∧
      M.drawing.IsNormal (discBd (ι '' D)) ∧ M.drawing.IsNormal (discBd (ι '' R)) := by
  intro ι
  have hι := OnePoint.isOpenEmbedding_coe (X := EuclideanPlane)
  obtain ⟨hD', hbD⟩ := isClosedDisc_image_injOn hD hD.isCompact
    hι.continuous.continuousOn hι.injective.injOn
  obtain ⟨hR', hbR⟩ := isClosedDisc_image_injOn hR hR.isCompact
    hι.continuous.continuousOn hι.injective.injOn
  obtain ⟨Γ₀, hΓ₀, _, _, hΓ₀v, _, _⟩ := GraphDrawing.ofSubgraph Γ hB
  have hcompact := hR.isCompact.of_isClosed_subset Γ₀.drawing.isClosed_U
    (hΓ₀.symm ▸ hband.trans sdiff_subset)
  obtain ⟨M, hM, _, hMv, _, _, _⟩ := GraphDrawing.transportOn Γ₀ hcompact
    (f := ι) hι.continuous.continuousOn hι.injective.injOn
  have hMU : M.drawing.U = ι '' graphDrawingSubgraphU Γ B := by rw [hM, hΓ₀]
  have hMpt (v : V(B)) : (M.iso.vertexEquiv v).1 = ι (vertexPt Γ v.1) := by
    rw [hMv, hΓ₀v, vertexEquiv_eq_vertexPt]
  have hNorm : M.drawing.IsNormal (ι '' (frontier D ∪ frontier R)) := by
    intro u hu
    obtain ⟨z, hzB, rfl⟩ := hMU ▸ hu.2
    obtain ⟨w, hw, hweq⟩ := hu.1
    have hz := hι.injective hweq ▸ hw
    rcases mem_subgraphU_cases Γ hB hzB with ⟨v, hv, rfl⟩ | ⟨e, he, hze, _⟩
    · exact hMpt ⟨v, hv⟩ ▸ (M.iso.vertexEquiv ⟨v, hv⟩).2
    · exact (Set.disjoint_left.mp (hopen e he) hze hz).elim
  refine ⟨M, hMU, hMpt,
    hD', hbD, hR', hbR, ?_, ?_, ?_⟩
  · refine Set.disjoint_left.mpr ?_
    intro u hu huM
    obtain ⟨z, hzB, rfl⟩ := hMU ▸ huM
    obtain ⟨w, hwD, hwz⟩ := hu.1
    change ι w = ι z at hwz
    have hzD := hι.injective hwz ▸ hwD
    exact hu.2 (hbD.symm ▸ mem_image_of_mem ι
      (frontier_eq_discBd_plane hD ▸ ⟨subset_closure hzD, (hband hzB).2⟩))
  · intro u hu
    exact hNorm ⟨image_mono subset_union_left (frontier_eq_discBd_plane hD ▸ hbD ▸ hu.1), hu.2⟩
  · intro u hu
    exact hNorm ⟨image_mono subset_union_right (frontier_eq_discBd_plane hR ▸ hbR ▸ hu.1), hu.2⟩

/-- Convert the projection of an opened drawing to original vertex
labels. Each original edge has a prescribed lift whose incidences
project to that same edge. -/
theorem annular_projection_labels {T Y : Type} [TopologicalSpace T] [TopologicalSpace Y]
    (M : GraphDrawing B T) (H : Drawing Y) (f : Y → T) (defaultVertex : V)
    (hV : H.V = f ⁻¹' M.drawing.V) (honto : ∀ w ∈ M.drawing.V, ∃ y ∈ H.V, f y = w)
    (eb : E(M.drawing.toGraph) ≃ E(H.toGraph))
    (hproj : ∀ e : E(M.drawing.toGraph), ∀ x y, H.toGraph.IsLink (eb e).1 x y →
      M.drawing.toGraph.IsLink e.1 (f x) (f y)) :
    ∃ π : Y → V, ∃ lift : E(B) ≃ E(H.toGraph),
      (∀ y ∈ H.V, ∃ hv : π y ∈ V(B), (M.iso.vertexEquiv ⟨π y, hv⟩).1 = f y) ∧
      π '' H.V = V(B) ∧
      ∀ e : E(B), ∀ x y, H.toGraph.IsLink (lift e).1 x y → B.IsLink e.1 (π x) (π y) := by
  classical
  let inv (y : Y) (hy : y ∈ H.V) : V(B) :=
    M.iso.vertexEquiv.symm ⟨f y, (show y ∈ f ⁻¹' M.drawing.V from hV ▸ hy)⟩
  let π (y : Y) : V := if hy : y ∈ H.V then (inv y hy).1 else defaultVertex
  let lift := M.iso.edgeEquiv.trans eb
  have hπ (y : Y) (hy : y ∈ H.V) : π y = (inv y hy).1 := dite_eq_left hy
  have hcoord (y : Y) (hy : y ∈ H.V) :
      (M.iso.vertexEquiv (inv y hy)).1 = f y :=
    congrArg Subtype.val (M.iso.vertexEquiv.apply_symm_apply _)
  have hinv (y : Y) (hy : y ∈ H.V) (v : V(B)) (he : f y = (M.iso.vertexEquiv v).1) :
      inv y hy = v := by
    apply M.iso.vertexEquiv.injective
    exact Subtype.ext ((hcoord y hy).trans he)
  refine ⟨π, lift, fun y hy => ⟨hπ y hy ▸ (inv y hy).2, ?_⟩, ?_, ?_⟩
  · have he : (⟨π y, hπ y hy ▸ (inv y hy).2⟩ : V(B)) = inv y hy := Subtype.ext (hπ y hy)
    exact he.symm ▸ hcoord y hy
  · refine subset_antisymm (fun _ ⟨y, hy, he⟩ => (he ▸ hπ y hy) ▸ (inv y hy).2) ?_
    intro v hv
    obtain ⟨y, hy, heq⟩ := honto _ (M.iso.vertexEquiv ⟨v, hv⟩).2
    exact ⟨y, hy, (hπ y hy).trans (congrArg Subtype.val (hinv y hy ⟨v, hv⟩ heq))⟩
  · intro e x y he
    have hx : x ∈ H.V := he.left_mem
    have hy : y ∈ H.V := he.right_mem
    rw [hπ x hx, hπ y hy]
    apply (M.iso.isLink_iff e (inv x hx) (inv y hy)).mpr
    rw [hcoord x hx, hcoord y hy]
    exact hproj _ _ _ he

/-- Extend the projection over the added slit edge. Removing the two
old copies leaves a bijective labelling of the original vertices, and
the added edge becomes a stationary step in the projected walks. -/
theorem pinched_projection_labels {X F : Type} {H H' : Graph X F}
    (hHH' : H ≤ H') (π : X → V) {a b c : X} {e₀ : F} {v₀ : V}
    (hH'V : V(H') = insert b V(H)) (hH'E : E(H') = insert e₀ E(H))
    (hslit : H'.IsLink e₀ a b) (ha : a ∈ V(H)) (hb : b ∉ V(H)) (hc : c ∈ V(H))
    (haπ : π a = v₀) (hcπ : π c = v₀)
    (hV : π '' V(H) = V(B))
    (hinj : InjOn π (V(H) \ {a, c}))
    (hfiber : ∀ x ∈ V(H), π x = v₀ → x ∈ ({a, c} : Set X))
    (hproj : ∀ e x y, H.IsLink e x y → ∃ e', B.IsLink e' (π x) (π y)) :
    ∃ π' : X → V, (∀ x ∈ V(H), π' x = π x) ∧ π' b = v₀ ∧
      MapsTo π' V(H') V(B) ∧ InjOn π' (V(H') \ {a, c}) ∧
      π' '' (V(H') \ {a, c}) = V(B) ∧
      ∀ e x y, H'.IsLink e x y → π' x = π' y ∨ ∃ e', B.IsLink e' (π' x) (π' y) := by
  classical
  let π' x := if x = b then v₀ else π x
  have hpb : π' b = v₀ := by simp [π']
  have hp (x : X) (hx : x ∈ V(H)) : π' x = π x := by
    have hx' : x ≠ b := fun h => hb (h ▸ hx)
    simp [π', hx']
  have hv₀ : v₀ ∈ V(B) := hV ▸ (hcπ ▸ mem_image_of_mem π hc)
  have hmap : MapsTo π' V(H') V(B) := by
    intro x hx
    rcases mem_insert_iff.mp (hH'V ▸ hx) with rfl | hx
    · exact hpb ▸ hv₀
    · exact (hp x hx).symm ▸ (hV ▸ mem_image_of_mem π hx)
  have hba : b ≠ a := fun h => hb (h.symm ▸ ha)
  refine ⟨π', hp, hpb, hmap, ?_, subset_antisymm (fun _ ⟨x, hx, he⟩ => he ▸ hmap hx.1) ?_, ?_⟩
  · intro x hx y hy h
    rcases mem_insert_iff.mp (hH'V ▸ hx.1) with rfl | hx'
    · rcases mem_insert_iff.mp (hH'V ▸ hy.1) with rfl | hy'
      · rfl
      · exact (hy.2 (hfiber y hy' ((hp y hy').symm.trans (h.symm.trans hpb)))).elim
    · rcases mem_insert_iff.mp (hH'V ▸ hy.1) with rfl | hy'
      · exact (hx.2 (hfiber x hx' ((hp x hx').symm.trans (h.trans hpb)))).elim
      · exact hinj ⟨hx', hx.2⟩ ⟨hy', hy.2⟩ ((hp x hx').symm.trans (h.trans (hp y hy')))
  · intro v hv
    by_cases h : v = v₀
    · exact ⟨b, ⟨hslit.right_mem, fun hb' => hb'.elim hba (fun h' => hb (h'.symm ▸ hc))⟩,
        hpb.trans h.symm⟩
    · obtain ⟨x, hx, he⟩ := hV.symm ▸ hv
      refine ⟨x, ⟨hHH'.vertexSet_mono hx, ?_⟩, (hp x hx).trans he⟩
      rintro (rfl | rfl)
      · exact h (he.symm.trans haπ)
      · exact h (he.symm.trans hcπ)
  · intro e x y he
    rcases mem_insert_iff.mp (hH'E ▸ he.edge_mem) with rfl | h
    · have ha' : π' a = v₀ := by simp [π', hba.symm, haπ]
      rcases he.left_eq_or_eq hslit with rfl | rfl
      · exact Or.inl (ha'.trans ((he.right_unique hslit).symm ▸ hpb).symm)
      · exact Or.inl (hpb.trans ((he.right_unique hslit.symm).symm ▸ ha').symm)
    · have hl := (hHH'.isLink_iff h).mpr he
      exact Or.inr (by rw [hp x hl.left_mem, hp y hl.right_mem]; exact hproj e x y hl)

end Paper2.ExtKNTW18Nest
