module

public import Paper2.ExtKNTW18Nest.CutGraph
import Paper2.ExtKNTW18Nest.CircuitExpansion
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Lawns
import GraphMinor.GM14.Section8
import GraphMinor.Surface.PlaneOrientation
import Mathlib.Topology.Piecewise

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09

private theorem clockwise_of_three_fixed_points {D K : Set EuclideanPlane}
    (hD : IsClosedDisc D) (hK : IsClosedDisc K) (hDK : D ⊆ K)
    {φ : Circle ≃ₜ subBd D} (hφ : IsClockwiseDiscHomeo D φ)
    (ψ : Circle ≃ₜ subBd K) {a b c : Circle} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha : (φ a).val = (ψ a).val) (hb : (φ b).val = (ψ b).val) (hc : (φ c).val = (ψ c).val) :
    IsClockwiseDiscHomeo K ψ := by
  rcases isClockwiseDiscHomeo_or_inv hK rfl ψ with h | h
  · exact h
  exfalso
  have flip {u v w : Circle} (hcy : CircleCyclic u v w)
      (hu : (φ u).val = (ψ u).val) (hv : (φ v).val = (ψ v).val) (hw : (φ w).val = (ψ w).val) : False := by
    have he (j : Circle) : (((Homeomorph.inv Circle).trans ψ) j⁻¹).val = (ψ j).val := by
      change (ψ ((j⁻¹)⁻¹)).val = _
      rw [inv_inv]
    have hz : CircleCyclic u⁻¹ v⁻¹ w⁻¹ :=
      order_of_nested_euclideanPlane hD hK hDK rfl rfl hφ h hcy
        (hu.trans (he u).symm) (hv.trans (he v).symm) (hw.trans (he w).symm)
    exact not_circleCyclic_both hz (circleCyclic_inv hcy)
  rcases circleCyclic_or hab hac hbc with hcy | hcy
  · exact flip hcy ha hb hc
  · exact flip hcy ha hc hb

/-- Replacing the old bank by the new bank transports a clockwise circle
parametrization. The complementary arc keeps its pointwise coordinates. -/
theorem exists_boundary_param_after_ear {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane}
    (H : EarData D c L A B x y) {φ : Circle ≃ₜ subBd D} (hφ : IsClockwiseDiscHomeo D φ) :
    ∃ ψ : Circle ≃ₜ subBd (D ∪ L), IsClockwiseDiscHomeo (D ∪ L) ψ ∧
      (∀ z, (φ z).val ∈ B → (ψ z).val = (φ z).val) ∧
      (∀ z, (ψ z).val ∈ c ↔ (φ z).val ∈ A) := by
  classical
  obtain ⟨a, hax, hay⟩ := H.lineA
  obtain ⟨f, hfx, hfy⟩ := H.line
  let σ : A ≃ₜ c := a.symm.trans f
  let g (p : EuclideanPlane) := if hp : p ∈ A then (σ ⟨p, hp⟩).val else p
  have hgA (p : A) : g p.val = (σ p).val := by simp [g]
  have hgx : g x = x := by
    rw [← hax, hgA]
    simpa [σ] using hfx.trans hax.symm
  have hgy : g y = y := by
    rw [← hay, hgA]
    simpa [σ] using hfy.trans hay.symm
  have hgB (p : EuclideanPlane) (hp : p ∈ B) : g p = p := by
    by_cases hpA : p ∈ A
    · rcases H.inter ▸ (show p ∈ A ∩ B from ⟨hpA, hp⟩) with rfl | rfl
      · exact hgx
      · exact hgy
    · exact dite_eq_right hpA
  have hBc : B ∩ c = {x, y} := by
    refine subset_antisymm (fun z hz => H.inter_c ⟨hz.2, discBd_subset _ (H.B_subset hz.1)⟩) ?_
    exact pair_subset ⟨H.lineB.left_mem, H.line.left_mem⟩ ⟨H.lineB.right_mem, H.line.right_mem⟩
  have hσA : MapsTo g A c := fun p hp => hgA ⟨p, hp⟩ ▸ (σ ⟨p, hp⟩).property
  have hci : InjOn g A := by
    intro u hu v hv huv
    rw [hgA ⟨u, hu⟩, hgA ⟨v, hv⟩] at huv
    exact congrArg Subtype.val (σ.injective (Subtype.ext huv))
  have hgi : InjOn g (A ∪ B) := by
    have hcross {u v : EuclideanPlane} (hu : u ∈ A) (hv : v ∈ B) (he : g u = g v) : u = v := by
      have hvc : v ∈ c := hgB v hv ▸ he ▸ hσA hu
      rcases hBc ▸ (show v ∈ B ∩ c from ⟨hv, hvc⟩) with rfl | rfl
      · exact hci hu H.lineA.left_mem he
      · exact hci hu H.lineA.right_mem he
    intro u hu v hv he
    rcases hu with hu | hu <;> rcases hv with hv | hv
    · exact hci hu hv he
    · exact hcross hu hv he
    · exact (hcross hv hu he.symm).symm
    · simpa only [hgB _ hu, hgB _ hv] using he
  have hgcA : ContinuousOn g A := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp σ.continuous).congr (fun z => (hgA z).symm)
  have hgcB : ContinuousOn g B := continuous_id.continuousOn.congr hgB
  have hgc := hgcA.union_of_isClosed hgcB H.lineA.isCompact.isClosed H.lineB.isCompact.isClosed
  have hdom (z : Circle) : (φ z).val ∈ A ∪ B :=
    H.union.symm ▸ (subBd_eq_discBd_plane H.disc₀ ▸ (φ z).property)
  let ψ₀ (z : Circle) := g (φ z).val
  have hψc : Continuous ψ₀ := hgc.comp_continuous (continuous_subtype_val.comp φ.continuous) hdom
  have hψi : Function.Injective ψ₀ := fun a b h => φ.injective (Subtype.ext (hgi (hdom a) (hdom b) h))
  have hψr : range ψ₀ = subBd (D ∪ L) := by
    rw [subBd_eq_discBd_plane H.discW, H.bdW]
    apply subset_antisymm
    · rintro _ ⟨z, rfl⟩
      rcases hdom z with h | h
      · exact Or.inr (hσA h)
      · exact Or.inl (show g (φ z).val ∈ B by rw [hgB _ h]; exact h)
    · intro z hz
      have hp : ∃ p ∈ A ∪ B, g p = z := by
        rcases hz with hz | hz
        · exact ⟨z, Or.inr hz, hgB _ hz⟩
        · let p := σ.symm ⟨z, hz⟩
          exact ⟨p.val, Or.inl p.property, (hgA p).trans (congrArg Subtype.val (σ.apply_symm_apply ⟨z, hz⟩))⟩
      obtain ⟨p, hp, hpz⟩ := hp
      let p' : subBd D := ⟨p, (subBd_eq_discBd_plane H.disc₀).symm ▸ H.union ▸ hp⟩
      exact ⟨φ.symm p', (congrArg (fun z : subBd D => g z.val) (φ.apply_symm_apply p')).trans hpz⟩
  let ψ : Circle ≃ₜ subBd (D ∪ L) :=
    (hψc.isClosedEmbedding hψi).isEmbedding.toHomeomorph.trans (Homeomorph.setCongr hψr)
  have hfix (z : Circle) (hz : (φ z).val ∈ B) : (ψ z).val = (φ z).val := hgB _ hz
  have hw : IsClockwiseDiscHomeo (D ∪ L) ψ := by
    obtain ⟨z, hzB, hz⟩ := H.lineB.nonempty_sdiff
    let lift (p : EuclideanPlane) (hp : p ∈ B) :=
      φ.symm ⟨p, (subBd_eq_discBd_plane H.disc₀).symm ▸ H.B_subset hp⟩
    have hlift (p : EuclideanPlane) (hp : p ∈ B) : (φ (lift p hp)).val = p :=
      congrArg Subtype.val (φ.apply_symm_apply _)
    have hne {u v : EuclideanPlane} (hu : u ∈ B) (hv : v ∈ B) (h : u ≠ v) :
        lift u hu ≠ lift v hv := fun h' =>
      h ((hlift u hu).symm.trans ((congrArg (fun w : Circle => (φ w).val) h').trans (hlift v hv)))
    apply clockwise_of_three_fixed_points H.disc₀ H.discW subset_union_left hφ ψ
      (a := lift x H.lineB.left_mem) (b := lift y H.lineB.right_mem) (c := lift z hzB)
    · exact hne H.lineB.left_mem H.lineB.right_mem H.ne
    · exact hne H.lineB.left_mem hzB (fun h => hz (Or.inl h.symm))
    · exact hne H.lineB.right_mem hzB (fun h => hz (Or.inr h.symm))
    · exact (hfix _ ((hlift x H.lineB.left_mem).symm ▸ H.lineB.left_mem)).symm
    · exact (hfix _ ((hlift y H.lineB.right_mem).symm ▸ H.lineB.right_mem)).symm
    · exact (hfix _ ((hlift z hzB).symm ▸ hzB)).symm
  refine ⟨ψ, hw, hfix, fun z => ⟨fun hz => ?_, fun hz => hσA hz⟩⟩
  by_contra hn
  have hBz := (hdom z).resolve_left hn
  have he : (φ z).val ∈ B ∩ c := ⟨hBz, hfix _ hBz ▸ hz⟩
  have he' : (φ z).val ∈ A ∩ B := H.inter.symm ▸ hBc ▸ he
  exact hn he'.1

/-- A line on a parametrised circle is the image of one of the two
closed arcs between its endpoints. -/
theorem boundary_line_eq_image_arc {f : Circle → EuclideanPlane} (hfc : Continuous f)
    (hfi : Function.Injective f) {a b : Circle} (hab : a ≠ b) {A : Set EuclideanPlane}
    (hA : IsLineWithEnds A (f a) (f b)) (hsub : A ⊆ range f) :
    A = f '' (circleOpenArc a b ∪ {a, b}) ∨ A = f '' (circleOpenArc b a ∪ {b, a}) := by
  let I (a b : Circle) := circleOpenArc a b ∪ {a, b}
  have hsplit : ({a, b} : Set Circle)ᶜ = circleOpenArc a b ∪ circleOpenArc b a :=
    compl_pair_eq_union_circleOpenArc hab
  have hUnion : I a b ∪ I b a = univ := by
    apply eq_univ_of_univ_subset
    intro z _
    by_cases hz : z ∈ ({a, b} : Set Circle)
    · exact Or.inl (Or.inr hz)
    · exact (hsplit ▸ (show z ∈ ({a, b} : Set Circle)ᶜ from hz)).imp Or.inl Or.inl
  have hInter : I a b ∩ I b a = {a, b} := by
    refine subset_antisymm ?_ (fun _ h => ⟨Or.inr h, Or.inr (pair_comm a b ▸ h)⟩)
    rintro z ⟨hz, hw⟩
    by_contra hz'
    exact Set.disjoint_left.mp (disjoint_circleOpenArc hab) (hz.resolve_right hz')
      (hw.resolve_right (fun h => hz' (pair_comm b a ▸ h)))
  have hIm (a b : Circle) : f '' I a b = f '' circleOpenArc a b ∪ {f a, f b} := by
    simp only [I, image_union, image_pair]
  have h₁ : IsLineWithEnds (f '' I a b) (f a) (f b) := by
    simpa only [hIm] using isLineWithEnds_image_circle_arc hfc hfi hab
  have h₂ : IsLineWithEnds (f '' I b a) (f a) (f b) := by
    simpa only [hIm] using (isLineWithEnds_image_circle_arc hfc hfi hab.symm).symm
  have hMeet : (f '' I a b) ∩ (f '' I b a) = {f a, f b} := by
    rw [← image_inter hfi, hInter, image_pair]
  have hcover : (f '' I a b) ∪ (f '' I b a) = range f := by
    rw [← image_union, hUnion, image_univ]
  exact line_eq_or_eq_of_subset_union hA h₁ h₂ hMeet (hcover.symm ▸ hsub)

/-- One of the two closed circular arcs between the ear ends maps
exactly to the old bank. This identifies the clockwise end order that
places the old bank before its complement. -/
theorem exists_circle_arc_of_ear_bank {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane}
    (H : EarData D c L A B x y) (φ : Circle ≃ₜ subBd D) :
    ∃ a b : Circle, a ≠ b ∧ ({(φ a).val, (φ b).val} : Set EuclideanPlane) = {x, y} ∧
      ∀ z, (φ z).val ∈ A ↔ z ∈ circleOpenArc a b ∪ {a, b} := by
  let f (z : Circle) := (φ z).val
  have hfi : Function.Injective f := fun _ _ h => φ.injective (Subtype.ext h)
  have hfc : Continuous f := continuous_subtype_val.comp φ.continuous
  have hF : subBd D = discBd D := subBd_eq_discBd_plane H.disc₀
  let a := φ.symm ⟨x, hF.symm ▸ H.left_mem⟩
  let b := φ.symm ⟨y, hF.symm ▸ H.right_mem⟩
  have ha : f a = x := congrArg Subtype.val (φ.apply_symm_apply _)
  have hb : f b = y := congrArg Subtype.val (φ.apply_symm_apply _)
  have hab : a ≠ b := fun h => H.ne (ha.symm.trans ((congrArg f h).trans hb))
  have hfr : range f = discBd D := by
    rw [← hF]
    exact (φ.surjective.range_comp _).trans Subtype.range_coe
  have hA : IsLineWithEnds A (f a) (f b) := ha.symm ▸ hb.symm ▸ H.lineA
  let I (a b : Circle) := circleOpenArc a b ∪ {a, b}
  have hmem {a b : Circle} (h : A = f '' I a b) (z : Circle) : f z ∈ A ↔ z ∈ I a b := by
    rw [h]
    exact ⟨fun ⟨w, hw, he⟩ => hfi he ▸ hw, fun hz => ⟨z, hz, rfl⟩⟩
  rcases boundary_line_eq_image_arc hfc hfi hab hA (hfr.symm ▸ H.A_subset) with h | h
  · exact ⟨a, b, hab, by change {f a, f b} = _; rw [ha, hb], hmem h⟩
  · exact ⟨b, a, hab.symm, by change {f b, f a} = _; rw [ha, hb, pair_comm], hmem h⟩

variable {V E : Type} {G : Graph V E}

/-- A clockwise parametrization of a disc in a drawing determines the
cyclic order of exactly the drawn vertices on its frontier. -/
theorem exists_disc_boundary_order (Γ : GraphDrawing G EuclideanPlane) (hV : V(G).Finite)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (φ : Circle ≃ₜ subBd D) :
    ∃ Ω : CyclicPerm V, Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier D} ∧
      DrawingAgreesWithOArcHomeo Γ Ω (subBd D) φ := by
  let X := {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier D}
  have hF : frontier D = subBd D := (frontier_eq_discBd_plane hD).trans (subBd_eq_discBd_plane hD).symm
  obtain ⟨Ω, hΩ, hag⟩ := GM14.exists_cyclicPerm_agrees_injOn φ
    (hV.subset (show X ⊆ V(G) from fun _ h => h.1)) (α_pt := vertexPt Γ)
    (fun _ ha _ hb he => vertexPt_injOn Γ ha.1 hb.1 he)
    (fun _ hv => hF ▸ hv.2 ((mem_vertexSet_iff Γ hv.1).mpr rfl))
  refine ⟨Ω, hΩ, fun v hv => hF ▸ (hΩ ▸ hv : v ∈ X).2, ?_⟩
  intro u v w h
  obtain ⟨a, b, c, hab, hbc, hca, ha, hb, hc⟩ := hag.2 u v w h
  have hv (z : V) (hz : z ∈ [u, v, w]) : z ∈ V(G) := (hΩ ▸ h.2.1 z hz : z ∈ X).1
  exact ⟨a, b, c, hab, hbc, hca, (mem_vertexSet_iff Γ (hv u (by simp))).mpr ha,
    (mem_vertexSet_iff Γ (hv v (by simp))).mpr hb, (mem_vertexSet_iff Γ (hv w (by simp))).mpr hc⟩

/-- The graph in a closed disc is a rural society in the order read
from the drawing. Its entire frontier vertex set is retained. -/
theorem rural_society_in_disc (Γ : GraphDrawing G EuclideanPlane) (hV : V(G).Finite) (hE : E(G).Finite)
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd D}
    (hφ : IsClockwiseDiscHomeo D φ)
    (hΩ : Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier D})
    (hag : DrawingAgreesWithOArcHomeo Γ Ω (subBd D) φ) :
    ∃ T : Society V E, T.G = graphInDisc Γ D ∧ T.Ω = Ω ∧ T.IsRuralSociety := by
  let J := graphInDisc Γ D
  have hJ := graphInDisc_le Γ D
  have hcl := hD.isCompact.isClosed
  have hΩJ : Ω.bar ⊆ V(J) := fun v hv => by
    have hz := hΩ ▸ hv
    exact ⟨hz.1, hz.2.trans hcl.frontier_subset⟩
  let T : Society V E := ⟨J, Ω, hV.subset hJ.vertexSet_mono, hE.subset hJ.edgeSet_mono, hΩJ⟩
  obtain ⟨Γ', hU, _, _, _, hvert, _, _⟩ := GM09.GraphDrawing.ofSubgraph Γ hJ
  have hdraw : Γ'.drawing.U ⊆ D := by
    rw [hU]
    rintro z (hz | hz)
    · obtain ⟨v, hv, hzv⟩ := mem_iUnion₂.mp hz
      exact hv.2 hzv
    · obtain ⟨e, he, hze⟩ := mem_iUnion₂.mp hz
      exact closure_minimal ((edgeSet_graphInDisc Γ hcl ▸ he).2) hcl hze
  let Ω₀ : CyclicPerm V := ⟨∅, id, finite_empty, bijOn_empty _, fun _ h => h.elim⟩
  have hf : subBd D = frontier D := (subBd_eq_discBd_plane hD).trans (frontier_eq_discBd_plane hD).symm
  refine ⟨T, rfl, rfl, Ω₀, empty_subset _, rfl, Γ', D, ∅, hD, empty_subset _, ?_, ?_, ?_,
    ⟨φ, hφ, hag.congr fun v hv => hvert v (hΩJ hv)⟩, Or.inl ⟨rfl, rfl⟩⟩
  · simpa using hdraw
  · intro v hv
    rw [hvert v hv, hf, hΩ]
    exact ⟨fun h => ⟨hJ.vertexSet_mono hv, h⟩, And.right⟩
  · intro v hv
    rw [Surface.subBd_eq_frontier, frontier_empty]
    exact ⟨fun h => h ((mem_vertexSet_iff Γ' hv).mpr rfl), fun h => h.elim⟩

end Paper2.ExtKNTW18Nest
