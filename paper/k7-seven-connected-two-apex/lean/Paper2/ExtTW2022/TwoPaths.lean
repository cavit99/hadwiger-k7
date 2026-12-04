module

public import Paper2.ExtTW2022.ArrangementRendition
import Paper2.ExtTW2022.DiscTransport
import GraphMinor.GM09.RuralAdd
import GraphMinor.GM14.Section8Core
import GraphMinor.Surface.PlaneDisc

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 GraphMinor.GM14 GraphMinor.Surface
open Paper2.Surfaces Set SimpleGraph Topology

/-- View a finite simple graph with a cyclic boundary order as a
Graph Minors society. -/
@[expose] def simpleGraphSociety {V : Type} [Finite V] (G : SimpleGraph V) (Ω : CyclicPerm V) :
    Society V (Sym2 V) :=
  ⟨Graph.ofSimpleGraph G, Ω, Set.toFinite _, Set.toFinite _, subset_univ _⟩

/-- Closed discs and their boundaries are preserved by topological embeddings. -/
private theorem disc_image_of_embedding {S T : Type} [TopologicalSpace S] [TopologicalSpace T]
    {f : S → T} (hf : IsEmbedding f) {A : Set S} (hA : IsClosedDisc A) :
    IsClosedDisc (f '' A) ∧ discBd (f '' A) = f '' discBd A := by
  let e := hf.homeomorphImage A
  obtain ⟨d⟩ := hA
  refine ⟨⟨d.trans e⟩, ?_⟩
  unfold discBd
  rw [← image_bd_homeomorph e, image_image, image_image]
  rfl

/-- The two-paths theorem in the crossing-drawing representation used
for TW renditions. The supplied closed disc becomes the rendition disc. -/
theorem exists_vortexFree_rendition_of_no_cross_closedSurface
    {S V : Type} [TopologicalSpace S] [Finite V] {G : SimpleGraph V}
    (hS : IsClosedSurface S) {Δ : Set S} (hΔ : IsClosedDisc Δ) {Ω : CyclicPerm V}
    (hNo : ¬ ∃ P Q, (simpleGraphSociety G Ω).IsCross P Q) :
    ∃ D : TWDiscRendition S G Ω, D.disk = Δ ∧
      ∀ Γ ∈ D.dec.cells, ¬ D.dec.IsVortex Γ := by
  classical
  let : T2Space S := hS.2.1
  let A := simpleGraphSociety G Ω
  have hNo' (P : Set (Graph V (Sym2 V))) (hP : A.IsCrookedTransaction P) : P.ncard ≠ 2 :=
    fun hc => hNo (GM14.Society.exists_isCross_of_isCrookedTransaction hP hc)
  obtain ⟨k, A₀, A₁, hFeasible, hZero, hThree⟩ := exists_feasibleSegregation_of_no_cross A hNo'
  let e := hΔ.some
  obtain ⟨K, E, p, hSeg, _, hArr, hPull⟩ :=
    exists_surface_arrangement A e.symm hFeasible (by rw [hZero]; simp) hThree
  let F (i : K) : G.Subgraph :=
    { verts := i.val.G.vertexSet
      Adj := i.val.G.Adj
      adj_sub := fun h => (Graph.ofSimpleGraph_adj_iff ..).mp (h.mono (hSeg.1.le _ i.property))
      edge_vert := fun ⟨_, h⟩ => h.left_mem
      symm := ⟨fun _ _ h => h.symm⟩ }
  let B (i : K) := i.val.Ω.bar
  let point : V → S := fun v => (p v).val
  let cell (i : K) : Set S := Subtype.val '' E i.val
  have hE (i : K) : IsClosedDisc (cell i) ∧ discBd (cell i) = Subtype.val '' discBd (E i.val) :=
    disc_image_of_embedding IsEmbedding.subtypeVal (hArr.isClosedDisc _ i.property).1
  have hBD : Subtype.val '' bd Δ = discBd Δ := rfl
  have hSub (i : K) : cell i ⊆ Δ := by
    rintro _ ⟨x, _, rfl⟩
    exact x.property
  have hLe : ∀ J ∈ (fun W : Society V (Sym2 V) => W.G) '' K, J ≤ Graph.ofSimpleGraph G := by
    rintro _ ⟨i, hi, rfl⟩
    exact hSeg.1.le i hi
  have hUnion : subgraphSUnion (Graph.ofSimpleGraph G) ((fun W => W.G) '' K) =
      Graph.ofSimpleGraph G := hSeg.1.union_eq
  have hCover (v : V) : ∃ i : K, v ∈ (F i).verts := by
    have hv : v ∈ (Graph.ofSimpleGraph G).vertexSet := mem_univ _
    rw [← hUnion, vertexSet_subgraphSUnion] at hv
    obtain ⟨_, ⟨i, hi, rfl⟩, hv⟩ := mem_iUnion₂.mp hv
    exact ⟨⟨i, hi⟩, hv⟩
  have hEdges (i : K) (a : Sym2 V) :
      a ∈ (F i).edgeSet ↔ a ∈ i.val.G.edgeSet := by
    induction a using Sym2.ind with
    | _ x y =>
      rw [Subgraph.mem_edgeSet]
      constructor
      · rintro ⟨b, hb⟩
        have he := (Graph.ofSimpleGraph_isLink G b x y).mp (hb.mono (hSeg.1.le _ i.property))
        exact he.1 ▸ hb.edge_mem
      · intro ha
        have hle := hSeg.1.le i.val i.property
        have ha' := hle.edgeSet_mono ha
        exact ⟨_, (hle.isLink_iff ha).mpr ((Graph.ofSimpleGraph_isLink G _ x y).mpr ⟨rfl, ha'⟩)⟩
  have hOwner (ed : G.edgeSet) : ∃! i : K, ed.val ∈ (F i).edgeSet := by
    have he : ed.val ∈ (Graph.ofSimpleGraph G).edgeSet := ed.property
    rw [← hUnion, edgeSet_subgraphSUnion hLe] at he
    obtain ⟨_, ⟨i, hi, rfl⟩, he⟩ := mem_iUnion₂.mp he
    refine ⟨⟨i, hi⟩, (hEdges _ _).mpr he, ?_⟩
    intro j hj
    by_contra hn
    exact Set.disjoint_left.mp (hSeg.1.edge_disjoint j.val j.property i hi
      (fun heq => hn (Subtype.ext heq))) ((hEdges _ _).mp hj) he
  have hBars : (⋃ i, B i) = segregationVertices K := by
    ext v
    simp [B, segregationVertices]
  have hContact (i : K) : MapsTo point (B i) (discBd (cell i)) := by
    intro x hx
    rw [(hE i).2]
    exact mem_image_of_mem _ (subBd_subset_discBd e.symm (hArr.isClosedDisc _ i.property).1
      ((hArr.isClosedDisc _ i.property).2 x hx))
  have hInter {i j : K} (hij : i ≠ j) : cell i ∩ cell j ⊆ point '' (B i ∩ B j) := by
    rintro _ ⟨⟨x, hx, rfl⟩, y, hy, hEq⟩
    have hxy : y = x := Subtype.ext hEq
    subst y
    obtain ⟨v, hv, rfl⟩ := hArr.inter_discs i.val i.property j.val j.property
      (fun e' => hij (Subtype.ext e')) ⟨hx, hy⟩
    exact ⟨v, hv, rfl⟩
  have hRimInter (i : K) : cell i ∩ discBd Δ ⊆ point '' B i := by
    rintro _ ⟨⟨x, hx, rfl⟩, hxRim⟩
    have hxBd : x ∈ bd Δ := by
      obtain ⟨y, hy, hEq⟩ := hBD.symm ▸ hxRim
      rwa [← Subtype.ext hEq]
    obtain ⟨v, hv, rfl⟩ := hArr.inter_bd i.val i.property ⟨hx, hxBd⟩
    exact ⟨v, hv, rfl⟩
  have hInj : InjOn point (⋃ i, B i) := by
    rw [hBars]
    exact fun _ hv _ hw he => hArr.injOn_pts hv hw (Subtype.ext he)
  have hRim : Ω.bar = {v | v ∈ ⋃ i, B i ∧ point v ∈ discBd Δ} := by
    rw [hBars, show Ω.bar = _ from hPull.1]
    ext v
    change (v ∈ segregationVertices K ∧ p v ∈ bd Δ) ↔
      (v ∈ segregationVertices K ∧ (p v).val ∈ discBd Δ)
    rw [← hBD, Subtype.val_injective.mem_set_image]
  obtain ⟨_, φ, hMem, hClock⟩ := hPull.2
  let ψ : bd Δ ≃ₜ discBd Δ := IsEmbedding.subtypeVal.homeomorphImage (bd Δ)
  have hOrder : IsNaturalOrderFrom point Ω (discBd Δ) := by
    refine ⟨⟨φ.trans ψ⟩, φ.trans ψ, ?_, ?_⟩
    · intro v hv
      exact mem_image_of_mem Subtype.val (hMem v hv)
    · intro a b c h
      obtain ⟨u, v, w, huv, hvw, hwu, ha, hb, hc⟩ := hClock a b c h
      exact ⟨u, v, w, huv, hvw, hwu, congrArg Subtype.val ha, congrArg Subtype.val hb,
        congrArg Subtype.val hc⟩
  exact exists_vortexFree_rendition_of_arranged_pieces hS hΔ F B cell point
    (fun i => (hE i).1) hSub hCover hOwner (fun i => i.val.bar_subset)
    (fun i => hSeg.2 _ i.property) (fun {i j} hij =>
      hSeg.1.vertex_inter_subset i.val i.property j.val j.property
        (fun he => hij (Subtype.ext he)))
    (@hInter) hRimInter hInj hContact hRim hOrder

/-- The two-paths conclusion holds in any supplied topological disc.
Construct the arrangement in a spherical disc and transport it via
the intrinsic topology of the two discs. -/
theorem exists_vortexFree_rendition_of_no_cross
    {S V : Type} [TopologicalSpace S] [Finite V] {G : SimpleGraph V}
    {Δ : Set S} (hΔ : IsClosedDisc Δ) {Ω : CyclicPerm V}
    (hNo : ¬ ∃ P Q, (simpleGraphSociety G Ω).IsCross P Q) :
    ∃ D : TWDiscRendition S G Ω, D.disk = Δ ∧
      ∀ Γ ∈ D.dec.cells, ¬ D.dec.IsVortex Γ := by
  let f : EuclideanPlane → OnePoint EuclideanPlane := (↑)
  let e : ClosedUnitDisc ≃ₜ f '' ClosedUnitDisc :=
    OnePoint.isOpenEmbedding_coe.isEmbedding.homeomorphImage ClosedUnitDisc
  obtain ⟨D, hDisk, hFree⟩ := exists_vortexFree_rendition_of_no_cross_closedSurface
    GM09.isClosedSurface_sphere ⟨e⟩ hNo
  let e' : D.disk ≃ₜ Δ := (Homeomorph.setCongr hDisk).trans (e.symm.trans hΔ.some)
  obtain ⟨D', hDisk', hTransfer⟩ := exists_transport_disc_rendition D e'
  exact ⟨D', hDisk', hTransfer hFree⟩

end Paper2.ExtTW2022
