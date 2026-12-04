module

public import Paper2.ExtBridges.FMWCofacial
import GraphMinor.Compute.Bridge13
import GraphMinor.GM14.SubDataSep
import GraphMinor.GM14.Whitney
import GraphMinor.GM11.PerimeterPull
import GraphMinor.GM11.PlaneFacts
import GraphMinor.HP25.Embedding
import GraphMinor.Surface.TriLocal

public section

namespace Paper2.ExtBridges

open GraphMinor GraphMinor.GM09 GraphMinor.GM14 GraphMinor.HP25 GraphMinor.Surface
open Graph Set SimpleGraph Metric Topology

variable {V : Type} {G : SimpleGraph V}

private theorem simple_three_connected_incidence [Finite V] (hG : IsKConnected 3 G) :
    IsSimpleThreeConnectedGraph (Graph.ofSimpleGraph G) := by
  have horder : 4 ≤ (Graph.ofSimpleGraph G).vertexSet.ncard := by
    change 4 ≤ (univ : Set V).ncard
    rw [ncard_univ]
    exact hG.1
  refine ⟨Compute.isSimpleGraph_ofSimpleGraph G, horder, ?_⟩
  intro F₁ F₂ sep small
  by_contra! both
  let A := F₁.vertexSet
  let B := F₂.vertexSet
  have huniv : A ∪ B = univ := sep.2.2.1
  have difference_nonempty {X Y : Set V} (h : X ∪ Y = univ) (hy : Y ≠ univ) :
      (X \ Y).Nonempty := by
    obtain ⟨u, hu⟩ := Set.nonempty_compl.mpr hy
    exact ⟨u, (h.symm ▸ mem_univ u : u ∈ X ∪ Y).resolve_right hu, hu⟩
  have ha := difference_nonempty huniv both.2
  have hb := difference_nonempty ((union_comm _ _).trans huniv) both.1
  have avoid : ∀ a ∈ A \ B, ∀ b ∈ B \ A, ¬ G.Adj a b := by
    intro a ha b hb e
    have hl : (Graph.ofSimpleGraph G).IsLink s(a, b) a b := ⟨rfl, e⟩
    have hm : s(a, b) ∈ F₁.edgeSet ∪ F₂.edgeSet := sep.2.2.2.1.symm ▸ hl.edge_mem
    rcases hm with h₁ | h₂
    · exact hb.2 ((sep.1.isLink_iff h₁).mpr hl).right_mem
    · exact ha.2 ((sep.2.1.isLink_iff h₂).mpr hl).left_mem
  have hcut : ((A \ B) ∪ (B \ A))ᶜ ⊆ A ∩ B := by
    intro x hx
    rcases (huniv.symm ▸ mem_univ x : x ∈ A ∪ B) with ha | hb
    · exact ⟨ha, Classical.byContradiction (fun h => hx (Or.inl ⟨ha, h⟩))⟩
    · exact ⟨Classical.byContradiction (fun h => hx (Or.inr ⟨hb, h⟩)), hb⟩
  have hlo := hG.2 (A \ B) (B \ A) ha hb
    (Set.disjoint_left.mpr (fun _ ha hb => ha.2 hb.1)) avoid
  exact (not_lt_of_ge (hlo.trans (ncard_le_ncard hcut))) small

/-
The individual-edge subdivision witness follows the incidence adapter
in Paper2/WhitneyConnectivity.lean from the main Paper 2 Lean branch.
-/
section

variable {α β : Type} {H : Graph α β}

/-- The trivial subdivision path for an edge consists of that edge and
its two endpoints. -/
private def edgePath (H : Graph α β) (e : β) : Graph α β :=
  (H.induce {u | H.Inc e u}).restrict {e}

private theorem edgePath_le (H : Graph α β) (e : β) : edgePath H e ≤ H :=
  restrict_le.trans (induce_le (fun _ h => h.vertex_mem))

private theorem edgePath_vertices {e : β} {u v : α} (h : H.IsLink e u v) :
    V(edgePath H e) = {u, v} := by
  ext x
  change H.Inc e x ↔ x = u ∨ x = v
  constructor
  · rintro ⟨y, hy⟩
    exact H.eq_or_eq_of_isLink_of_isLink hy h
  · rintro (rfl | rfl)
    · exact ⟨v, h⟩
    · exact ⟨u, h.symm⟩

private theorem edgePath_edges {e : β} (he : e ∈ E(H)) : E(edgePath H e) = {e} := by
  unfold edgePath
  rw [edgeSet_restrict, inter_eq_right, singleton_subset_iff]
  obtain ⟨u, v, h⟩ := H.exists_isLink_of_mem_edgeSet he
  exact ⟨u, v, h, ⟨v, h⟩, ⟨u, h.symm⟩⟩

/-- A simple three-connected graph is a subdivision of itself, witnessed
by its individual edges. -/
private theorem subdivision_self (hs : IsSimpleThreeConnectedGraph H) : Whitney.SubData H H (edgePath H) := by
  refine ⟨hs, subset_rfl, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨u, v, h⟩ := H.exists_isLink_of_mem_edgeSet he
    have huv : u ≠ v := by
      rintro rfl
      exact hs.1.1 e he u h
    have hl : (edgePath H e).IsLink e u v :=
      (edgePath_le H e).isLink_iff'.mpr ⟨h, edgePath_edges he ▸ mem_singleton e⟩
    let walk : GraphWalk (edgePath H e) u v := .cons hl (.nil hl.right_mem)
    refine ⟨u, v, h, ⟨edgePath_le H e, walk, ?_, ?_, ?_⟩, ?_, ?_⟩
    · simp [walk, GraphWalk.IsSimple, GraphWalk.support, huv]
    · rw [edgePath_vertices h]
      ext x
      simp [walk, GraphWalk.support]
    · rw [edgePath_edges he]
      ext x
      simp [walk, GraphWalk.edges]
    · rw [edgePath_edges he]
      exact singleton_nonempty e
    · rw [inter_eq_left.mpr (edgePath_le H e).vertexSet_mono, edgePath_vertices h]
  · intro e he f hf ne
    refine ⟨?_, inter_subset_left.trans (edgePath_le H e).vertexSet_mono⟩
    rw [edgePath_edges he, edgePath_edges hf]
    exact disjoint_singleton.mpr ne
  · refine Subset.antisymm subset_union_left (union_subset subset_rfl ?_)
    intro u hu
    obtain ⟨e, _, he⟩ := mem_iUnion₂.mp hu
    exact (edgePath_le H e).vertexSet_mono he
  · ext e
    simp only [mem_iUnion]
    constructor
    · intro he
      exact ⟨e, he, edgePath_edges he ▸ mem_singleton e⟩
    · rintro ⟨f, hf, he⟩
      exact (edgePath_le H f).edgeSet_mono he

end

private theorem whitney_on_plane_sphere [Finite V] (conn : IsKConnected 3 G)
    (E F : PlaneEmbedding G univ) :
    ∃ f : PlaneSphere ≃ₜ PlaneSphere,
      f '' (planeToSphere '' E.U) = planeToSphere '' F.U ∧
      ∀ v, f (planeToSphere (E.pt v)) = planeToSphere (F.pt v) := by
  classical
  obtain ⟨J₁, hU₁, hpt₁⟩ := sphereDrawing_of_plane_on E
  obtain ⟨J₂, hU₂, hpt₂⟩ := sphereDrawing_of_plane_on F
  have hsph : IsSphere PlaneSphere := ⟨Homeomorph.refl _⟩
  have hdata := subdivision_self (simple_three_connected_incidence conn)
  have hsub : IsSubdivisionOfSimpleThreeConnected (Graph.ofSimpleGraph G) :=
    ⟨_, hdata.simple, hdata.sub, _, hdata.path, hdata.disj, hdata.vunion, hdata.eunion⟩
  let ι : Iso J₁.drawing.toGraph J₂.drawing.toGraph := {
    vertexEquiv := J₁.iso.vertexEquiv.symm.trans J₂.iso.vertexEquiv
    edgeEquiv := J₁.iso.edgeEquiv.symm.trans J₂.iso.edgeEquiv
    isLink_iff := fun e a b => by
      let e' := J₁.iso.edgeEquiv.symm e
      let a' := J₁.iso.vertexEquiv.symm a
      let b' := J₁.iso.vertexEquiv.symm b
      have h₁ := (J₁.iso.isLink_iff e' a' b').symm
      have h₂ := J₂.iso.isLink_iff e' a' b'
      simpa only [e', a', b', Equiv.apply_symm_apply, Equiv.trans_apply] using h₁.trans h₂ }

  obtain ⟨f, hV, hE, _⟩ := Whitney.whitney_fixing (GM11.IsSphere.isClosedSurface hsph).1.isSurface hsph
    J₁.drawing J₂.drawing (GM14.isSubdivision_of_iso_het hsub J₁.iso) ι ∅ (by simp)
  have hp (v : V) : f (planeToSphere (E.pt v)) = planeToSphere (F.pt v) := by
    let w : (Graph.ofSimpleGraph G).vertexSet := ⟨v, mem_univ _⟩
    calc
      f (planeToSphere (E.pt v)) = f (J₁.iso.vertexEquiv w).val := by rw [hpt₁ w]
      _ = (J₂.iso.vertexEquiv w).val := by
        simpa [ι] using hV (J₁.iso.vertexEquiv w)
      _ = planeToSphere (F.pt v) := hpt₂ w
  refine ⟨f, ?_, hp⟩
  rw [← hU₁, ← hU₂]
  have hv : f '' J₁.drawing.V = J₂.drawing.V := by
    apply Subset.antisymm
    · rintro _ ⟨v, hv, rfl⟩
      rw [hV ⟨v, hv⟩]
      exact (ι.vertexEquiv ⟨v, hv⟩).property
    · intro v hv
      obtain ⟨u, he⟩ := ι.vertexEquiv.surjective ⟨v, hv⟩
      exact ⟨u.val, u.property, (hV u).trans (congrArg Subtype.val he)⟩
  rw [J₁.drawing.U_eq, J₂.drawing.U_eq, image_union, hv]
  congr 1
  simp only [image_iUnion]
  apply Subset.antisymm
  · intro z hz
    obtain ⟨e, he, hz⟩ := mem_iUnion₂.mp hz
    have hcl : f '' closure e = closure (ι.edgeEquiv ⟨e, he⟩).val := by
      rw [f.image_closure, hE ⟨e, he⟩]
    exact mem_iUnion₂.mpr ⟨_, (ι.edgeEquiv ⟨e, he⟩).property, hcl ▸ hz⟩
  · intro z hz
    obtain ⟨e, he, hz⟩ := mem_iUnion₂.mp hz
    obtain ⟨e₀, heq⟩ := ι.edgeEquiv.surjective ⟨e, he⟩
    have hcl : f '' closure e₀.val = closure e := by
      rw [f.image_closure, hE e₀, heq]
    exact mem_iUnion₂.mpr ⟨e₀.val, e₀.property, hcl.symm ▸ hz⟩

/-- A disc drawing with the four prescribed boundary vertices places them
on one face in every plane embedding of the same three-connected graph. -/
theorem common_face_of_rural [Finite V] (conn : IsKConnected 3 G)
    (x : Fin 4 ↪ V) (rural : (DiscSociety.mk x : DiscSociety G 4).Rural)
    (F : PlaneEmbedding G univ) : ∃ face ∈ F.faces, ∀ i, F.pt (x i) ∈ frontier face := by
  obtain ⟨E, hE, θ, _, _, hpt⟩ := rural
  obtain ⟨f, hU, hv⟩ := whitney_on_plane_sphere conn E F
  let j := planeToSphere
  have hj : IsOpenEmbedding j := planeToSphere_isOpenEmbedding
  let O := (closedBall (0 : ℂ) 1)ᶜ
  have hOpen : IsOpen O := isClosed_closedBall.isOpen_compl
  have hConn : IsPreconnected O := isPreconnected_compl_closedBall 1 zero_le_one
  let W := f '' (j '' O)
  have hWo : IsOpen W := f.isOpenMap _ (hj.isOpenMap _ hOpen)
  have hWc : IsPreconnected W :=
    (hConn.image j hj.continuous.continuousOn).image f f.continuous.continuousOn
  have hWU : W ⊆ (j '' F.U)ᶜ := by
    rintro _ ⟨_, ⟨z, hz, rfl⟩, rfl⟩ hu
    have him : f (j z) ∈ f '' (j '' E.U) := hU.symm ▸ hu
    obtain ⟨_, ⟨p, hp, rfl⟩, he⟩ := him
    have hpz := hj.injective (f.injective he)
    exact hz (mem_closedBall_zero_iff.mpr (hE (hpz ▸ hp)))
  have hS : IsClosedSurface PlaneSphere :=
    (GM11.IsSphere.isClosedSurface ⟨Homeomorph.refl _⟩).1
  let W' := W \ ({OnePoint.infty} : Set PlaneSphere)
  have hW'c : IsPreconnected W' := Surface.IsPreconnected.diff_point hS hWc hWo _
  have hWr : W' ⊆ range j := by
    change W' ⊆ range planeToSphere
    rw [range_planeToSphere]
    exact fun _ hz => hz.2
  let O' := j ⁻¹' W'
  have hO'c : IsPreconnected O' := by
    let : PreconnectedSpace ↥W' := isPreconnected_iff_preconnectedSpace.mp hW'c
    let e := hj.isEmbedding.homeomorphOfSubsetRange hWr
    have hc := (isPreconnected_univ : IsPreconnected (univ : Set ↥W')).image e.symm
      e.symm.continuous.continuousOn
    rw [Set.image_univ, Set.range_eq_univ.mpr e.symm.surjective] at hc
    exact isPreconnected_iff_preconnectedSpace.mpr ⟨hc⟩
  have hO'U : O' ⊆ F.Uᶜ := fun z hz hu => hWU hz.1 (mem_image_of_mem j hu)
  have hCl (i : Fin 4) : F.pt (x i) ∈ closure O' := by
    have hp : E.pt (x i) ∈ sphere (0 : ℂ) 1 := by
      have he : E.pt (x i) = Complex.exp (-(θ i : ℂ) * Complex.I) := by simpa using hpt i
      simp [he, Complex.norm_exp]
    have hcl : E.pt (x i) ∈ closure O := by
      apply frontier_subset_closure
      rwa [show O = (closedBall (0 : ℂ) 1)ᶜ from rfl, frontier_compl,
        frontier_closedBall _ one_ne_zero]
    have hpW : j (F.pt (x i)) ∈ closure W := by
      change planeToSphere (F.pt (x i)) ∈ closure W
      rw [← hv (x i)]
      exact image_closure_subset_closure_image f.continuous
        (mem_image_of_mem _ (image_closure_subset_closure_image hj.continuous
          (mem_image_of_mem _ hcl)))
    have hfinite : j (F.pt (x i)) ∉ ({OnePoint.infty} : Set PlaneSphere) := by
      have h : j (F.pt (x i)) ∈ range planeToSphere := mem_range_self _
      rwa [range_planeToSphere] at h
    have hpW' : j (F.pt (x i)) ∈ closure W' :=
      closure_sdiff ⟨hpW, by simpa only [closure_singleton] using hfinite⟩
    change F.pt (x i) ∈ closure (j ⁻¹' W')
    rw [hj.isEmbedding.closure_eq_preimage_closure_image, image_preimage_eq_of_subset hWr]
    exact hpW'
  have hnon : O'.Nonempty := by
    by_contra h
    have he := Set.not_nonempty_iff_eq_empty.mp h
    have hc := hCl 0
    rw [he, closure_empty] at hc
    exact hc
  obtain ⟨z, hz⟩ := hnon
  let face := connectedComponentIn (univ \ F.U) z
  have hzU : z ∈ univ \ F.U := ⟨mem_univ _, hO'U hz⟩
  have hf : face ∈ F.faces := ⟨z, hzU, rfl⟩
  have hsub : O' ⊆ face := F.subset_face hf hO'c hO'U hz (mem_connectedComponentIn hzU)
  refine ⟨face, hf, fun i => ⟨closure_mono hsub (hCl i), ?_⟩⟩
  intro hi
  exact (F.isOpen_of_mem_faces hf).2.2 (interior_subset hi) (F.pt_mem_U (mem_univ _))

/-- The fixed-embedding facial conclusion for the missing-pairing case. -/
theorem common_face_of_no_opposite_pair [Finite V] (conn : IsKConnected 3 G)
    (F : PlaneEmbedding G univ) (x : Fin 4 ↪ V)
    (noPair : ¬ ∃ (p : G.Walk (x 0) (x 2)) (q : G.Walk (x 1) (x 3)),
      p.IsPath ∧ q.IsPath ∧ Disjoint {z | z ∈ p.support} {z | z ∈ q.support}) :
    ∃ face ∈ F.faces, ∀ i, F.pt (x i) ∈ frontier face :=
  common_face_of_rural conn x (rural_of_no_opposite_pair conn ⟨F⟩ x noPair) F

end Paper2.ExtBridges
