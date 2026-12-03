module

public import Paper2.Integration.ProjectiveModel
public import Paper2.Surfaces.External
public import Paper2.ExtBridges.ShallowVortex
import GraphMinor.GM07.CutEdge
import GraphMinor.GM19.FeatureDissect
import GraphMinor.GM19.Section6Graph
import GraphMinor.Surface.CapCoh
import GraphMinor.Surface.Triangulate

@[expose] public section

namespace Paper2.Integration

open GraphMinor Surface SimpleGraph Set Surfaces

/-- Keep the edges of a labelled multigraph distinct when taking its drawing. -/
def labelledMultigraph {V E : Type} (C : LooplessMultigraph V E) : Graph V E where
  vertexSet := univ
  edgeSet := univ
  IsLink e x y := (x = C.left e ∧ y = C.right e) ∨ (x = C.right e ∧ y = C.left e)
  isLink_symm := by
    intro e he
    exact ⟨fun _ _ h => h.elim (fun h => Or.inr ⟨h.2, h.1⟩)
      (fun h => Or.inl ⟨h.2, h.1⟩)⟩
  eq_or_eq_of_isLink_of_isLink := by
    rintro e x y v w (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp
  edge_mem_iff_exists_isLink e :=
    ⟨fun _ => ⟨C.left e, C.right e, Or.inl ⟨rfl, rfl⟩⟩, fun _ => mem_univ _⟩
  left_mem_of_isLink := by intro e x y h; exact mem_univ x

def labelledMultigraphIso {V E : Type} (C : LooplessMultigraph V E) :
    (labelledMultigraph C).toSimpleGraph ≃g C.underlying where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := by
    intro x y
    change (_ : Prop) ↔ x ≠ y ∧ ∃ e, (labelledMultigraph C).IsLink e x.val y.val
    refine and_congr (Subtype.ext_iff.not.symm) ?_
    constructor
    · rintro (⟨e, hx, hy⟩ | ⟨e, hy, hx⟩)
      · exact ⟨e, Or.inl ⟨hx.symm, hy.symm⟩⟩
      · exact ⟨e, Or.inr ⟨hx.symm, hy.symm⟩⟩
    · rintro ⟨e, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
      · exact Or.inl ⟨e, hx.symm, hy.symm⟩
      · exact Or.inr ⟨e, hy.symm, hx.symm⟩

def multigraphDrawingOfLabels {V E : Type} {s : SurfaceKind} {C : LooplessMultigraph V E}
    (D : MultigraphDrawing s C) : GraphDrawing (labelledMultigraph C) s.Space :=
  graphDrawingOfIncidence D.drawing ((Equiv.Set.univ V).trans D.vertex)
    ((Equiv.Set.univ E).trans D.edge) (by
      intro x e
      change (D.vertex x.val).val ∈ closure (D.edge e.val).val ↔
        (labelledMultigraph C).Inc e.val x.val
      rw [D.incident]
      constructor
      · rintro (h | h)
        · exact ⟨C.right e.val, Or.inl ⟨h, rfl⟩⟩
        · exact ⟨C.left e.val, Or.inr ⟨h, rfl⟩⟩
      · rintro ⟨y, ⟨h, _⟩ | ⟨h, _⟩⟩
        · exact Or.inl h
        · exact Or.inr h)

theorem dt2014_23_surface
    {U : Type} [Finite U] {F : SimpleGraph U} {s : SurfaceKind}
    (hs : s ≠ .sphere) (hDraw : HasSurfaceEmbedding s F) :
    ∃ r : ℕ, 1 ≤ r ∧ ∀ {V E : Type} (C : LooplessMultigraph V E)
      (D : MultigraphDrawing s C), FaceWidthAtLeast D.drawing r → IsMinor F C.underlying := by
  let := surfaceKind_connected s
  have hns : ¬ IsSphere s.Space := by
    cases s with
    | sphere => exact (hs rfl).elim
    | projective => exact GM07.not_isSphere_of_model projectiveKind_model (by decide)
    | klein => exact GM07.not_isSphere_of_model kleinKind_model (by decide)
  obtain ⟨draw⟩ := hDraw
  obtain ⟨r, hr, transfer⟩ := dt2014_23_of_labelled_drawings (surfaceKind_closed s) hns
    (simpleGraphDrawingOfIncidence draw.drawing draw.vertex draw.edge draw.incident)
  exact ⟨r, hr, fun C D hD => ExtDT2014.isMinor_of_hostIso (labelledMultigraphIso C)
    (transfer (multigraphDrawingOfLabels D) hD)⟩

private theorem projective_graph_edge_bound {X : Type} [TopologicalSpace X] [ConnectedSpace X]
    (closed : IsClosedSurface X) (hK : Nat.card (KCl X (ZMod 2)) = 2 ^ 1)
    {W : Set X} {E : Set (Set X)} (hg : IsGraph W E)
    (simple : ∀ e ∈ E, ∀ f ∈ E, e ∩ W = f ∩ W → e = f) :
    E.ncard ≤ 3 * W.ncard := by
  have := closed.2.1
  by_cases h3 : 3 ≤ E.ncard
  · let W₀ := W ∩ ⋃₀ E
    have happ {e : Set X} (he : e ∈ E) : e ∩ W₀ = e ∩ W := by
      ext x
      exact ⟨fun hx => ⟨hx.1, hx.2.1⟩, fun hx => ⟨hx.1, hx.2, ⟨e, he, hx.1⟩⟩⟩
    have hg₀ : IsGraph W₀ E := by
      refine ⟨hg.fin.subset inter_subset_left, hg.fine, fun e he => ?_, fun e he f hf hne x hx => ?_⟩
      · rw [happ he]
        exact hg.edge e he
      · exact ⟨hg.disj e he f hf hne hx, ⟨e, he, hx.1⟩⟩
    have hbd : bd X ⊆ ⋃₀ E := fun x hx => (hx (closed.2.2 x)).elim
    obtain ⟨_, E₁, _, hd, hW, hU⟩ := GM19.exists_dissection_graph closed.isSurface hg₀ inter_subset_right hbd
    have hE : ⋃₀ E ⊆ ⋃₀ E₁ := by
      rintro x ⟨e, he, hx⟩
      obtain ⟨u, v, huv, hl, ends⟩ := hg₀.edge e he
      have hu : u ∈ e ∩ W₀ := ends ▸ .inl rfl
      have hv : v ∈ e ∩ W₀ := ends ▸ .inr rfl
      obtain ⟨Y, hY, _, hcover, _⟩ :=
        hd.graph.exists_subdiv _ rfl hl huv (hW hu.2) (hW hv.2) (fun y hy => hU ⟨e, he, hy⟩)
      exact sUnion_mono hY (hcover ▸ hx)
    obtain ⟨_, _, _, ht, hV, hUE, _⟩ := hd.exists_triang
    obtain ⟨κ, hκ, hEuler⟩ := ht.euler_ncard closed
    have hk : κ = 1 := Nat.pow_right_injective (by decide : 2 ≤ (2 : ℕ)) (hκ.symm.trans hK)
    have hbound := ht.graph_bound closed hg₀
      (fun x hx => hV ⟨hW hx, hE hx.2⟩) (hE.trans hUE)
      (fun e he f hf h => simple e he f hf (by rwa [happ he, happ hf] at h)) h3
    have hmono : W₀.ncard ≤ W.ncard := ncard_le_ncard inter_subset_left hg.fin
    omega
  · obtain rfl | ⟨e, he⟩ := E.eq_empty_or_nonempty
    · simp
    · obtain ⟨u, _, _, _, ends⟩ := hg.edge e he
      have hu : u ∈ e ∩ W := ends ▸ .inl rfl
      have hpos := (ncard_pos (s := W) (hs := hg.fin)).mpr ⟨u, hu.2⟩
      omega

theorem projectiveEuler {V : Type} [Finite V] {G : SimpleGraph V}
    (P : SimpleDrawing .projective G) : edgeCount G ≤ 3 * order V := by
  let := surfaceKind_connected .projective
  let := (surfaceKind_closed .projective).2.1
  let D := P.drawing
  let edge := P.edge
  let vertex := P.vertex
  have hK : Nat.card (KCl SurfaceKind.projective.Space (ZMod 2)) = 2 ^ 1 := by
    obtain ⟨e⟩ := projectiveKind_model
    simpa using card_kCl_of_model e
  have ends (e : D.E) : ∃ u v : V, u ≠ v ∧
      (edge.symm e).val = s(u, v) := by
    let f := edge.symm e
    obtain ⟨⟨u, v⟩, he⟩ := Sym2.mk_surjective f.val
    change s(u, v) = f.val at he
    have hn := G.not_isDiag_of_mem_edgeSet f.property
    rw [← he, Sym2.mk_isDiag_iff] at hn
    exact ⟨u, v, hn, he.symm⟩
  have inc (e : D.E) (x : V) :
      (vertex x).val ∈ closure e.val ↔ x ∈ (edge.symm e).val := by
    simpa only [edge, Equiv.apply_symm_apply] using P.incident x (edge.symm e)
  have hloops : GM19.LoopFree D := by
    intro e he
    rcases D.edge_cond e he with ⟨u, v, hne, hends, hl⟩ | ⟨w, hends, _⟩
    · exact ⟨u, v, hne, (GM19.tilde_eq_inter_V D he).trans hends, hl⟩
    · obtain ⟨u, v, huv, hpair⟩ := ends ⟨e, he⟩
      have atEnd (x : V) (hx : x ∈ (edge.symm ⟨e, he⟩).val) : (vertex x).val = w :=
        mem_singleton_iff.mp (hends ▸ (show (vertex x).val ∈ closure e ∩ D.V from
          ⟨(inc ⟨e, he⟩ x).mpr hx, (vertex x).property⟩))
      have hu := atEnd u (hpair.symm ▸ Sym2.mem_mk_left _ _)
      have hv := atEnd v (hpair.symm ▸ Sym2.mem_mk_right _ _)
      exact (huv (vertex.injective (Subtype.ext (hu.trans hv.symm)))).elim
  have hsimple : ∀ e ∈ closure '' D.E, ∀ f ∈ closure '' D.E, e ∩ D.V = f ∩ D.V → e = f := by
    rintro _ ⟨e, he, rfl⟩ _ ⟨f, hf, rfl⟩ h
    have heq : edge.symm ⟨e, he⟩ = edge.symm ⟨f, hf⟩ := by
      apply Subtype.ext
      apply Sym2.ext
      intro v
      rw [← inc ⟨e, he⟩, ← inc ⟨f, hf⟩]
      exact ⟨fun hv => (h ▸ (show (vertex v).val ∈ closure e ∩ D.V from ⟨hv, (vertex v).property⟩)).1,
        fun hv => (h.symm ▸ (show (vertex v).val ∈ closure f ∩ D.V from ⟨hv, (vertex v).property⟩)).1⟩
    rw [show e = f from congrArg Subtype.val (edge.symm.injective heq)]
  have hinj : InjOn closure D.E := by
    intro e he f hf h
    rw [← D.closure_diff_V he, ← D.closure_diff_V hf, h]
  have hE : (closure '' D.E).ncard = edgeCount G := by
    rw [hinj.ncard_image, ← Nat.card_coe_set_eq, ← Nat.card_congr edge, Nat.card_coe_set_eq]
    rfl
  have hV : D.V.ncard = order V := by
    rw [← Nat.card_coe_set_eq, ← Nat.card_congr vertex]
  have bound := projective_graph_edge_bound (surfaceKind_closed .projective) hK
    (GM19.isGraph_of_loopFree D hloops) hsimple
  rwa [hE, hV] at bound

theorem kleinSurfaceEuler {V : Type} [Finite V] {G : SimpleGraph V}
    (h : HasSurfaceEmbedding .klein G) : edgeCount G ≤ 3 * order V := by
  obtain ⟨D⟩ := h
  obtain ⟨e⟩ := kleinKind_model
  exact ExtBridges.kleinEuler_model e D.drawing D.vertex D.edge D.incident

theorem tw2022_surface_k7 : HasK7Minor (Surfaces.shallowVortexGrid 18) :=
  ExtBridges.tw2022_k7

end Paper2.Integration
