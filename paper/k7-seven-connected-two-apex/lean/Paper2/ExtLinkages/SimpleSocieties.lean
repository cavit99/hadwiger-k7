module

public import Paper2.ExtLinkages.LargeSociety
import GraphMinor.GM09.Basic
import Paper2.ExtLinkages.CapDecomposition
import Paper2.ExtLinkages.NestCut
import GraphMinor.GM09.NestUncrossing
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section4a
import GraphMinor.GM09.Section10g
import GraphMinor.GM09.Section11a
import GraphMinor.GM09.DiscDrawing
import GraphMinor.GM09.Section11b
import GraphMinor.GM09.Section2e

/-! Relabel finite society graphs by the unordered pairs of their distinct
ends. The operation retains the vertex sets of paths, including paths
that meet at a junction. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface

/-- The loopless simple graph on the ambient vertex type that records
adjacency in a graph with arbitrary edge labels. -/
def ambientSimpleGraph {V E : Type} (H : Graph V E) : SimpleGraph V where
  Adj x y := x ≠ y ∧ H.Adj x y
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- The simple edge-labelled graph with the original vertex set, retaining
isolated vertices. -/
def simpleSocietyGraph {V E : Type} (H : Graph V E) : Graph V (Sym2 V) :=
  (Graph.ofSimpleGraph (ambientSimpleGraph H)).induce V(H)

theorem simpleSocietyGraph_le {V E : Type} (H : Graph V E) :
    simpleSocietyGraph H ≤ Graph.ofSimpleGraph (ambientSimpleGraph H) :=
  induce_le (subset_univ _)

private theorem shadow_isLink {V E : Type} {H : Graph V E} {e : Sym2 V} {x y : V} :
    (simpleSocietyGraph H).IsLink e x y ↔ e = s(x, y) ∧ x ≠ y ∧ H.Adj x y := by
  change (_ ∧ x ∈ V(H) ∧ y ∈ V(H)) ↔ _
  rw [Graph.ofSimpleGraph_isLink]
  constructor
  · rintro ⟨⟨rfl, h⟩, _, _⟩
    exact ⟨rfl, ((ambientSimpleGraph H).mem_edgeSet.mp h)⟩
  · rintro ⟨rfl, hne, h⟩
    exact ⟨⟨rfl, (ambientSimpleGraph H).mem_edgeSet.mpr ⟨hne, h⟩⟩, h.left_mem, h.right_mem⟩

private theorem shadow_mono {V E : Type} {H J : Graph V E} (h : H ≤ J) :
    simpleSocietyGraph H ≤ simpleSocietyGraph J :=
  ⟨h.vertexSet_mono, fun _ _ _ hl =>
    shadow_isLink.mpr ⟨(shadow_isLink.mp hl).1, (shadow_isLink.mp hl).2.1,
      (shadow_isLink.mp hl).2.2.mono h⟩⟩

private theorem shadow_union {V E : Type} {G H J : Graph V E} (hH : H ≤ G) (hJ : J ≤ G) :
    simpleSocietyGraph (subgraphUnion G H J) =
      subgraphUnion (simpleSocietyGraph G) (simpleSocietyGraph H) (simpleSocietyGraph J) := by
  apply Graph.ext
  · exact (vertexSet_subgraphUnion G H J).trans
      (vertexSet_subgraphUnion (simpleSocietyGraph G) (simpleSocietyGraph H) (simpleSocietyGraph J)).symm
  · intro e x y
    rw [subgraphUnion_isLink (shadow_mono hH) (shadow_mono hJ), shadow_isLink, shadow_isLink,
      shadow_isLink]
    change (_ ∧ _ ∧ ∃ f, (subgraphUnion G H J).IsLink f x y) ↔ _
    simp only [subgraphUnion_isLink hH hJ, exists_or, Graph.Adj]
    tauto

theorem simpleSocietyGraph_finite_edges {V E : Type} {H : Graph V E} (hf : V(H).Finite) :
    E(simpleSocietyGraph H).Finite := by
  refine ((hf.prod hf).image (fun p : V × V => s(p.1, p.2))).subset ?_
  intro e he
  obtain ⟨x, y, h⟩ := (simpleSocietyGraph H).exists_isLink_of_mem_edgeSet he
  obtain ⟨rfl, _, hxy⟩ := shadow_isLink.mp h
  exact ⟨(x, y), ⟨hxy.left_mem, hxy.right_mem⟩, rfl⟩

/-- The society retains its entire cyclic permutation under simplification. -/
def simpleSociety {V E : Type} (S : Society V E) : Society V (Sym2 V) :=
  ⟨simpleSocietyGraph S.G, S.Ω, S.finite_V, simpleSocietyGraph_finite_edges S.finite_V, S.bar_subset⟩

private def shadowWalk {V E : Type} {H : Graph V E} {a b : V} (W : GraphWalk H a b)
    (hn : ∀ f ∈ W.edges, ∀ x y, H.IsLink f x y → x ≠ y) :
    GraphWalk (simpleSocietyGraph H) a b :=
  match W with
  | .nil ha => .nil ha
  | .cons he T =>
    .cons (shadow_isLink.mpr ⟨rfl, hn _ (by simp [GraphWalk.edges]) _ _ he, _, he⟩)
      (shadowWalk T (fun f hf => hn f (by simp [GraphWalk.edges, hf])))

private theorem shadowWalk_support {V E : Type} {H : Graph V E} {a b : V} (W : GraphWalk H a b)
    (hn : ∀ f ∈ W.edges, ∀ x y, H.IsLink f x y → x ≠ y) :
    (shadowWalk W hn).support = W.support := by
  induction W with
  | nil => rfl
  | cons h T ih => simp only [shadowWalk, GraphWalk.support, ih]

private theorem mem_shadowWalk_edges {V E : Type} {H : Graph V E} {a b : V} (W : GraphWalk H a b)
    (hn : ∀ f ∈ W.edges, ∀ x y, H.IsLink f x y → x ≠ y) {x y : V} :
    s(x, y) ∈ (shadowWalk W hn).edges ↔ ∃ f ∈ W.edges, H.IsLink f x y := by
  induction W with
  | nil => simp [shadowWalk, GraphWalk.edges]
  | @cons u v w f huv T ih =>
    simp only [shadowWalk, GraphWalk.edges, List.mem_cons, ih]
    constructor
    · rintro (h | ⟨g, hg, h⟩)
      · obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.mp h
        · exact ⟨f, Or.inl rfl, huv⟩
        · exact ⟨f, Or.inl rfl, huv.symm⟩
      · exact ⟨g, Or.inr hg, h⟩
    · rintro ⟨g, rfl | hg, h⟩
      · exact Or.inl (Sym2.eq_iff.mpr (h.eq_and_eq_or_eq_and_eq huv))
      · exact Or.inr ⟨g, hg, h⟩

private theorem shadowWalk_covers {V E : Type} {H : Graph V E} {a b : V}
    (W : GraphWalk H a b) (hn : ∀ f ∈ W.edges, ∀ x y, H.IsLink f x y → x ≠ y)
    (he : E(H) = {e | e ∈ W.edges}) :
    E(simpleSocietyGraph H) = {e | e ∈ (shadowWalk W hn).edges} := by
  ext e
  induction e using Sym2.ind
  rename_i x y
  rw [mem_ofPred_eq, mem_shadowWalk_edges]
  constructor
  · intro h
    obtain ⟨u, v, h⟩ := (simpleSocietyGraph H).exists_isLink_of_mem_edgeSet h
    obtain ⟨heq, _, f, hf⟩ := shadow_isLink.mp h
    obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := Sym2.eq_iff.mp heq
    · exact ⟨f, show f ∈ {e | e ∈ W.edges} from he ▸ hf.edge_mem, hf⟩
    · exact ⟨f, show f ∈ {e | e ∈ W.edges} from he ▸ hf.edge_mem, hf.symm⟩
  · rintro ⟨f, hf, h⟩
    exact (shadow_isLink.mpr ⟨rfl, hn f hf x y h, f, h⟩).edge_mem

private theorem simpleWalk_link_ne {V E : Type} {H : Graph V E} {a b : V}
    (W : GraphWalk H a b) (hW : W.IsSimple) :
    ∀ f ∈ W.edges, ∀ x y, H.IsLink f x y → x ≠ y := by
  induction W with
  | nil => simp [GraphWalk.edges]
  | @cons u v w e h T ih =>
    have hs := List.nodup_cons.mp hW
    intro f hf x y hxy he
    rcases List.mem_cons.mp hf with rfl | hf
    · subst y
      obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := h.eq_and_eq_or_eq_and_eq hxy
      all_goals exact hs.1 T.start_mem_support
    · exact ih hs.2 f hf x y hxy he

/-- A path in an arbitrary edge-labelled graph survives simplification
with its original ends and vertex set. -/
theorem simpleSocietyGraph_path {V E : Type} {G P : Graph V E} {a b : V}
    (h : IsGraphPathWithEnds G P a b) :
    IsGraphPathWithEnds (simpleSocietyGraph G) (simpleSocietyGraph P) a b := by
  obtain ⟨hle, W, hW, hv, he⟩ := h
  let hn := simpleWalk_link_ne W hW
  exact ⟨shadow_mono hle, shadowWalk W hn, by simpa only [GraphWalk.IsSimple, shadowWalk_support] using hW,
    (shadowWalk_support W hn).symm ▸ hv, shadowWalk_covers W hn he⟩


private theorem shadow_bump {V E : Type} {S : Society V E} {P : Graph V E} {a b : V}
    (h : IsBump S P a b) : IsBump (simpleSociety S) (simpleSocietyGraph P) a b :=
  ⟨⟨simpleSocietyGraph_path h.1.1, h.1.2⟩, h.2⟩

private theorem shadow_turtle_neck {V E : Type} {S : Society V E} {P : Graph V E}
    {a b : V} {Z : Set V} (h : IsTurtleNeck S a b P Z) :
    IsTurtleNeck (simpleSociety S) a b (simpleSocietyGraph P) Z := by
  rcases h with ⟨hP, rfl⟩ | ⟨x, y, A, B, hx, hy, hA, hB, hd, rfl, hZ⟩
  · exact Or.inl ⟨shadow_bump hP, rfl⟩
  · exact Or.inr ⟨x, y, simpleSocietyGraph A, simpleSocietyGraph B, hx, hy,
      shadow_bump hA, shadow_bump hB, hd, shadow_union hA.1.1.1 hB.1.1.1, hZ⟩

/-- Simplification preserves a three-crossed-paths witness. -/
theorem three_crossed_paths_simpleSociety {V E : Type} {S : Society V E}
    (h : HasThreeCrossedPaths S) : HasThreeCrossedPaths (simpleSociety S) := by
  obtain ⟨u, v, P, hcw, hP, hd⟩ := h
  exact ⟨u, v, simpleSocietyGraph ∘ P, hcw, fun i => shadow_bump (hP i), hd⟩

/-- Simplification preserves all three gridlet boundary orders. -/
theorem gridlet_simpleSociety {V E : Type} {S : Society V E}
    (h : HasGridlet S) : HasGridlet (simpleSociety S) := by
  obtain ⟨u, v, P, hcw, hP, hd⟩ := h
  exact ⟨u, v, simpleSocietyGraph ∘ P, hcw, fun i => shadow_bump (hP i), hd⟩

/-- Simplification preserves the connector and its contacts with the bumps. -/
theorem separated_doublecross_simpleSociety {V E : Type} {S : Society V E} {whole : Bool}
    (h : HasSeparatedDoublecrossOrientedWith S whole) :
    HasSeparatedDoublecrossOrientedWith (simpleSociety S) whole := by
  obtain ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hQi⟩ := h
  exact ⟨Ω, u, v, simpleSocietyGraph ∘ P, simpleSocietyGraph Q, a, b, hΩ, hcw,
    fun i => shadow_bump (hP i), hd, simpleSocietyGraph_path hQ, ha, hb, hQi⟩

/-- Simplification preserves the turtle's body intersections. -/
theorem turtle_simpleSociety {V E : Type} {S : Society V E} {disjointBodies : Bool}
    (h : HasTurtleWith S disjointBodies) : HasTurtleWith (simpleSociety S) disjointBodies := by
  obtain ⟨u, v, P, L, Z, a, b, Q, hcw, hP₀, hP₁, hL, hd, hd₀, hd₁,
      hb, hbmem, hex₀, hex₁, hQ⟩ := h
  refine ⟨u, v, simpleSocietyGraph ∘ P, simpleSocietyGraph L, Z, a, b,
      simpleSocietyGraph ∘ Q, hcw, shadow_bump hP₀, shadow_bump hP₁, shadow_turtle_neck hL,
      hd, hd₀, hd₁, hb, hbmem, hex₀, hex₁, ?_⟩
  cases disjointBodies
  · exact fun i => ⟨(hQ i).1, simpleSocietyGraph_path (hQ i).2.1, (hQ i).2.2⟩
  · exact ⟨fun i => ⟨(hQ.1 i).1, simpleSocietyGraph_path (hQ.1 i).2.1, (hQ.1 i).2.2⟩, hQ.2⟩

/-- Simplification preserves the four obstruction predicates with the
same boundary vertices, connector ends and intersections. -/
theorem society_obstruction_oriented_simpleSociety {V E : Type} {S : Society V E}
    (h : HasSocietyObstructionOriented S) : HasSocietyObstructionOriented (simpleSociety S) := by
  rcases h with h | h | h | h
  · exact Or.inl (turtle_simpleSociety h)
  · exact Or.inr (Or.inl (three_crossed_paths_simpleSociety h))
  · exact Or.inr (Or.inr (Or.inl (gridlet_simpleSociety h)))
  · exact Or.inr (Or.inr (Or.inr (separated_doublecross_simpleSociety h)))


private theorem shadowWalk_length {V E : Type} {H : Graph V E} {a b : V} (W : GraphWalk H a b)
    (hn : ∀ f ∈ W.edges, ∀ x y, H.IsLink f x y → x ≠ y) :
    (shadowWalk W hn).length = W.length := by
  induction W with
  | nil => rfl
  | cons h T ih =>
    simp only [GraphWalk.length, shadowWalk, GraphWalk.edges, List.length_cons]
    exact congrArg (· + 1) (ih _)

private theorem shadowWalk_nodup_edges {V E : Type} {H : Graph V E} (hs : IsSimpleGraph H)
    {a b : V} (W : GraphWalk H a b) (hn : ∀ f ∈ W.edges, ∀ x y, H.IsLink f x y → x ≠ y)
    (hW : W.edges.Nodup) : (shadowWalk W hn).edges.Nodup := by
  induction W with
  | nil => exact List.nodup_nil
  | cons h T ih =>
    rw [shadowWalk, GraphWalk.edges, List.nodup_cons]
    refine ⟨?_, ih _ (List.nodup_cons.mp hW).2⟩
    rw [mem_shadowWalk_edges]
    rintro ⟨f, hf, h'⟩
    exact (List.nodup_cons.mp hW).1 (hs.2 _ h'.edge_mem _ h.edge_mem _ _ h' h ▸ hf)

/-- Relabelling a simple circuit preserves the circuit. -/
theorem simpleSocietyGraph_circuit {V E : Type} {G C : Graph V E}
    (h : IsGraphCircuit G C) (hs : IsSimpleGraph C) :
    IsGraphCircuit (simpleSocietyGraph G) (simpleSocietyGraph C) := by
  obtain ⟨hle, a, W, hW, hpos, hv, he⟩ := h
  have hn (f) (hf : f ∈ W.edges) (x y) (hxy : C.IsLink f x y) : x ≠ y := by
    rintro rfl
    exact hs.1 f hxy.edge_mem x hxy
  exact ⟨shadow_mono hle, a, shadowWalk W hn,
    ⟨by simpa only [shadowWalk_support] using hW.1, shadowWalk_nodup_edges hs W hn hW.2⟩,
    by simpa only [shadowWalk_length] using hpos,
    (shadowWalk_support W hn).symm ▸ hv, shadowWalk_covers W hn he⟩

private noncomputable def edgeName {V E : Type} {G : Graph V E} (e : E(G)) : Sym2 V :=
  let h := G.exists_isLink_of_mem_edgeSet e.property
  s(h.choose, h.choose_spec.choose)

private theorem edgeName_eq_iff {V E : Type} {G : Graph V E} (e : E(G)) (x y : V) :
    edgeName e = s(x, y) ↔ G.IsLink e x y := by
  let h := G.exists_isLink_of_mem_edgeSet e.property
  have hl := h.choose_spec.choose_spec
  change s(h.choose, h.choose_spec.choose) = s(x, y) ↔ _
  rw [Sym2.eq_iff]
  exact (hl.isLink_iff).symm

private noncomputable def simpleEdgeEquiv {V E : Type} {G : Graph V E}
    (hs : IsSimpleGraph G) : E(G) ≃ E(simpleSocietyGraph G) := by
  classical
  have hl (e : E(G)) : ∃ x y, (simpleSocietyGraph G).IsLink (edgeName e) x y := by
    obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet e.property
    exact ⟨x, y, shadow_isLink.mpr ⟨(edgeName_eq_iff e x y).mpr h,
      fun he => hs.1 _ e.property x (he ▸ h), e, h⟩⟩
  refine Equiv.ofBijective (fun e => ⟨edgeName e, (hl e).choose_spec.choose_spec.edge_mem⟩) ⟨?_, ?_⟩
  · intro e f he
    obtain ⟨x, y, h⟩ := G.exists_isLink_of_mem_edgeSet e.property
    have hf : edgeName f = s(x, y) :=
      (congrArg Subtype.val he).symm.trans ((edgeName_eq_iff e x y).mpr h)
    exact Subtype.ext (hs.2 _ e.property _ f.property x y h ((edgeName_eq_iff f x y).mp hf))
  · intro e
    obtain ⟨x, y, h⟩ := (simpleSocietyGraph G).exists_isLink_of_mem_edgeSet e.property
    obtain ⟨he, _, f, hf⟩ := shadow_isLink.mp h
    exact ⟨⟨f, hf.edge_mem⟩, Subtype.ext (((edgeName_eq_iff _ x y).mpr hf).trans he.symm)⟩

private theorem simpleEdgeEquiv_isLink {V E : Type} {G : Graph V E} (hs : IsSimpleGraph G)
    (e : E(G)) (x y : V) : (simpleSocietyGraph G).IsLink (simpleEdgeEquiv hs e).val x y ↔
      G.IsLink e.val x y := by
  change (simpleSocietyGraph G).IsLink (edgeName e) x y ↔ _
  rw [shadow_isLink, edgeName_eq_iff]
  exact ⟨And.left, fun h => ⟨h, fun he => hs.1 _ e.property x (he ▸ h), _, h⟩⟩

private noncomputable def shadowDrawing {V E : Type} {G : Graph V E} {X : Type}
    [TopologicalSpace X] (Γ : GraphDrawing G X) (hs : IsSimpleGraph G) :
    GraphDrawing (simpleSocietyGraph G) X where
  drawing := Γ.drawing
  iso := {
    vertexEquiv := Γ.iso.vertexEquiv
    edgeEquiv := (simpleEdgeEquiv hs).symm.trans Γ.iso.edgeEquiv
    isLink_iff := by
      intro e x y
      have h := simpleEdgeEquiv_isLink hs ((simpleEdgeEquiv hs).symm e) x y
      rw [Equiv.apply_symm_apply] at h
      exact h.trans (Γ.iso.isLink_iff ((simpleEdgeEquiv hs).symm e)
        (show V(G) from x) (show V(G) from y)) }

private theorem shadowDrawing_subgraphU {V E : Type} {G H : Graph V E}
    (Γ : GraphDrawing G EuclideanPlane) (hs : IsSimpleGraph G) (hH : H ≤ G) :
    graphDrawingSubgraphU (shadowDrawing Γ hs) (simpleSocietyGraph H) =
      graphDrawingSubgraphU Γ H := by
  have hedge (f : E(G)) : (simpleEdgeEquiv hs f).val ∈ E(simpleSocietyGraph H) ↔ f.val ∈ E(H) := by
    constructor
    · intro h
      obtain ⟨x, y, hl⟩ := (simpleSocietyGraph H).exists_isLink_of_mem_edgeSet h
      have hg := (simpleEdgeEquiv_isLink hs f x y).mp (hl.mono (shadow_mono hH))
      obtain ⟨_, _, e, he⟩ := shadow_isLink.mp hl
      exact hs.2 _ (he.mono hH).edge_mem _ f.property x y (he.mono hH) hg ▸ he.edge_mem
    · intro h
      obtain ⟨x, y, hl⟩ := H.exists_isLink_of_mem_edgeSet h
      exact (shadow_isLink.mpr ⟨(edgeName_eq_iff f x y).mpr (hl.mono hH),
        fun he => hs.1 _ f.property y ((he ▸ hl).mono hH), _, hl⟩).edge_mem
  have hdraw (f : E(G)) : graphDrawingEdgeSet (shadowDrawing Γ hs) (simpleEdgeEquiv hs f).val =
      graphDrawingEdgeSet Γ f.val := by
    rw [graphDrawingEdgeSet_eq _ (simpleEdgeEquiv hs f).property, graphDrawingEdgeSet_eq _ f.property]
    change (Γ.iso.edgeEquiv ((simpleEdgeEquiv hs).symm (simpleEdgeEquiv hs f))).val = _
    rw [Equiv.symm_apply_apply]
  unfold graphDrawingSubgraphU
  congr 1
  ext z
  simp only [mem_iUnion]
  constructor
  · rintro ⟨e, he, hz⟩
    let es : E(simpleSocietyGraph G) := ⟨e, (shadow_mono hH).edgeSet_mono he⟩
    let f := (simpleEdgeEquiv hs).symm es
    have hf : simpleEdgeEquiv hs f = es := (simpleEdgeEquiv hs).apply_symm_apply es
    have hfv : (simpleEdgeEquiv hs f).val = e := congrArg Subtype.val hf
    exact ⟨f.val, (hedge f).mp (hfv.symm ▸ he), hdraw f ▸ hfv.symm ▸ hz⟩
  · rintro ⟨f, hf, hz⟩
    let fs : E(G) := ⟨f, hH.edgeSet_mono hf⟩
    exact ⟨_, (hedge fs).mpr hf, (hdraw fs).symm ▸ hz⟩

private def simpleNeighborhood {V E : Type} (N : Neighborhood V E) : Neighborhood V (Sym2 V) :=
  ⟨simpleSocietyGraph N.G, N.Ω, N.Ω₀, N.finite_V, simpleSocietyGraph_finite_edges N.finite_V,
    N.bar_subset, N.bar₀_subset⟩

private noncomputable def shadowPresentation {V E : Type} {N : Neighborhood V E}
    (D : Presentation N) (hs : IsSimpleGraph N.G) : Presentation (simpleNeighborhood N) where
  Γ := shadowDrawing D.Γ hs
  Δ := D.Δ
  Δ₀ := D.Δ₀
  isClosedDisc_Δ := D.isClosedDisc_Δ
  Δ₀_subset_Δ := D.Δ₀_subset_Δ
  U_subset := D.U_subset
  mem_bd_Δ_iff := D.mem_bd_Δ_iff
  mem_bd_Δ₀_iff := D.mem_bd_Δ₀_iff
  agrees_Δ := D.agrees_Δ
  agrees_Δ₀ := D.agrees_Δ₀

/-- A simple drawing of the annulus can be relabelled while the core
graph can have arbitrary parallel edges and loops. -/
theorem simpleSociety_nested_of_simple_annulus {V E : Type} {S U : Society V E}
    {N : Neighborhood V E} {s : ℕ} {D : Presentation N} {C : Fin s → Graph V E}
    (htr : IsPlanarTruncation S U N) (hΔ₀ : IsClosedDisc D.Δ₀) (hC : N.IsNest D C)
    (hs : IsSimpleGraph N.G) : IsNestedSociety (simpleSociety S) s := by
  classical
  obtain ⟨hU, hN, hunion, houter, hinner, hV, _⟩ := htr
  let D' := shadowPresentation D hs
  refine ⟨simpleSociety U, simpleNeighborhood N,
    ⟨shadow_mono hU, shadow_mono hN, ?_, houter, hinner, hV, ?_⟩,
    D', simpleSocietyGraph ∘ C, hΔ₀, ?_⟩
  · exact (shadow_union hU hN).symm.trans (congrArg simpleSocietyGraph hunion)
  · exact ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ, D'.U_subset,
      D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩
  · obtain ⟨hcir, hd, K, hK, hKs, hKm⟩ := hC
    refine ⟨fun i => simpleSocietyGraph_circuit (hcir i) ?_, hd, K,
      fun i => ⟨(hK i).1, (hK i).2.trans (shadowDrawing_subgraphU D.Γ hs (hcir i).1).symm⟩,
      hKs, hKm⟩
    obtain ⟨hn, hp⟩ := hs
    exact ⟨fun e he v h => hn e ((hcir i).1.edgeSet_mono he) v (h.mono (hcir i).1),
      fun e he f hf x y hx hy => hp e ((hcir i).1.edgeSet_mono he) f
        ((hcir i).1.edgeSet_mono hf) x y (hx.mono (hcir i).1) (hy.mono (hcir i).1)⟩


/-- A simple prescribed subgraph can be kept while choosing one edge for
each pair of distinct adjacent vertices of the original graph. -/
theorem exists_simple_spanning_graph {V E : Type} {G B : Graph V E}
    (hB : B ≤ G) (hs : IsSimpleGraph B) :
    ∃ K : Graph V E, B ≤ K ∧ K ≤ G ∧ IsSimpleGraph K ∧
      V(K) = V(G) ∧ simpleSocietyGraph K = simpleSocietyGraph G := by
  classical
  have representative (e : E(simpleSocietyGraph G)) :
      ∃ f : E, (∀ x y, (simpleSocietyGraph G).IsLink e.val x y → G.IsLink f x y) ∧
        (e.val ∈ E(simpleSocietyGraph B) → f ∈ E(B)) := by
    by_cases he : e.val ∈ E(simpleSocietyGraph B)
    · obtain ⟨u, v, huv⟩ := (simpleSocietyGraph B).exists_isLink_of_mem_edgeSet he
      obtain ⟨_, _, f, hf⟩ := shadow_isLink.mp huv
      exact ⟨f, fun x y h => ((hf.mono hB).isLink_iff).mpr
        ((huv.mono (shadow_mono hB)).isLink_iff.mp h), fun _ => hf.edge_mem⟩
    · obtain ⟨u, v, huv⟩ := (simpleSocietyGraph G).exists_isLink_of_mem_edgeSet e.property
      obtain ⟨_, _, f, hf⟩ := shadow_isLink.mp huv
      exact ⟨f, fun x y h => hf.isLink_iff.mpr (huv.isLink_iff.mp h), fun h => (he h).elim⟩
  choose f hf hfb using representative
  let K := G.restrict (range f)
  have hKG : K ≤ G := restrict_le
  have hBK : B ≤ K := by
    refine ⟨hB.vertexSet_mono, fun e x y h => ⟨?_, h.mono hB⟩⟩
    have hn : x ≠ y := by
      rintro rfl
      exact hs.1 e h.edge_mem x h
    have hlB : (simpleSocietyGraph B).IsLink s(x, y) x y :=
      shadow_isLink.mpr ⟨rfl, hn, e, h⟩
    have hlG := hlB.mono (shadow_mono hB)
    let t : E(simpleSocietyGraph G) := ⟨s(x, y), hlG.edge_mem⟩
    have he : f t ∈ E(B) := hfb t hlB.edge_mem
    obtain ⟨u, v, huv⟩ := B.exists_isLink_of_mem_edgeSet he
    have hxy : B.IsLink (f t) x y :=
      huv.isLink_iff.mpr ((huv.mono hB).isLink_iff.mp (hf t x y hlG))
    exact ⟨t, hs.2 _ he _ h.edge_mem _ _ hxy h⟩
  have hK : IsSimpleGraph K := by
    constructor
    · rintro e _ v ⟨⟨t, rfl⟩, h⟩
      obtain ⟨x, y, ht⟩ := (simpleSocietyGraph G).exists_isLink_of_mem_edgeSet t.property
      have hxy := hf t x y ht
      have hn := (shadow_isLink.mp ht).2.1
      exact hn ((hxy.isLink_iff.mp h).elim (fun h => h.1.trans h.2.symm) (fun h => h.1.trans h.2.symm))
    · rintro e _ e' _ x y ⟨⟨t, rfl⟩, h⟩ ⟨⟨t', rfl⟩, h'⟩
      have name (p : E(simpleSocietyGraph G)) (hp : G.IsLink (f p) x y) : p.val = s(x, y) := by
        obtain ⟨u, v, hu⟩ := (simpleSocietyGraph G).exists_isLink_of_mem_edgeSet p.property
        obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ := (hf p u v hu).isLink_iff.mp hp
        · exact (shadow_isLink.mp hu).1
        · exact (shadow_isLink.mp hu.symm).1
      exact congrArg f (Subtype.ext ((name t h).trans (name t' h').symm))
  refine ⟨K, hBK, hKG, hK, rfl, Graph.ext rfl (fun e x y => ?_)⟩
  refine ⟨fun h => h.mono (shadow_mono hKG), fun h => shadow_isLink.mpr ?_⟩
  let t : E(simpleSocietyGraph G) := ⟨e, h.edge_mem⟩
  exact ⟨(shadow_isLink.mp h).1, (shadow_isLink.mp h).2.1, f t, mem_range_self t, hf t x y h⟩

private theorem ring_union_isSimple {V E : Type} {G : Graph V E} {s : ℕ}
    {C : Fin s → Graph V E} (hC : ∀ i, C i ≤ G) (hs : ∀ i, IsSimpleGraph (C i))
    (hd : Pairwise fun i j => Disjoint V(C i) V(C j)) :
    IsSimpleGraph (subgraphSUnion G (range C)) := by
  have link {e : E} {x y : V} (h : (subgraphSUnion G (range C)).IsLink e x y) :
      ∃ i, (C i).IsLink e x y := by
    have he : e ∈ ⋃ P ∈ range C, E(P) := h.1
    obtain ⟨_, ⟨i, rfl⟩, he⟩ := mem_iUnion₂.mp he
    obtain ⟨u, v, huv⟩ := (C i).exists_isLink_of_mem_edgeSet he
    exact ⟨i, huv.isLink_iff.mpr ((huv.mono (hC i)).isLink_iff.mp h.2.1)⟩
  constructor
  · intro e _ v h
    obtain ⟨i, hi⟩ := link h
    exact (hs i).1 e hi.edge_mem v hi
  · intro e _ f _ x y hx hy
    obtain ⟨i, hi⟩ := link hx
    obtain ⟨j, hj⟩ := link hy
    have hij : i = j := by
      by_contra h
      exact Set.disjoint_left.mp (hd h) hi.left_mem hj.left_mem
    subst j
    exact (hs i).2 _ hi.edge_mem _ hj.edge_mem x y hi hj

/-- A nest whose circuits are simple survives simplification even when
the annulus contains other loops and parallel edges. -/
theorem simpleSociety_nested_of_simple_rings {V E : Type} {S U : Society V E}
    {N : Neighborhood V E} {s : ℕ} {D : Presentation N} {C : Fin s → Graph V E}
    (htr : IsPlanarTruncation S U N) (hΔ₀ : IsClosedDisc D.Δ₀) (hC : N.IsNest D C)
    (hs : ∀ i, IsSimpleGraph (C i)) : IsNestedSociety (simpleSociety S) s := by
  let B := subgraphSUnion N.G (range C)
  have hBN : B ≤ N.G := (restrict_le.trans (induce_le (by
    intro x hx
    obtain ⟨_, ⟨i, rfl⟩, hi⟩ := mem_iUnion₂.mp hx
    exact (hC.1 i).1.vertexSet_mono hi)))
  obtain ⟨K, hBK, hKN, hKs, hKV, hKe⟩ := exists_simple_spanning_graph hBN
    (ring_union_isSimple (fun i => (hC.1 i).1) hs hC.2.1)
  let N' : Neighborhood V E := ⟨K, N.Ω, N.Ω₀, hKV.symm ▸ N.finite_V,
    N.finite_E.subset hKN.edgeSet_mono, hKV.symm ▸ N.bar_subset, hKV.symm ▸ N.bar₀_subset⟩
  obtain ⟨D', hΔ', hΔ₀', _, hdraw⟩ := D.exists_of_le (N' := N') hKN D.isClosedDisc_Δ D.Δ₀_subset_Δ
    ((graphDrawingSubgraphU_subset_U D.Γ K).trans D.U_subset)
    (fun v hv => D.mem_bd_Δ_iff v (hKN.vertexSet_mono hv))
    (fun v hv => D.mem_bd_Δ₀_iff v (hKN.vertexSet_mono hv))
    D.agrees_Δ D.agrees_Δ₀
  obtain ⟨hU, hN, hunion, hΩ, hΩ₀, hV, _⟩ := htr
  have hKS := hKN.trans hN
  let S' : Society V E := ⟨subgraphUnion S.G U.G K, S.Ω,
    S.finite_V.subset (subgraphUnion_le hU hKS).vertexSet_mono,
    S.finite_E.subset (subgraphUnion_le hU hKS).edgeSet_mono,
    fun v hv => Or.inr (hKV.symm ▸ N.bar_subset (hΩ.symm ▸ hv))⟩
  have hV' : V(U.G) ∩ V(K) = U.Ω.bar := hKV ▸ hV
  have htr' : IsPlanarTruncation S' U N' := by
    refine ⟨le_subgraphUnion_left hU hKS, le_subgraphUnion_right hU hKS, ?_,
      hΩ, hΩ₀, hV', ?_⟩
    · apply (Compatible.of_le_le
        (subgraphUnion_le (le_subgraphUnion_left hU hKS) (le_subgraphUnion_right hU hKS))
        (show S'.G ≤ S'.G from le_rfl)).ext
      · exact vertexSet_subgraphUnion S'.G U.G K
      · rw [edgeSet_subgraphUnion (le_subgraphUnion_left hU hKS) (le_subgraphUnion_right hU hKS)]
        exact (edgeSet_subgraphUnion hU hKS).symm
    · exact ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ, D'.U_subset,
        D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩
  have hCK (i : Fin s) : C i ≤ K := by
    apply le_trans ?_ hBK
    have hv : V(C i) ⊆ V(B) := fun v h => mem_iUnion₂.mpr ⟨C i, mem_range_self i, h⟩
    refine ⟨hv, fun e x y h => ⟨mem_iUnion₂.mpr ⟨C i, mem_range_self i, h.edge_mem⟩,
      h.mono (hC.1 i).1, hv h.left_mem, hv h.right_mem⟩⟩
  have hC' : N'.IsNest D' C := by
    obtain ⟨hcir, hd, R, hR, hRs, hRm⟩ := hC
    exact ⟨fun i => ⟨hCK i, (hcir i).2⟩, hd, R,
      fun i => ⟨(hR i).1, (hR i).2.trans (hdraw (C i) (hCK i)).symm⟩,
      fun i => ⟨hΔ₀'.symm ▸ (hRs i).1, hΔ'.symm ▸ (hRs i).2⟩, hRm⟩
  have hS' : simpleSociety S' = simpleSociety S := by
    have he := (shadow_union hU hKS).trans (congrArg₂ (subgraphUnion (simpleSocietyGraph S.G))
      (rfl : simpleSocietyGraph U.G = _) hKe) |>.trans
      ((shadow_union hU hN).symm.trans (congrArg simpleSocietyGraph hunion))
    have eqSociety : ∀ A B : Society V (Sym2 V), A.G = B.G → A.Ω = B.Ω → A = B := by
      rintro ⟨G₁, Ω₁, _, _, _⟩ ⟨G₂, Ω₂, _, _, _⟩ hG hΩ'
      cases hG
      cases hΩ'
      rfl
    exact eqSociety _ _ he rfl
  rw [← hS']
  exact simpleSociety_nested_of_simple_annulus htr' (hΔ₀'.symm ▸ hΔ₀) hC' hKs


private theorem circuit_simple_of_three_vertices {V E : Type} {G C : Graph V E}
    (hC : IsGraphCircuit G C) (hsize : ∀ x y, ∃ z ∈ V(C), z ∉ ({x, y} : Set V)) :
    IsSimpleGraph C := by
  have noLoop {P : Graph V E} {a b : V} (hP : IsGraphPathWithEnds C P a b)
      {e : E} {v : V} (h : P.IsLink e v v) : False := by
    obtain ⟨_, W, hW, _, he⟩ := hP
    have hm : e ∈ {f | f ∈ W.edges} := he ▸ h.edge_mem
    exact simpleWalk_link_ne W hW e hm v v h rfl
  have noLoopC {e : E} {v : V} (h : C.IsLink e v v) : False := by
    obtain ⟨w, hw, hn⟩ := hsize v v
    have hvw : v ≠ w := fun he => hn (Or.inl he.symm)
    obtain ⟨A, B, hAC, hBC, hA, hB, _, _, _, _, hu⟩ :=
      (show IsGraphCircuit C C from ⟨le_rfl, hC.2⟩).exists_two_paths h.left_mem hw hvw
    have hl : (subgraphUnion C A B).IsLink e v v := hu.symm ▸ h
    exact ((subgraphUnion_isLink hAC hBC).mp hl).elim (noLoop hA) (noLoop hB)
  refine ⟨fun e _ v h => noLoopC h, ?_⟩
  intro e _ f _ x y he hf
  have hxy : x ≠ y := by
    rintro rfl
    exact noLoopC he
  obtain ⟨A, B, hAC, hBC, hA, hB, _, _, _, _, hu⟩ :=
    (show IsGraphCircuit C C from ⟨le_rfl, hC.2⟩).exists_two_paths he.left_mem he.right_mem hxy
  have edge_path {P : Graph V E} (hP : IsGraphPathWithEnds C P x y)
      {g : E} (hg : P.IsLink g x y) : P = singleEdgeSubgraph P g :=
    (hP.eq_of_le_of_same_ends ((isGraphPathWithEnds_singleEdgeSubgraph hxy hg).mono
      ((singleEdgeSubgraph_le P g).trans hP.le)) (singleEdgeSubgraph_le P g)).symm
  have same {P : Graph V E} (hP : IsGraphPathWithEnds C P x y)
      (he : P.IsLink e x y) (hf : P.IsLink f x y) : e = f := by
    have hu := congrArg Graph.edgeSet (edge_path hP he)
    rw [edgeSet_singleEdgeSubgraph he.edge_mem] at hu
    exact (mem_singleton_iff.mp (hu ▸ hf.edge_mem)).symm
  have separate {P Q : Graph V E} (hP : IsGraphPathWithEnds C P x y)
      (hQ : IsGraphPathWithEnds C Q x y) (he : P.IsLink e x y) (hf : Q.IsLink f x y)
      (hV : V(C) = V(P) ∪ V(Q)) : False := by
    obtain ⟨z, hz, hn⟩ := hsize x y
    rw [hV, congrArg Graph.vertexSet (edge_path hP he), congrArg Graph.vertexSet (edge_path hQ hf),
      vertexSet_singleEdgeSubgraph_eq_pair he, vertexSet_singleEdgeSubgraph_eq_pair hf, union_self] at hz
    exact hn hz
  have hV : V(C) = V(A) ∪ V(B) :=
    (congrArg Graph.vertexSet hu).symm.trans (vertexSet_subgraphUnion _ _ _)
  rcases (subgraphUnion_isLink hAC hBC).mp (hu.symm ▸ he) with he | he <;>
    rcases (subgraphUnion_isLink hAC hBC).mp (hu.symm ▸ hf) with hf | hf
  · exact same hA he hf
  · exact (separate hA hB he hf hV).elim
  · exact (separate hB hA he hf (hV.trans (union_comm _ _))).elim
  · exact same hB he hf

private theorem exists_crossed_bumps_of_oriented_obstruction {V E : Type} {S : Society V E}
    (h : HasSocietyObstructionOriented S) :
    ∃ (P Q : Graph V E) (a b c d : V), IsBump S P a b ∧ IsBump S Q c d ∧
      Disjoint V(P) V(Q) ∧ S.Ω.Crosses a b c d := by
  rcases h with h | h | h | h
  · obtain ⟨u, v, P, _, _, _, _, _, hcw, hP, hQ, _, hd, _⟩ := h
    refine ⟨P 0, P 1, u 0, v 0, u 1, v 1, hP, hQ, hd, Or.inl (hcw.sublist ?_)⟩
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · obtain ⟨u, v, P, hcw, hP, hd⟩ := h
    refine ⟨P 0, P 1, u 0, v 0, u 1, v 1, hP 0, hP 1, hd (by decide), Or.inl (hcw.sublist ?_)⟩
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · obtain ⟨u, v, P, hcw, hP, hd⟩ := h
    refine ⟨P 0, P 2, u 0, v 0, u 2, v 2, hP 0, hP 2, ?_, Or.inl ?_⟩
    · refine Set.disjoint_left.mpr (fun w hw hw' => ?_)
      have hbad := (hd 0 2 (by decide) w ⟨hw, hw'⟩).2.2
      rcases hbad with ⟨h, _⟩ | ⟨h, _⟩
      · exact (by decide : (0 : Fin 4) ≠ 1) h
      · exact (by decide : (0 : Fin 4) ≠ 3) h
    · rcases hcw with hcw | hcw | ⟨_, hcw⟩ <;> apply hcw.sublist <;>
        repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  · obtain ⟨Ω, u, v, P, _, _, _, hΩ, hcw, hP, hd, _⟩ := h
    have hc : Ω.Crosses (u 0) (v 0) (u 1) (v 1) := Or.inl (hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))
    refine ⟨P 0, P 1, u 0, v 0, u 1, v 1, hP 0, hP 1, hd (by decide), ?_⟩
    rcases hΩ with rfl | rfl
    · exact hc
    · exact crosses_reverse_iff.mp hc

private theorem ring_simple_of_crossed_bumps {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} {s : ℕ} {D : Presentation N} {C : Fin s → Graph V E}
    (hcomp : S.IsComposition T N) (hC : N.IsNest D C) (i : Fin s) (hi : i.val + 2 < s)
    {P Q : Graph V E} {a b c d : V} (hP : IsBump S P a b) (hQ : IsBump S Q c d)
    (hd : Disjoint V(P) V(Q)) (hcross : S.Ω.Crosses a b c d) :
    IsSimpleGraph (C i) := by
  obtain ⟨K⟩ := exists_cut_at_ring D hC i
  obtain ⟨T', hcomp', _, _, _⟩ := K.compose hcomp
  have hsep : Disjoint K.outer.Ω.bar K.outer.Ω₀.bar :=
    disjoint_bar_bar₀_of_isNest K.outer_nest (by omega)
  have hr : K.outer.IsRural := by
    let D' := K.outerPresentation
    exact ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ, D'.U_subset,
      D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩
  have hv {R : Graph V E} {x y : V} (h : IsBump S R x y) :
      V(R) ∩ S.Ω.bar = {x, y} :=
    subset_antisymm h.2 (by
      rintro _ (rfl | rfl)
      · exact ⟨h.1.1.left_mem, h.1.2.2.1⟩
      · exact ⟨h.1.1.right_mem, h.1.2.2.2⟩)
  obtain ⟨_, M, _, x, y, hxy, hL, hR, hM, _, hMP, _⟩ :=
    crossed_path_radial_decomposition hcomp' hr hsep hP.1 (hv hP)
      ⟨Q, hd.symm, c, d, a, b, hQ.1, hP.1, hcross.symm⟩
  obtain ⟨_, A, _, z, t, hzt, hL', hR', hA, _, hAQ, _⟩ :=
    crossed_path_radial_decomposition hcomp' hr hsep hQ.1 (hv hQ)
      ⟨P, hd, a, b, c, d, hP.1, hQ.1, hcross⟩
  have hbar : K.outer.Ω₀.bar = V(C i) := by rw [K.common_order, K.cut_eq]
  have foot {L : Graph V E} {p q : V}
      (h : IsFromToPathWithEnds K.outer.G L K.outer.Ω.bar K.outer.Ω₀.bar p q) : q ∈ V(C i) :=
    hbar ▸ ((h.2.2 ▸ mem_singleton q : q ∈ V(L) ∩ K.outer.Ω₀.bar).2)
  have hxt : x ≠ z := fun e => Set.disjoint_left.mp hd (hMP.vertexSet_mono hM.left_mem)
    (e ▸ hAQ.vertexSet_mono hA.left_mem)
  apply circuit_simple_of_three_vertices (hC.1 i)
  intro p q
  by_cases hp : x ∉ ({p, q} : Set V)
  · exact ⟨x, foot hL, hp⟩
  by_cases hq : y ∉ ({p, q} : Set V)
  · exact ⟨y, foot hR, hq⟩
  refine ⟨z, foot hL', ?_⟩
  have hyz : y ≠ z := fun e => Set.disjoint_left.mp hd (hMP.vertexSet_mono hM.right_mem)
    (e ▸ hAQ.vertexSet_mono hA.left_mem)
  simp only [not_not, mem_insert_iff, mem_singleton_iff] at hp hq
  simp only [mem_insert_iff, mem_singleton_iff]
  rcases hp with rfl | rfl <;> rcases hq with hq | hq <;>
    aesop

/-- Crossed bumps preserve the nest under simplification after
discarding the two outermost circuits. -/
theorem simpleSociety_nested_of_crossed_bumps {V E : Type} {S : Society V E} {s : ℕ}
    (hn : IsNestedSociety S (s + 2)) {P Q : Graph V E} {a b c d : V}
    (hP : IsBump S P a b) (hQ : IsBump S Q c d) (hd₀ : Disjoint V(P) V(Q))
    (hc : S.Ω.Crosses a b c d) :
    IsNestedSociety (simpleSociety S) s := by
  obtain ⟨U, N, htr, D, C, hΔ₀, hC⟩ := hn
  obtain ⟨T, hcomp, _⟩ := htr.exists_composition
  let ι : Fin s ↪ Fin (s + 2) := Fin.castAddEmb 2
  have hs (i : Fin s) : IsSimpleGraph (C (ι i)) :=
    ring_simple_of_crossed_bumps hcomp hC _ (by have := i.isLt; change i.val + 2 < s + 2; omega)
      hP hQ hd₀ hc
  apply simpleSociety_nested_of_simple_rings htr hΔ₀ _ hs
  obtain ⟨hr, hd, K, hK, hKs, hKm⟩ := hC
  exact ⟨fun i => hr (ι i), fun _ _ ne => hd (ι.injective.ne ne), K ∘ ι,
    fun i => hK (ι i), fun i => hKs (ι i), fun i j hij => hKm (ι i) (ι j) hij⟩

/-- The four oriented obstructions supply crossed bumps, so all but the
two outermost rings survive simplification. -/
theorem simpleSociety_nested_of_oriented_obstruction {V E : Type} {S : Society V E} {s : ℕ}
    (hn : IsNestedSociety S (s + 2)) (h : HasSocietyObstructionOriented S) :
    IsNestedSociety (simpleSociety S) s := by
  obtain ⟨P, Q, a, b, c, d, hP, hQ, hd, hc⟩ := exists_crossed_bumps_of_oriented_obstruction h
  exact simpleSociety_nested_of_crossed_bumps hn hP hQ hd hc


/-- Relabelling preserves the underlying simple graph on the vertex set. -/
theorem simpleSocietyGraph_toSimpleGraph {V E : Type} (H : Graph V E) :
    (simpleSocietyGraph H).toSimpleGraph = H.toSimpleGraph := by
  ext x y
  change (x ≠ y ∧ (simpleSocietyGraph H).Adj x.val y.val) ↔ (x ≠ y ∧ H.Adj x.val y.val)
  constructor
  · rintro ⟨hne, e, he⟩
    exact ⟨hne, (shadow_isLink.mp he).2.2⟩
  · rintro ⟨hne, h⟩
    exact ⟨hne, s(x.val, y.val), shadow_isLink.mpr ⟨rfl, fun e => hne (Subtype.ext e), h⟩⟩

end Paper2.ExtLinkages
