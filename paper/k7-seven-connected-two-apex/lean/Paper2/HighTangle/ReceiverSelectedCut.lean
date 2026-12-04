module

public import Paper2.HighTangle.ReceiverManyClean
public import Paper2.HighTangle.ReceiverNestedCut
public import Paper2.HighTangle.ReceiverProtectedRow
public import Paper2.HighTangle.ReceiverProtectedSociety
public import Paper2.HighTangle.ReceiverRailedAnnulus
import Paper2.HighTangle.PackedWallRerouting
import Paper2.Join

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph Graph GraphMinor GraphMinor.GM09 GraphMinor.GM16 GraphMinor.Surface

/-- The cut rim follows the exterior nest and precedes the prescribed
number of interior guard rings. -/
def receiverCutRing (rings guards : ℕ) : Fin (rings + 1 + guards + 1) :=
  ⟨rings + 1, by omega⟩

/-- Registration of the surviving planted labels in the selected drawing. -/
structure ReceiverRegisteredCore {U V : Type} (Q : SimpleGraph U) (D : SurfaceGraphDrawing SphereSpace Q)
    {K : Graph V (Sym2 V)} (Γ : GraphDrawing K SphereSpace) (B : Set SphereSpace) where
  label : U ↪ V
  strict : ∀ u, D.vertexPoint u ∈ interior B → label u ∈ K.vertexSet
  point : ∀ u (hu : label u ∈ K.vertexSet), (Γ.iso.vertexEquiv ⟨label u, hu⟩).val = D.vertexPoint u
  edge : ∀ ⦃u v⦄ (e : Q.Adj u v), closure (D.edge ⟨s(u, v), e⟩).val ⊆ B →
    ∃ h : K.IsLink s(label u, label v) (label u) (label v),
      closure (Γ.iso.edgeEquiv ⟨s(label u, label v), h.edge_mem⟩).val = closure (D.edge ⟨s(u, v), e⟩).val

/-- A surviving core walk contained in the selected disc carries its
original labels and its full drawing into the actual cut collar. -/
theorem ReceiverRegisteredCore.walk_on_host {U V : Type} {Q : SimpleGraph U}
    {G : SimpleGraph V} {D : SurfaceGraphDrawing SphereSpace Q}
    {K : Graph V (Sym2 V)} {Γ : GraphDrawing K SphereSpace} {B : Set SphereSpace}
    (core : ReceiverRegisteredCore Q D Γ B) (host : K ≤ Graph.ofSimpleGraph G)
    (f : Q →g G) (label : ∀ v, f v = core.label v)
    {a b : U} (P : Q.Walk a b) (stay : D.walkTrace P ⊆ interior B) :
    receiverLabelSubgraph (P.map f).toSubgraph ≤ K ∧
      graphDrawingSubgraphU Γ (receiverLabelSubgraph (P.map f).toSubgraph) = D.walkTrace P := by
  classical
  let L := receiverLabelSubgraph (P.map f).toSubgraph
  have hV : L.vertexSet = core.label '' walkVertices P := by
    change (P.map f).toSubgraph.verts = _
    rw [Walk.toSubgraph_map, Subgraph.map_verts, Walk.verts_toSubgraph]
    exact congrArg (fun h : U → V => h '' walkVertices P) (funext label)
  have hE : L.edgeSet = Sym2.map core.label '' {e | e ∈ P.edges} := by
    rw [receiverLabelSubgraph_edgeSet]
    ext e
    rw [Walk.mem_edges_toSubgraph, Walk.edges_map]
    rw [show Sym2.map f = Sym2.map core.label from congrArg Sym2.map (funext label)]
    exact List.mem_map
  have edges (u v : U) (h : s(u, v) ∈ P.edges) :
      ∃ e : K.IsLink s(core.label u, core.label v) (core.label u) (core.label v),
        closure (Γ.iso.edgeEquiv ⟨s(core.label u, core.label v), e.edge_mem⟩).val =
          closure (D.edge ⟨s(u, v), P.edges_subset_edgeSet h⟩).val := by
    have e := Q.mem_edgeSet.1 (P.edges_subset_edgeSet h)
    exact core.edge e ((D.edge_subset_walkTrace P e h).trans (stay.trans interior_subset))
  have below : L ≤ K := by
    apply (Compatible.of_le_le (receiverLabelSubgraph_le (P.map f).toSubgraph) host).le_iff.2
    constructor
    · rintro v hv
      obtain ⟨u, hu, rfl⟩ := hV ▸ hv
      exact core.strict u (stay (D.vertex_mem_walkTrace P hu))
    · rintro e he
      obtain ⟨e', he', rfl⟩ := hE ▸ he
      induction e' using Sym2.inductionOn with
      | _ u v =>
        rw [Sym2.map_mk]
        exact (edges u v he').choose.edge_mem
  have pointV (u : U) (hu : u ∈ P.support) :
      graphDrawingVertexSet Γ (core.label u) = {D.vertexPoint u} := by
    have hv : core.label u ∈ K.vertexSet := core.strict u (stay (D.vertex_mem_walkTrace P hu))
    rw [graphDrawingVertexSet_eq_singleton Γ hv, core.point u hv]
  have pointE (e : Sym2 U) (he : e ∈ P.edges) :
      closure (graphDrawingEdgeSet Γ (Sym2.map core.label e)) = closure (D.edgePoint e) := by
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨link, loc⟩ := edges u v he
      rw [Sym2.map_mk, graphDrawingEdgeSet_eq Γ link.edge_mem, loc,
        SurfaceGraphDrawing.edgePoint, dite_eq_left (P.edges_subset_edgeSet he)]
  refine ⟨below, ?_⟩
  ext z
  change z ∈ graphDrawingSubgraphU Γ L ↔ z ∈ (GM11.walkDrawing D.drawing (D.walk P)).U
  rw [GM11.mem_walkDrawing_U, D.walk_support, D.walk_edges]
  simp only [graphDrawingSubgraphU, mem_union, mem_iUnion]
  constructor
  · rintro (⟨v, hv, hz⟩ | ⟨e, he, hz⟩)
    · obtain ⟨u, hu, rfl⟩ := hV ▸ hv
      exact Or.inl (List.mem_map.2 ⟨u, hu, (mem_singleton_iff.1 (pointV u hu ▸ hz)).symm⟩)
    · obtain ⟨t, ht, rfl⟩ := hE ▸ he
      exact Or.inr ⟨D.edgePoint t, List.mem_map.2 ⟨t, ht, rfl⟩, pointE t ht ▸ hz⟩
  · rintro (hv | ⟨e, he, hz⟩)
    · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hv
      exact Or.inl ⟨core.label u, hV.symm ▸ mem_image_of_mem _ hu, (pointV u hu).symm ▸ mem_singleton _⟩
    · obtain ⟨t, ht, rfl⟩ := List.mem_map.1 he
      exact Or.inr ⟨Sym2.map core.label t, hE.symm ▸ mem_image_of_mem _ ht, (pointE t ht).symm ▸ hz⟩

/-- Select a clean receiver copy and construct its exact nested exterior.
The protected row lies inside the innermost guard and supplies a lower
bound on the number of strict interior host vertices. -/
theorem SphericalCut.select_protected_receiver_cut
    {n a₁ u₁ b₁ h b w r g : ℕ} {H : SimpleGraph (Fin n)} {T : HostTangle H} {A₀ : Set (Fin n)}
    (cut : SphericalCut T A₀ a₁ u₁ b₁ h) (C : TrackedClearing cut.coreDrawing.drawing cut.designated b)
    (a : Fin n) (ha : a ∈ cut.major)
    (cleared : ∀ c ∈ cut.major, c ≠ a → cut.apexNeighbours C.drawing c = ∅)
    (hole : Fin (b + 1) → WallRectangle w)
    (working : Fin (b + 1) → Fin (r + 1 + g + 1) → WallRectangle w)
    (low : Fin w) (htop : ∀ c, (hole c).top = low)
    (contains : ∀ c i, (working c i).contains (hole c))
    (space : ∀ c i, low.val + 1 < (working c i).top.val)
    (nest : ∀ c ⦃i j⦄, i < j → (working c i).contains (working c j))
    (columns : ∀ ⦃c d⦄, c < d → ∀ i j, (working c i).right + 1 < (working d j).left)
    [LinearOrder ↥(receiverMultiOutside hole)]
    (S : TemplateSubdivision (receiverMultiShell hole) (cut.coreDrawing.restrictGraph C.drawing))
    {p : ℕ} (hp : 0 < p) (start : Fin (b + 1) → ℕ)
    (startIn : ∀ c, (working c (Fin.last (r + 1 + g))).left + 1 < start c)
    (endIn : ∀ c, start c + p - 1 < (working c (Fin.last (r + 1 + g))).right) :
    let V := ↥({a}ᶜ : Set (Fin n))
    let G := delete H {a}
    let D := cut.coreDrawing.restrictDrawing C.subdrawing
    ∃ (c : Fin (b + 1)) (A : ∀ i, RetainedWallEnclosure (working c i) low S D)
      (K : Graph V (Sym2 V)) (E : Society V (Sym2 V)) (Γ : GraphDrawing K SphereSpace)
      (ν : V → SphereSpace) (φ : Circle ≃ₜ discBd (interior (A (receiverCutRing r g)).disc)ᶜ),
      let B := (A (receiverCutRing r g)).disc
      let O := (interior B)ᶜ
      (∀ ⦃i j⦄, i < j → (A j).disc ⊆ interior (A i).disc) ∧
      (∀ f ∈ C.designated, Disjoint (A 0).disc f) ∧
      K ≤ Graph.ofSimpleGraph G ∧ E.G ≤ Graph.ofSimpleGraph G ∧
      K.vertexSet ∩ E.G.vertexSet = E.Ω.bar ∧ K.vertexSet ∪ E.G.vertexSet = univ ∧
      K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph G).edgeSet ∧ Disjoint K.edgeSet E.G.edgeSet ∧
      IsClosedDisc O ∧ Γ.drawing.U ⊆ B ∧ B ∩ O ⊆ discBd O ∧
      (∀ v : K.vertexSet, (Γ.iso.vertexEquiv v).val = ν v.val) ∧
      AgreesWithOArcHomeo ν E.Ω (discBd O) φ ∧ IsNestedSociety E r ∧
      p ≤ (K.vertexSet \ E.G.vertexSet).ncard ∧
      (∀ i, receiverCutRing r g ≤ i →
        ∃ R, IsGraphCircuit K R ∧ frontier (A i).disc = graphDrawingSubgraphU Γ R) ∧
      (∃ P : Set K.vertexSet, p ≤ P.ncard ∧ (K.toSimpleGraph.induce P).Connected ∧
        ∀ v ∈ P, v.val ∉ E.G.vertexSet ∧
          (Γ.iso.vertexEquiv v).val ∈ interior (A (Fin.last (r + 1 + g))).disc) ∧
      (∃ (x y : cut.coreDrawing.SurvivingVertices C.drawing)
        (path : (cut.coreDrawing.restrictGraph C.drawing).Walk x y),
        path.IsPath ∧ p ≤ (walkVertices path).ncard ∧
        D.walkTrace path ⊆ interior (A (Fin.last (r + 1 + g))).disc) ∧
      ∃ core : ReceiverRegisteredCore (cut.coreDrawing.restrictGraph C.drawing) D Γ B,
        ∀ v, (core.label v).val = v.val.val := by
  classical
  intro V G D
  obtain ⟨c, A, nested, clean⟩ := receiver_many_clean_working_discs hole working low htop contains space
    nest columns S D C.designated C.designated_faces (by simpa using C.bound)
  let inner := receiverCutRing r g
  let guard := Fin.last (r + 1 + g)
  let mid (i : Fin r) : Fin (r + 1 + g + 1) := ⟨i.val + 1, by have := i.isLt; omega⟩
  have firstMid (i : Fin r) : (0 : Fin (r + 1 + g + 1)) < mid i := by
    change 0 < i.val + 1
    omega
  have midLast (i : Fin r) : mid i < inner := by
    change i.val + 1 < r + 1
    exact Nat.succ_lt_succ i.isLt
  have middle (i j : Fin r) (hij : i < j) : mid i < mid j := Nat.succ_lt_succ hij
  have hA : (A inner).disc ⊆ interior (A 0).disc := nested (by change 0 < r + 1; omega)
  have guardInside : interior (A guard).disc ⊆ interior (A inner).disc := by
    have le : inner ≤ guard := by change r + 1 ≤ r + 1 + g; omega
    rcases le.lt_or_eq with lt | eq
    · exact interior_subset.trans (nested lt)
    · rw [eq]
  have upper : {v : WallVertex w | low ≤ v.2} ⊆ receiverMultiOutside hole := by
    intro v hv d hd
    exact hd.2.2.2.not_ge ((htop d).symm ▸ hv)
  have exit : ((A 0).disc)ᶜ.Nonempty := by
    let row : Fin w := ⟨(working c 0).top.val + 1, (working c 0).above⟩
    have lowRow : low ≤ row := by
      have := space c 0
      change low.val ≤ (working c 0).top.val + 1
      omega
    let v : ↥(receiverMultiOutside hole) := ⟨(0, row), upper lowRow⟩
    let W : (receiverMultiShell hole).Walk v v := .nil
    have past : walkVertices W ⊆ {u | (working c 0).top < u.val.2} := by
      intro u hu
      have eq : u = v := List.mem_singleton.1 hu
      subst u
      exact Nat.lt_succ_self _
    refine ⟨D.vertexPoint (S.vertex v), fun hz => ?_⟩
    exact disjoint_left.1 (A 0).apart hz
      ((A 0).above W past (S.drawnWalk_mem_of_mem_support D W W.start_mem_support))
  let incl : cut.coreDrawing.restrictGraph C.drawing →g cut.coreGraph := ⟨Subtype.val, fun e => e.1⟩
  have inj : Function.Injective incl := Subtype.val_injective
  have positions (x : cut.coreDrawing.SurvivingVertices C.drawing) :
      cut.coreDrawing.vertexPoint (incl x) = D.vertexPoint x := rfl
  have edges (x y : cut.coreDrawing.SurvivingVertices C.drawing)
      (e : (cut.coreDrawing.restrictGraph C.drawing).Adj x y) :
      (cut.coreDrawing.edge ⟨s(incl x, incl y), incl.map_adj e⟩).val = (D.edge ⟨s(x, y), e⟩).val := rfl
  let ring (i : Fin (r + 1 + g + 1)) := (S.liftWalk (A i).circuit).map incl
  have ringCycle (i : Fin (r + 1 + g + 1)) := (S.liftWalk_isCycle (A i).isCycle).map inj
  have drawnRing (i : Fin (r + 1 + g + 1)) : frontier (A i).disc = cut.coreDrawing.walkTrace (ring i) :=
    (A i).frontier_eq.trans (congrArg Drawing.U
      (D.walkDrawing_map_eq cut.coreDrawing incl positions edges (S.liftWalk (A i).circuit))).symm
  obtain ⟨K, E, Γ, ν, φ, f, hK, hE, meetV, allV, allE, edgeApart, outerDisc,
      drawn, meet, pos, order, nesting, fVal, strict, fPos, strictIncidence, inRings, exactEdge⟩ :=
    cut.receiver_nested_exterior_after_clearing C a ha cleared (A inner).isClosedDisc (A 0).isClosedDisc
      exit clean hA (ring inner) (ring 0) (ringCycle inner) (ringCycle 0)
      (drawnRing inner) (drawnRing 0) (fun i => (A (mid i)).disc)
      (fun i => incl (S.vertex (A (mid i)).anchor)) (fun i => ring (mid i)) (fun i => ringCycle (mid i))
      (fun i => (A (mid i)).isClosedDisc) (fun i => drawnRing (mid i))
      (fun i => ⟨nested (midLast i), nested (firstMid i)⟩) (fun i j hij => nested (middle i j hij))
  obtain ⟨u, v, path, simple, size, stay⟩ := (A guard).lift_protected_row upper hp (startIn c) (endIn c)
    low le_rfl (Nat.lt_of_succ_lt (space c guard))
  have enough := size.trans (ncard_le_ncard_of_injOn (f ∘ incl)
    (fun x hx => strict (incl x) ((positions x).symm ▸ guardInside (stay (D.vertex_mem_walkTrace path hx))))
    (f.injective.comp inj).injOn)
  refine ⟨c, A, K, E, Γ, ν, φ, nested, clean, hK, hE, meetV, allV, allE, edgeApart, outerDisc,
    drawn, meet, pos, order, nesting, enough, ?_, ?_, ⟨u, v, path, simple, size, stay⟩, ?_⟩
  · intro i hi
    have trace : cut.coreDrawing.walkTrace (ring i) ⊆ (A inner).disc := by
      rw [← drawnRing i]
      refine (A i).isClosedDisc.isClosed.frontier_subset.trans ?_
      rcases hi.lt_or_eq with hj | rfl
      · exact (nested hj).trans interior_subset
      · exact Subset.rfl
    obtain ⟨R, hR, traceEq, _⟩ := inRings (ring i) (ringCycle i) trace
    exact ⟨R, hR, (drawnRing i).trans traceEq.symm⟩
  · let Y := walkVertices path
    have within (z : Y) : cut.coreDrawing.vertexPoint (incl z.val) ∈ interior (A guard).disc :=
      (positions z.val).symm ▸ stay (D.vertex_mem_walkTrace path z.2)
    have hStrict (z : Y) : f (incl z.val) ∈ K.vertexSet \ E.G.vertexSet :=
      strict _ (guardInside (within z))
    let emb : Y ↪ K.vertexSet := ⟨fun z => ⟨f (incl z.val), (hStrict z).1⟩,
      fun _ _ eq => Subtype.ext (inj (f.injective (congrArg Subtype.val eq)))⟩
    let P := range emb
    let into : ((cut.coreDrawing.restrictGraph C.drawing).induce Y) →g K.toSimpleGraph.induce P :=
      ⟨fun z => ⟨emb z, mem_range_self z⟩, fun {z z'} e => by
        have adj : H.Adj (emb z).val.val (emb z').val.val := by
          change H.Adj (f (incl z.val)).val (f (incl z'.val)).val
          rw [fVal, fVal]
          have edge : (cut.coreDrawing.restrictGraph C.drawing).Adj z.val z'.val := e
          exact cut.core_literal edge.1
        have link : (Graph.ofSimpleGraph G).IsLink s((emb z).val, (emb z').val) (emb z).val (emb z').val :=
          ⟨rfl, G.mem_edgeSet.2 adj⟩
        have edge := strictIncidence (hStrict z) link
        exact ⟨fun he => adj.ne (congrArg (fun p : K.vertexSet => p.val.val) he), _, edge⟩⟩
    have conn : (K.toSimpleGraph.induce P).Connected :=
      path.connected_induce_support.map into (by
        rintro ⟨_, z, rfl⟩
        exact ⟨z, rfl⟩)
    have hSize : p ≤ P.ncard := by
      change p ≤ (range emb).ncard
      rw [← image_univ, ncard_image_of_injective _ emb.injective, ncard_univ, Nat.card_coe_set_eq]
      exact size
    refine ⟨P, hSize, conn, ?_⟩
    rintro _ ⟨z, rfl⟩
    exact ⟨(hStrict z).2, (fPos _ (hStrict z).1).symm ▸ within z⟩

  · let core : ReceiverRegisteredCore (cut.coreDrawing.restrictGraph C.drawing) D Γ (A inner).disc :=
      { label := ⟨f ∘ incl, f.injective.comp inj⟩
        strict := fun u hu => (strict (incl u) ((positions u).symm ▸ hu)).1
        point := fun u hu => (fPos (incl u) hu).trans (positions u)
        edge := by
          intro u v e insideEdge
          change ∃ h : K.IsLink s(f (incl u), f (incl v)) (f (incl u)) (f (incl v)),
            closure (Γ.iso.edgeEquiv ⟨s(f (incl u), f (incl v)), h.edge_mem⟩).val =
              closure (D.edge ⟨s(u, v), e⟩).val
          obtain ⟨h, loc⟩ := exactEdge (incl.map_adj e) (by rwa [edges u v e])
          exact ⟨h, loc.trans (congrArg closure (edges u v e))⟩ }
    exact ⟨core, fun v => fVal (incl v)⟩

/-- In a selected protected receiver, the two rural outcomes are settled
in the original host. In the obstruction outcome the retained collar
owns no edge of the truncated society. -/
theorem receiver_reduce_selected_cut {D : ArrangementProjection} (ext : HighTangleExternalInputs D)
    (r : ℕ) (depth : 25 ≤ r) :
    ∃ k : ℕ, 1 ≤ k ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}, IsSevenConnected G →
      ∀ a : V, let X := ↥({a}ᶜ : Set V)
      let H := delete G {a}
      ∀ {K : Graph X (Sym2 X)} (E : Society X (Sym2 X)) (Γ : GraphDrawing K SphereSpace),
        K ≤ Graph.ofSimpleGraph H → E.G ≤ Graph.ofSimpleGraph H →
        K.vertexSet ∪ E.G.vertexSet = univ →
        K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph H).edgeSet →
        Disjoint K.edgeSet E.G.edgeSet → K.vertexSet ∩ E.G.vertexSet = E.Ω.bar →
        ∀ {A O : Set SphereSpace}, IsClosedDisc O → Γ.drawing.U ⊆ A → A ∩ O ⊆ discBd O →
        ∀ {ν : X → SphereSpace} {φ : Circle ≃ₜ discBd O},
          (∀ v : K.vertexSet, (Γ.iso.vertexEquiv v).val = ν v.val) →
          AgreesWithOArcHomeo ν E.Ω (discBd O) φ →
          ∀ p : ℕ, 3 ≤ p → (6 * k) ^ 2 + 6 * (6 * k) + 12 < 12 * p →
          p ≤ (K.vertexSet \ E.G.vertexSet).ncard → IsNestedSociety E (2 * r + 1) →
          IsTwoApex G ∨ ∃ U N, IsPlanarTruncation E U N ∧
            Disjoint N.G.edgeSet U.G.edgeSet ∧ U.Ω.bar.Nonempty ∧
            IsNestedSociety U r ∧ HasSocietyObstruction U := by
  obtain ⟨k, hk, reduce⟩ := receiver_reduce_protected_nested_society ext r depth
  refine ⟨k, hk, ?_⟩
  intro V fv G connected a X H K E Γ hK hE allV allE apart rim A O disc inside meet ν φ
    register order p hp margin size nested
  have conn : IsKConnected 6 H := by
    simpa only [ncard_singleton] using IsKConnected.delete connected (S := {a}) (by rw [ncard_singleton]; decide)
  have strict : (K.vertexSet \ E.G.vertexSet).Nonempty :=
    (ncard_pos (Set.toFinite _)).1 ((show 0 < p by omega).trans_le size)
  let : Nonempty SphereSpace := ⟨(disc.isOArc_discBd.some (1 : Circle)).val⟩
  rcases reduce conn sphereSpace_isClosedSurface sphereSpace_isSphere E Γ hK hE allV allE apart rim
    strict A disc inside meet register order p (size.trans (ncard_le_ncard sdiff_subset)) hp margin nested with
    apex | ⟨U, N, truncate, nonempty, hU, obstruction⟩
  · exact Or.inl (receiver_two_apex_of_apex_deletion a apex)
  · obtain ⟨M, truncation, _, _, _, _, edgeApart⟩ := truncate.edge_disjointify
    exact Or.inr ⟨U, M, truncation, edgeApart, nonempty, hU, obstruction⟩

end Paper2.HighTangle
