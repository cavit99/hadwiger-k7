module

public import Paper2.HighTangle.CleanDiscWallSystem
public import Paper2.HighTangle.SubdivisionMinor
public import GraphMinor.GM16.Section4WallContraction
public import Paper2.HandoffLifting

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 Surface Set SimpleGraph

private def TemplateSubdivision.restrictAlongEmbedding {U W V : Type} [LinearOrder U] [LinearOrder W]
    {H : SimpleGraph U} {K : SimpleGraph W} {G : SimpleGraph V} (S : TemplateSubdivision H G)
    (f : K ↪g H) (Y : Set V) (hv : ∀ u, S.vertex (f u) ∈ Y)
    (hp : ∀ (e : TemplateEdge K), walkVertices (S.replacement (f.toHom.map_adj e.property.2)) ⊆ Y) :
    TemplateSubdivision K (G.induce Y) := by
  let vertex : W ↪ Y := ⟨fun u => ⟨S.vertex (f u), hv u⟩,
    fun _ _ h => f.injective (S.vertex.injective (congrArg Subtype.val h))⟩
  let P (e : TemplateEdge K) := S.replacement (f.toHom.map_adj e.property.2)
  let P' (e : TemplateEdge K) : (G.induce Y).Walk (vertex e.val.1) (vertex e.val.2) :=
    (P e).induce Y fun _ h => hp e h
  have hP (e : TemplateEdge K) : (P' e).support.map Subtype.val = (P e).support := by
    change (P' e).support.map (SimpleGraph.Embedding.induce (G := G) Y).toHom = _
    rw [← Walk.support_map]
    rw [show (P' e).map (SimpleGraph.Embedding.induce (G := G) Y).toHom = P e from Walk.map_induce ..]
    rfl
  have hmem (e : TemplateEdge K) {z : Y} (hz : z ∈ (P' e).support) : z.val ∈ (P e).support := by
    rw [← hP e]
    exact List.mem_map.2 ⟨z, hz, rfl⟩
  refine ⟨vertex, P', fun e => ?_, fun e z hz hbranch => ?_, fun e g heg z he hg => ?_⟩
  · rw [Walk.isPath_def]
    apply List.Nodup.of_map Subtype.val
    rw [hP e]
    exact (S.replacement_isPath _).support_nodup
  · obtain ⟨u, rfl⟩ := hbranch
    rcases (S.branch_mem_replacement _).1 (hmem e hz) with he | he
    · exact Or.inl (congrArg vertex (f.injective he))
    · exact Or.inr (congrArg vertex (f.injective he))
  · let ae := f.toHom.map_adj e.property.2
    let ag := f.toHom.map_adj g.property.2
    have hne : templateEdgeIndex ae ≠ templateEdgeIndex ag := by
      intro h
      have hPair := congrArg (fun i : TemplateEdge H => s(i.val.1, i.val.2)) h
      rw [templateEdgeIndex_pair, templateEdgeIndex_pair] at hPair
      have hEq : s(e.val.1, e.val.2) = s(g.val.1, g.val.2) := Sym2.map.injective f.injective hPair
      rcases Sym2.mk_eq_mk_iff.1 hEq with h | h
      · exact heg (Subtype.ext h)
      · have h₁ := congrArg Prod.fst h
        have h₂ := congrArg Prod.snd h
        apply e.property.1.not_ge
        rw [h₂, h₁]
        exact g.property.1.le
    obtain ⟨u, hu⟩ := S.disjoint _ _ hne z.val
      ((S.mem_replacement ae).1 (hmem e he)) ((S.mem_replacement ag).1 (hmem g hg))
    have hz : S.vertex u ∈ (P e).support := hu.symm ▸ hmem e he
    rcases (S.branch_mem_replacement ae).1 hz with h | h
    · exact ⟨e.val.1, Subtype.ext ((congrArg S.vertex h.symm).trans hu)⟩
    · exact ⟨e.val.2, Subtype.ext ((congrArg S.vertex h.symm).trans hu)⟩

/-- The square grid is a minor of the wall by contracting its designated
horizontal pairs. The chosen contacts are the parity-dependent grid edges. -/
def squareGridWallModel (n : ℕ) :
    MinorModel (pathGraph n □ pathGraph n) (sphereWallSimpleGraph n) where
  bag := sphereWallPair n
  connected v := by
    let x : sphereWallPair n v := ⟨sphereWallPairVertex n v 0, mem_insert _ _⟩
    let y : sphereWallPair n v := ⟨sphereWallPairVertex n v 1, mem_insert_of_mem _ rfl⟩
    have hxy : ((sphereWallSimpleGraph n).induce (sphereWallPair n v)).Adj x y :=
      sphereWallPairVertex_adj n v
    refine (connected_iff_exists_forall_reachable _).2 ⟨x, ?_⟩
    rintro ⟨z, hz⟩
    rcases hz with rfl | rfl
    · exact Reachable.rfl
    · exact hxy.reachable
  disjoint := fun _ _ h => sphereWallPair_disjoint h
  contact := by
    intro u v huv
    have hm := sphereWallGridEdge_mem (show s(u, v) ∈ (GM01.gridGraph n).edgeSet from huv)
    rw [sphereWallGridEdge_mk, sphereWallEdgePair] at hm
    split_ifs at hm with hRow hCol
    · exact ⟨_, mem_insert_of_mem _ rfl, _, mem_insert _ _, hm⟩
    · exact ⟨_, mem_insert _ _, _, mem_insert_of_mem _ rfl, hm⟩
    · let b : Fin 2 := ⟨min u.2.val v.2.val % 2, Nat.mod_lt _ (by decide)⟩
      have hb (v : Fin n × Fin n) : sphereWallPairVertex n v b ∈ sphereWallPair n v := by
        have hbLt := b.isLt
        by_cases hb : b.val = 0
        · have he : b = 0 := Fin.ext hb
          exact Or.inl (congrArg (sphereWallPairVertex n v) he)
        · have he : b = 1 := Fin.ext (by change b.val = 1; omega)
          exact Or.inr (congrArg (sphereWallPairVertex n v) he)
      exact ⟨_, hb u, _, hb v, hm⟩

attribute [local instance] wallVertexOrder

variable {n a₁ u₁ b₁ h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}

/-- Each guard contains a square grid minor entirely on the surviving
strict interior core vertices. -/
theorem SphericalCut.CleanWallSystem.guard_grid_minor {cut : SphericalCut T A₀ a₁ u₁ b₁ h}
    {b rings guards width : ℕ} {C : TrackedClearing cut.coreDrawing.drawing cut.designated b}
    (W : cut.CleanWallSystem C rings guards width) (j : Fin guards) :
    IsMinor (pathGraph width □ pathGraph width) ((cut.coreDrawing.restrictGraph C.drawing).induce
      {v | (cut.coreDrawing.restrictDrawing C.subdrawing).vertexPoint v ∈ interior (W.guardDisc j).disc}) := by
  let D := cut.coreDrawing.restrictDrawing C.subdrawing
  let S := W.subdivision
  let Y := {v | D.vertexPoint v ∈ interior (W.guardDisc j).disc}
  obtain ⟨f, hf⟩ := W.subwall_inside j
  have hv (x : WallVertex width) : S.vertex (f x) ∈ Y := by
    let P : (sphereWallSimpleGraph width).Walk x x := .nil
    exact hf P (S.drawnWalk_mem_of_mem_support D _ (P.map f.toHom).start_mem_support)
  have hp (e : TemplateEdge (sphereWallSimpleGraph width)) :
      walkVertices (S.replacement (f.toHom.map_adj e.property.2)) ⊆ Y := by
    intro z hz
    let P := e.property.2.toWalk
    have he : S.liftWalk (P.map f.toHom) = S.replacement (f.toHom.map_adj e.property.2) := by
      change (S.replacement _).append .nil = _
      exact Walk.append_nil _
    apply hf P
    apply (GM11.mem_walkDrawing_U D.drawing (D.walk (S.liftWalk (P.map f.toHom)))).2
    left
    rw [D.walk_support, he]
    exact List.mem_map.2 ⟨z, hz, rfl⟩
  let S' := S.restrictAlongEmbedding f Y hv hp
  exact ⟨(squareGridWallModel width).comp S'.toRoutedModel.toMinorModel⟩

end Paper2.HighTangle
