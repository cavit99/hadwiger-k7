module

public import Paper2.HighTangle.CleanDiscWallSides

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 Surface Set SimpleGraph

variable {U V X : Type} [LinearOrder U] [TopologicalSpace X] [T2Space X]
  {H : SimpleGraph U} {G : SimpleGraph V}

/-- The actual drawing of a walk in a planted template. -/
noncomputable abbrev TemplateSubdivision.drawnWalk (S : TemplateSubdivision H G)
    (D : SurfaceGraphDrawing X G) {a b : U} (W : H.Walk a b) : Drawing X :=
  GM11.walkDrawing D.drawing (D.walk (S.liftWalk W))

theorem TemplateSubdivision.drawnWalk_mem_of_mem_support (S : TemplateSubdivision H G)
    (D : SurfaceGraphDrawing X G) {a b u : U} (W : H.Walk a b) (hu : u ∈ W.support) :
    D.vertexPoint (S.vertex u) ∈ (S.drawnWalk D W).U := by
  apply (GM11.mem_walkDrawing_U _ _).2
  left
  rw [D.walk_support]
  exact List.mem_map.2 ⟨_, (S.branch_mem_liftWalk W).2 hu, rfl⟩

private theorem drawn_append_U (S : TemplateSubdivision H G) (D : SurfaceGraphDrawing X G)
    {a b c : U} (P : H.Walk a b) (Q : H.Walk b c) :
    (S.drawnWalk D (P.append Q)).U = (S.drawnWalk D P).U ∪ (S.drawnWalk D Q).U := by
  change (GM11.walkDrawing D.drawing (D.walk (S.liftWalk (P.append Q)))).U = _
  rw [S.liftWalk_append, D.walk_append]
  ext x
  simp only [GM11.mem_walkDrawing_U, mem_union, GraphWalk.mem_support_append,
    GraphWalk.edges_append, List.mem_append]
  constructor
  · rintro ((hp | hq) | ⟨e, hp | hq, hxe⟩)
    · exact Or.inl (Or.inl hp)
    · exact Or.inr (Or.inl hq)
    · exact Or.inl (Or.inr ⟨e, hp, hxe⟩)
    · exact Or.inr (Or.inr ⟨e, hq, hxe⟩)
  · rintro ((hp | ⟨e, hp, hxe⟩) | (hq | ⟨e, hq, hxe⟩))
    · exact Or.inl (Or.inl hp)
    · exact Or.inr ⟨e, Or.inl hp, hxe⟩
    · exact Or.inl (Or.inr hq)
    · exact Or.inr ⟨e, Or.inr hq, hxe⟩

/-- The cyclic order of four vertices is preserved in an arbitrary
embedding of a subdivision. -/
theorem TemplateSubdivision.drawn_cycle_alternates (S : TemplateSubdivision H G)
    (D : SurfaceGraphDrawing X G) {a : U} (C : H.Walk a a) (hC : C.IsCycle)
    {i j k : ℕ} (hi : 0 < i) (hij : i < j) (hjk : j < k) (hk : k < C.length) :
    PairsCrossOn (S.drawnWalk D C).U (D.vertexPoint (S.vertex a))
      (D.vertexPoint (S.vertex (C.getVert j))) (D.vertexPoint (S.vertex (C.getVert i)))
      (D.vertexPoint (S.vertex (C.getVert k))) := by
  let A := C.take j
  let B := C.drop j
  let f := D.vertexPoint ∘ S.vertex
  have hab : A.append B = C := C.append_take_drop_eq j
  have hlenA : A.length = j := by simp [A, min_eq_left (hjk.trans hk).le]
  have hlenB : B.length = C.length - j := C.drop_length j
  have hE : Disjoint {e | e ∈ A.edges} {e | e ∈ B.edges} := by
    have hn := hC.isTrail.edges_nodup
    rw [← hab, Walk.edges_append] at hn
    exact Set.disjoint_left.2 (List.disjoint_of_nodup_append hn)
  have hV : walkVertices A ∩ walkVertices B = {a, C.getVert j} := by
    ext z
    constructor
    · rintro ⟨hzA, hzB⟩
      obtain ⟨u, hu, huL⟩ := Walk.mem_support_iff_exists_getVert.1 hzA
      obtain ⟨v, hv, hvL⟩ := Walk.mem_support_iff_exists_getVert.1 hzB
      rw [hlenA] at huL
      rw [hlenB] at hvL
      change (C.take j).getVert u = z at hu
      change (C.drop j).getVert v = z at hv
      rw [Walk.take_getVert, inf_eq_right.mpr huL] at hu
      rw [Walk.drop_getVert] at hv
      by_cases hlast : j + v = C.length
      · exact Or.inl (hv.symm.trans (by rw [hlast, Walk.getVert_length]))
      · have heq := cycle_vertex_inj hC (by omega : u < C.length) (by omega : j + v < C.length)
          (hu.trans hv.symm)
        exact Or.inr (hu.symm.trans (congrArg C.getVert (show u = j by omega)))
    · rintro (rfl | rfl)
      · exact ⟨A.start_mem_support, B.end_mem_support⟩
      · exact ⟨A.end_mem_support, B.start_mem_support⟩
  have hU : (S.drawnWalk D C).U = (S.drawnWalk D A).U ∪ (S.drawnWalk D B).U :=
    (congrArg (fun W : H.Walk a a => (S.drawnWalk D W).U) hab.symm).trans (drawn_append_U S D A B)
  have hmeet : (S.drawnWalk D A).U ∩ (S.drawnWalk D B).U = {f a, f (C.getVert j)} := by
    exact (S.drawn_liftWalks_inter D A B hE).trans (by rw [hV, image_pair])
  have ha : C.getVert i ∈ A.support := by
    have he : A.getVert i = C.getVert i := by
      change (C.take j).getVert i = _
      rw [Walk.take_getVert, inf_eq_right.mpr hij.le]
    rw [← he]
    exact A.getVert_mem_support i
  have hb : C.getVert k ∈ B.support := by
    have he : B.getVert (k - j) = C.getVert k := by
      change (C.drop j).getVert (k - j) = _
      rw [Walk.drop_getVert, Nat.add_sub_of_le hjk.le]
    rw [← he]
    exact B.getVert_mem_support _
  have hne (u v : ℕ) (hu : u < C.length) (hv : v < C.length) (huv : u ≠ v) :
      f (C.getVert u) ≠ f (C.getVert v) :=
    fun he => huv (cycle_vertex_inj hC hu hv (S.vertex.injective (D.vertexPoint_injective he)))
  have hzero : ∀ {m}, 0 < m → m < C.length → f a ≠ f (C.getVert m) := by
    intro m hm hml
    simpa only [Walk.getVert_zero] using hne 0 m (by omega) hml hm.ne
  exact pairs_cross_on_arc_union hU (S.drawnWalk D A).isClosed_U (S.drawnWalk D B).isClosed_U
    hmeet (S.drawnWalk_mem_of_mem_support D A ha) (S.drawnWalk_mem_of_mem_support D B hb)
    (hzero (by omega) (by omega)) (hzero hi (by omega)) (hzero (by omega) hk)
    (hne j i (by omega) (by omega) hij.ne') (hne j k (by omega) hk hjk.ne)

end Paper2.HighTangle
