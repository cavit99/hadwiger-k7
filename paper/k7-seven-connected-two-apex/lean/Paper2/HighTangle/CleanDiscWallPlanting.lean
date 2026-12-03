module

public import Paper2.HighTangle.CleanDiscWallAlternation
public import Paper2.HighTangle.CleanDiscWallDrawing
import GraphMinor.GM11.NiceStatements
import GraphMinor.GM11.Section6
import GraphMinor.Surface.ChartCells

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor GM16 Surface Set SimpleGraph

variable {U V X : Type} [LinearOrder U] [TopologicalSpace X] [T2Space X] [ConnectedSpace X]
  {H : SimpleGraph U} {G : SimpleGraph V}

theorem TemplateSubdivision.drawnWalk_connected (S : TemplateSubdivision H G)
    (D : SurfaceGraphDrawing X G) {a b : U} (P : H.Walk a b) : IsConnected (S.drawnWalk D P).U := by
  have he : (S.drawnWalk D P).U = {x | x ∈ (D.walk (S.liftWalk P)).support ∨
      ∃ e ∈ (D.walk (S.liftWalk P)).edges, x ∈ closure e} :=
    Set.ext fun _ => GM11.mem_walkDrawing_U _ _
  rw [he]
  exact (GM11.isPathConnected_walk_U _).isConnected

omit [LinearOrder U] in
private theorem edgeDisjoint_of_support_inter {a b c d : U} (P : H.Walk a b) (Q : H.Walk c d)
    (h : walkVertices P ∩ walkVertices Q ⊆ {a, b}) (hn : ¬ H.Adj a b) :
    Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges} := by
  refine Set.disjoint_left.2 ?_
  intro e heP heQ
  induction e using Sym2.inductionOn with
  | _ x y =>
    have he := H.mem_edgeSet.1 (P.edges_subset_edgeSet heP)
    have hx := h ⟨Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, heP, Sym2.mem_mk_left _ _⟩),
      Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, heQ, Sym2.mem_mk_left _ _⟩)⟩
    have hy := h ⟨Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, heP, Sym2.mem_mk_right _ _⟩),
      Walk.mem_support_iff_exists_mem_edges.2 (Or.inr ⟨_, heQ, Sym2.mem_mk_right _ _⟩)⟩
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact he.ne rfl
    · exact hn he
    · exact hn he.symm
    · exact he.ne rfl

private theorem extend_side_by_detour (S : TemplateSubdivision H G) (D : SurfaceGraphDrawing X G)
    {a b c : U} (C : H.Walk c c) (P : H.Walk a b) (hP : P.IsPath) (hab : a ≠ b)
    (hn : ¬ H.Adj a b) {Y : Set U} (hY : (H.induce Y).Connected)
    (hCY : Disjoint Y (walkVertices C)) (hPside : walkInterior P ⊆ Y)
    (ha : a ∈ C.support) (hb : b ∈ C.support) :
    ∃ A : Set X, IsPreconnected A ∧ Disjoint A (S.drawnWalk D C).U ∧
      (S.drawnWalk D P).U \ (S.drawnWalk D C).U ⊆ A ∧
      ∀ {x y : U} (W : H.Walk x y), walkVertices W ⊆ Y → (S.drawnWalk D W).U ⊆ A := by
  let f := D.vertexPoint ∘ S.vertex
  let B := (S.drawnWalk D P).U \ (S.drawnWalk D C).U
  obtain ⟨A, hA, hAC, hTrace⟩ := S.connected_trace_avoiding D Y hY C hCY
  have hPC : walkVertices P ∩ walkVertices C = {a, b} := by
    refine subset_antisymm (fun z hz => ?_) ?_
    · by_contra hn'
      exact Set.disjoint_left.1 hCY (hPside (show z ∈ walkInterior P from ⟨hz.1, hn'⟩)) hz.2
    · rintro z (rfl | rfl)
      · exact ⟨P.start_mem_support, ha⟩
      · exact ⟨P.end_mem_support, hb⟩
  have hMeet : (S.drawnWalk D P).U ∩ (S.drawnWalk D C).U = {f a, f b} :=
    (S.drawn_liftWalks_inter D P C (edgeDisjoint_of_support_inter P C hPC.subset hn)).trans
      (by rw [hPC, image_pair])
  have hBE : B = (S.drawnWalk D P).U \ {f a, f b} := by
    rw [← hMeet]
    ext z
    change _ ∧ ¬ _ ↔ _ ∧ ¬ (_ ∧ _)
    tauto
  have hpath : (S.drawnWalk D P).IsPathBetween (f a) (f b) := by
    apply GM11.walkDrawing_isPathBetween
    rw [GraphWalk.IsSimple, D.walk_support]
    exact (S.liftWalk_isPath hP).support_nodup.map D.vertexPoint_injective
  have hB : IsPreconnected B := by
    rw [hBE]
    exact (GM11.isLine_of_isPathBetween hpath
      (fun h => hab (S.vertex.injective (D.vertexPoint_injective h)))).isPreconnected_diff
  have hLen : 1 < P.length := by
    have hpos : 0 < P.length := Nat.pos_of_ne_zero fun h => hab (Walk.eq_of_length_eq_zero h)
    by_contra h
    have he : 1 = P.length := by omega
    have hadj := P.adj_getVert_succ hpos
    change H.Adj (P.getVert 0) (P.getVert 1) at hadj
    rw [Walk.getVert_zero, he, Walk.getVert_length] at hadj
    exact hn hadj
  let w := P.getVert 1
  have hwP : w ∈ P.support := P.getVert_mem_support _
  have hwa : w ≠ a := by
    intro h
    have he : P.getVert 1 = P.getVert 0 := h.trans P.getVert_zero.symm
    have h1 := hP.getVert_injOn (show 1 ≤ P.length by omega) (show 0 ≤ P.length by omega) he
    omega
  have hwb : w ≠ b := by
    intro h
    have he : P.getVert 1 = P.getVert P.length := h.trans P.getVert_length.symm
    have h1 := hP.getVert_injOn (show 1 ≤ P.length by omega) (show P.length ≤ P.length by omega) he
    omega
  have hwY : w ∈ Y := hPside ⟨hwP, fun h => h.elim hwa hwb⟩
  have hwA : f w ∈ A := hTrace (Walk.nil : H.Walk w w)
    (fun _ hy => (List.mem_singleton.1 hy).symm ▸ hwY)
    (S.drawnWalk_mem_of_mem_support D _ (Walk.nil : H.Walk w w).start_mem_support)
  have hwB : f w ∈ B := ⟨S.drawnWalk_mem_of_mem_support D P hwP,
    fun h => Set.disjoint_left.1 hAC hwA h⟩
  exact ⟨A ∪ B, hA.union (f w) hwA hwB hB,
    disjoint_union_left.2 ⟨hAC, Set.disjoint_left.2 fun _ h h' => h.2 h'⟩,
    subset_union_right, fun W hW => (hTrace W hW).trans subset_union_left⟩

/-- The precise boundary bands occupied by a rectangle's circuit. -/
def WallRectangle.band {n : ℕ} (R : WallRectangle n) : Set (WallVertex n) :=
  {v | R.left ≤ v.1.val ∧ v.1.val ≤ R.right + 1 ∧ R.bottom ≤ v.2 ∧ v.2 ≤ R.top ∧
    (v.2 = R.bottom ∨ v.2 = R.top ∨ v.1.val ≤ R.left + 1 ∨ R.right ≤ v.1.val)}

attribute [local instance] wallVertexOrder

/-- The closed disc of an arbitrarily drawn wall rectangle, with its entire
strict template interior inside and all rows above it outside. -/
structure WallRectangle.Enclosure {n : ℕ} {V : Type} {G : SimpleGraph V} (R : WallRectangle n)
    (S : TemplateSubdivision (sphereWallSimpleGraph n) G) (D : SurfaceGraphDrawing SphereSpace G) where
  anchor : WallVertex n
  circuit : (sphereWallSimpleGraph n).Walk anchor anchor
  isCycle : circuit.IsCycle
  in_band : walkVertices circuit ⊆ R.band
  rows : {v | (v.2 = R.bottom ∨ v.2 = R.top) ∧ R.left + 1 ≤ v.1.val ∧ v.1.val ≤ R.right} ⊆
    walkVertices circuit
  disc : Set SphereSpace
  isClosedDisc : IsClosedDisc disc
  frontier_eq : frontier disc = (S.drawnWalk D circuit).U
  inside {x y : WallVertex n} (W : (sphereWallSimpleGraph n).Walk x y) :
    walkVertices W ⊆ R.interior → (S.drawnWalk D W).U ⊆ _root_.interior disc
  exterior : Set SphereSpace
  exterior_connected : IsPreconnected exterior
  exterior_disjoint : Disjoint disc exterior
  above {x y : WallVertex n} (W : (sphereWallSimpleGraph n).Walk x y) :
    walkVertices W ⊆ {v | R.top < v.2} → (S.drawnWalk D W).U ⊆ exterior

/-- The coordinate layout determines the correct enclosed side in the
sphere, for every embedding of the wall subdivision. -/
theorem WallRectangle.drawn_enclosure {n : ℕ} {V : Type} {G : SimpleGraph V} (R : WallRectangle n)
    (S : TemplateSubdivision (sphereWallSimpleGraph n) G) (D : SurfaceGraphDrawing SphereSpace G) :
    Nonempty (R.Enclosure S D) := by
  classical
  let : ConnectedSpace SphereSpace := (GM11.IsSphere.isClosedSurface sphereSpace_isSphere).2
  let H := sphereWallSimpleGraph n
  have hwidth := R.width
  have hright := R.right_bound
  have hheight := R.inside_height
  have hbt : R.bottom < R.top := by change R.bottom.val < R.top.val; omega
  obtain ⟨C, hC, hRows, hBand, k, hk, hWalk⟩ := wall_rectangle_cycle_ordered (by omega : R.left + 1 < R.right)
    hright R.bottom R.top hbt
  obtain ⟨a, ha, ha', hev⟩ := R.alternating_feet
  let foot (i : Fin 4) : WallVertex n := ⟨⟨a + i.val, by have := i.isLt; omega⟩, R.top⟩
  let pos (i : Fin 4) := k + (R.right - (a + i.val))
  have hpos (i : Fin 4) : pos i < C.length := by
    have := i.isLt
    dsimp [pos]
    omega
  have hvert (i : Fin 4) : C.getVert (pos i) = foot i := by
    have := i.isLt
    obtain ⟨hx, hy⟩ := hWalk (R.right - (a + i.val)) (by omega)
    exact Prod.ext (Fin.ext (by dsimp [pos, foot]; omega)) hy
  obtain ⟨W, hW, hWL, hWverts, hIdx⟩ := rotate_cycle_at_index C hC (hpos 3)
  have hWvert (i : Fin 4) : W.getVert (3 - i.val) = foot i := by
    have hi := i.isLt
    have hj : pos 3 ≤ pos i := by dsimp [pos]; omega
    have he : pos i - pos 3 = 3 - i.val := by dsimp [pos]; omega
    rw [← he, hIdx _ hj (hpos i), hvert]
  have hWlong : 3 < W.length := by
    have h0 := hpos 0
    have he : pos 0 = pos 3 + 3 := by dsimp [pos]; omega
    rw [hWL]
    omega
  have hStart : C.getVert (pos 3) = foot 3 := hvert 3
  have hCross := S.drawn_cycle_alternates D W hW (i := 1) (j := 2) (k := 3)
    (by decide) (by decide) (by decide) hWlong
  have hv1 : W.getVert 1 = foot 2 := hWvert 2
  have hv2 : W.getVert 2 = foot 1 := hWvert 1
  have hv3 : W.getVert 3 = foot 0 := hWvert 0
  have hCross' : PairsCrossOn (S.drawnWalk D W).U (D.vertexPoint (S.vertex (foot 3)))
      (D.vertexPoint (S.vertex (foot 1))) (D.vertexPoint (S.vertex (foot 2)))
      (D.vertexPoint (S.vertex (foot 0))) := by
    simpa only [hStart, hv1, hv2, hv3] using hCross
  obtain ⟨P, Q, hP, hQ, hPQ, hPI, hQO⟩ := wall_alternating_top_detours ha ha'
    (by omega : R.right < 2 * n + 1) R.bottom R.top R.inside_height R.above hev
  have hFoot (i : Fin 4) : foot i ∈ W.support := by
    rw [← hWvert i]
    exact W.getVert_mem_support _
  have hWband : walkVertices W ⊆ R.band := hWverts.symm ▸ hBand
  have hWrows : {v | (v.2 = R.bottom ∨ v.2 = R.top) ∧ R.left + 1 ≤ v.1.val ∧ v.1.val ≤ R.right} ⊆
      walkVertices W := hWverts.symm ▸ hRows
  have hIW : Disjoint R.interior (walkVertices W) := by
    refine Set.disjoint_left.2 ?_
    intro v hI hWv
    rcases (hWband hWv).2.2.2.2 with h | h | h | h
    · exact hI.2.2.1.ne' h
    · exact hI.2.2.2.ne h
    · exact hI.1.not_ge h
    · exact hI.2.1.not_ge h
  have hOW : Disjoint {v | R.top < v.2} (walkVertices W) :=
    Set.disjoint_left.2 fun _ h hWv => h.not_ge (hWband hWv).2.2.2.1
  have hne {i j : Fin 4} (h : i ≠ j) : foot i ≠ foot j := by
    intro he
    apply h
    have hx := congrArg (fun v : WallVertex n => v.1.val) he
    exact Fin.ext (by dsimp [foot] at hx; omega)
  have hna (i : Fin 2) : ¬ H.Adj (foot ⟨i.val, by have := i.isLt; omega⟩)
      (foot ⟨i.val + 2, by have := i.isLt; omega⟩) := by
    rintro (⟨_, h | h⟩ | ⟨h, _⟩)
    · change a + i.val + 1 = a + (i.val + 2) at h
      omega
    · change a + (i.val + 2) + 1 = a + i.val at h
      omega
    · have he := congrArg Fin.val h
      change a + i.val = a + (i.val + 2) at he
      omega
  obtain ⟨I, hI, hIW', hPI', hInside⟩ := extend_side_by_detour S D W P hP (hne (by decide))
    (hna 1) R.interior_connected hIW hPI (hFoot 1) (hFoot 3)
  obtain ⟨O, hO, hOW', hQO', hAbove⟩ := extend_side_by_detour S D W Q hQ (hne (by decide))
    (hna 0) R.above_connected hOW hQO (hFoot 0) (hFoot 2)
  have hPE : Disjoint {e | e ∈ P.edges} {e | e ∈ Q.edges} :=
    edgeDisjoint_of_support_inter P Q (fun _ h => (Set.disjoint_left.1 hPQ h.1 h.2).elim) (hna 1)
  have hPQ' : Disjoint (S.drawnWalk D P).U (S.drawnWalk D Q).U := by
    rw [Set.disjoint_iff_inter_eq_empty, S.drawn_liftWalks_inter D P Q hPE,
      Set.disjoint_iff_inter_eq_empty.1 hPQ, image_empty]
  obtain ⟨J, _, hJ, hJV, hJE⟩ := D.circuit_subdrawing (S.liftWalk_isCycle hW)
  have hEq : J = S.drawnWalk D W := by
    apply Surface.Drawing.ext_of_V_E
    · rw [hJV]
      change _ = (GM11.walkDrawing D.drawing (D.walk (S.liftWalk W))).V
      rw [GM11.walkDrawing_V, D.walk_support]
      ext z
      exact List.mem_map.symm
    · rw [hJE]
      change _ = (GM11.walkDrawing D.drawing (D.walk (S.liftWalk W))).E
      rw [GM11.walkDrawing_E, D.walk_edges]
      ext e
      exact List.mem_map.symm
  have hCirc : (S.drawnWalk D W).IsCircuit := hEq ▸ hJ
  obtain ⟨Δ, hΔ, hfront, hInside', hOut⟩ := enclosing_disc_of_alternating_paths
    sphereSpace_isClosedSurface sphereSpace_isSphere (GM11.IsCircuit.isOArc_U hCirc) hI hO hIW' hOW'
    (S.drawnWalk D P).isClosed_U.isCompact (S.drawnWalk D Q).isClosed_U.isCompact
    (S.drawnWalk_connected D P) (S.drawnWalk_connected D Q) hPI' hQO' hPQ'
    (S.drawnWalk_mem_of_mem_support D P P.end_mem_support)
    (S.drawnWalk_mem_of_mem_support D P P.start_mem_support)
    (S.drawnWalk_mem_of_mem_support D Q Q.end_mem_support)
    (S.drawnWalk_mem_of_mem_support D Q Q.start_mem_support) hCross'
  exact ⟨⟨_, W, hW, hWband, hWrows, Δ, hΔ, hfront, fun T hT => (hInside T hT).trans hInside',
    O, hO, hOut, hAbove⟩⟩

end Paper2.HighTangle
