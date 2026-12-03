module

public import Paper2.HighTangle.ReceiverShellDetours
public import Paper2.HighTangle.WheelEnclosure
public import Paper2.HighTangle.RetainedWallSides
import GraphMinor.GM11.Separate

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor GraphMinor.GM16 GraphMinor.Surface

variable {n : ℕ}

set_option maxHeartbeats 800000 in
/-- The rim band and the retained upper rows determine the two sides of
the working ring in any spherical drawing of its subdivision. -/
theorem WallRectangle.drawn_retained_wall_enclosure (R : WallRectangle n)
    (keep : Set (WallVertex n)) (low : Fin n) (below : R.bottom < low)
    (space : low.val + 1 < R.top.val) (keepBand : R.band ⊆ keep)
    (keepUpper : {v : WallVertex n | low ≤ v.2} ⊆ keep)
    {V : Type} {G : SimpleGraph V} [LinearOrder ↥keep]
    (S : TemplateSubdivision ((sphereWallSimpleGraph n).induce keep) G) (D : SurfaceGraphDrawing SphereSpace G) :
    let H := (sphereWallSimpleGraph n).induce keep
    ∃ (x : ↥keep) (W : H.Walk x x) (Δ E : Set SphereSpace),
      W.IsCycle ∧ IsClosedDisc Δ ∧ frontier Δ = (S.drawnWalk D W).U ∧
      walkVertices W ⊆ Subtype.val ⁻¹' R.band ∧
      (∀ v : ↥keep, (v.val.2 = R.bottom ∨ v.val.2 = R.top) →
        R.left + 1 ≤ v.val.1.val → v.val.1.val ≤ R.right → v ∈ walkVertices W) ∧
      (∀ {x y : ↥keep} (P : H.Walk x y),
        walkVertices P ⊆ R.retainedUpperBox keep low → (S.drawnWalk D P).U ⊆ _root_.interior Δ) ∧
      IsPreconnected E ∧ Disjoint Δ E ∧
      ∀ {x y : ↥keep} (P : H.Walk x y),
        walkVertices P ⊆ {v | R.top < v.val.2} → (S.drawnWalk D P).U ⊆ E := by
  intro H
  let : ConnectedSpace SphereSpace := sphereSpace_isSphere.some.connectedSpace_iff.2 inferInstance
  obtain ⟨a, ha, ha', foot, P, Q, feet, hP, hQ, hPQ, inner, outer⟩ :=
    R.retained_wall_detours keep low space keepUpper
  have hw := R.width
  have hright := R.right_bound
  obtain ⟨C, hC, hRows, hBand, k, hk, hWalk⟩ :=
    wall_rectangle_cycle_ordered (by omega : R.left + 1 < R.right) hright R.bottom R.top
      (by have := R.inside_height; change R.bottom.val < R.top.val; omega)
  let pos (i : Fin 4) := k + (R.right - (a + i.val))
  have hpos (i : Fin 4) : pos i < C.length := by
    have := i.isLt
    dsimp [pos]
    omega
  have atPos (i : Fin 4) : C.getVert (pos i) = (foot i).val := by
    have := i.isLt
    obtain ⟨hX, hY⟩ := hWalk (R.right - (a + i.val)) (by omega)
    exact Prod.ext (Fin.ext (by rw [(feet i).1]; dsimp [pos]; omega))
      (hY.trans (feet i).2.symm)
  obtain ⟨C₁, hC₁, hLength, hVert, hIndex⟩ := rotate_cycle_at_index C hC (hpos 3)
  have atVert (i : Fin 4) : C₁.getVert (3 - i.val) = (foot i).val := by
    have hi := i.isLt
    have hpi : pos 3 ≤ pos i := by dsimp [pos]; omega
    have he : pos i - pos 3 = 3 - i.val := by dsimp [pos]; omega
    rw [← he, hIndex _ hpi (hpos i), atPos]
  have stays (v : WallVertex n) (hv : v ∈ C₁.support) : v ∈ keep :=
    keepBand (hBand (hVert ▸ (show v ∈ walkVertices C₁ from hv)))
  let W := C₁.induce keep stays
  let f := (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) keep).toHom
  have hMap : W.map f = C₁ := Walk.map_induce ..
  have hW : W.IsCycle := (Walk.isCycle_map_iff_of_injective
    (SimpleGraph.Embedding.induce (G := sphereWallSimpleGraph n) keep).injective).1
    (hMap.symm ▸ hC₁)
  have hv (i : Fin 4) : W.getVert (3 - i.val) = foot i := by
    apply Subtype.ext
    change f (W.getVert (3 - i.val)) = _
    rw [← Walk.getVert_map, hMap]
    exact atVert i
  have hsupp : W.support.map f = C₁.support := by
    simp [← Walk.support_map, hMap]
    rfl
  have rows (v : ↥keep) (hr : v.val.2 = R.bottom ∨ v.val.2 = R.top)
      (hl : R.left + 1 ≤ v.val.1.val) (hh : v.val.1.val ≤ R.right) : v ∈ walkVertices W := by
    have hCmem : v.val ∈ C₁.support :=
      (show v.val ∈ walkVertices C₁ from hVert.symm ▸ hRows ⟨hr, hl, hh⟩)
    rw [← hsupp] at hCmem
    obtain ⟨u, hu, he⟩ := List.mem_map.1 hCmem
    exact (Subtype.ext he) ▸ hu
  have band (v : ↥keep) (hv : v ∈ walkVertices W) :
      R.left ≤ v.val.1.val ∧ v.val.1.val ≤ R.right + 1 ∧ R.bottom ≤ v.val.2 ∧ v.val.2 ≤ R.top ∧
      (v.val.2 = R.bottom ∨ v.val.2 = R.top ∨ v.val.1.val ≤ R.left + 1 ∨ R.right ≤ v.val.1.val) := by
    have hmem : v.val ∈ C₁.support := hsupp ▸ List.mem_map.2 ⟨v, hv, rfl⟩
    exact hBand (hVert ▸ (show v.val ∈ walkVertices C₁ from hmem))
  have lengthEq : W.length = C.length := by
    rw [← Walk.length_map f W, hMap]
    exact hLength
  have long : 3 < W.length := by
    rw [lengthEq]
    have h0 := hpos 0
    have h3 := hpos 3
    dsimp [pos] at h0 h3
    omega
  have hStart : (⟨C.getVert (pos 3), stays _ C₁.start_mem_support⟩ : ↥keep) = foot 3 :=
    Subtype.ext (atPos 3)
  have hv1 : W.getVert 1 = foot 2 := hv 2
  have hv2 : W.getVert 2 = foot 1 := hv 1
  have hv3 : W.getVert 3 = foot 0 := hv 0
  have hCross := S.drawn_cycle_alternates D W hW (i := 1) (j := 2) (k := 3)
    (by decide) (by decide) (by decide) long
  let trace := (S.drawnWalk D W).U
  let pt (v : ↥keep) := D.vertexPoint (S.vertex v)
  have aligned {a b c d a' b' c' d' : SphereSpace} (ha : a = a') (hb : b = b')
      (hc : c = c') (hd : d = d') (h : PairsCrossOn trace a b c d) : PairsCrossOn trace a' b' c' d' := by
    subst a' b' c' d'
    exact h
  have hCross' : PairsCrossOn trace (pt (foot 3)) (pt (foot 1)) (pt (foot 2)) (pt (foot 0)) :=
    aligned (congrArg pt hStart) (congrArg pt hv2) (congrArg pt hv1) (congrArg pt hv3) hCross
  have footMem (i : Fin 4) : foot i ∈ W.support := (hv i) ▸ W.getVert_mem_support _
  have ne {i j : Fin 4} (h : i ≠ j) : foot i ≠ foot j := by
    intro he
    have hEq := congrArg (fun v : ↥keep => v.val.1.val) he
    have hEq' : (foot i).val.1.val = (foot j).val.1.val := hEq
    rw [(feet i).1, (feet j).1] at hEq'
    exact h (Fin.ext (by omega))
  have nonadj (i : Fin 2) : ¬ H.Adj
      (foot ⟨i.val, by have := i.isLt; omega⟩) (foot ⟨i.val + 2, by have := i.isLt; omega⟩) := by
    let j : Fin 4 := ⟨i.val, by have := i.isLt; omega⟩
    let l : Fin 4 := ⟨i.val + 2, by have := i.isLt; omega⟩
    have hj : (foot j).val.1.val = a + i.val := (feet j).1
    have hl : (foot l).val.1.val = a + (i.val + 2) := (feet l).1
    change ¬ (sphereWallSimpleGraph n).Adj (foot j).val (foot l).val
    rintro (⟨_, e | e⟩ | ⟨e, _⟩)
    · omega
    · omega
    · have he := congrArg Fin.val e
      omega
  have hspace : low < R.top := by change low.val < R.top.val; omega
  have hi := R.retainedUpperBox_connected keep low hspace keepUpper
  have ho := retained_wall_region_connected (A := {v : WallVertex n | R.top < v.2})
    (fun _ h => keepUpper (hspace.le.trans (le_of_lt h))) R.above_connected
  have avoidI : Disjoint (R.retainedUpperBox keep low) (walkVertices W) := by
    refine disjoint_left.2 ?_
    intro v hv hWv
    rcases (band v hWv).2.2.2.2 with hb | ht | hl | hr
    · exact (below.trans_le hv.2.2.1).ne' hb
    · exact hv.2.2.2.ne ht
    · exact hv.1.not_ge hl
    · exact hv.2.1.not_ge hr
  have avoidO : Disjoint {v | R.top < v.val.2} (walkVertices W) :=
    disjoint_left.2 fun v hv hw => hv.not_ge (band v hw).2.2.2.1
  obtain ⟨I, hI, hIF, captureP, keepI⟩ := extend_side_by_detour S D W P hP (ne (by decide))
    (nonadj 1) hi avoidI inner (footMem 1) (footMem 3)
  obtain ⟨E, hE, hEF, captureQ, keepE⟩ := extend_side_by_detour S D W Q hQ (ne (by decide))
    (nonadj 0) ho avoidO outer (footMem 0) (footMem 2)
  have hCirc := S.drawn_cycle_isCircuit D W hW
  obtain ⟨Δ, hΔ, front, inside, outside⟩ := enclosing_disc_of_alternating_paths
    sphereSpace_isClosedSurface sphereSpace_isSphere (GM11.IsCircuit.isOArc_U hCirc)
    hI hE hIF hEF (S.drawnWalk D P).isClosed_U.isCompact (S.drawnWalk D Q).isClosed_U.isCompact
    (S.drawnWalk_connected D P) (S.drawnWalk_connected D Q) captureP captureQ
    (draw_disjoint_walks S D P Q hPQ) (S.drawnWalk_mem_of_mem_support D P P.end_mem_support)
    (S.drawnWalk_mem_of_mem_support D P P.start_mem_support) (S.drawnWalk_mem_of_mem_support D Q Q.end_mem_support)
    (S.drawnWalk_mem_of_mem_support D Q Q.start_mem_support) hCross'
  exact ⟨_, W, Δ, E, hW, hΔ, front, fun v hv => band v hv, rows,
    fun P hP => (keepI P hP).trans inside, hE, outside, keepE⟩

/-- The one-hole wall has the required retained rim band and upper rows. -/
theorem WallRectangle.drawn_receiverShell_enclosure (R H : WallRectangle n)
    (contains : R.contains H) (space : H.top.val + 1 < R.top.val)
    {V : Type} {G : SimpleGraph V} [LinearOrder ↥H.interiorᶜ]
    (S : TemplateSubdivision H.receiverShell G) (D : SurfaceGraphDrawing SphereSpace G) :
    ∃ (x : ↥H.interiorᶜ) (W : H.receiverShell.Walk x x) (Δ E : Set SphereSpace),
      W.IsCycle ∧ IsClosedDisc Δ ∧ frontier Δ = (S.drawnWalk D W).U ∧
      (∀ v : ↥H.interiorᶜ, (v.val.2 = R.bottom ∨ v.val.2 = R.top) →
        R.left + 1 ≤ v.val.1.val → v.val.1.val ≤ R.right → v ∈ walkVertices W) ∧
      (∀ {x y : ↥H.interiorᶜ} (P : H.receiverShell.Walk x y),
        walkVertices P ⊆ R.receiverUpperBox H → (S.drawnWalk D P).U ⊆ _root_.interior Δ) ∧
      IsPreconnected E ∧ Disjoint Δ E ∧
      ∀ {x y : ↥H.interiorᶜ} (P : H.receiverShell.Walk x y),
        walkVertices P ⊆ {v | R.top < v.val.2} → (S.drawnWalk D P).U ⊆ E := by
  have keepBand : R.band ⊆ H.interiorᶜ := by
    intro v h hh
    rcases h.2.2.2.2 with hb | ht | hl | hr
    · exact (contains.2.2.1.trans hh.2.2.1).ne' hb
    · exact (hh.2.2.2.trans contains.2.2.2).ne ht
    · exact (contains.1.trans (Nat.lt_of_succ_lt hh.1)).not_ge hl
    · exact (hh.2.1.trans (Nat.lt_of_succ_lt contains.2.1)).not_ge hr
  have keepUpper : {v : WallVertex n | H.top ≤ v.2} ⊆ H.interiorᶜ :=
    fun _ h hh => hh.2.2.2.not_ge h
  have hbelow : R.bottom < H.top := contains.2.2.1.trans
    (show H.bottom.val < H.top.val by have := H.inside_height; omega)
  obtain ⟨x, W, Δ, E, hW, hΔ, front, _, rows, inside, hE, outside, above⟩ :=
    R.drawn_retained_wall_enclosure H.interiorᶜ H.top hbelow space keepBand keepUpper S D
  exact ⟨x, W, Δ, E, hW, hΔ, front, rows, inside, hE, outside, above⟩

end Paper2.HighTangle
