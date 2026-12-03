module

public import Paper2.ExtHT2018.FreeCrossOrder

/-! A free crossing of a fixed-mesh face produces a complete minor. -/

@[expose] public section

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas GraphMinor

variable {V : Type} {G : SimpleGraph V} (M : Subdivision (kleinMesh 4) G)
variable {a b c : Vertex 4} (hab : (kleinMesh 4).Adj a b)
variable (hbc : (kleinMesh 4).Adj b c) (hca : (kleinMesh 4).Adj c a)

/-- The segment supports of a facial triangle in boundary order. -/
def facialSegments : Fin 3 → Set V :=
  ![{x | x ∈ (M.path hab).support}, {x | x ∈ (M.path hbc).support}, {x | x ∈ (M.path hca).support}]

private theorem face_commute : ({a,b,c} : Set (Vertex 4)) = {b,c,a} := by
  ext x
  simp [or_comm, or_left_comm]

private theorem support_mem_of_patch_walk {K : G.Subgraph} {x y : V}
    (p : K.spanningCoe.Walk x y) (hx : x ∈ K.verts) :
    ∀ z ∈ p.support, z ∈ K.verts := by
  induction p with
  | nil =>
    intro z hz
    exact (List.mem_singleton.mp hz).symm ▸ hx
  | cons h q ih =>
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact hx
    · exact ih (Subgraph.Adj.snd_mem h) z hz

private theorem complete_minor_of_free_cross_and_escape
    {K : G.Subgraph}
    (hCK : M.image (inducedSubgraph (kleinMesh 4) {a,b,c}) ≤ K)
    (hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image (inducedSubgraph (kleinMesh 4) {a,b,c})).verts)
    (hcross : IsFreeCrossed K.spanningCoe
      (((M.path hab).append (M.path hbc)).append (M.path hca)).support.dropLast
      (facialSegments M hab hbc hca))
    {d y : V} (hd : d ∈ (M.path hca).support) (hda : d ≠ M.branch a) (hdc : d ≠ M.branch c)
    (hy : y ∈ (M.image ⊤).verts \ (M.image (inducedSubgraph (kleinMesh 4) {a,b,c})).verts)
    (e : G.Walk d y)
    (he : ∀ x ∈ e.support, x ∈ K.verts ∨ x ∈ (M.image ⊤).verts → x = d ∨ x = y) :
    HasK7Minor G := by
  classical
  let C := inducedSubgraph (kleinMesh 4) {a,b,c}
  have hC : C ∈ TriangularDisks (kleinMesh 4) := triangle_on hab hbc hca
  obtain ⟨n,f,ia,ib,ic,id,hRot,hRange,hstep,hclose,hId,hIa,hab',hbc',hA,hB,hC',hD,hAB,hBC,hCA⟩ :=
    M.exists_triangle_rim hab hbc hca hd hda hdc
  have hCross := hcross.of_isRotated hRot
  obtain ⟨x₁,x₃,x₂,x₄,p,q,hCross,hFree⟩ := hCross
  obtain ⟨⟨i,j,k,l,hij,hjk,hkl,hi,hj,hk,hl⟩,hp,hq,hpq⟩ := hCross
  have asIndex {i : ℕ} {x : V} (h : (List.ofFn (fun j => f j))[i]? = some x) :
      ∃ hi : i < n, f ⟨i,hi⟩ = x := by
    obtain ⟨hi,h⟩ := List.getElem?_eq_some_iff.mp h
    exact ⟨by simpa using hi, by simpa using h⟩
  obtain ⟨hi',rfl⟩ := asIndex hi
  obtain ⟨hj',rfl⟩ := asIndex hj
  obtain ⟨hk',rfl⟩ := asIndex hk
  obtain ⟨hl',rfl⟩ := asIndex hl
  let I : Fin n := ⟨i,hi'⟩
  let J : Fin n := ⟨j,hj'⟩
  let L : Fin n := ⟨l,hl'⟩
  let Q : Fin n := ⟨k,hk'⟩
  have memSeg (i : Fin n) (s : Fin 3) :
      f i ∈ facialSegments M hab hbc hca s ↔ onRimSegment ia.val ib.val ic.val i.val s := by
    fin_cases s
    · exact hAB i
    · exact hBC i
    · exact hCA i
  have hFirst s : ¬ (onRimSegment ia.val ib.val ic.val I.val s ∧
      onRimSegment ia.val ib.val ic.val Q.val s) := by
    intro h
    exact (hFree.1 s).1 ⟨(memSeg I s).mpr h.1,(memSeg Q s).mpr h.2⟩
  have hSecond s : ¬ (onRimSegment ia.val ib.val ic.val J.val s ∧
      onRimSegment ia.val ib.val ic.val L.val s) := by
    intro h
    exact (hFree.1 s).2 ⟨(memSeg J s).mpr h.1,(memSeg L s).mpr h.2⟩
  have hInterior (i : Fin n) (s : Fin 3)
      (h : ∀ j ≠ s, f i ∉ facialSegments M hab hbc hca j) :
      inRimSegment ia.val ib.val ic.val i.val s := by
    have h' j (hj : j ≠ s) := fun k => h j hj ((memSeg i j).mpr k)
    fin_cases s
    · have h₁ : ¬ (ib.val ≤ i.val ∧ i.val ≤ ic.val) := h' 1 (by decide)
      have h₂ : ¬ (ic.val ≤ i.val ∨ i.val ≤ ia.val) := h' 2 (by decide)
      change ia.val < i.val ∧ i.val < ib.val
      omega
    · have h₁ : ¬ (ia.val ≤ i.val ∧ i.val ≤ ib.val) := h' 0 (by decide)
      have h₂ : ¬ (ic.val ≤ i.val ∨ i.val ≤ ia.val) := h' 2 (by decide)
      change ib.val < i.val ∧ i.val < ic.val
      omega
    · have h₁ : ¬ (ia.val ≤ i.val ∧ i.val ≤ ib.val) := h' 0 (by decide)
      have h₂ : ¬ (ib.val ≤ i.val ∧ i.val ≤ ic.val) := h' 1 (by decide)
      change ic.val < i.val ∨ i.val < ia.val
      omega
  have hEach s : inRimSegment ia.val ib.val ic.val I.val s ∨ inRimSegment ia.val ib.val ic.val J.val s ∨
      inRimSegment ia.val ib.val ic.val Q.val s ∨ inRimSegment ia.val ib.val ic.val L.val s := by
    obtain ⟨x,hx,h⟩ := hFree.2 s
    rcases hx with rfl | rfl | rfl | rfl
    · exact Or.inl (hInterior I s h)
    · exact Or.inr (Or.inr (Or.inl (hInterior Q s h)))
    · exact Or.inr (Or.inl (hInterior J s h))
    · exact Or.inr (Or.inr (Or.inr (hInterior L s h)))
  have hle : K.spanningCoe ≤ G := fun _ _ h => K.adj_sub h
  have hFK i : f i ∈ K.verts := hCK.1 (hRange ▸ (show f i ∈ range f from ⟨i,rfl⟩))
  have hMeet {x y : V} {p : K.spanningCoe.Walk x y}
      (hp : HP25.IsTPath K.spanningCoe (List.ofFn (fun j => f j)) p) :
      ∀ z ∈ (p.mapLe hle).support, z ∈ range f → z = x ∨ z = y := by
    intro z hz hs
    by_contra! h
    obtain ⟨i,rfl⟩ := hs
    exact (hp.2.2.2 _ (by simpa using hz) h.1 h.2).1 (List.mem_ofFn.mpr ⟨i,rfl⟩)
  let A : C.verts := ⟨a, Or.inl rfl⟩
  let B : C.verts := ⟨b, Or.inr (Or.inl rfl)⟩
  let R : C.verts := ⟨c, Or.inr (Or.inr rfl)⟩
  have hE : ∀ x ∈ (e.copy hD.symm rfl).support, x ∈ K.verts ∨ x ∈ (M.image ⊤).verts →
      x = f id ∨ x = y := by
    intro x hx hs
    exact (he x (by simpa using hx) hs).imp (fun h => h.trans hD.symm) (fun h => h)
  exact fixed_mesh_K7_of_free_triangular_cross M hC hCK hkiss f hRange hstep hclose
    hId hIa hab' hbc' (a₀ := A) (b₀ := B) (c₀ := R) hA hB hC'
    (i := I) (j := J) (k := Q) (l := L) hij hjk hkl hFirst hSecond hEach
    (p.mapLe hle) (q.mapLe hle) (hp.1.mapLe hle) (hq.1.mapLe hle)
    (fun x hx => support_mem_of_patch_walk p (hFK I) x (by simpa using hx))
    (fun x hx => support_mem_of_patch_walk q (hFK J) x (by simpa using hx))
    (hMeet hp) (hMeet hq) (by simpa using hpq) hy (e.copy hD.symm rfl) hE

private theorem rotate_facial_cross {K : SimpleGraph V}
    (h : IsFreeCrossed K (((M.path hab).append (M.path hbc)).append (M.path hca)).support.dropLast
      (facialSegments M hab hbc hca)) :
    IsFreeCrossed K (((M.path hbc).append (M.path hca)).append (M.path hab)).support.dropLast
      (facialSegments M hbc hca hab) := by
  have hRot : (((M.path hbc).append (M.path hca)).append (M.path hab)).support.dropLast ~r
      (((M.path hab).append (M.path hbc)).append (M.path hca)).support.dropLast := by
    simp only [Subdivision.support_dropLast_append, List.append_assoc]
    simpa only [List.append_assoc] using (List.isRotated_append
      (l := (M.path hab).support.dropLast)
      (l' := (M.path hbc).support.dropLast ++ (M.path hca).support.dropLast)).symm
  let e : Fin 3 ≃ Fin 3 := Equiv.addRight 1
  have hSeg : facialSegments M hbc hca hab = facialSegments M hab hbc hca ∘ e := by
    funext i
    fin_cases i <;> rfl
  rw [hSeg]
  exact (h.of_isRotated hRot).reindex_segments e

/-- Any free crossing of a subdivision of a fixed Klein triangular face
gives a complete minor of order seven. The rim length is arbitrary. -/
theorem fixed_mesh_K7_of_free_facial_patch [Finite V]
    (hG : WeaklyFourConnected G) {K : G.Subgraph}
    (hCK : M.image (inducedSubgraph (kleinMesh 4) {a,b,c}) ≤ K)
    (hkiss : (M.image ⊤).verts ∩ K.verts ⊆ (M.image (inducedSubgraph (kleinMesh 4) {a,b,c})).verts)
    (hown : ∀ x ∈ K.verts \ (M.image (inducedSubgraph (kleinMesh 4) {a,b,c})).verts,
      ∀ y, G.Adj x y → K.Adj x y)
    (hFree : IsFreeCrossed K.spanningCoe
      (((M.path hab).append (M.path hbc)).append (M.path hca)).support.dropLast
      (facialSegments M hab hbc hca)) : HasK7Minor G := by
  let C := inducedSubgraph (kleinMesh 4) {a,b,c}
  have hC : C ∈ TriangularDisks (kleinMesh 4) := triangle_on hab hbc hca
  let W := ((M.path hab).append (M.path hbc)).append (M.path hca)
  have hCyc := M.triangle_walk hab hbc hca
  have hEq : W.toSubgraph = M.image C := hCyc.2
  obtain ⟨hT,hTV,_⟩ := cycleList_of_cycle_walk W hCyc.1 (hEq.symm ▸ hCK)
  have hT' : {x | x ∈ W.support.dropLast} = (M.image C).verts := hTV.trans (congrArg _ hEq)
  let X := M.branch '' C.verts
  let B := (M.image ⊤).verts \ (M.image C).verts
  have hX : X ⊆ (M.image C).verts := Set.subset_union_left
  have hB : Disjoint K.verts B := Set.disjoint_left.mpr (fun _ hK hb => hb.2 (hkiss ⟨hb.1,hK⟩))
  have hX3 : X.ncard ≤ 3 := by rw [Set.ncard_image_of_injective _ M.branch.injective, hC.2.1]
  obtain ⟨d,y,hd,hy,e,_,_,heK,heB⟩ := exists_escape_from_crossed_patch hG hCK hown hT
    (fun _ hx => hCK.1 (hT' ▸ hx)) hFree.isCrossed hX hB hX3 (fixed_mesh_face_outside M hC)
  have he x (hx : x ∈ e.support) (hx' : x ∈ K.verts ∨ x ∈ (M.image ⊤).verts) : x = d ∨ x = y := by
    rcases hx' with hx' | hx'
    · exact Or.inl (heK x hx hx')
    · by_cases hxC : x ∈ (M.image C).verts
      · exact Or.inl (heK x hx (hCK.1 hxC))
      · exact Or.inr (heB x hx ⟨hx',hxC⟩)
  have hroot {x : Vertex 4} (hx : x ∈ C.verts) : d ≠ M.branch x :=
    fun h => hd.2 ⟨x,hx,h.symm⟩
  have hda := hroot (Or.inl rfl : a ∈ C.verts)
  have hdb := hroot (Or.inr (Or.inl rfl) : b ∈ C.verts)
  have hdc := hroot (Or.inr (Or.inr rfl) : c ∈ C.verts)
  have hdW : d ∈ W.support := (Walk.mem_verts_toSubgraph _).mp (hEq.symm ▸ hd.1)
  dsimp only [W] at hdW
  rw [Walk.mem_support_append_iff, Walk.mem_support_append_iff] at hdW
  rcases hdW with (hdW | hdW) | hdW
  · have hEq' : ({b,c,a} : Set (Vertex 4)) = {a,b,c} := face_commute.symm
    exact complete_minor_of_free_cross_and_escape M hbc hca hab
      (by rw [hEq']; exact hCK) (by rw [hEq']; exact hkiss)
      (rotate_facial_cross M hab hbc hca hFree) hdW hdb hda
      (by rw [hEq']; exact hy) e he
  · have hEq' : ({c,a,b} : Set (Vertex 4)) = {a,b,c} := face_commute
    exact complete_minor_of_free_cross_and_escape M hca hab hbc
      (by rw [hEq']; exact hCK) (by rw [hEq']; exact hkiss)
      (rotate_facial_cross M hbc hca hab (rotate_facial_cross M hab hbc hca hFree)) hdW hdc hdb
      (by rw [hEq']; exact hy) e he
  · exact complete_minor_of_free_cross_and_escape M hab hbc hca hCK hkiss hFree hdW hda hdc hy e he

end Paper2.Surfaces.KleinSquareMesh
