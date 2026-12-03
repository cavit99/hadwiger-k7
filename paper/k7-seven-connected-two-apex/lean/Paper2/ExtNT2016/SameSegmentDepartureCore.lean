module

public import Paper2.ExtNT2016.SameSegmentFaceExit

/-! The connected interior supporting the exceptional same-face departure. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G}

/-- The outer path and its departure give a connected set touching
both outer feet and the new outward foot, disjoint from the other path. -/
theorem sameSegment_departure_core {F : LadderFace} {o j : Fin (F.boundaryList S).length}
    (X : SameSegmentCyclicCross S F o) (A : FaceAllocation S) (hPatch : X.inPatch A)
    {x : V} (hx : x ∈ walkInterior X.first.walk)
    (R : G.Walk x ((F.boundaryList S).get j)) (hR : R.IsPath)
    (hRO : ∀ z ∈ R.support, z ≠ (F.boundaryList S).get j → z ∉ S.carrier.verts)
    (hRQ : Disjoint {z | z ∈ R.support} {z | z ∈ X.second.walk.support}) :
    ∃ C : LadderComponent S, ∃ D : Set V, A.componentFace C = F ∧
      (G.induce D).Connected ∧ D ⊆ componentVerts C ∧
      Disjoint D {z | z ∈ X.second.walk.support} ∧
      (∃ y ∈ D, G.Adj (X.foot 0) y) ∧ (∃ y ∈ D, G.Adj (X.foot 2) y) ∧
      (∃ y ∈ D, G.Adj ((F.boundaryList S).get j) y) ∧
      {z | z ∈ R.support} ⊆ A.patchVerts F := by
  let P := X.first.walk
  let I := walkInterior P
  let J : Set V := {z | z ∈ R.dropLast.support}
  let D := I ∪ J
  have hxOut := X.first.internal_off x hx.1 hx.2.1 hx.2.2
  have hjS : (F.boundaryList S).get j ∈ S.carrier.verts :=
    F.boundary_subset S ((F.mem_boundaryList S _).mp (List.get_mem _ j))
  have hRn : ¬ R.Nil := fun h => hxOut (h.eq.symm ▸ hjS)
  have hRP (z : V) (hz : z ∈ J) : z ∈ R.support ∧ z ≠ (F.boundaryList S).get j := by
    rw [show J = {x} ∪ walkInterior R from walkPrefix_eq R hR hRn] at hz
    rcases hz with h | h
    · have hzX : z = x := h
      exact ⟨hzX.symm ▸ R.start_mem_support, fun hj => hxOut ((hzX.symm.trans hj).symm ▸ hjS)⟩
    · exact ⟨h.1, h.2.2⟩
  have hOut : D ⊆ S.carrier.vertsᶜ := by
    rintro z (hz | hz)
    · exact X.first.internal_off z hz.1 hz.2.1 hz.2.2
    · exact hRO z (hRP z hz).1 (hRP z hz).2
  have hxD : x ∈ D := Or.inl hx
  have hConn : (G.induce D).Connected :=
    induce_union_connected (walk_interior_connected P X.first.isPath X.first.nontrivial ⟨x, hx⟩).preconnected
      R.dropLast.connected_induce_support.preconnected ⟨x, hx, R.dropLast.start_mem_support⟩
  obtain ⟨i, hi, hile⟩ := Walk.mem_support_iff_exists_getVert.mp hx.1
  change i ≤ P.length at hile
  have hi₀ : i ≠ 0 := fun h => hx.2.1 (hi.symm.trans (h.symm ▸ P.getVert_zero))
  have hi₁ : i ≠ P.length := fun h => hx.2.2 (hi.symm.trans (h.symm ▸ P.getVert_length))
  have hLen : 1 < P.length := by omega
  obtain ⟨C, hIC, _, _⟩ := path_interior_component X.first hLen
  have hDC : D ⊆ componentVerts C := by
    obtain ⟨C', hDC'⟩ := connected_in_component hOut hConn
    exact component_eq_of_mem (hDC' hxD) (hIC hx) ▸ hDC'
  have hFace : A.componentFace C = F := by
    obtain ⟨C', hF, hxC'⟩ := (hPatch.1 hx.1).resolve_left (fun h => hxOut (F.boundary_subset S h))
    exact (component_eq_of_mem (hIC hx) hxC').symm ▸ hF
  have hQD : Disjoint D {z | z ∈ X.second.walk.support} := by
    apply Set.disjoint_left.mpr
    rintro z (hz | hz) hzQ
    · exact Set.disjoint_left.mp X.disjoint hz.1 hzQ
    · exact Set.disjoint_left.mp hRQ (hRP z hz).1 hzQ
  have hAt {k : ℕ} (h₀ : 0 < k) (h₁ : k < P.length) : P.getVert k ∈ I :=
    ⟨P.getVert_mem_support k, fun h => h₀.ne' ((X.first.isPath.getVert_eq_start_iff h₁.le).mp h),
      fun h => h₁.ne ((X.first.isPath.getVert_eq_end_iff h₁.le).mp h)⟩
  refine ⟨C, D, hFace, hConn, hDC, hQD, ?_, ?_, ?_, ?_⟩
  · refine ⟨P.getVert 1, Or.inl (hAt (by decide) hLen), ?_⟩
    have he := P.adj_getVert_succ (i := 0) (by omega)
    rwa [Walk.getVert_zero] at he
  · let k := P.length - 1
    have hk₀ : 0 < k := by dsimp [k]; omega
    have hk₁ : k < P.length := by dsimp [k]; omega
    have he : k + 1 = P.length := by dsimp [k]; omega
    refine ⟨P.getVert k, Or.inl (hAt hk₀ hk₁), ?_⟩
    have hed := (P.adj_getVert_succ hk₁).symm
    rwa [he, Walk.getVert_length] at hed
  · exact ⟨R.penultimate, Or.inr R.dropLast.end_mem_support, (R.adj_penultimate hRn).symm⟩
  · intro z hz
    by_cases he : z = (F.boundaryList S).get j
    · exact Or.inl (he.symm ▸ (F.mem_boundaryList S _).mp (List.get_mem _ j))
    · have hJ : z ∈ J := by
        rw [show J = {x} ∪ walkInterior R from walkPrefix_eq R hR hRn]
        by_cases hx' : z = x
        · exact Or.inl hx'
        · exact Or.inr ⟨hz, hx', he⟩
      exact Or.inr ⟨C, hFace, hDC (Or.inr hJ)⟩

end Paper2.ExtNT2016
