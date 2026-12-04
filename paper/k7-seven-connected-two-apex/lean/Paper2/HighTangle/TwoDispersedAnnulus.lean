module

public import Paper2.HighTangle.TwoDispersedGraft
import Paper2.Join

@[expose] public section

namespace Paper2.HighTangle

open Set SimpleGraph GraphMinor.HP25 GraphMinor.Surface

variable {V : Type} {G : SimpleGraph V}

/-- The annular and inner portions of a clean planted copy together force
planarity after deleting its two apices. All paths use the specified feet
of the planted subdivision. -/
theorem planar_of_drawn_wheelFork [Finite V] (yu : Yu2003_2_4)
    (S : TemplateSubdivision wheelForkTemplate G) (apex : Fin 2 ↪ V)
    (hfree : ¬ HasK7Minor G) (hG : IsSevenConnected G)
    (hroot : ∀ i a, G.Adj (apex a) (S.vertex (wheelForkLeaf i a)))
    {H : SimpleGraph ↥(range apex)ᶜ} {R : Set ↥(range apex)ᶜ}
    (d : PlaneEmbedding H R) (hsub : H ≤ delete G (range apex))
    {A : Set ℂ} (hA : IsClosedDisc A) (hAin : d.U ⊆ A)
    (D : List ↥(range apex)ᶜ) (hD : IsCycleList H D) (hDR : ∀ v ∈ D, v ∈ R)
    (hbd : discBd A = d.cycleImage D)
    (hEdge : ∀ {u v}, u ∈ strictCycleVertices d D → (delete G (range apex)).Adj u v →
      v ∈ R ∧ H.Adj u v)
    {c : ↥(range apex)ᶜ} (C : H.Walk c c) (hC : C.IsCycle)
    (hCR : ∀ v ∈ C.support.dropLast, v ∈ R)
    (r : Fin 4 → ↥(range apex)ᶜ) (W : ∀ i, H.Walk (r i) (r i)) (hW : ∀ i, (W i).IsCycle)
    (hWR : ∀ i, ∀ v ∈ (W i).support.dropLast, v ∈ R)
    (hDisj : Pairwise fun i j =>
      Disjoint {v | v ∈ (W i).support.dropLast} {v | v ∈ (W j).support.dropLast})
    (fourth : Fin 4)
    (hInner : ∀ i, closedInner (d.cycleImage C.support.dropLast) ⊆
      inner (d.cycleImage (W i).support.dropLast))
    (hNested : ∀ i, inner (d.cycleImage (W i).support.dropLast) ⊆
      inner (d.cycleImage (W fourth).support.dropLast))
    (hOuter : closedInner (d.cycleImage (W fourth).support.dropLast) ⊆ inner (d.cycleImage D))
    (x : Fin 4 ↪ ↥(strictCycleVertices d C.support.dropLast)ᶜ)
    (hx : ∀ i, (x i).val ∈ C.support.dropLast)
    (hfeet : ∀ i, (x i).val.val = S.vertex (wheelForkFoot i))
    (hsite : S.support ⊆ Subtype.val '' strictCycleVertices d C.support.dropLast ∪
      range (S.vertex ∘ wheelForkFoot))
    (rails : Fin 4 → Set ↥(strictCycleVertices d C.support.dropLast)ᶜ)
    (hPconn : ∀ i, (((delete G (range apex)).induce (strictCycleVertices d C.support.dropLast)ᶜ).induce
      (rails i)).Connected)
    (hPdis : Pairwise fun i j => Disjoint (rails i) (rails j))
    (hxrail : ∀ i, x i ∈ rails i)
    (hOuterRail : ∀ i, ∃ v ∈ rails i, v.val ∈ D) :
    IsPlanar (delete G (range apex)) := by
  classical
  by_contra hn
  have hsize : (range apex).ncard = 2 := by rw [ncard_range_of_injective apex.injective, Nat.card_fin]
  have hJ₅ : IsKConnected 5 (delete G (range apex)) := by
    simpa only [hsize] using hG.delete (S := range apex) (by rw [hsize]; decide)
  have hJ : IsKConnected 4 (delete G (range apex)) :=
    ⟨(show 4 < 5 by decide).trans hJ₅.1, fun X Y hX hY hXY e =>
      (show 4 ≤ 5 by decide).trans (hJ₅.2 X Y hX hY hXY e)⟩
  obtain ⟨P, Q, hP, hQ, hPQ⟩ :=
    annular_cross_of_drawn_rings yu hJ hn d hsub hA hAin D hD hDR hbd hEdge
      C hC hCR r W hW hWR hDisj fourth hInner hNested hOuter x hx rails hPconn hPdis hxrail hOuterRail
  let U := strictCycleVertices d C.support.dropLast
  let I : Set V := Subtype.val '' U
  let J := delete G (range apex)
  let incl : J.induce Uᶜ →g G := ⟨fun v => v.val.val, fun h => h⟩
  have hinj : Function.Injective incl := Subtype.val_injective.comp Subtype.val_injective
  let P' := (P.map incl).copy (hfeet 0) (hfeet 2)
  let Q' := (Q.map incl).copy (hfeet 1) (hfeet 3)
  have hP' : P'.IsPath := by
    simpa only [P', Walk.isPath_def, Walk.support_copy] using (hP.map hinj).support_nodup
  have hQ' : Q'.IsPath := by
    simpa only [Q', Walk.isPath_def, Walk.support_copy] using (hQ.map hinj).support_nodup
  have supportP (z : V) (hz : z ∈ P'.support) : ∃ v ∈ P.support, incl v = z := by
    rw [show P'.support = (P.support.map incl) from (Walk.support_copy _ _ _).trans (Walk.support_map ..)] at hz
    exact List.mem_map.1 hz
  have supportQ (z : V) (hz : z ∈ Q'.support) : ∃ v ∈ Q.support, incl v = z := by
    rw [show Q'.support = (Q.support.map incl) from (Walk.support_copy _ _ _).trans (Walk.support_map ..)] at hz
    exact List.mem_map.1 hz
  have retained (v : ↥Uᶜ) : incl v ∉ I ∪ range apex := by
    rintro (⟨w, hw, he⟩ | h)
    · have h' : w = v.val := Subtype.ext he
      exact v.2 (h' ▸ hw)
    · exact v.val.2 h
  have hapex (a : Fin 2) : apex a ∉ S.support := by
    intro ha
    rcases hsite ha with ⟨w, _, hw⟩ | ⟨i, hi⟩
    · exact w.2 ⟨a, hw.symm⟩
    · exact (x i).val.2 ⟨a, hi.symm.trans (hfeet i).symm⟩
  apply hfree (k7_minor_of_clean_wheelFork S I apex hapex hroot hsite P' Q' hP' hQ' ?_ ?_ ?_)
  · exact Set.disjoint_left.2 fun z hz ho => by
      obtain ⟨v, _, rfl⟩ := supportP z hz
      exact retained v ho
  · exact Set.disjoint_left.2 fun z hz ho => by
      obtain ⟨v, _, rfl⟩ := supportQ z hz
      exact retained v ho
  · exact Set.disjoint_left.2 fun z hz hz' => by
      obtain ⟨v, hv, rfl⟩ := supportP z hz
      obtain ⟨w, hw, he⟩ := supportQ _ hz'
      exact Set.disjoint_left.1 hPQ hv (hinj he ▸ hw)

end Paper2.HighTangle
