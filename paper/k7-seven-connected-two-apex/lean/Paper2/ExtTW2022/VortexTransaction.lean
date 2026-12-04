module

public import Paper2.ExtTW2022.RimCross
import Paper2.Surfaces.TWDepth

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph Surface

private theorem all_vortex_edges_of_one {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) {x y : V} {w : G.Walk x y}
    (hPath : w.IsPath)
    (hTouch : twWalkVertices w ∩ R.rendition.dec.boundary R.vortex ⊆ {x, y})
    {f : G.edgeSet} (hf : f ∈ R.rendition.dec.cellEdges R.vortex) (hfW : f.val ∈ w.edges) :
    ∀ e : G.edgeSet, e.val ∈ w.edges → e ∈ R.rendition.dec.cellEdges R.vortex := by
  let D := R.rendition.dec
  let E (i : ℕ) (hi : i < w.length) : G.edgeSet :=
    ⟨s(w.getVert i, w.getVert (i + 1)), G.mem_edgeSet.mpr (w.adj_getVert_succ hi)⟩
  have hIndex (e : G.edgeSet) (he : e.val ∈ w.edges) : ∃ i, ∃ hi, E i hi = e := by
    obtain ⟨⟨u, v⟩, huv⟩ := Sym2.mk_surjective e.val
    obtain ⟨i, hi, hEq⟩ := w.mk_mem_edges_iff_exists.mp (huv.symm ▸ he)
    exact ⟨i, hi, Subtype.ext (hEq.trans huv)⟩
  have hInternal (i : ℕ) (hi : 0 < i) (hi' : i < w.length) :
      R.point (w.getVert i) ∉ discBd R.vortex := by
    intro h
    rcases hTouch ⟨w.getVert_mem_support i, h⟩ with h | h
    · exact hi.ne' (hPath.getVert_injOn hi'.le (Nat.zero_le _) (h.trans w.getVert_zero.symm))
    · exact hi'.ne (hPath.getVert_injOn hi'.le (Nat.le_refl _) (h.trans w.getVert_length.symm))
  have hInc₁ (i : ℕ) (hi : i < w.length) :
      R.point (w.getVert (i + 1)) ∈ D.drawing.line (E i hi) :=
    (D.drawing.line_vertices _ _).mpr (Sym2.mem_iff.mpr (Or.inr rfl))
  have hInc₂ (i : ℕ) (hi : i < w.length) :
      R.point (w.getVert i) ∈ D.drawing.line (E i hi) :=
    (D.drawing.line_vertices _ _).mpr (Sym2.mem_iff.mpr (Or.inl rfl))
  have hStep (i : ℕ) (hi : i + 1 < w.length) :
      E i (by omega) ∈ D.cellEdges R.vortex ↔ E (i + 1) hi ∈ D.cellEdges R.vortex := by
    constructor
    · intro h
      by_contra hn
      exact Set.disjoint_left.mp (edge_avoids_vortex_interior hS R hn) (hInc₂ _ hi)
        ⟨h (hInc₁ i (by omega)), hInternal _ (by omega) hi⟩
    · intro h
      by_contra hn
      exact Set.disjoint_left.mp (edge_avoids_vortex_interior hS R hn) (hInc₁ i (by omega))
        ⟨h (hInc₂ _ hi), hInternal _ (by omega) hi⟩
  obtain ⟨k, hk, rfl⟩ := hIndex f hfW
  have hZero (i : ℕ) (hi : i < w.length) :
      E i hi ∈ D.cellEdges R.vortex ↔ E 0 (by omega) ∈ D.cellEdges R.vortex := by
    induction i with
    | zero => rfl
    | succ i ih => exact (hStep i hi).symm.trans (ih (by omega))
  intro e he
  obtain ⟨i, hi, rfl⟩ := hIndex e he
  exact (hZero i hi).mpr ((hZero k hk).mp hf)

/-- Trim a path between complementary sets of contacts so that only its
ends meet the contact set. -/
theorem exists_path_section_between_complementary_contacts {V : Type} {G : SimpleGraph V}
    {A X : Set V} {x y : V} (W : G.Walk x y) (hW : W.IsPath) (hx : x ∈ A) (hy : y ∈ X \ A) :
    ∃ u ∈ A, ∃ v ∈ X \ A, ∃ w : G.Walk u v, w.IsPath ∧
      twWalkVertices w ⊆ twWalkVertices W ∧ w.edgeSet ⊆ W.edgeSet ∧
      twWalkVertices w ∩ X ⊆ {u, v} := by
  classical
  let B := X \ A
  have hExists : ∃ i : ℕ, W.getVert i ∈ B := ⟨W.length, W.getVert_length.symm ▸ hy⟩
  let r := Nat.find hExists
  have hr : W.getVert r ∈ B := Nat.find_spec hExists
  have hrLe : r ≤ W.length := Nat.find_min' hExists (W.getVert_length.symm ▸ hy)
  let l := Nat.findGreatest (fun i => W.getVert i ∈ A) r
  have hStart : W.getVert 0 ∈ A := W.getVert_zero.symm ▸ hx
  have hl : W.getVert l ∈ A :=
    Nat.findGreatest_spec (P := fun i => W.getVert i ∈ A) (Nat.zero_le r) hStart
  have hlLe : l ≤ r := Nat.findGreatest_le _
  obtain ⟨w, hPath, hEdges, hSup⟩ := exists_path_section hW hlLe hrLe
  have hSub : twWalkVertices w ⊆ twWalkVertices W := by
    intro z hz
    obtain ⟨j, _, _, rfl⟩ := (hSup z).mp hz
    exact W.getVert_mem_support _
  refine ⟨_, hl, _, hr, w, hPath, hSub, fun e he => hEdges e he, ?_⟩
  rintro z ⟨hz, hzX⟩
  obtain ⟨j, hjL, hjR, rfl⟩ := (hSup z).mp hz
  rcases hjR.lt_or_eq with h | rfl
  · have hjA : W.getVert j ∈ A := Classical.byContradiction fun hNot =>
      Nat.find_min hExists h ⟨hzX, hNot⟩
    have hjLe : j ≤ l := Nat.le_findGreatest (P := fun i => W.getVert i ∈ A) hjR hjA
    exact Or.inl (congrArg W.getVert (hjLe.antisymm hjL))
  · exact Or.inr rfl

/-- Two exterior arms across the annulus force a path between opposite
vortex intervals, disjoint from the arms, to have a section in the
vortex cell joining those intervals. -/
theorem exists_vortex_section_of_interval_crossing {S V : Type} [TopologicalSpace S] [T2Space S]
    {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {s t a c : V} (p : G.Walk s a) (q : G.Walk t c)
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t)
    (hArms : ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ p.edges ∧ e.val ∉ q.edges)
    {A : Set V}
    (hOpp : ∀ ⦃u v⦄, u ∈ A → v ∈ R.rendition.dec.boundary R.vortex \ A →
      u ≠ a → u ≠ c → v ≠ a → v ≠ c →
      PairsCrossOn (discBd R.vortex) (R.point a) (R.point c) (R.point u) (R.point v))
    {x y : V} (W : G.Walk x y) (hW : W.IsPath)
    (hx : x ∈ A) (hy : y ∈ R.rendition.dec.boundary R.vortex \ A)
    (hP : Disjoint (twWalkVertices p) (twWalkVertices W))
    (hQ : Disjoint (twWalkVertices q) (twWalkVertices W)) :
    ∃ u ∈ A, ∃ v ∈ R.rendition.dec.boundary R.vortex \ A, ∃ w : G.Walk u v,
      w.IsPath ∧ twWalkVertices w ⊆ twWalkVertices W ∧
      ∀ e : G.edgeSet, e.val ∈ w.edges → e ∈ R.rendition.dec.cellEdges R.vortex := by
  obtain ⟨u, hu, v, hv, w, hPath, hSub, _, hTouch⟩ :=
    exists_path_section_between_complementary_contacts W hW hx hy
  have hPD := hP.mono_right hSub
  have hQD := hQ.mono_right hSub
  have hNeP (z : V) (hz : z ∈ twWalkVertices w) : z ≠ a := fun h =>
    Set.disjoint_left.mp hPD p.end_mem_support (h ▸ hz)
  have hNeQ (z : V) (hz : z ∈ twWalkVertices w) : z ≠ c := fun h =>
    Set.disjoint_left.mp hQD q.end_mem_support (h ▸ hz)
  have hCross := hOpp hu hv (hNeP _ w.start_mem_support) (hNeQ _ w.start_mem_support)
    (hNeP _ w.end_mem_support) (hNeQ _ w.end_mem_support)
  have hSome : ∃ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∈ w.edges := by
    by_contra! h
    exact exterior_walk_cannot_cross_radial_walks hS R hClean p q w hs ht hst
      (fun e he => ⟨(hArms e he).1, (hArms e he).2, h e he⟩) hPD hQD hCross
  obtain ⟨e, he, hew⟩ := hSome
  exact ⟨_, hu, _, hv, w, hPath, hSub, all_vortex_edges_of_one hS R hPath hTouch he hew⟩

private theorem exists_cell_walk {S V : Type} [TopologicalSpace S]
    {G : SimpleGraph V} (D : TWDecomposition S G) {Δ : Set S}
    {H : SimpleGraph (D.cellVertices Δ)}
    (hH : ∀ x y, H.Adj x y ↔ ∃ e ∈ D.cellEdges Δ, e.val = s(x.val, y.val))
    {x y : V} (w : G.Walk x y) (hx : x ∈ D.cellVertices Δ) (hy : y ∈ D.cellVertices Δ)
    (hEdges : ∀ e : G.edgeSet, e.val ∈ w.edges → e ∈ D.cellEdges Δ) :
    ∃ w' : H.Walk ⟨x, hx⟩ ⟨y, hy⟩, w'.support.map Subtype.val = w.support := by
  induction w with
  | nil => exact ⟨Walk.nil, rfl⟩
  | @cons u v z huv w ih =>
    let e : G.edgeSet := ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
    have he : e ∈ D.cellEdges Δ := hEdges e (by simp [e])
    have hv : v ∈ D.cellVertices Δ :=
      he ((D.drawing.line_vertices e v).mpr (Sym2.mem_iff.mpr (Or.inr rfl)))
    obtain ⟨w', hSupp⟩ := ih hv hy (fun f hf => hEdges f (by simp [hf]))
    have hAdj : H.Adj ⟨u, hx⟩ ⟨v, hv⟩ := (hH _ _).mpr ⟨e, he, rfl⟩
    refine ⟨Walk.cons hAdj w', ?_⟩
    change u :: w'.support.map Subtype.val = u :: w.support
    rw [hSupp]

/-- The depth of the vortex bounds a disjoint family of paths connecting
its opposite boundary intervals and avoiding the two pinned arms. -/
theorem interval_crossing_linkage_le_vortex_depth {S V : Type} [TopologicalSpace S] [T2Space S]
    [Finite V] {G : SimpleGraph V} {Ω : CyclicPerm V} (hS : IsClosedSurface S)
    (R : TWCylindricalRendition (S := S) G Ω) (hClean : HasCleanCells R)
    {s t a c : V} (p : G.Walk s a) (q : G.Walk t c)
    (hs : s ∈ Ω.bar) (ht : t ∈ Ω.bar) (hst : s ≠ t)
    (hArms : ∀ e ∈ R.rendition.dec.cellEdges R.vortex, e.val ∉ p.edges ∧ e.val ∉ q.edges)
    {A : Set V} (hA : A ⊆ R.rendition.dec.boundary R.vortex)
    (hOpp : ∀ ⦃u v⦄, u ∈ A → v ∈ R.rendition.dec.boundary R.vortex \ A →
      u ≠ a → u ≠ c → v ≠ a → v ≠ c →
      PairsCrossOn (discBd R.vortex) (R.point a) (R.point c) (R.point u) (R.point v))
    {Ψ : CyclicPerm (R.rendition.dec.cellVertices R.vortex)}
    (hBar : Ψ.bar = Subtype.val ⁻¹' R.rendition.dec.boundary R.vortex)
    {H : SimpleGraph (R.rendition.dec.cellVertices R.vortex)}
    (hH : ∀ x y, H.Adj x y ↔ ∃ e ∈ R.rendition.dec.cellEdges R.vortex, e.val = s(x.val, y.val))
    {θ m : ℕ} (hDepth : twDepthAtMost H Ψ θ) (hSeg : twSegment Ψ (Subtype.val ⁻¹' A))
    (L : TWLinkage G A (R.rendition.dec.boundary R.vortex \ A) m)
    (hP : ∀ i, Disjoint (twWalkVertices p) (twWalkVertices (L.path i)))
    (hQ : ∀ i, Disjoint (twWalkVertices q) (twWalkVertices (L.path i))) :
    m ≤ θ := by
  classical
  by_contra! hm
  let f : Fin (θ + 1) ↪ Fin m := ⟨Fin.castLE hm, Fin.castLE_injective _⟩
  let D := R.rendition.dec
  choose x hx y hy w hPath hSub hEdges using fun i : Fin (θ + 1) =>
    exists_vortex_section_of_interval_crossing hS R hClean p q hs ht hst hArms hOpp
      (L.path (f i)) (L.isPath (f i)) (L.first_mem (f i)) (L.last_mem (f i)) (hP (f i)) (hQ (f i))
  let x' (i) : D.cellVertices R.vortex := ⟨x i,
    discBd_subset R.vortex (show R.point (x i) ∈ discBd R.vortex from hA (hx i))⟩
  let y' (i) : D.cellVertices R.vortex := ⟨y i,
    discBd_subset R.vortex (show R.point (y i) ∈ discBd R.vortex from (hy i).1)⟩
  have hLift (i : Fin (θ + 1)) : ∃ w' : H.Walk (x' i) (y' i),
      w'.support.map Subtype.val = (w i).support :=
    exists_cell_walk D hH (w i) (x' i).property (y' i).property (hEdges i)
  choose w' hw' using hLift
  apply complementary_intervals_of_twDepthAtMost hDepth (Subtype.val ⁻¹' A) hSeg
  refine ⟨fun i => ⟨x' i, y' i, w' i, ?_, hx i, ?_⟩, ?_⟩
  · have h := (hPath i).support_nodup
    rw [← hw'] at h
    exact (Walk.isPath_def _).mpr (List.Nodup.of_map _ h)
  · refine ⟨?_, (hy i).2⟩
    rw [hBar]
    exact (hy i).1
  · intro i j hij
    refine Set.disjoint_left.mpr fun u hu hv => ?_
    have hGet (i) (h : u ∈ (w' i).support) : u.val ∈ twWalkVertices (w i) := by
      change u.val ∈ (w i).support
      rw [← hw']
      exact List.mem_map_of_mem h
    exact Set.disjoint_left.mp (L.disjoint (f.injective.ne hij))
      (hSub i (hGet i hu)) (hSub j (hGet j hv))

end Paper2.ExtTW2022
