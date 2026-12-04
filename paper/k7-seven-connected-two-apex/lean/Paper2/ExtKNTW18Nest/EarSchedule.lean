module

public import Paper2.ExtKNTW18Nest.BandSchedule
public import Paper2.ExtKNTW18Nest.CutGraph
public import Paper2.ExtKNTW18Nest.EarConvexity
import GraphMinor.GM09.Lawns
import GraphMinor.GM09.Section9

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09 Paper2.ExtKNTW18Leaps

variable {V E : Type} {G : Graph V E}

/-- A retained ear follows a genuine subpath of the ring between the
drawn endpoints of the ear. -/
theorem ring_subpath_of_bank (Γ : GraphDrawing G EuclideanPlane)
    {C : Graph V E} (hC : IsGraphCircuit G C) {R c : Set EuclideanPlane} (hR : IsClosedDisc R)
    (hRbd : discBd R = graphDrawingSubgraphU Γ C) (hc : c ⊆ discBd R)
    {x y : EuclideanPlane} (hxy : x ≠ y) (hline : IsLineWithEnds c x y)
    (hfeet : {x, y} ⊆ Γ.drawing.V) :
    ∃ a b : V, ∃ P ≤ C, IsGraphPathWithEnds G P a b ∧
      vertexPt Γ a = x ∧ vertexPt Γ b = y ∧ c = graphDrawingSubgraphU Γ P := by
  obtain ⟨a, ha, hax⟩ := exists_vertexPt_of_mem_V Γ (hfeet (mem_insert _ _))
  obtain ⟨b, hb, hby⟩ := exists_vertexPt_of_mem_V Γ (hfeet (mem_insert_of_mem _ rfl))
  have haC : a ∈ V(C) := mem_vertexSet_of_vertexPt_mem Γ hC.1 ha
    (hax ▸ hRbd ▸ hc hline.left_mem)
  have hbC : b ∈ V(C) := mem_vertexSet_of_vertexPt_mem Γ hC.1 hb
    (hby ▸ hRbd ▸ hc hline.right_mem)
  have hab : a ≠ b := fun h => hxy (hax.trans (h ▸ hby.symm))
  obtain ⟨P, Q, hPC, hQC, hP, hQ, _, _, _, hLP, hLQ, hmeet, hcover⟩ :=
    circuit_two_arcs_drawing Γ hC hR ((subBd_eq_discBd_plane hR).trans hRbd) haC hbC hab
  have hax' : (Γ.iso.vertexEquiv ⟨a, hC.1.vertexSet_mono haC⟩).val = x := by
    simpa only [vertexPt, ha, dite_eq_left] using hax.symm
  have hby' : (Γ.iso.vertexEquiv ⟨b, hC.1.vertexSet_mono hbC⟩).val = y := by
    simpa only [vertexPt, hb, dite_eq_left] using hby.symm
  rw [hax', hby'] at hLP hLQ hmeet
  rcases line_eq_or_eq_of_subset_union hline hLP hLQ hmeet (hcover ▸ hc) with he | he
  · exact ⟨a, b, P, hPC, hP, hax.symm, hby.symm, he⟩
  · exact ⟨a, b, Q, hQC, hQ, hax.symm, hby.symm, he⟩

/-- A path whose vertices are enumerated from end to end and whose
edges join adjacent slots has an edge across every internal gap. -/
theorem path_has_edge_across_each_gap {Q : Graph V E} {q : ℕ} (r : Fin (q + 1) → V)
    (hr : Function.Injective r) (hV : V(Q) = range r)
    (hQ : IsGraphPathWithEnds G Q (r 0) (r (Fin.last q)))
    (hE : ∀ e ∈ E(Q), ∃ k : Fin (q + 1), ∀ v, Q.Inc e v →
      ∃ j, r j = v ∧ (j = k ∨ j.val + 1 = k.val)) :
    ∀ j : Fin q, ∃ e, Q.IsLink e (r j.castSucc) (r j.succ) := by
  intro j
  let S := {v : V | ∃ k : Fin (q + 1), r k = v ∧ k.val ≤ j.val}
  have hcross {a b : V} (W : GraphWalk Q a b) (ha : a ∈ S) (hb : b ∉ S) :
      ∃ e u v, Q.IsLink e u v ∧ u ∈ S ∧ v ∉ S := by
    induction W with
    | nil => exact (hb ha).elim
    | @cons a x b e he W ih =>
      by_cases hx : x ∈ S
      · exact ih hx hb
      · exact ⟨e, a, x, he, ha, hx⟩
  have hfirst : r 0 ∈ S := ⟨0, rfl, Nat.zero_le _⟩
  have hlast : r (Fin.last q) ∉ S := by
    rintro ⟨k, hk, hk'⟩
    rw [hr hk, Fin.val_last] at hk'
    exact j.isLt.not_ge hk'
  obtain ⟨_, W, _, _, _⟩ := hQ
  obtain ⟨e, u, v, he, ⟨a, rfl, ha⟩, hv⟩ := hcross W hfirst hlast
  obtain ⟨b, rfl⟩ := hV ▸ he.right_mem
  have hb : j.val < b.val := Nat.lt_of_not_ge (fun h => hv ⟨b, rfl, h⟩)
  obtain ⟨k, hk⟩ := hE e he.edge_mem
  obtain ⟨a', ha', hka⟩ := hk _ he.inc_left
  obtain ⟨b', hb', hkb⟩ := hk _ he.inc_right
  rw [hr ha'] at hka
  rw [hr hb'] at hkb
  have hab : a.val + 1 = b.val := by
    rcases hka with rfl | hka <;> rcases hkb with rfl | hkb <;> omega
  have haj : a = j.castSucc := Fin.ext (by simpa using (show a.val = j.val by omega))
  have hbj : b = j.succ := Fin.ext (by simpa using (show b.val = j.val + 1 by omega))
  exact ⟨e, haj ▸ hbj ▸ he⟩

/-- A subgraph whose drawing is contained in a closed disc belongs to
the graph assigned to that disc. -/
theorem le_graphInDisc_of_drawing (Γ : GraphDrawing G EuclideanPlane)
    {D : Set EuclideanPlane} (hD : IsClosed D) {P : Graph V E} (hP : P ≤ G)
    (hPD : graphDrawingSubgraphU Γ P ⊆ D) : P ≤ graphInDisc Γ D := by
  refine (Compatible.of_le_le hP (graphInDisc_le Γ D)).le_iff.mpr ⟨?_, ?_⟩
  · intro v hv
    rw [vertexSet_graphInDisc]
    exact ⟨hP.vertexSet_mono hv, (graphDrawingVertexSet_subset_subgraphU_of_mem Γ hv).trans hPD⟩
  · intro e he
    rw [edgeSet_graphInDisc Γ hD]
    exact ⟨hP.edgeSet_mono he, (graphDrawingEdgeSet_subset_subgraphU_of_mem Γ he).trans hPD⟩

/-- Either orientation of a disc band can be used to test whether two
paths with alternating ends intersect. -/
theorem exists_disc_band (Γ : GraphDrawing G EuclideanPlane) (hV : V(G).Finite) (hE : E(G).Finite)
    {L : Set EuclideanPlane} (hL : IsClosedDisc L) {Ω : CyclicPerm V} {ζ : Circle ≃ₜ subBd L}
    (hΩ : Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier L})
    (hag : DrawingAgreesWithOArcHomeo Γ Ω (subBd L) ζ) :
    ∃ T : Society V E, T.G = graphInDisc Γ L ∧ T.Ω = Ω ∧ BandPathsIntersect T := by
  let J := graphInDisc Γ L
  have hJ := graphInDisc_le Γ L
  have hcl := hL.isCompact.isClosed
  have hj (v : V) (hv : v ∈ Ω.bar) : v ∈ V(J) := by
    have hv' := hΩ ▸ hv
    exact ⟨hv'.1, hv'.2.trans hcl.frontier_subset⟩
  let T : Society V E := ⟨J, Ω, hV.subset hJ.vertexSet_mono, hE.subset hJ.edgeSet_mono, hj⟩
  refine ⟨T, rfl, rfl, fun P Q _ _ _ _ hP hQ hc => ?_⟩
  exact nonempty_inter_of_crosses_in_disc hL hag (hP.mono hJ) (hQ.mono hJ)
    ((graphDrawingSubgraphU_mono Γ hP.le).trans (graphInDisc_drawing Γ hcl))
    ((graphDrawingSubgraphU_mono Γ hQ.le).trans (graphInDisc_drawing Γ hcl)) hc

/-- For a contained exterior ear, tightness forbids a chord between
internal new-bank feet that avoids the ear frontier in its interior.
This only uses the single ear, even when other parts of the ring lie
outside the enlarged cut. -/
theorem no_chord_in_contained_ear (Γ : GraphDrawing G EuclideanPlane)
    {D R L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (hR : IsClosedDisc R) (hLR : L ⊆ R) (hn : IsNormal Γ D)
    {C P Q : Graph V E} (hC : C ≤ G) (hP : P ≤ G)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hc : c ⊆ discBd R)
    (hcP : c = graphDrawingSubgraphU Γ P)
    (hconv : ∀ {J : Graph V E} {u v : V}, IsGraphPathWithEnds G J u v → u ≠ v →
      V(J) ∩ V(C) = {u, v} → Disjoint E(J) E(C) → graphDrawingSubgraphU Γ J ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ J) → False)
    {u v : V} (hQ : IsGraphPathWithEnds (graphInDisc Γ L) Q u v) (huv : u ≠ v)
    (hu : vertexPt Γ u ∈ c \ {x, y}) (hv : vertexPt Γ v ∈ c \ {x, y})
    (hclean : ∀ w ∈ V(Q) \ {u, v}, vertexPt Γ w ∉ frontier L) :
    ¬ Disjoint E(Q) E(P) := by
  intro hQP
  have hQG := hQ.le.trans (graphInDisc_le Γ L)
  have hdrawL := (graphDrawingSubgraphU_mono Γ hQ.le).trans (graphInDisc_drawing Γ H.disc.isCompact.isClosed)
  have hinted {w : V} (hw : w ∈ V(Q) \ {u, v}) : vertexPt Γ w ∈ interior L := by
    have hwL := hdrawL (vertexPt_mem_subgraphU Γ hw.1 hQG)
    by_contra h
    exact hclean w hw (H.disc.isCompact.isClosed.frontier_eq ▸ ⟨hwL, h⟩)
  have hdisV : Disjoint V(Q) V(graphInDisc Γ D) := by
    refine Set.disjoint_left.mpr fun w hw hwd => ?_
    have hpt := hwd.2 ((mem_vertexSet_iff Γ hwd.1).mpr rfl)
    by_cases hw' : w ∈ ({u, v} : Set V)
    · rcases hw' with rfl | rfl
      · exact Set.disjoint_left.mp H.disjoint_open hu hpt
      · exact Set.disjoint_left.mp H.disjoint_open hv hpt
    · exact Set.disjoint_left.mp H.disjoint_interior (hinted ⟨hw, hw'⟩) hpt
  have hdis := disjoint_drawing_of_disjoint_inside_vertices Γ H.disc₀ hn hQG hdisV
  have huC : u ∈ V(C) :=
    mem_vertexSet_of_vertexPt_mem Γ hC (hQG.vertexSet_mono hQ.left_mem) (hbd ▸ hc hu.1)
  have hvC : v ∈ V(C) :=
    mem_vertexSet_of_vertexPt_mem Γ hC (hQG.vertexSet_mono hQ.right_mem) (hbd ▸ hc hv.1)
  apply hconv (hQ.mono (graphInDisc_le Γ L)) huv _ _ (hdrawL.trans hLR) hdis
  · ext w
    constructor
    · rintro ⟨hw, hwC⟩
      by_contra hn'
      have hr := interior_mono hLR (hinted ⟨hw, hn'⟩)
      rw [interior_eq_discInt_plane hR] at hr
      exact hr.2 (hbd.symm ▸ vertexPt_mem_subgraphU Γ hwC hC)
    · rintro (rfl | rfl)
      · exact ⟨hQ.left_mem, huC⟩
      · exact ⟨hQ.right_mem, hvC⟩
  · refine Set.disjoint_left.mpr fun e heQ heC => ?_
    have heG := hQG.edgeSet_mono heQ
    obtain ⟨z, hz⟩ := (graphDrawingEdgeSet_mem Γ heG).2.2.1.isConnected.nonempty
    have hzQ := graphDrawingEdgeSet_subset_subgraphU_of_mem Γ heQ hz
    have hzR : z ∈ discBd R := hbd.symm ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem Γ heC hz
    have hzL : z ∈ discBd L := by
      have hL : z ∉ interior L := by
        intro h
        have hr := interior_mono hLR h
        rw [interior_eq_discInt_plane hR] at hr
        exact hr.2 hzR
      exact frontier_eq_discBd_plane H.disc ▸ H.disc.isCompact.isClosed.frontier_eq.symm ▸
        ⟨hdrawL hzQ, hL⟩
    have hzc := (H.bdL ▸ hzL : z ∈ A ∪ c).resolve_left fun hzA =>
      Set.disjoint_left.mp hdis (discBd_subset _ (H.A_subset hzA)) hzQ
    rcases mem_subgraphU_cases Γ hP (hcP ▸ hzc) with ⟨w, hw, rfl⟩ | ⟨f, hf, hzf, _⟩
    · exact edgeSet_disjoint_V Γ heG hz (vertexPt_mem_V Γ (hP.vertexSet_mono hw))
    · exact Set.disjoint_left.mp hQP heQ
        ((eq_of_mem_edgeSet Γ heG (hP.edgeSet_mono hf) hz hzf).symm ▸ hf)

/-- Tightness supplies the two-vertex schedule for a single contained
ear once its two banks are enumerated in their boundary order. -/
theorem schedule_contained_ear (Γ : GraphDrawing G EuclideanPlane)
    {D R L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (hR : IsClosedDisc R) (hLR : L ⊆ R) (hn : IsNormal Γ D)
    {C P : Graph V E} (hC : C ≤ G) (hP : P ≤ G)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hc : c ⊆ discBd R)
    (hcP : c = graphDrawingSubgraphU Γ P)
    (hconv : ∀ {J : Graph V E} {u v : V}, IsGraphPathWithEnds G J u v → u ≠ v →
      V(J) ∩ V(C) = {u, v} → Disjoint E(J) E(C) → graphDrawingSubgraphU Γ J ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ J) → False)
    {T : Society V E} (hT : BandPathsIntersect T) (hTG : T.G = graphInDisc Γ L)
    (hTbar : T.Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier L})
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r) (hbar : T.Ω.bar = range s ∪ range r)
    (hfirst : s 0 = r 0) (hlast : s (Fin.last p) = r (Fin.last q))
    (hcommon : ∀ j k, s j = r k → (j = 0 ∧ k = 0) ∨ (j = Fin.last p ∧ k = Fin.last q))
    (hcross₁ : ∀ {j k a b}, j ≠ 0 → j ≠ Fin.last q → k ≠ 0 → k ≠ Fin.last q → j < k → b < a →
      Disjoint ({r j, s a} : Set V) {r k, s b} → T.Ω.Crosses (r j) (s a) (r k) (s b))
    (hcross₂ : ∀ {j a b c}, j ≠ 0 → j ≠ Fin.last q → a < b → b < c →
      Disjoint ({s a, s c} : Set V) {r j, s b} → T.Ω.Crosses (s a) (s c) (r j) (s b))
    (hRV : V(P) = range r)
    (hends : ({vertexPt Γ (r 0), vertexPt Γ (r (Fin.last q))} : Set EuclideanPlane) = {x, y})
    (hRE : ∀ e ∈ E(P), ∃ k : Fin (q + 1), ∀ v, T.G.Inc e v →
      ∃ j, r j = v ∧ (j = k ∨ j.val + 1 = k.val)) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (a : BoundaryArcs V q),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧ a.CoversEdges T.G ∧
      (∀ k, k ∈ a.slots (r k)) ∧
      (∀ j k, j ≤ b k → (∀ k' < k, b k' ≤ j) → k ∈ a.slots (s j)) ∧
      (∀ k, (a.traversers V(T.G) k).ncard ≤ 2) ∧
      a.traversers V(T.G) (Fin.last q) = ∅ ∧
      ∀ i, i ≠ Fin.last q → b i = 0 ∨
        ∃ j Q, j ≠ 0 ∧ j ≠ Fin.last q ∧ j ≤ i ∧ IsGraphPathWithEnds T.G Q (r j) (s (b i)) ∧
          V(Q) ⊆ (V(T.G) \ T.Ω.bar) ∪ {r j, s (b i)} ∧ Disjoint E(Q) E(P) := by
  have hTG' : T.G ≤ G := hTG ▸ graphInDisc_le Γ _
  have hPT : P ≤ T.G := hTG ▸ le_graphInDisc_of_drawing Γ H.disc.isCompact.isClosed hP
    (hcP ▸ H.c_subset_L)
  apply band_schedule_of_no_bank_chord hT s r hs hr hbar hfirst hlast hcommon hcross₁ hcross₂
    hPT hRV.subset hRE
  intro Q j k hj₀ hjlast hk₀ hklast hjk hQ hQV
  have hpoint (l : Fin (q + 1)) (hl₀ : l ≠ 0) (hlast : l ≠ Fin.last q) :
      vertexPt Γ (r l) ∈ c \ {x, y} := by
    have hm (m : Fin (q + 1)) : r m ∈ V(P) := hRV.symm ▸ mem_range_self m
    have hinj : Function.Injective fun m => vertexPt Γ (r m) :=
      fun _ _ h => hr (vertexPt_injOn Γ (hP.vertexSet_mono (hm _)) (hP.vertexSet_mono (hm _)) h)
    refine ⟨hcP ▸ vertexPt_mem_subgraphU Γ (hm l) hP, ?_⟩
    intro hl
    rcases (show vertexPt Γ (r l) ∈ {vertexPt Γ (r 0), vertexPt Γ (r (Fin.last q))}
      from hends.symm ▸ hl) with he | he
    · exact hl₀ (hinj he)
    · exact hlast (hinj he)
  apply no_chord_in_contained_ear Γ H hR hLR hn hC hP hbd hc hcP hconv
    (hTG ▸ hQ) (hr.ne hjk) (hpoint j hj₀ hjlast) (hpoint k hk₀ hklast)
  rintro w ⟨hw, hwend⟩ hz
  have hwG := hTG'.vertexSet_mono (hQ.le.vertexSet_mono hw)
  have hwb : w ∈ T.Ω.bar := hTbar.symm ▸
    ⟨hwG, fun _ h => (mem_vertexSet_iff Γ hwG).mp h ▸ hz⟩
  exact hwend ((hQV hw).resolve_left fun h => h.2 hwb)

/-- Tightness of a ring supplies the chord exclusion for scheduling an
actual retained ear, including ears whose discs extend beyond the ring. -/
theorem schedule_retained_ear (Γ : GraphDrawing G EuclideanPlane)
    {ι : Type*} {D R : Set EuclideanPlane} {I : Set ι}
    {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hnD : IsNormal Γ D) (hRc : R ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd R)
    {i : ι} (hi : i ∈ I) {C P : Graph V E} (hC : C ≤ G) (hP : P ≤ G)
    (hbd : discBd R = graphDrawingSubgraphU Γ C) (hcP : c i = graphDrawingSubgraphU Γ P)
    (hconv : ∀ {Q : Graph V E} {a b : V}, IsGraphPathWithEnds G Q a b → a ≠ b →
      V(Q) ∩ V(C) = {a, b} → Disjoint E(Q) E(C) → graphDrawingSubgraphU Γ Q ⊆ R →
      Disjoint D (graphDrawingSubgraphU Γ Q) → False)
    {T : Society V E} (hT : BandPathsIntersect T) (hTG : T.G = graphInDisc Γ (L i))
    (hTbar : T.Ω.bar = {v ∈ V(G) | graphDrawingVertexSet Γ v ⊆ frontier (L i)})
    {p q : ℕ} (s : Fin (p + 1) → V) (r : Fin (q + 1) → V)
    (hs : Function.Injective s) (hr : Function.Injective r) (hbar : T.Ω.bar = range s ∪ range r)
    (hfirst : s 0 = r 0) (hlast : s (Fin.last p) = r (Fin.last q))
    (hcommon : ∀ j k, s j = r k → (j = 0 ∧ k = 0) ∨ (j = Fin.last p ∧ k = Fin.last q))
    (hcross₁ : ∀ {j k a b}, j ≠ 0 → j ≠ Fin.last q → k ≠ 0 → k ≠ Fin.last q → j < k → b < a →
      Disjoint ({r j, s a} : Set V) {r k, s b} → T.Ω.Crosses (r j) (s a) (r k) (s b))
    (hcross₂ : ∀ {j a b c}, j ≠ 0 → j ≠ Fin.last q → a < b → b < c →
      Disjoint ({s a, s c} : Set V) {r j, s b} → T.Ω.Crosses (s a) (s c) (r j) (s b))
    (hRV : V(P) = range r)
    (hends : ({vertexPt Γ (r 0), vertexPt Γ (r (Fin.last q))} : Set EuclideanPlane) = {x i, y i})
    (hRE : ∀ e ∈ E(P), ∃ k : Fin (q + 1), ∀ v, T.G.Inc e v →
      ∃ j, r j = v ∧ (j = k ∨ j.val + 1 = k.val)) :
    ∃ (b : Fin (q + 1) → Fin (p + 1)) (a : BoundaryArcs V q),
      Monotone b ∧ b (Fin.last q) = Fin.last p ∧ a.CoversEdges T.G ∧
      (∀ k, k ∈ a.slots (r k)) ∧
      (∀ j k, j ≤ b k → (∀ k' < k, b k' ≤ j) → k ∈ a.slots (s j)) ∧
      (∀ k, (a.traversers V(T.G) k).ncard ≤ 2) ∧
      a.traversers V(T.G) (Fin.last q) = ∅ ∧
      ∀ i, i ≠ Fin.last q → b i = 0 ∨
        ∃ j Q, j ≠ 0 ∧ j ≠ Fin.last q ∧ j ≤ i ∧ IsGraphPathWithEnds T.G Q (r j) (s (b i)) ∧
          V(Q) ⊆ (V(T.G) \ T.Ω.bar) ∪ {r j, s (b i)} ∧ Disjoint E(Q) E(P) := by
  have H := F.ear i hi
  have hTG' : T.G ≤ G := hTG ▸ graphInDisc_le Γ _
  have hPT : P ≤ T.G := hTG ▸ le_graphInDisc_of_drawing Γ H.disc.isCompact.isClosed hP
    (hcP ▸ H.c_subset_L)
  apply band_schedule_of_no_bank_chord hT s r hs hr hbar hfirst hlast hcommon hcross₁ hcross₂
    hPT hRV.subset hRE
  intro Q j k hj₀ hjlast hk₀ hklast hjk hQ hQV
  have hpoint (l : Fin (q + 1)) (hl₀ : l ≠ 0) (hlast : l ≠ Fin.last q) :
      vertexPt Γ (r l) ∈ c i \ {x i, y i} := by
    have hm : r l ∈ V(P) := hRV.symm ▸ mem_range_self l
    refine ⟨hcP ▸ vertexPt_mem_subgraphU Γ hm hP, ?_⟩
    intro hl
    rcases (show vertexPt Γ (r l) ∈ {vertexPt Γ (r 0), vertexPt Γ (r (Fin.last q))}
      from hends.symm ▸ hl) with h | h
    · exact hl₀ (hr (vertexPt_injOn Γ (hP.vertexSet_mono hm)
        (hP.vertexSet_mono (hRV.symm ▸ mem_range_self 0)) h))
    · exact hlast (hr (vertexPt_injOn Γ (hP.vertexSet_mono hm)
        (hP.vertexSet_mono (hRV.symm ▸ mem_range_self (Fin.last q))) h))
  have hj := hpoint j hj₀ hjlast
  have hk := hpoint k hk₀ hklast
  have hQL : graphDrawingSubgraphU Γ Q ⊆ L i :=
    (graphDrawingSubgraphU_mono Γ hQ.le).trans (hTG ▸ graphInDisc_drawing Γ H.disc.isCompact.isClosed)
  apply no_chord_in_retained_ear Γ F hD hR hnD hRc hc hi hC hP hbd hcP hconv
    (hQ.mono hTG') (hr.ne hjk) hj hk.1 hQL
  intro v hv hvD
  have hvG := (hQ.le.trans hTG').vertexSet_mono hv
  have hvL := hQL (vertexPt_mem_subgraphU Γ hv (hQ.le.trans hTG'))
  have hvA : vertexPt Γ v ∈ A i := H.L_inter ▸ ⟨hvL, hvD⟩
  have hvF : vertexPt Γ v ∈ frontier (L i) :=
    (frontier_eq_discBd_plane H.disc).symm ▸ H.bdL ▸ Or.inl hvA
  have hvbar : v ∈ T.Ω.bar := by
    rw [hTbar]
    exact ⟨hvG, fun _ hz => (mem_vertexSet_iff Γ hvG).mp hz ▸ hvF⟩
  rcases hQV hv with h | (rfl | rfl)
  · exact h.2 hvbar
  · exact Set.disjoint_left.mp H.disjoint_open hj hvD
  · exact Set.disjoint_left.mp H.disjoint_open hk hvD

end Paper2.ExtKNTW18Nest
