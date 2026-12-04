module

public import Paper2.ExtKNTW18Nest.WeightedEar

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps
open BoundaryArcs

variable {V E : Type} {N : Neighborhood V E} {S U : Society V E}

private theorem extend_bank_arcs {q : ℕ} {B : Graph V E}
    (c : BoundaryArcs V q) (hzero : c.traversers V(B) (Fin.last q) = ∅) (tail : ℕ) :
    ∃ c' : BoundaryArcs V (q + tail),
      (∀ v ∈ V(B), ∀ i, i ∈ c.slots v → bankIndex tail i ∈ c'.slots v) ∧
      (∀ j (hj : j.val < q), c'.traversers V(B) j ⊆ c.traversers V(B) ⟨j.val, by omega⟩) ∧
      ∀ j, q ≤ j.val → c'.traversers V(B) j = ∅ := by
  let c' : BoundaryArcs V (q + tail) := ⟨bankIndex tail ∘ c.first, bankIndex tail ∘ c.last⟩
  have hstraight {v : V} (hv : v ∈ V(B)) : c.first v ≤ c.last v := by
    by_contra h
    have hwrap : v ∈ c.traversers V(B) (Fin.last q) := ⟨hv, by
      rw [BoundaryArcs.gaps, arcGaps, ite_eq_right h]
      exact Or.inl (Fin.le_last _)⟩
    exact (hzero ▸ hwrap : v ∈ (∅ : Set V)).elim
  refine ⟨c', ?_, ?_, ?_⟩
  · intro v hv i hi
    rw [BoundaryArcs.slots, arcSlots, ite_eq_left (hstraight hv)] at hi
    rw [BoundaryArcs.slots, arcSlots, ite_eq_left (show c'.first v ≤ c'.last v from hstraight hv)]
    exact ⟨hi.1, hi.2⟩
  · intro j hj v hv
    have hg := hv.2
    rw [BoundaryArcs.gaps, arcGaps, ite_eq_left (show c'.first v ≤ c'.last v from hstraight hv.1)] at hg
    refine ⟨hv.1, ?_⟩
    rw [BoundaryArcs.gaps, arcGaps, ite_eq_left (hstraight hv.1)]
    exact ⟨hg.1, hg.2⟩
  · intro j hj
    rw [eq_empty_iff_forall_notMem]
    rintro v ⟨hv, hg⟩
    rw [BoundaryArcs.gaps, arcGaps, ite_eq_left (show c'.first v ≤ c'.last v from hstraight hv)] at hg
    have hg' : j.val < (c.last v).val := hg.2
    have := (c.last v).isLt
    omega

/-- The internal splice charge uses the old gap selected by the band
frontier, clamped to the gap before the last old port. The other gaps
inherit the load of the corresponding gap on the unchanged bank. -/
theorem splice_ordered_band_with_exact_charge {p q : ℕ} (hp : 0 < p) (tail : ℕ)
    {G A B : Graph V E} (hA : A ≤ G) (hB : B ≤ G) (hG : subgraphUnion G A B = G)
    (t : Fin (p + tail + 1) → V) (w : Fin (q + tail + 1) → V)
    (hout : ∀ (i : Fin (p + tail + 1)) (j : Fin (q + tail + 1)),
      p ≤ i.val → j.val = q + (i.val - p) → t i = w j)
    (hrootA : range t ⊆ V(A)) (hrootB : ∀ i : Fin (q + 1), w (bankIndex tail i) ∈ V(B))
    (hinterface : V(A) ∩ V(B) ⊆ range (t ∘ bankIndex tail))
    (a : BoundaryArcs V (p + tail)) (ha : a.CoversEdges A) (hat : ∀ i, i ∈ a.slots (t i))
    (b : Fin (q + 1) → Fin (p + 1)) (hb : Monotone b) (he : b (Fin.last q) = Fin.last p)
    (c : BoundaryArcs V q) (hc : c.CoversEdges B)
    (hcr : ∀ i : Fin (q + 1), i ∈ c.slots (w (bankIndex tail i)))
    (hcs : ∀ (j : Fin (p + 1)) (i : Fin (q + 1)), j ≤ b i →
      (∀ k < i, b k ≤ j) → i ∈ c.slots (t (bankIndex tail j)))
    (hcload : ∀ i, (c.traversers V(B) i).ncard ≤ 2)
    (hzero : c.traversers V(B) (Fin.last q) = ∅) (hfin : V(G).Finite) :
    ∃ (g : Fin (q + tail + 1) → Fin (p + tail + 1)) (d : BoundaryArcs V (q + tail)),
      d.CoversEdges G ∧ (∀ i, i ∈ d.slots (w i)) ∧
      (∀ i (hi : i.val < q), (g i).val = min (b ⟨i.val, by omega⟩).val (p - 1) ∧
        (d.traversers V(G) i).ncard ≤ (a.traversers V(A) (g i)).ncard + 2) ∧
      ∀ i, q ≤ i.val → (g i).val = p + (i.val - q) ∧
        (d.traversers V(G) i).ncard ≤ (a.traversers V(A) (g i)).ncard := by
  obtain ⟨f, g, hfg, hg₁, hg₂, htail, hports⟩ := exists_band_reindex hp tail b hb he
  obtain ⟨c', hc'₁, hc'₂, hc'₃⟩ := extend_bank_arcs c hzero tail
  have hc' : c'.CoversEdges B := by
    intro e he'
    obtain ⟨i, hi⟩ := hc e he'
    exact ⟨bankIndex tail i, fun v hv => hc'₁ v hv.vertex_mem i (hi v hv)⟩
  obtain ⟨d, hd, hda, hdc, hg⟩ := a.splice c' hA hB hG hfg ha hc' (by
    intro v hv
    obtain ⟨j, rfl⟩ := hinterface hv
    obtain ⟨i, hi, h₁, h₂⟩ := hports j
    have hij : f (bankIndex tail j) = bankIndex tail i := Fin.ext hi
    exact ⟨bankIndex tail j, hat _, hij.symm ▸ hc'₁ _ hv.2 i (hcs j i h₁ h₂)⟩)
  have hfinA : V(A).Finite := hfin.subset hA.vertexSet_mono
  have hfinB : V(B).Finite := hfin.subset hB.vertexSet_mono
  have hsize (i : Fin (q + tail + 1)) :
      (d.traversers V(G) i).ncard ≤
        (a.traversers V(A) (g i)).ncard + (c'.traversers V(B) i).ncard :=
    (ncard_le_ncard (hg i) ((hfinA.subset fun _ h => h.1).union (hfinB.subset fun _ h => h.1))).trans
      (ncard_union_le _ _)
  refine ⟨g, d, hd, ?_, ?_, ?_⟩
  · intro j
    by_cases hj : j.val ≤ q
    · let i : Fin (q + 1) := ⟨j.val, Nat.lt_succ_of_le hj⟩
      have heq : bankIndex tail i = j := Fin.ext rfl
      rw [← heq]
      exact hdc _ (hrootB i) (hc'₁ _ (hrootB i) i (hcr i))
    · let i : Fin (p + tail + 1) := ⟨p + (j.val - q), by have := j.isLt; omega⟩
      have hi : p ≤ i.val := by simp [i]
      have hfj : (f i).val = j.val := by
        rw [htail i hi]
        change q + (p + (j.val - q) - p) = j.val
        omega
      have hw : t i = w j := hout i j hi (by change j.val = q + (p + (j.val - q) - p); omega)
      rw [← hw, ← Fin.ext hfj]
      exact hda _ (hrootA (mem_range_self i)) ⟨i, hat i, rfl⟩
  · intro i hi
    refine ⟨hg₁ i hi, ?_⟩
    have hcSize := ncard_le_ncard (hc'₂ i hi) (hfinB.subset fun _ h => h.1)
    exact (hsize i).trans (Nat.add_le_add_left (hcSize.trans (hcload _)) _)
  · intro i hi
    refine ⟨hg₂ i hi, ?_⟩
    simpa only [hc'₃ i hi, ncard_empty, Nat.add_zero] using hsize i

/-- Ring edges retained anywhere in a cut, whether on its frontier or
in its interior. -/
def retainedRingEdges (P : Presentation N) {s : ℕ}
    (C : Fin s → Graph V E) (D : Set EuclideanPlane) : Set E :=
  {e | (∃ j, e ∈ E(C j)) ∧ graphDrawingEdgeSet P.Γ e ⊆ D}

/-- The total number of distinct retained ring edges. -/
noncomputable def retainedRingScore (P : Presentation N) {s : ℕ}
    (C : Fin s → Graph V E) (D : Set EuclideanPlane) : ℕ :=
  (retainedRingEdges P C D).ncard

private theorem retainedRingEdges_subset (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} (hC : ∀ j, C j ≤ N.G) (D : Set EuclideanPlane) :
    retainedRingEdges P C D ⊆ E(N.G) := by
  rintro e ⟨⟨j, hj⟩, _⟩
  exact (hC j).edgeSet_mono hj

theorem retainedRingScore_mono (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} (hC : ∀ j, C j ≤ N.G)
    {D D' : Set EuclideanPlane} (hDD' : D ⊆ D') :
    retainedRingScore P C D ≤ retainedRingScore P C D' :=
  ncard_le_ncard (fun _ h => ⟨h.1, h.2.trans hDD'⟩)
    (N.finite_E.subset (retainedRingEdges_subset P hC D'))

/-- Any expansion that captures a new ring edge strictly raises the
retained-ring score. -/
theorem retainedRingScore_lt_of_new_edge (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} (hC : ∀ j, C j ≤ N.G)
    {D D' : Set EuclideanPlane} (hDD' : D ⊆ D')
    {i : Fin s} {e : E} (he : e ∈ E(C i)) (heD : ¬ graphDrawingEdgeSet P.Γ e ⊆ D)
    (heD' : graphDrawingEdgeSet P.Γ e ⊆ D') :
    retainedRingScore P C D < retainedRingScore P C D' := by
  refine ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨fun _ h => ⟨h.1, h.2.trans hDD'⟩, ?_⟩)
    (N.finite_E.subset (retainedRingEdges_subset P hC D'))
  intro heq
  have he' : e ∈ retainedRingEdges P C D' := ⟨⟨i, he⟩, heD'⟩
  exact heD ((heq.symm ▸ he' : e ∈ retainedRingEdges P C D).2)

/-- Under expansion, capturing a new drawn edge strictly enlarges the
actual core, since it cannot already belong to the undrawn core. -/
theorem coreInDisc_lt_of_new_drawn_edge (hcomp : S.IsComposition U N) (P : Presentation N)
    {D D' : Set EuclideanPlane} (hD : IsClosed D) (hD' : IsClosed D') (hDD' : D ⊆ D')
    {e : E} (he : e ∈ E(N.G)) (heD : ¬ graphDrawingEdgeSet P.Γ e ⊆ D)
    (heD' : graphDrawingEdgeSet P.Γ e ⊆ D') :
    coreInDisc S U P D < coreInDisc S U P D' := by
  have hU := hcomp.1.1.1
  have hN := hcomp.1.1.2.1
  have hmem (K : Set EuclideanPlane) (hK : IsClosed K) :
      e ∈ E(coreInDisc S U P K) ↔ graphDrawingEdgeSet P.Γ e ⊆ K := by
    rw [coreInDisc, edgeSet_subgraphUnion hU ((graphInDisc_le P.Γ K).trans hN),
      edgeSet_graphInDisc P.Γ hK]
    exact ⟨fun h => (h.resolve_left (fun heU => Set.disjoint_left.mp hcomp.1.1.2.2.2.2 heU he)).2,
      fun h => Or.inr ⟨he, h⟩⟩
  refine lt_of_le_of_ne (coreInDisc_mono hcomp P hD hD' hDD') ?_
  intro heq
  exact heD ((hmem D hD).mp (heq.symm ▸ (hmem D' hD').mpr heD'))

/-- The retained-ring score reaches a maximum among compatible cuts. -/
theorem WeightedCut.exists_maximal_retained {P : Presentation N} {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane} (hC : ∀ j, C j ≤ N.G)
    (h : Nonempty (WeightedCut S U P C R d)) :
    ∃ W : WeightedCut S U P C R d,
      ∀ W' : WeightedCut S U P C R d, retainedRingScore P C W'.disc ≤ retainedRingScore P C W.disc := by
  let f (W : WeightedCut S U P C R d) := retainedRingScore P C W.disc
  have hf : (f '' univ).Finite := (finite_Iic E(N.G).ncard).subset (by
    rintro _ ⟨W, _, rfl⟩
    exact ncard_le_ncard (retainedRingEdges_subset P hC W.disc) N.finite_E)
  obtain ⟨W, hW⟩ := hf.exists_maximalFor' f univ (by obtain ⟨W⟩ := h; exact ⟨W, mem_univ W⟩)
  exact ⟨W, fun W' => le_of_not_gt fun hl => hl.not_ge (hW.le_of_le (mem_univ W') hl.le)⟩

/-- Close the maximisation once the first missing ring always admits
an improvement in retained edges. -/
theorem WeightedCut.restore_of_retained_improvement (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀) {s d : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : N.IsNest P C) (hstart : Nonempty (WeightedCut S U P C R d))
    (himprove : ∀ (W : WeightedCut S U P C R d) (i : Fin s),
      (∀ j < i, graphDrawingSubgraphU P.Γ (C j) ⊆ W.disc) →
      ¬ graphDrawingSubgraphU P.Γ (C i) ⊆ W.disc →
      ∃ W' : WeightedCut S U P C R d, retainedRingScore P C W.disc < retainedRingScore P C W'.disc) :
    ∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧
      T.HasLinearDecompositionOfDepthLE (2 * (d + 2 * s)) := by
  obtain ⟨W, hW⟩ := WeightedCut.exists_maximal_retained (fun j => (hC.1 j).1) hstart
  apply W.restore hcomp hinner hC
  by_contra! h
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min
    {j : Fin s | ¬ graphDrawingSubgraphU P.Γ (C j) ⊆ W.disc} h
  have hprior (j : Fin s) (hj : j < i) : graphDrawingSubgraphU P.Γ (C j) ⊆ W.disc := by
    by_contra hmiss
    exact hmin j hmiss hj
  obtain ⟨W', hlt⟩ := himprove W i hprior hi
  exact (hW W').not_gt hlt

/-- Along the open new bank, adding one member of a retained ear family
has the same local effect as adding the whole family. -/
theorem retained_ear_agrees_near_single_bank {ι : Type*} {D R : Set EuclideanPlane}
    {I : Set ι} {c L A B : ι → Set EuclideanPlane} {x y : ι → EuclideanPlane}
    (F : EarFamily D I c L A B x y) (hD : IsClosedDisc D) (hR : IsClosedDisc R)
    (hRc : R ⊆ D ∪ ⋃ j ∈ I, L j) (hc : ∀ j ∈ I, c j ⊆ discBd R)
    {i : ι} (hi : i ∈ I) {z : EuclideanPlane} (hz : z ∈ c i \ {x i, y i}) :
    ∃ U, IsOpen U ∧ z ∈ U ∧ U ∩ (D ∪ L i) = U ∩ R := by
  obtain ⟨U, hU, hzU, hUR⟩ := ear_agrees_with_ring_near_bank F hD hR hRc hc hi hz
  obtain ⟨O, hO, hzO, hOL⟩ := F.exists_nhds_subset hD hi (F.not_mem_others hi hz)
  refine ⟨U ∩ O, hU.inter hO, ⟨hzU, hzO⟩, ?_⟩
  ext w
  constructor
  · rintro ⟨hw, hwD | hwL⟩
    · exact ⟨hw, (hUR ▸ (show w ∈ U ∩ (D ∪ ⋃ j ∈ I, L j) from ⟨hw.1, Or.inl hwD⟩)).2⟩
    · exact ⟨hw, (hUR ▸ (show w ∈ U ∩ (D ∪ ⋃ j ∈ I, L j) from
        ⟨hw.1, EarFamily.L_subset_union hi hwL⟩)).2⟩
  · rintro ⟨hw, hwR⟩
    exact ⟨hw, Or.inr (hOL ⟨hw.2, (hUR.symm ▸ (show w ∈ U ∩ R from ⟨hw.1, hwR⟩)).2⟩)⟩

/-- A gap on the unchanged bank inherits its old budget because each
of its old frontier edges is disjoint from the added ear. -/
theorem retained_ear_unchanged_budget (P : Presentation N)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ i, C i ≤ N.G)
    {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (hfeet : {x, y} ⊆ P.Γ.drawing.V)
    {p q tail : ℕ} (t : Fin (p + tail + 1) → V) (w : Fin (q + tail + 1) → V)
    (hfirst : t 0 = w 0)
    (hout : ∀ (i : Fin (p + tail + 1)) (j : Fin (q + tail + 1)),
      p ≤ i.val → j.val = q + (i.val - p) → t i = w j)
    (hbank : ∀ (k : Fin (p + tail + 1)) e, p ≤ k.val →
      N.G.IsLink e (t k) (t (k + 1)) → graphDrawingEdgeSet P.Γ e ⊆ frontier D →
      graphDrawingEdgeSet P.Γ e ⊆ B)
    (a : BoundaryArcs V (p + tail))
    (hgap : ∀ k, (a.traversers V(coreInDisc S U P D) k).ncard ≤
      d + 2 * ringWeight P C R D s(t k, t (k + 1)))
    (j : Fin (q + tail + 1)) (k : Fin (p + tail + 1))
    (hj : q ≤ j.val) (hk : k.val = p + (j.val - q)) :
    (a.traversers V(coreInDisc S U P D) k).ncard ≤
      d + 2 * ringWeight P C R (D ∪ L) s(w j, w (j + 1)) := by
  have hstay : ringWeight P C R D s(t k, t (k + 1)) ≤ ringWeight P C R (D ∪ L) s(t k, t (k + 1)) := by
    apply ringWeight_le_of_disjoint_edges P hC H.disc.isCompact.isClosed
    intro e he heF
    refine Set.disjoint_left.mpr fun z hz hzL => ?_
    have hzA : z ∈ A := H.L_inter ▸ ⟨hzL, H.disc₀.isCompact.isClosed.frontier_subset (heF hz)⟩
    exact edgeSet_disjoint_V P.Γ he.edge_mem hz (hfeet (H.inter ▸ ⟨hzA, hbank k e (by omega) he heF hz⟩))
  rw [← matching_tail_pairs t w hfirst hout hj hk]
  exact (hgap k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hstay) d)

/-- A scheduled retained ear raises the retained-ring score once the
selected old gaps have spare budget. All other old-bank gaps may have
higher weight, since the new cut does not inherit their loads. -/
theorem weighted_splice_of_retained_ear (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, C j ≤ N.G) (hdisj : Pairwise fun j k => Disjoint V(C j) V(C k))
    {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (hinnerD : P.Δ₀ ⊆ D) (houter : D ∪ L ⊆ P.Δ) (hn : IsNormal P.Γ D)
    {i : Fin s} (hR : IsClosedDisc (R i)) (hbd : discBd (R i) = graphDrawingSubgraphU P.Γ (C i))
    (hcR : c ⊆ discBd (R i)) (hfeet : {x, y} ⊆ P.Γ.drawing.V)
    (hlocal : ∀ z ∈ c \ {x, y}, ∃ O, IsOpen O ∧ z ∈ O ∧ O ∩ (D ∪ L) = O ∩ R i)
    {p q tail : ℕ} (hp : 0 < p) (hq : 0 < q)
    (t : Fin (p + tail + 1) → V) (w : Fin (q + tail + 1) → V)
    (hold : range (t ∘ bankIndex tail) = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ A})
    (ht : range t ⊆ V(coreInDisc S U P D))
    (hout : ∀ (j : Fin (p + tail + 1)) (k : Fin (q + tail + 1)),
      p ≤ j.val → k.val = q + (j.val - p) → t j = w k)
    (haNew : ∀ j : Fin (q + 1), w (bankIndex tail j) ∈ V(graphInDisc P.Γ L))
    (hnew : ∀ j : Fin (q + tail + 1), j.val < q →
      ∃ e, (C i).IsLink e (w j) (w (j + 1)) ∧ graphDrawingEdgeSet P.Γ e ⊆ c)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd (D ∪ L)}
    (hφ : IsClockwiseDiscHomeo (D ∪ L) φ)
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier (D ∪ L)})
    (hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd (D ∪ L)) φ)
    (hw : Function.Injective w) (hwRange : range w = Ω.bar) (hclock : Ω.IsClockwiseSeq (List.ofFn w))
    (a : BoundaryArcs V (p + tail)) (ha : a.CoversEdges (coreInDisc S U P D))
    (hat : ∀ j, j ∈ a.slots (t j))
    (b : Fin (q + 1) → Fin (p + 1)) (hb : Monotone b) (hbLast : b (Fin.last q) = Fin.last p)
    (cL : BoundaryArcs V q) (hcover : cL.CoversEdges (graphInDisc P.Γ L))
    (hroot : ∀ j : Fin (q + 1), j ∈ cL.slots (w (bankIndex tail j)))
    (hport : ∀ (j : Fin (p + 1)) k, j ≤ b k → (∀ l < k, b l ≤ j) →
      k ∈ cL.slots (t (bankIndex tail j)))
    (hload : ∀ j, (cL.traversers V(graphInDisc P.Γ L) j).ncard ≤ 2)
    (hzero : cL.traversers V(graphInDisc P.Γ L) (Fin.last q) = ∅)
    (hselected : ∀ (j : Fin q) (k : Fin (p + tail + 1)),
      k.val = min (b j.castSucc).val (p - 1) →
      (a.traversers V(coreInDisc S U P D) k).ncard ≤ d + 2 * i.val)
    (hunchanged : ∀ (j : Fin (q + tail + 1)) (k : Fin (p + tail + 1)),
      q ≤ j.val → k.val = p + (j.val - q) →
      (a.traversers V(coreInDisc S U P D) k).ncard ≤
        d + 2 * ringWeight P C R (D ∪ L) s(w j, w (j + 1))) :
    ∃ W : WeightedCut S U P C R d, W.disc = D ∪ L ∧
      coreInDisc S U P D < coreInDisc S U P W.disc ∧
      retainedRingScore P C D < retainedRingScore P C W.disc := by
  have hnR := normal_of_circuit_boundary P.Γ (hC i) hR hbd
  have hnL := normal_of_ear P.Γ H hR hn hnR hcR hfeet
  have hDL : D ∩ L = A := inter_comm D L ▸ H.L_inter
  obtain ⟨_, _, hnUL⟩ := union_normal_discs_along_bank P.Γ H.disc₀ H.disc H.lineA H.ne hDL
    ((frontier_eq_discBd_plane H.disc₀).symm ▸ H.A_subset)
    (by rw [frontier_eq_discBd_plane H.disc, H.bdL]; exact subset_union_left)
    hfeet hn hnL
  have hD₀ := coreInDisc_le hcomp P D
  have hL₀ := (graphInDisc_le P.Γ L).trans hcomp.1.1.2.1
  have hU := coreInDisc_le hcomp P (D ∪ L)
  have hG := coreInDisc_union hcomp P H.disc₀ hn H.disc.isCompact.isClosed
  have hdU := hG.symm ▸ le_subgraphUnion_left hD₀ hL₀
  have hlU := hG.symm ▸ le_subgraphUnion_right hD₀ hL₀
  have hUU : subgraphUnion (coreInDisc S U P (D ∪ L)) (coreInDisc S U P D) (graphInDisc P.Γ L) =
      coreInDisc S U P (D ∪ L) := by
    apply (Compatible.of_le_le ((subgraphUnion_le hdU hlU).trans hU) hU).ext
    · rw [vertexSet_subgraphUnion, hG, vertexSet_subgraphUnion]
    · rw [edgeSet_subgraphUnion hdU hlU, hG, edgeSet_subgraphUnion hD₀ hL₀]
  have hinterface := vertex_of_band_intersection hcomp P hinner (L := L) hinnerD
  rw [hDL, ← hold] at hinterface
  obtain ⟨g, a', ha', haroot, htrans, htail⟩ :=
    splice_ordered_band_with_exact_charge hp tail hdU hlU hUU t w hout ht haNew hinterface
      a ha hat b hb hbLast cL hcover hroot hport hload hzero (S.finite_V.subset hU.vertexSet_mono)
  have hnewPair j (hj : j.val < q) :
      s(w j, w (j + 1)) ∈ ringBoundaryPairs P (D ∪ L) (R i) (C i) := by
    obtain ⟨e, he, hec⟩ := hnew j hj
    have hstep : j < j + 1 := by
      have hval : j.val + 1 < q + tail + 1 := by omega
      change j.val < (j + 1).val
      rw [Fin.val_add_one_of_lt' hval]
      exact Nat.lt_succ_self _
    refine ⟨w j, w (j + 1), e, hw.ne hstep.ne, rfl, he, ?_, ?_⟩
    · rw [frontier_eq_discBd_plane H.discW, H.bdW]
      exact hec.trans subset_union_right
    · intro z hz
      exact hlocal z ⟨hec hz, fun hz' => edgeSet_disjoint_V P.Γ ((hC i).edgeSet_mono he.edge_mem) hz (hfeet hz')⟩
  let W : WeightedCut S U P C R d :=
    ⟨D ∪ L, H.discW, hinnerD.trans subset_union_left, houter, hnUL,
      Ω, hΩ, φ, hφ, hag, q + tail, w, hw, hwRange, hclock, a', ha', haroot, by
      intro j
      by_cases hj : j.val < q
      · obtain ⟨hgj, hbound⟩ := htrans j hj
        rw [ringWeight_eq_of_mem P hdisj (hnewPair j hj)]
        let k : Fin q := ⟨j.val, hj⟩
        have hlow := hselected k (g j) hgj
        omega
      · have hj' := Nat.le_of_not_gt hj
        obtain ⟨hgj, hbound⟩ := htail j hj'
        exact hbound.trans (hunchanged j (g j) hj' hgj)⟩
  obtain ⟨e, he, hec⟩ := hnew 0 hq
  have heN := (hC i).edgeSet_mono he.edge_mem
  have heD : ¬ graphDrawingEdgeSet P.Γ e ⊆ D := by
    intro h
    obtain ⟨z, hz⟩ := (graphDrawingEdgeSet_mem P.Γ heN).2.2.1.isConnected.nonempty
    exact Set.disjoint_left.mp H.disjoint_open
      ⟨hec hz, fun hz' => edgeSet_disjoint_V P.Γ heN hz (hfeet hz')⟩ (h hz)
  have heU : graphDrawingEdgeSet P.Γ e ⊆ D ∪ L := hec.trans (H.c_subset_L.trans subset_union_right)
  exact ⟨W, rfl,
    coreInDisc_lt_of_new_drawn_edge hcomp P H.disc₀.isCompact.isClosed H.discW.isCompact.isClosed
      subset_union_left heN heD heU,
    retainedRingScore_lt_of_new_edge P hC subset_union_left he.edge_mem heD heU⟩

end Paper2.ExtKNTW18Nest
