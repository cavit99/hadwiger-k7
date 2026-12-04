module

public import Paper2.HighTangle.ReceiverCatalogue
public import Paper2.HighTangle.BoundaryAlignment
public import Paper2.HighTangle.ReceiverBoundary
import Paper2.HighTangle.WheelSubdivisionTransfer
import GraphMinor.HP25.Embedding
import GraphMinor.LRPlanarity.PolygonalizationMiddle
import GraphMinor.LRPlanarity.PolygonalizationNeighborhoods
import GraphMinor.LRPlanarity.PolygonalizationRadial
import GraphMinor.LRPlanarity.PolygonalizationTails
import GraphMinor.Surface.SurfaceGraph
import GraphMinor.Surface.PlaneOrientation
import Mathlib.Analysis.Convex.Topology

@[expose] public section

namespace Paper2.HighTangle

open Set Metric SimpleGraph GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface GraphMinor.LRPlanarity

/-- Use the vertex discs and radial tails from polygonalization, choosing
the middle neighbourhoods inside the convex region. All original vertex
points are fixed, and the only boundary contacts are original vertices. -/
theorem polygonalize_receiver_fixed_vertices {n : ℕ} {G : SimpleGraph (Fin n)}
    (drawing : PlaneEmbedding G univ) {B : Set ℂ} (convex : Convex ℝ B)
    (vertexIn : ∀ v, drawing.pt v ∈ B)
    (drawn : drawing.U ⊆ interior B ∪ range drawing.pt) :
    ∃ d : PlaneEmbedding G univ, d.pt = drawing.pt ∧
      d.U ⊆ interior B ∪ range drawing.pt ∧
      ∀ u v, G.Adj u v →
        ∃ pieces : Finset (ℂ × ℂ), d.line u v = ⋃ p ∈ pieces, segment ℝ p.1 p.2 := by
  classical
  let E := {e : Fin n × Fin n // G.Adj e.1 e.2 ∧ e.1 < e.2}
  obtain ⟨r, source, target, middle, hr, discs, data, avoids, disjointMiddles, nonincident⟩ :=
    exists_drawing_middle_arcs drawing
  let endpoint (e : E) (side : Bool) := if side then e.val.1 else e.val.2
  let port (e : E) (side : Bool) := if side then source e else target e
  let radial (e : E) (side : Bool) := segment ℝ (drawing.pt (endpoint e side)) (port e side)
  have end_mem (e : E) (s : Bool) : endpoint e s ∈ ({e.val.1, e.val.2} : Set (Fin n)) := by
    cases s <;> simp [endpoint]
  have portSphere (e : E) (s : Bool) :
      port e s ∈ sphere (drawing.pt (endpoint e s)) (r (endpoint e s)) := by
    cases s
    · exact (data e).2.1
    · exact (data e).1
  have portMiddle (e : E) (s : Bool) : port e s ∈ middle e := by
    cases s
    · exact (data e).2.2.1.right_mem
    · exact (data e).2.2.1.left_mem
  have middleInside (e : E) : middle e ⊆ interior B := by
    intro x hx
    have hU : x ∈ drawing.U := drawing.line_subset_U (mem_univ e.val.1) (mem_univ e.val.2) e.2.1
      ((data e).2.2.2.1 hx)
    rcases drawn hU with h | ⟨v, hv⟩
    · exact h
    · exact (avoids e v (hv.symm ▸ hx)).elim
  have radialInside (e : E) (s : Bool) : radial e s ⊆ interior B ∪ range drawing.pt := by
    rintro x ⟨a, b, ha, hb, hab, rfl⟩
    rcases eq_or_lt_of_le hb with he | hp
    · have ha' : a = 1 := by linarith
      exact Or.inr (by simp [ha', ← he])
    · exact Or.inl (convex.combo_self_interior_mem_interior (vertexIn _) (middleInside e (portMiddle e s))
        ha hp hab)
  have radialDisc (e : E) (s : Bool) :
      radial e s ⊆ closedBall (drawing.pt (endpoint e s)) (r (endpoint e s)) :=
    radial_segment_subset_disc (hr _) (portSphere e s)
  have radialAvoids (e : E) (s : Bool) (v : Fin n)
      (hv : drawing.pt v ∈ radial e s) : v = endpoint e s := by
    by_contra hne
    exact disjoint_left.1 (discs v (endpoint e s) hne)
      (mem_closedBall_self (hr v).le) (radialDisc e s hv)
  have radialMeets (e f : E) (hne : e ≠ f) (s t : Bool) : radial e s ∩ radial f t ⊆
      drawing.pt '' (({e.val.1, e.val.2} : Set (Fin n)) ∩ {f.val.1, f.val.2}) := by
    intro x hx
    by_cases h : endpoint e s = endpoint f t
    · have pn : port e s ≠ port f t := fun eq =>
        disjoint_left.1 (disjointMiddles hne) (portMiddle e s) (eq ▸ portMiddle f t)
      have ht := portSphere f t
      rw [← h] at ht
      have singleton := radial_segments_inter (hr (endpoint e s)) (portSphere e s) ht pn
      have hm : x ∈ segment ℝ (drawing.pt (endpoint e s)) (port e s) ∩
          segment ℝ (drawing.pt (endpoint e s)) (port f t) := by
        simpa only [radial, h] using hx
      exact ⟨endpoint e s, ⟨end_mem e s, h ▸ end_mem f t⟩,
        (mem_singleton_iff.1 (singleton ▸ hm)).symm⟩
    · exact (disjoint_left.1 (discs _ _ h) (radialDisc e s hx.1) (radialDisc f t hx.2)).elim
  have middleRadial (e f : E) (hne : e ≠ f) (s : Bool) : Disjoint (middle e) (radial f s) := by
    have hqM : port f s ∉ middle e := fun hx => disjoint_left.1 (disjointMiddles hne) hx (portMiddle f s)
    have hq := portSphere f s
    change Disjoint (middle e) (segment ℝ (drawing.pt (endpoint f s)) (port f s))
    by_cases hs : e.val.1 = endpoint f s
    · rw [← hs] at hq ⊢
      exact disjoint_middle_radial_segment (hr _) (data e).1 hq (data e).2.2.2.2.1 hqM
    · by_cases ht : e.val.2 = endpoint f s
      · rw [← ht] at hq ⊢
        exact disjoint_middle_radial_segment (hr _) (data e).2.1 hq (data e).2.2.2.2.2 hqM
      · exact (nonincident e _ hs ht).mono_right (radialDisc f s)
  let forbidden (e : E) : Set ℂ := range drawing.pt ∪ ⋃ f : E, ⋃ s : Bool,
    if f = e then ∅ else radial f s
  have forbiddenClosed (e : E) : IsClosed (forbidden e) := by
    apply IsCompact.isClosed
    apply (finite_range drawing.pt).isCompact.union
    apply isCompact_iUnion
    intro f
    apply isCompact_iUnion
    intro s
    split_ifs
    · exact isCompact_empty
    · change IsCompact (segment ℝ _ _)
      rw [segment_eq_image_lineMap]
      exact isCompact_Icc.image AffineMap.lineMap_continuous
  have forbiddenAvoided (e : E) : Disjoint (middle e) (forbidden e) := by
    refine disjoint_left.2 ?_
    rintro x hx (⟨v, rfl⟩ | hf)
    · exact avoids e v hx
    · obtain ⟨f, s, hs⟩ := mem_iUnion₂.1 hf
      by_cases he : f = e
      · simp only [he, ↓reduceIte, mem_empty_iff_false] at hs
      · exact disjoint_left.1 (middleRadial e f (Ne.symm he) s) hx
          (by simpa only [he, ↓reduceIte] using hs)
  obtain ⟨δ, hδ, disjointNbhds⟩ := exists_disjoint_middle_neighborhoods middle forbidden
    (fun e => (data e).2.2.1.isCompact) disjointMiddles forbiddenClosed forbiddenAvoided
  let U (e : E) := thickening (δ e) (middle e) ∩ interior B
  have middleIn (e : E) : middle e ⊆ U e := fun _ hx =>
    ⟨self_subset_thickening (hδ e).1 _ hx, middleInside e hx⟩
  have nearRadial (e f : E) (hne : e ≠ f) (s : Bool) : Disjoint (U e) (radial f s) := by
    refine ((hδ e).2.mono_left inter_subset_left).mono_right ?_
    intro x hx
    exact Or.inr (mem_iUnion₂.2 ⟨f, s, by simpa only [hne.symm, ↓reduceIte] using hx⟩)
  let support (e : E) := radial e true ∪ U e ∪ radial e false
  have supportWithin (e : E) : support e ⊆ interior B ∪ range drawing.pt :=
    union_subset (union_subset (radialInside e true) (inter_subset_right.trans subset_union_left))
      (radialInside e false)
  have supportAvoids (e : E) (v : Fin n) (hv : drawing.pt v ∈ support e) :
      v = e.val.1 ∨ v = e.val.2 := by
    rcases hv with (h | h) | h
    · exact Or.inl (radialAvoids e true v h)
    · exact (disjoint_left.1 (hδ e).2 h.1 (Or.inl (mem_range_self v))).elim
    · exact Or.inr (radialAvoids e false v h)
  have supportMeets (e f : E) (hne : e ≠ f) : support e ∩ support f ⊆
      drawing.pt '' (({e.val.1, e.val.2} : Set (Fin n)) ∩ {f.val.1, f.val.2}) := by
    rintro x ⟨(hx | hx) | hx, (hy | hy) | hy⟩
    · exact radialMeets e f hne true true ⟨hx, hy⟩
    · exact (disjoint_left.1 (nearRadial f e hne.symm true) hy hx).elim
    · exact radialMeets e f hne true false ⟨hx, hy⟩
    · exact (disjoint_left.1 (nearRadial e f hne true) hx hy).elim
    · exact (disjoint_left.1 (disjointNbhds hne) hx.1 hy.1).elim
    · exact (disjoint_left.1 (nearRadial e f hne false) hx hy).elim
    · exact radialMeets e f hne false true ⟨hx, hy⟩
    · exact (disjoint_left.1 (nearRadial f e hne.symm false) hy hx).elim
    · exact radialMeets e f hne false false ⟨hx, hy⟩
  have replacement (e : E) : ∃ L : Set ℂ,
      IsLineWithEnds L (drawing.pt e.val.1) (drawing.pt e.val.2) ∧ L ⊆ support e ∧
      ∃ pieces : Finset (ℂ × ℂ), L = ⋃ p ∈ pieces, segment ℝ p.1 p.2 := by
    obtain ⟨f, hf, hfRange, hf0, hf1⟩ := (data e).2.2.1.exists_arc
    have hfU : range f ⊆ U e := hfRange ▸ middleIn e
    have hUopen : IsOpen (U e) := isOpen_thickening.inter isOpen_interior
    have hne : drawing.pt e.val.1 ≠ drawing.pt e.val.2 := fun eq =>
      e.2.1.ne (drawing.injOn (mem_univ _) (mem_univ _) eq)
    obtain ⟨L, hL, hLsub, pieces, hpieces⟩ := exists_polygonal_arc_with_tails hf.1 hUopen hfU _ _ hne
    refine ⟨L, hL, ?_, pieces, hpieces⟩
    simpa [hf0, hf1, support, radial, endpoint, port, segment_symm ℝ (target e) (drawing.pt e.val.2)]
      using hLsub
  choose L simple within polygonal using replacement
  let index {u v : Fin n} (e : G.Adj u v) : E :=
    let i := templateEdgeIndex e
    ⟨i.val, i.2.2, i.2.1⟩
  have indexSymm {u v : Fin n} (e : G.Adj u v) : index e = index e.symm := by
    apply Subtype.ext
    change (templateEdgeIndex e).val = (templateEdgeIndex e.symm).val
    exact congrArg Subtype.val (templateEdgeIndex_symm e)
  have indexPair {u v : Fin n} (e : G.Adj u v) : s((index e).val.1, (index e).val.2) = s(u, v) :=
    templateEdgeIndex_pair e
  have indexEnds {u v : Fin n} (e : G.Adj u v) :
      ({(index e).val.1, (index e).val.2} : Set (Fin n)) = {u, v} := by
    rcases Sym2.eq_iff.1 (indexPair e) with ⟨a, b⟩ | ⟨a, b⟩
    · rw [a, b]
    · rw [a, b, pair_comm]
  let line (u v : Fin n) := if e : G.Adj u v then L (index e) else ∅
  have edgeLine {u v : Fin n} (e : G.Adj u v) : line u v = L (index e) := by simp [line, e]
  let d : PlaneEmbedding G univ := {
    pt := drawing.pt
    line := line
    finite := drawing.finite
    injOn := drawing.injOn
    line_comm := by
      intro u v
      by_cases e : G.Adj u v
      · rw [edgeLine e, edgeLine e.symm, indexSymm e]
      · have rev : ¬ G.Adj v u := fun h => e h.symm
        simp [line, e, rev]
    isLine := by
      intro u _ v _ e
      rw [edgeLine e]
      rcases Sym2.eq_iff.1 (indexPair e) with ⟨a, b⟩ | ⟨a, b⟩
      · simpa only [a, b] using simple (index e)
      · simpa only [a, b] using (simple (index e)).symm
    inter := by
      intro u _ v _ w _ z _ e f hne x hx
      rw [edgeLine e, edgeLine f] at hx
      have different : index e ≠ index f := by
        intro he
        have pair := congrArg (fun g : E => s(g.val.1, g.val.2)) he
        exact hne ((indexPair e).symm.trans (pair.trans (indexPair f)))
      have meet := supportMeets (index e) (index f) different
        ⟨within (index e) hx.1, within (index f) hx.2⟩
      rwa [indexEnds e, indexEnds f] at meet
    avoid := by
      intro u _ v _ e w _ hw
      rw [edgeLine e] at hw
      have h : w ∈ ({(index e).val.1, (index e).val.2} : Set (Fin n)) :=
        supportAvoids (index e) w (within (index e) hw)
      rwa [indexEnds e] at h }
  refine ⟨d, rfl, ?_, ?_⟩
  · rintro _ (⟨v, _, rfl⟩ | h)
    · exact Or.inr (mem_range_self v)
    · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 h
      obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
      obtain ⟨e, he⟩ := mem_iUnion.1 hv
      change _ ∈ line u v at he
      rw [edgeLine e] at he
      exact supportWithin (index e) (within (index e) he)
  · intro u v e
    change ∃ pieces : Finset (ℂ × ℂ), line u v = ⋃ p ∈ pieces, segment ℝ p.1 p.2
    rw [edgeLine e]
    exact polygonal (index e)

/-- A drawing within a convex disc whose boundary contacts are registered
vertices belongs to the polygonal catalogue at exactly the same slots. -/
theorem receiver_polygonal_registration_of_topological_drawing {n q : ℕ}
    {G : SimpleGraph (Fin n)} {B : Set ℂ} (convex : Convex ℝ B)
    (slot : Fin q → ℂ) (ports : Fin q → Option (Fin n)) (slotIn : ∀ i, slot i ∈ B)
    (drawing : PlaneEmbedding G univ) (drawn : drawing.U ⊆ interior B ∪ range slot)
    (used : ∀ i, slot i ∈ drawing.U → ∃ v, ports i = some v)
    (register : ∀ i v, ports i = some v → drawing.pt v = slot i) :
    HasPolygonalRegistration (interior B ∪ range slot) slot G ports := by
  have posIn (v : Fin n) : drawing.pt v ∈ B := by
    rcases drawn (drawing.pt_mem_U (mem_univ v)) with h | ⟨i, hi⟩
    · exact interior_subset h
    · exact hi ▸ slotIn i
  have covered : drawing.U ⊆ interior B ∪ range drawing.pt := by
    intro x hx
    rcases drawn hx with h | ⟨i, rfl⟩
    · exact Or.inl h
    · obtain ⟨v, hv⟩ := used i hx
      exact Or.inr ⟨v, register i v hv⟩
  obtain ⟨d, same, hd, hpoly⟩ := polygonalize_receiver_fixed_vertices drawing convex posIn covered
  refine ⟨d, hd.trans (union_subset subset_union_left ?_), hpoly, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact drawn (drawing.pt_mem_U (mem_univ v))
  · intro i v hv
    rw [same]
    exact register i v hv

/-- Transport the topological drawing to the convex receiver disc along a
boundary homeomorphism that sends the marked vertices to their slots. -/
theorem receiver_polygonal_registration_of_matched_boundary {n q : ℕ} {G : SimpleGraph (Fin n)}
    {I : Type}
    {A B : Set ℂ} (hA : IsClosedDisc A) (hB : IsClosedDisc B) (convex : Convex ℝ B)
    (drawing : PlaneEmbedding G univ) (slot : Fin q → ℂ) (ports : Fin q → Option (Fin n))
    (mark : I → Fin n) (gate : I → Fin q)
    (registered : ∀ i v, ports i = some v → ∃ j, gate j = i ∧ mark j = v)
    (inside : drawing.U ⊆ interior A ∪ range (fun j => drawing.pt (mark j)))
    (θ : discBd A ≃ₜ discBd B)
    (atSource : ∀ j, drawing.pt (mark j) ∈ discBd A)
    (atTarget : ∀ j, (θ ⟨drawing.pt (mark j), atSource j⟩).val = slot (gate j)) :
    HasPolygonalRegistration (interior B ∪ range slot) slot G ports := by
  have inDisc : drawing.U ⊆ A := by
    apply inside.trans (union_subset interior_subset ?_)
    rintro _ ⟨j, rfl⟩
    exact discBd_subset A (atSource j)
  obtain ⟨f, continuous, injective, maps, boundary⟩ := extend_disc_boundary_homeo hA hB θ
  have frontA : frontier A = discBd A :=
    (GraphMinor.Surface.subBd_eq_frontier A).symm.trans (subBd_eq_discBd_complex hA)
  have frontB : frontier B = discBd B :=
    (GraphMinor.Surface.subBd_eq_frontier B).symm.trans (subBd_eq_discBd_complex hB)
  have interiorMaps : MapsTo f (interior A) (interior B) := by
    intro x hx
    by_contra hn
    have hb : f x ∈ frontier B := ⟨subset_closure (maps (interior_subset hx)), hn⟩
    let z : discBd B := ⟨f x, frontB ▸ hb⟩
    let y := θ.symm z
    have eq : f y.val = f x := (boundary y).trans (congrArg Subtype.val (θ.apply_symm_apply z))
    have hy := injective (discBd_subset A y.property) (interior_subset hx) eq
    have hfront : y.val ∈ frontier A := frontA.symm ▸ y.property
    exact hfront.2 (hy.symm ▸ hx)
  have aligned (j : I) : f (drawing.pt (mark j)) = slot (gate j) :=
    (boundary ⟨drawing.pt (mark j), atSource j⟩).trans (atTarget j)
  obtain ⟨placed, points, image⟩ := plane_drawing_image drawing f (continuous.mono inDisc)
    (injective.mono inDisc)
  have positions (v : Fin n) : placed.pt v ∈ B := by
    rw [points, Function.comp_apply]
    exact maps (inDisc (drawing.pt_mem_U (mem_univ v)))
  have moved {X : Set ℂ} (accept : ∀ j, f (drawing.pt (mark j)) ∈ X) :
      placed.U ⊆ interior B ∪ X := by
    intro x hx
    rw [image] at hx
    obtain ⟨y, hy, rfl⟩ := hx
    rcases inside hy with hi | ⟨j, rfl⟩
    · exact Or.inl (interiorMaps hi)
    · exact Or.inr (accept j)
  have movedVertices : placed.U ⊆ interior B ∪ range placed.pt :=
    moved fun j => ⟨mark j, congrFun points (mark j)⟩
  have movedSlots : placed.U ⊆ interior B ∪ range slot :=
    moved fun j => ⟨gate j, (aligned j).symm⟩
  obtain ⟨d, same, hd, hpoly⟩ := polygonalize_receiver_fixed_vertices placed convex positions movedVertices
  refine ⟨d, hd.trans (union_subset subset_union_left ?_), hpoly, ?_⟩
  · rintro _ ⟨v, rfl⟩
    exact movedSlots (placed.pt_mem_U (mem_univ v))
  · intro i v hv
    obtain ⟨j, hj, hmark⟩ := registered i v hv
    rw [← hmark, ← hj, same, points, Function.comp_apply]
    exact aligned j

/-- Transport the topological drawing from any closed plane disc to the
convex receiver disc. The two circle charts register the same ordered
ports. Unused slots may occur anywhere on the receiver boundary. -/
theorem receiver_polygonal_registration_of_ordered_disc {n q k : ℕ} {G : SimpleGraph (Fin n)}
    {A B : Set ℂ} (hA : IsClosedDisc A) (hB : IsClosedDisc B) (convex : Convex ℝ B)
    (drawing : PlaneEmbedding G univ) (slot : Fin q → ℂ) (ports : Fin q → Option (Fin n))
    (mark : Fin k → Fin n) (gate : Fin k → Fin q)
    (registered : ∀ i v, ports i = some v → ∃ j, gate j = i ∧ mark j = v)
    (inside : drawing.U ⊆ interior A ∪ range (fun j => drawing.pt (mark j)))
    (α : Circle ≃ₜ discBd A) (β : Circle ≃ₜ discBd B) (s t : Fin k → ℝ)
    (hs : StrictMono s) (ht : StrictMono t) (hs₀ : ∀ j, s j ∈ Ioo 0 1)
    (ht₀ : ∀ j, t j ∈ Ioo 0 1)
    (atSource : ∀ j, drawing.pt (mark j) = (α (ee (s j))).val)
    (atTarget : ∀ j, slot (gate j) = (β (ee (t j))).val) :
    HasPolygonalRegistration (interior B ∪ range slot) slot G ports := by
  obtain ⟨σ, _, matchAngles⟩ := circle_match_ordered s t hs ht hs₀ ht₀
  let θ := α.symm.trans (σ.trans β)
  have atBd (j : Fin k) : drawing.pt (mark j) ∈ discBd A := (atSource j).symm ▸ (α (ee (s j))).property
  refine receiver_polygonal_registration_of_matched_boundary hA hB convex drawing slot ports mark gate
    registered inside θ atBd (fun j => ?_)
  have same : (⟨drawing.pt (mark j), atBd j⟩ : discBd A) = α (ee (s j)) := Subtype.ext (atSource j)
  rw [same]
  change (β (σ (α.symm (α (ee (s j)))))).val = slot (gate j)
  rw [α.symm_apply_apply, matchAngles, atTarget]

/-- Use the common cyclic order witnessed by the source marks and the
destination slots. This also applies when there are fewer than three ports. -/
theorem receiver_polygonal_registration_of_cyclic_order {n q : ℕ} {G : SimpleGraph (Fin n)}
    {I : Type} {A B : Set ℂ} (hA : IsClosedDisc A) (hB : IsClosedDisc B) (convex : Convex ℝ B)
    (drawing : PlaneEmbedding G univ) (slot : Fin q → ℂ) (ports : Fin q → Option (Fin n))
    (mark : I ↪ Fin n) (gate : I ↪ Fin q) (distinctSlots : Function.Injective slot)
    (registered : ∀ i v, ports i = some v → ∃ j, gate j = i ∧ mark j = v)
    (inside : drawing.U ⊆ interior A ∪ range (fun j => drawing.pt (mark j)))
    (Ω : CyclicPerm I) (all : Ω.bar = univ) (α : Circle ≃ₜ discBd A) (β : Circle ≃ₜ discBd B)
    (source : AgreesWithOArcHomeo (drawing.pt ∘ mark) Ω (discBd A) α)
    (target : AgreesWithOArcHomeo (slot ∘ gate) Ω (discBd B) β) :
    HasPolygonalRegistration (interior B ∪ range slot) slot G ports := by
  have sourceInj : Function.Injective (drawing.pt ∘ mark) := fun _ _ eq =>
    mark.injective (drawing.injOn (mem_univ _) (mem_univ _) eq)
  obtain ⟨θ, hθ⟩ := receiver_match_society_boundaries source target sourceInj.injOn
    (distinctSlots.comp gate.injective).injOn
  have markIn (i : I) : i ∈ Ω.bar := all.symm ▸ mem_univ i
  exact receiver_polygonal_registration_of_matched_boundary hA hB convex drawing slot ports mark gate
    registered inside θ (fun i => source.1 i (markIn i)) (fun i => hθ i (markIn i))

end Paper2.HighTangle
