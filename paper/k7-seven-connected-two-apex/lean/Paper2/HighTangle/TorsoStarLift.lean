module

public import Paper2.HighTangle.PlaneShortStar
public import Paper2.HighTangle.FacialCycleLift
public import Paper2.HighTangle.TorsoNeighbourhood
import GraphMinor.HP25.SplitTools
import GraphMinor.Surface.Fan

@[expose] public section

namespace Paper2.HighTangle

open GraphMinor.HP25 GraphMinor.Surface Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem induced_drawing_meets_removed_line_only_at_end (d : PlaneEmbedding G univ)
    {R : Set V} {u v : V} (e : G.Adj u v) (hu : u ∉ R) {z : ℂ}
    (hZ : z ∈ (induced_plane_drawing d R).U) (hz : z ∈ d.line u v) : z = d.pt v := by
  rcases hZ with ⟨a, _, rfl⟩ | hZ
  · rcases d.avoid _ (mem_univ _) _ (mem_univ _) e a.val (mem_univ _) hz with he | he
    · exact (hu (he ▸ a.2)).elim
    · exact congrArg d.pt he
  · obtain ⟨a, _, ha⟩ := mem_iUnion₂.1 hZ
    obtain ⟨b, _, hb⟩ := mem_iUnion₂.1 ha
    obtain ⟨f, hf⟩ := mem_iUnion.1 hb
    have en : s(u, v) ≠ s(a.val, b.val) := by
      intro eg
      exact hu ((Sym2.eq_iff.1 eg).elim (fun h => h.1.symm ▸ a.2) (fun h => h.1.symm ▸ b.2))
    obtain ⟨w, ⟨hw, hw'⟩, he⟩ := d.inter _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
      _ (mem_univ _) e f en ⟨hz, hf⟩
    have hwR : w ∈ R := hw'.elim (fun h => h.symm ▸ a.2) (fun h => h.symm ▸ b.2)
    exact he.symm.trans (congrArg d.pt (hw.resolve_left (fun h => hu (h ▸ hwR))))

/-- A bounded facial cycle of one induced component survives putting the
deleted vertices back, provided its open face contains none of them. -/
theorem bounded_face_of_induced_component (d : PlaneEmbedding G univ) (hconn : G.Connected)
    {R D : Set V} (hsep : ∀ u ∈ R, ∀ v ∉ R, G.Adj u v → v ∈ D)
    {L : List R} (hL : IsCycleList (G.induce R) L) {q : Set ℂ}
    (hq : q ∈ (induced_plane_drawing d R).faces)
    (hfront : frontier q = (induced_plane_drawing d R).cycleImage L) (hqB : Bornology.IsBounded q)
    (hD : ∀ v ∈ D, d.pt v ∉ q) : q ∈ d.faces := by
  let b := induced_plane_drawing d R
  let C := L.map Subtype.val
  obtain ⟨hC, htrace⟩ := induced_cycle_image d R hL
  have hfr : frontier q = d.cycleImage C := hfront.trans htrace
  let J := isJordanParts (d.isOArc_cycleImage hC (fun _ _ => mem_univ _)).some
  have heq := b.eq_inner_of_frontier J hq (htrace ▸ b.cycleImage_subset_U hL (fun _ _ => mem_univ _)) hfr hqB
  rw [heq]
  refine face_of_cycle_side_without_incident_edge d hconn hC J.isOpen_inner J.isConnected_inner
    J.isOpen_outer J.disjoint J.union_eq ?_
  intro u hu v e
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hu
  by_cases hv : v ∈ R
  · have hl : d.line a.val v ⊆ b.U := b.line_subset_U (u := a) (v := ⟨v, hv⟩)
      (mem_univ _) (mem_univ _) e
    exact Set.disjoint_left.2 fun _ h h' => (b.isOpen_of_mem_faces hq).2.2 (heq.symm ▸ h') (hl h)
  · let A := d.line a.val v \ {d.pt a.val}
    have haC : d.pt a.val ∈ d.cycleImage C := d.pt_mem_cycleImage hC (fun _ _ => mem_univ _) hu
    have hL : IsLineWithEnds (d.line a.val v) (d.pt a.val) (d.pt v) :=
      d.isLine a.val (mem_univ _) v (mem_univ _) e
    have hp : IsPreconnected A := hL.isPreconnected_diff_left
    have hsub : A ⊆ (d.cycleImage C)ᶜ := by
      rintro z ⟨hz, hza⟩ hCz
      obtain ⟨⟨s, t⟩, hm, hzst⟩ := mem_iUnion₂.1 hCz
      have hsC : s ∈ C := (List.of_mem_zip hm).1
      have htC : t ∈ C := List.mem_rotate.1 (List.of_mem_zip hm).2
      have hs : s ∈ R := by obtain ⟨w, _, rfl⟩ := List.mem_map.1 hsC; exact w.2
      have ht : t ∈ R := by obtain ⟨w, _, rfl⟩ := List.mem_map.1 htC; exact w.2
      have hne : s(a.val, v) ≠ s(s, t) := fun h =>
        hv ((Sym2.eq_iff.1 h).elim (fun he => he.2.symm ▸ ht) (fun he => he.2.symm ▸ hs))
      obtain ⟨p, ⟨hp₁, hp₂⟩, hpt⟩ := d.inter _ (mem_univ _) _ (mem_univ _) _ (mem_univ _)
        _ (mem_univ _) e (hC.2.2 (s, t) hm) hne ⟨hz, hzst⟩
      rcases hp₁ with he | he
      · exact hza (hpt.symm.trans (congrArg d.pt he))
      · exact hv (he ▸ hp₂.elim (fun h => h.symm ▸ hs) (fun h => h.symm ▸ ht))
    have hvA : d.pt v ∈ A := ⟨hL.right_mem,
      fun he => e.ne.symm (d.injOn (mem_univ _) (mem_univ _) he)⟩
    rcases IsPreconnected.subset_or_subset J.isOpen_inner J.isOpen_outer J.disjoint
      (J.union_eq.symm ▸ hsub) hp with hi | ho
    · exact (hD v (hsep _ a.2 v hv e) (heq.symm ▸ hi hvA)).elim
    · refine Set.disjoint_left.2 fun z hz hzI => ?_
      have hzA : z ∈ A := ⟨hz, fun he => (J.inner_subset_compl hzI) (he.symm ▸ haC)⟩
      exact Set.disjoint_left.1 J.disjoint hzI (ho hzA)

private theorem lift_anchored_cycle {R : Set V} {marks : Set R}
    (T : AnchoredTorso (G.induce R) marks) {u : T.Vertex} (C : T.graph.Walk u u) (hC : C.IsCycle)
    (hkeep : ∀ v ∈ C.support, (G.induce R).neighborSet (T.anchor v) ⊆ range T.anchor) :
    ∃ P : G.Walk (T.anchor u).val (T.anchor u).val,
      P.IsCycle ∧ P.length = C.length ∧ P.support = C.support.map (fun v => (T.anchor v).val) := by
  let a := T.anchor.trans (Function.Embedding.subtype R)
  let L := G.comap a
  have hl : ∀ e, e ∈ C.edges → e ∈ L.edgeSet := by
    intro e he
    induction e using Sym2.inductionOn with
    | hf x y =>
      have hx : x ∈ C.support := Walk.mem_support_iff_exists_mem_edges.2
        (Or.inr ⟨_, he, Sym2.mem_mk_left _ _⟩)
      have hxy := T.graph.mem_edgeSet.1 (C.edges_subset_edgeSet he)
      have hn : T.anchor y ∈ T.anchor '' T.graph.neighborSet x := ⟨y, hxy, rfl⟩
      rw [T.neighbourhood_of_retained_neighbours x (hkeep x hx)] at hn
      exact L.mem_edgeSet.2 hn
  let f : L →g G := ⟨a, fun e => e⟩
  refine ⟨(C.transfer L hl).map f, ((Walk.isCycle_transfer hl).2 hC).map a.injective, ?_, ?_⟩
  · exact (Walk.length_map f (C.transfer L hl)).trans (Walk.length_transfer C hl)
  · exact (Walk.support_map f (C.transfer L hl)).trans (congrArg (List.map f) (Walk.support_transfer C hl))

/-- Lift a bounded torso star across the anchored contraction and put the
deleted vertices back. The five old faces and their rim stay literal. -/
theorem lifts_short_closed_star_with_cavity (d : PlaneEmbedding G univ) (hconn : G.Connected)
    {R D : Set V} {marks : Set R} (hR : (G.induce R).Connected)
    (hsep : ∀ u ∈ R, ∀ v ∉ R, G.Adj u v → v ∈ D)
    (T : AnchoredTorso (G.induce R) marks)
    (P : PlaneMinor (induced_plane_drawing d R) T.model) {x : T.Vertex}
    (S : ShortClosedStar P.drawing x)
    (hcav : inner (P.drawing.cycleImage S.rim) ∈
      (induced_plane_drawing P.drawing ({x}ᶜ : Set T.Vertex)).faces)
    (hcentre : P.drawing.pt x ∈ inner (P.drawing.cycleImage S.rim))
    (hkeep : ∀ i u, u ∈ (S.cycle i).support → (G.induce R).neighborSet (T.anchor u) ⊆ range T.anchor)
    (hdeleted : ∀ a ∈ D, ∀ i, P.pointMap (d.pt a) ∉ (S.face i).val)
    (hneigh : ∀ a ∈ D, ¬ G.Adj (T.anchor x).val a) :
    ∃ L : ShortClosedStar d (T.anchor x).val, L.vertices ⊆ R ∧
      inner (d.cycleImage L.rim) ∈ (induced_plane_drawing d ({(T.anchor x).val}ᶜ : Set V)).faces ∧
        d.pt (T.anchor x).val ∈ inner (d.cycleImage L.rim) := by
  classical
  let b := induced_plane_drawing d R
  let a := T.anchor.trans (Function.Embedding.subtype R)
  let B := P.drawing
  let Delta := ⋃ i, closure (S.face i).val
  have unit (i : Fin 5) (u : T.Vertex) (hu : u ∈ (S.cycle i).support.dropLast) :
      T.model.bag u = {T.anchor u} :=
    T.singleton_of_retained_neighbours u (hkeep i u (List.mem_of_mem_dropLast hu))
  have keep (i : Fin 5) (u : T.Vertex) (hu : u ∈ (S.cycle i).support.dropLast) :
      (G.induce R).neighborSet (T.anchor u) ⊆ range T.anchor :=
    hkeep i u (List.mem_of_mem_dropLast hu)
  have pullFace (i : Fin 5) := P.lifts_literal_facial_cycle_bounded hR T.anchor T.anchored
    (cycle_list_of_walk (S.cycle i) (S.simpleCycle i)) (unit i) (keep i) T.retainsEdges
    (S.face i).2.1 (S.boundary i)
  have faces (i : Fin 5) : ∃ q ∈ b.faces,
      frontier q = b.cycleImage ((S.cycle i).support.dropLast.map T.anchor) ∧
        P.pointMap '' q = (S.face i).val ∧ Bornology.IsBounded q := by
    obtain ⟨_, q, hq, hf, hi, hb⟩ := pullFace i
    exact ⟨q, hq, hf, hi, hb.2 (S.disc.isCompact.isBounded.subset
      (fun _ hz => mem_iUnion.2 ⟨i, subset_closure hz⟩))⟩
  choose q hq hfq hiq hbq using faces
  choose C hC hlen hsupport using fun i => lift_anchored_cycle T (S.cycle i) (S.simpleCycle i) (hkeep i)
  have faceCycle (i : Fin 5) : (C i).support.dropLast = (S.cycle i).support.dropLast.map a := by
    rw [hsupport i, ← List.map_dropLast]
    rfl
  have protection (i : Fin 5) := P.protects_literal_cycle T.anchor T.anchored
    (cycle_list_of_walk (S.cycle i) (S.simpleCycle i)) (unit i) (keep i)
  have liftCycle (i : Fin 5) : IsCycleList (G.induce R) ((S.cycle i).support.dropLast.map T.anchor) :=
    (protection i).1
  have sameCycle (i : Fin 5) : b.cycleImage ((S.cycle i).support.dropLast.map T.anchor) =
      d.cycleImage (C i).support.dropLast := by
    rw [faceCycle i]
    change b.cycleImage ((S.cycle i).support.dropLast.map T.anchor) =
      d.cycleImage ((S.cycle i).support.dropLast.map (Subtype.val ∘ T.anchor))
    rw [← List.map_map]
    exact (induced_cycle_image d R (liftCycle i)).2
  have qFace (i : Fin 5) : q i ∈ d.faces :=
    bounded_face_of_induced_component d hconn hsep (liftCycle i) (hq i) (hfq i) (hbq i)
      (fun z hz hin => hdeleted z hz i (hiq i ▸ mem_image_of_mem _ hin))
  have qFront (i : Fin 5) : frontier (q i) = d.cycleImage (C i).support.dropLast :=
    (hfq i).trans (sameCycle i)
  let Z := ⋃ i, closure (q i)
  have imageClosed (i : Fin 5) : P.pointMap '' closure (q i) = closure ((S.face i).val) := by
    rw [← hiq i]
    exact (image_closure_subset_closure_image P.continuous).antisymm
      (closure_minimal (image_mono subset_closure)
        ((Metric.isCompact_of_isClosed_isBounded isClosed_closure (hbq i).closure).image P.continuous).isClosed)
  have imageZ : P.pointMap '' Z = Delta := by simp only [Z, Delta, image_iUnion, imageClosed]
  have singleZ (z : ℂ) (hz : z ∈ Z) (w : ℂ) (hzw : P.pointMap z = P.pointMap w) : z = w := by
    obtain ⟨i, hi⟩ := mem_iUnion.1 hz
    rw [closure_eq_self_union_frontier] at hi
    apply P.single z ?_ w hzw
    rcases hi with hi | hi
    · rintro ⟨_, u, _, v, _, e, hzL⟩
      exact (b.isOpen_of_mem_faces (hq i)).2.2 hi (b.line_subset_U (mem_univ _) (mem_univ _) e hzL)
    · exact (protection i).2.2.1 z (hfq i ▸ hi)
  have keepRim (u : T.Vertex) (hu : u ∈ S.rim) :
      (G.induce R).neighborSet (T.anchor u) ⊆ range T.anchor := by
    have hpt := B.pt_mem_cycleImage S.rim_cycle (fun _ _ => mem_univ _) hu
    have hZ : B.pt u ∈ Delta := discBd_subset _ (S.rim_boundary.symm ▸ hpt)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hZ
    rw [closure_eq_self_union_frontier] at hi
    have hfront := hi.resolve_left (fun hz =>
      (B.isOpen_of_mem_faces (S.face i).2.1).2.2 hz (B.pt_mem_U (mem_univ _)))
    exact keep i u ((pt_mem_cycleImage_iff B (S.cycle i) (S.simpleCycle i) u).1 (S.boundary i ▸ hfront))
  obtain ⟨hr, himgR, hprotect, _⟩ := P.protects_literal_cycle T.anchor T.anchored S.rim_cycle
    (fun u hu => T.singleton_of_retained_neighbours u (keepRim u hu)) keepRim
  let rim := (S.rim.map T.anchor).map Subtype.val
  obtain ⟨hrim, htrace⟩ := induced_cycle_image d R hr
  let Q := d.cycleImage rim
  let Q' := B.cycleImage S.rim
  let JO := d.isOArc_cycleImage hrim (fun _ _ => mem_univ _)
  let JO' := B.isOArc_cycleImage S.rim_cycle (fun _ _ => mem_univ _)
  let J := isJordanParts JO.some
  let J' := isJordanParts JO'.some
  have hmap : P.pointMap '' Q = Q' := by
    change P.pointMap '' d.cycleImage rim = _
    rw [← htrace]
    exact himgR
  have hsides := sides_preserved_by_plane_quotient J J' P.continuous P.surjective hmap
    (fun z hz w he => P.single z (hprotect z (htrace.symm ▸ hz)) w he)
  have targetDisc : Delta = closedInner Q' := eq_closedInner_of_discBd JO' S.disc S.rim_boundary
  have hmapDisc : P.pointMap '' closedInner Q = Delta := by
    change P.pointMap '' (inner Q ∪ Q) = Delta
    rw [image_union, hsides.1, hmap, targetDisc]
    rfl
  have hZ : Z = closedInner Q := by
    ext z
    constructor
    · intro hz
      have himage : P.pointMap z ∈ P.pointMap '' closedInner Q :=
        hmapDisc.symm ▸ (imageZ ▸ mem_image_of_mem _ hz)
      obtain ⟨w, hw, hwz⟩ := himage
      exact (singleZ z hz w hwz.symm).symm ▸ hw
    · intro hz
      have himage : P.pointMap z ∈ P.pointMap '' Z := imageZ.symm ▸ (hmapDisc ▸ mem_image_of_mem _ hz)
      obtain ⟨w, hw, hwz⟩ := himage
      exact (singleZ w hw z hwz) ▸ hw
  have hxP : P.pointMap (d.pt (a x)) = B.pt x := (P.points x (T.anchor x) (T.anchored x)).symm
  have hxInner : d.pt (a x) ∈ GraphMinor.Surface.inner Q := by
    have himg : B.pt x ∈ P.pointMap '' GraphMinor.Surface.inner Q := hsides.1.symm ▸ hcentre
    obtain ⟨z, hz, hzP⟩ := himg
    have hzZ : z ∈ Z := hZ.symm ▸ (show z ∈ closedInner Q from Or.inl hz)
    exact singleZ z hzZ _ (hzP.trans hxP.symm) ▸ hz
  have onFace (i : Fin 5) : d.pt (a x) ∈ frontier (q i) := by
    rw [qFront i, pt_mem_cycleImage_iff d (C i) (hC i)]
    rw [← (C i).support_dropLast (hC i).not_nil]
    exact (C i).dropLast.start_mem_support
  let I := {p : Set ℂ // p ∈ d.faces ∧ d.pt (a x) ∈ frontier p}
  let f (i : Fin 5) : I := ⟨q i, qFace i, onFace i⟩
  have hbij : Function.Bijective f := by
    constructor
    · intro i j he
      have hqeq : q i = q j := congrArg Subtype.val he
      exact S.face.injective (Subtype.ext ((hiq i).symm.trans (hqeq ▸ hiq j)))
    · intro p
      obtain ⟨z, hzI, hzp⟩ := mem_closure_iff.1 (frontier_subset_closure p.2.2) _ J.isOpen_inner hxInner
      have hzZ : z ∈ Z := hZ.symm ▸ (show z ∈ closedInner Q from Or.inl hzI)
      obtain ⟨i, hzi⟩ := mem_iUnion.1 hzZ
      rw [closure_eq_self_union_frontier, qFront i] at hzi
      have hqU := d.cycleImage_subset_U (cycle_list_of_walk (C i) (hC i)) (fun _ _ => mem_univ _)
      exact ⟨i, Subtype.ext (d.eq_of_mem_faces (qFace i) p.2.1
        (hzi.resolve_right (fun h => (d.isOpen_of_mem_faces p.2.1).2.2 hzp (hqU h))) hzp)⟩
  have hNeighbours : Subtype.val '' (G.induce R).neighborSet (T.anchor x) = G.neighborSet (a x) := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact hv
    · intro hu
      have huR : u ∈ R := by
        by_contra h
        exact hneigh u (hsep _ (T.anchor x).2 u h hu) hu
      exact ⟨⟨u, huR⟩, hu, rfl⟩
  have hd : degree G (a x) = 5 := by
    unfold Paper2.degree
    rw [← hNeighbours, ncard_image_of_injective _ Subtype.val_injective,
      ← T.neighbourhood_of_retained_neighbours x (hkeep 0 x (S.cycle 0).start_mem_support),
      ncard_image_of_injective _ T.anchor.injective]
    exact S.degree_eq
  obtain ⟨hDisc, hRim⟩ := isClosedDisc_closedInner JO
  have hZDisc : IsClosedDisc Z := hZ.symm ▸ hDisc
  have hZRim : discBd Z = Q := by rw [hZ]; exact hRim
  let L : ShortClosedStar d (a x) := ⟨hd, Equiv.ofBijective f hbij, C, hC,
    fun i => (hlen i).trans_le (S.short i), qFront, hZDisc, rim, hrim, hZRim⟩
  have hLR : L.vertices ⊆ R := by
    rintro v (rfl | hv | hv)
    · exact (T.anchor x).2
    · obtain ⟨w, _, rfl⟩ := hNeighbours.symm ▸ hv
      exact w.2
    · obtain ⟨i, hi⟩ := mem_iUnion.1 hv
      change v ∈ (C i).support at hi
      rw [hsupport i] at hi
      obtain ⟨w, _, rfl⟩ := List.mem_map.1 hi
      exact (T.anchor w).2
  refine ⟨L, hLR, ?_, hxInner⟩
  let old := induced_plane_drawing d ({a x}ᶜ : Set V)
  let new := induced_plane_drawing B ({x}ᶜ : Set T.Vertex)
  have noDraw : GraphMinor.Surface.inner Q ⊆ old.Uᶜ := by
    intro z hz hzU
    have hnew : P.pointMap z ∈ GraphMinor.Surface.inner Q' := hsides.1 ▸ ⟨z, hz, rfl⟩
    have hzZ : z ∈ Z := hZ.symm ▸ (show z ∈ closedInner Q from Or.inl hz)
    obtain ⟨i, hi⟩ := mem_iUnion.1 hzZ
    rw [closure_eq_self_union_frontier] at hi
    have hzC : z ∈ b.cycleImage ((S.cycle i).support.dropLast.map T.anchor) := by
      apply hfq i ▸ hi.resolve_left (fun hzq => ?_)
      have hsub : old.U ⊆ d.U := by
        rintro w (⟨v, _, rfl⟩ | hw)
        · exact d.pt_mem_U (mem_univ v.val)
        · obtain ⟨u, _, hu⟩ := mem_iUnion₂.1 hw
          obtain ⟨v, _, hv⟩ := mem_iUnion₂.1 hu
          obtain ⟨e, he⟩ := mem_iUnion.1 hv
          exact d.line_subset_U (mem_univ u.val) (mem_univ v.val) e he
      exact (d.isOpen_of_mem_faces (qFace i)).2.2 hzq (hsub hzU)
    obtain ⟨edge, he, hzL⟩ := mem_iUnion₂.1 hzC
    have zip : ((S.cycle i).support.dropLast.map T.anchor).zip
        (((S.cycle i).support.dropLast.map T.anchor).rotate 1) =
        ((S.cycle i).support.dropLast.zip ((S.cycle i).support.dropLast.rotate 1)).map
          (Prod.map T.anchor T.anchor) := by simp only [← List.map_rotate, List.zip_map]
    rw [zip] at he
    obtain ⟨⟨u, v⟩, huv, rfl⟩ := List.mem_map.1 he
    have e := (cycle_list_of_walk (S.cycle i) (S.simpleCycle i)).2.2 (u, v) huv
    have hl := (protection i).2.2.2 u (List.of_mem_zip huv).1 v e
    have bad (hy : P.pointMap z ∈ new.U) := (new.isOpen_of_mem_faces hcav).2.2 hnew hy
    by_cases hu : u = x
    · subst u
      have hzx := induced_drawing_meets_removed_line_only_at_end d hl.1
        (show a x ∉ ({a x}ᶜ : Set V) by simp) hzU hzL
      rw [hzx] at bad
      change P.pointMap (d.pt (a v)) ∈ new.U → False at bad
      rw [← show B.pt v = P.pointMap (d.pt (a v)) from P.points v (T.anchor v) (T.anchored v)] at bad
      exact bad (new.pt_mem_U (u := ⟨v, e.ne.symm⟩) (mem_univ _))
    · by_cases hv : v = x
      · subst v
        have hzx := induced_drawing_meets_removed_line_only_at_end d hl.1.symm
          (show a x ∉ ({a x}ᶜ : Set V) by simp) hzU (d.line_comm _ _ ▸ hzL)
        rw [hzx] at bad
        change P.pointMap (d.pt (a u)) ∈ new.U → False at bad
        rw [← show B.pt u = P.pointMap (d.pt (a u)) from P.points u (T.anchor u) (T.anchored u)] at bad
        exact bad (new.pt_mem_U (u := ⟨u, e.ne⟩) (mem_univ _))
      · exact bad (new.line_subset_U (u := ⟨u, hu⟩) (v := ⟨v, hv⟩) (mem_univ _) (mem_univ _) e
          (hl.2.symm ▸ mem_image_of_mem _ hzL))
  refine old.mem_faces_of_frontier J.isOpen_inner J.isConnected_inner noDraw ?_
  rw [J.frontier_inner]
  intro z hz
  obtain ⟨⟨u, v⟩, hp, hl⟩ := mem_iUnion₂.1 hz
  have hu : u ∈ rim := (List.of_mem_zip hp).1
  have hv : v ∈ rim := List.mem_rotate.1 (List.of_mem_zip hp).2
  have away {w : V} (hw : w ∈ rim) : w ∉ ({a x} : Set V) := by
    intro hw'
    have h := d.pt_mem_cycleImage hrim (fun _ _ => mem_univ _) hw
    exact (J.inner_subset_compl hxInner) ((mem_singleton_iff.1 hw') ▸ h)
  exact old.line_subset_U (u := ⟨u, away hu⟩) (v := ⟨v, away hv⟩) (mem_univ _) (mem_univ _)
    (hrim.2.2 (u, v) hp) hl

end Paper2.HighTangle
