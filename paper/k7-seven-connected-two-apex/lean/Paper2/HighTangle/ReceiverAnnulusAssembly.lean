module

public import Paper2.HighTangle.ReceiverBandRails
public import Paper2.HighTangle.ReceiverRailedAnnulus

@[expose] public section

namespace Paper2.HighTangle

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.Surface

variable {V S : Type} [TopologicalSpace S] [T2Space S] [Nonempty S] [CompactSpace S]

omit [Nonempty S] [CompactSpace S] in
private theorem interior_receiver_complement (surface : IsClosedSurface S) (sphere : IsSphere S)
    {A : Set S} (disc : IsClosedDisc A) : interior (interior A)ᶜ = Aᶜ := by
  obtain ⟨outer, bd⟩ := sphere_exterior_disc surface sphere disc
  have interiorEq : interior (interior A)ᶜ = (interior A)ᶜ \ discBd (interior A)ᶜ := by
    rw [← GM14.IsClosedDisc.frontier_eq_discBd surface outer, frontier, outer.isClosed.closure_eq,
      sdiff_sdiff_cancel_left interior_subset]
  rw [interiorEq, bd, ← GM14.IsClosedDisc.frontier_eq_discBd surface disc, frontier, disc.isClosed.closure_eq]
  ext x
  constructor
  · rintro ⟨hout, hn⟩ hx
    exact hn ⟨hx, hout⟩
  · intro hx
    exact ⟨fun hi => hx (interior_subset hi), fun h => hx h.1⟩

/-- Reroute the genuine annular linkage in its selected working band,
reserve the first `q` rings on the receiver side, and assemble the
remaining rings and trimmed rails into the combing annulus of the host. -/
theorem receiver_assemble_rerouted_annulus [ConnectedSpace S] [Finite V]
    (surface : IsClosedSurface S) (sphere : IsSphere S) (dkw : DKW2012_5_1)
    {G : SimpleGraph V} {L T X : Graph V (Sym2 V)} (Γ : GraphDrawing L S) (Ψ : GraphDrawing X S)
    (host : L ≤ Graph.ofSimpleGraph G) (rest : T ≤ Graph.ofSimpleGraph G) (xL : X ≤ L)
    (allV : L.vertexSet ∪ T.vertexSet = univ)
    (allE : L.edgeSet ∪ T.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (trace : ∀ R ≤ X, graphDrawingSubgraphU Ψ R = graphDrawingSubgraphU Γ R)
    {H Δ A : Set S} (hole : IsClosedDisc H) (cap : IsClosedDisc Δ)
    (clear : Γ.drawing.U ⊆ (interior H)ᶜ) (apart : Disjoint H Δ)
    (shared : ∀ v : L.vertexSet, v.val ∈ T.vertexSet → (Γ.iso.vertexEquiv v).val ∈ H)
    (drawn : Ψ.drawing.U ⊆ Δ) (capRim : discBd Δ ⊆ Ψ.drawing.U)
    {p q : ℕ} (hp : 5 ≤ p) (hq : 3 ≤ q) (odd : Odd p)
    (D : Fin (q + (p + q) + 3) → Set S)
    (discs : ∀ j, IsClosedDisc (D j)) (strict : ∀ j k, j < k → D j ⊆ interior (D k))
    (within : ∀ j, D j ⊆ interior Δ) (ringTrace : ∀ j, discBd (D j) ⊆ Ψ.drawing.U)
    (guard : A ⊆ interior (D 0))
    (a : Fin q ↪ X.vertexSet) (b : Fin q → X.vertexSet) (P : ∀ i, X.toSimpleGraph.Walk (a i) (b i))
    (path : ∀ i, (P i).IsPath)
    (disj : Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j)))
    (starts : ∀ i, (Ψ.iso.vertexEquiv (a i)).val ∈ A)
    (ends : ∀ i, (Ψ.iso.vertexEquiv (b i)).val ∈ discBd Δ) :
    ∃ A' : RailedAnnulus G p q,
      (∀ i, A'.start i ∈ (A'.ring ⟨0, by omega⟩).toSubgraph.verts) ∧
      (∀ i, A'.finish i ∈ (A'.ring ⟨p - 1, by omega⟩).toSubgraph.verts) ∧
      ∀ v : A'.compass.verts, ∃ hv : v.val ∈ L.vertexSet,
        (Γ.iso.vertexEquiv ⟨v.val, hv⟩).val ∈ interior Δ \ D 0 := by
  obtain ⟨F, support, point, f, label, lowering⟩ := receiver_surface_walks_on_host_labels Ψ (xL.trans host)
  have inj : Function.Injective f := fun x y h => Subtype.ext ((label x).symm.trans (h.trans (label y)))
  obtain ⟨R, u, C, z, Q, W, rawR, cycles, apartR, mono, zPos, rawQ, disQ, contact⟩ :=
    receiver_reroute_disc_band surface dkw F cap (support.symm ▸ drawn) (support.symm ▸ capRim)
      (by omega : 0 < q) D discs strict within (fun j => support.symm ▸ ringTrace j) guard a b P path disj
      (fun i => point (a i) ▸ starts i) (fun i => point (b i) ▸ ends i)
  let box := fun j => GM14.discIns Δ (R j)
  obtain ⟨boxes, contained⟩ := receiver_strict_rerouted_ring_discs surface cap R
    (fun j => ⟨(rawR j).1, (rawR j).2.1, (rawR j).2.2.1⟩) apartR mono
  let lo : Fin (p + q) := ⟨q, by omega⟩
  let hi : Fin (p + q) := ⟨p + q - 1, by omega⟩
  let index (j : Fin p) : Fin (p + q) := ⟨p + q - 1 - j.val, by omega⟩
  have rangeIndex (j : Fin p) : lo ≤ index j ∧ index j ≤ hi := by
    change q ≤ p + q - 1 - j.val ∧ p + q - 1 - j.val ≤ p + q - 1
    have := j.isLt
    omega
  have atFirst : index ⟨0, by omega⟩ = hi := Fin.ext (Nat.sub_zero _)
  have atLast : index ⟨p - 1, by omega⟩ = lo := Fin.ext (by change p + q - 1 - (p - 1) = q; omega)
  have startPos (i : Fin q) : F.vertexPoint (a i) ∈ interior (box lo) :=
    (rawR lo).2.2.2 (interior_subset (guard (point (a i) ▸ starts i)))
  have endPos (i : Fin q) : F.vertexPoint (z i) ∉ box hi := by
    intro h
    exact ((GM14.IsClosedDisc.frontier_eq_discBd surface cap).symm ▸ zPos i :
      F.vertexPoint (z i) ∈ frontier Δ).2 ((boxes hi).2.2 h)
  have qPoints (i : Fin q) : (Q i).V = F.vertexPoint '' walkVertices (W i) := by
    rw [(rawQ i).2.2, GM11.walkDrawing_V, F.walk_support]
    ext x
    exact List.mem_map
  obtain ⟨v, w, W', paths, apartW, segments⟩ := receiver_trim_labelled_band_rails surface sphere
    F box R (fun j => (boxes j).1) contained (fun j => (rawR j).1) (fun j => (boxes j).2.1)
    u C (fun j => (cycles j).2) (show lo < hi by change q < p + q - 1; omega)
    Q (F.vertexPoint ∘ a) (F.vertexPoint ∘ z) (fun i => (rawQ i).1)
    (fun i => (rawQ i).2.2.symm ▸ GM11.walkDrawing_isPathBetween F.drawing (by
      rw [GraphWalk.IsSimple, F.walk_support]
      exact (rawQ i).2.1.support_nodup.map F.vertexPoint_injective))
    (fun i j ne => by
      change Disjoint (Q i).V (Q j).V
      rw [qPoints, qPoints]
      exact (Set.disjoint_image_iff F.vertexPoint_injective).2 (disQ ne)) startPos endPos contact
  let O (j : Fin p) := (interior (box (index j)))ᶜ
  have Odisc (j : Fin p) := sphere_exterior_disc surface sphere (boxes (index j)).1
  have Oint (j : Fin p) : interior (O j) = (box (index j))ᶜ :=
    interior_receiver_complement surface sphere (boxes (index j)).1
  have Oorder (j k : Fin p) (h : j < k) : O j ⊆ interior (O k) := by
    rw [Oint k]
    exact compl_subset_compl.2 (contained _ _ (show index k < index j by
      change p + q - 1 - k.val < p + q - 1 - j.val
      have := k.isLt; have := j.isLt; exact by omega))
  have Hside (j : Fin p) : H ⊆ interior (O j) := by
    rw [Oint j]
    exact fun x hx h => disjoint_left.1 apart hx (interior_subset ((boxes (index j)).2.2 h))
  let ring (j : Fin p) := (C (index j)).map f
  let rail (i : Fin q) := (W' i).reverse.map f
  have railEq (i : Fin q) : (rail i).toSubgraph = ((W' i).map f).toSubgraph := by
    change ((W' i).reverse.map f).toSubgraph = ((W' i).map f).toSubgraph
    rw [← Walk.reverse_map, Walk.toSubgraph_reverse]
  have Rl (j : Fin p) : receiverLabelSubgraph (ring j).toSubgraph ≤ L := (lowering (C (index j))).1.trans xL
  have Wl (i : Fin q) : receiverLabelSubgraph (rail i).toSubgraph ≤ L := by
    rw [railEq]
    exact (lowering (W' i)).1.trans xL
  have rTrace (j : Fin p) : discBd (O j) = graphDrawingSubgraphU Γ (receiverLabelSubgraph (ring j).toSubgraph) := by
    change discBd (O j) = graphDrawingSubgraphU Γ (receiverLabelSubgraph ((C (index j)).map f).toSubgraph)
    rw [(Odisc j).2, ← trace _ (lowering (C (index j))).1, (lowering (C (index j))).2,
      ← (cycles (index j)).2, ← (boxes (index j)).2.1]
    exact (GM14.IsClosedDisc.frontier_eq_discBd surface (boxes (index j)).1).symm
  have wTrace (i : Fin q) : graphDrawingSubgraphU Γ (receiverLabelSubgraph (rail i).toSubgraph) ⊆
      (interior (O ⟨0, by omega⟩))ᶜ \ interior (interior (O ⟨p - 1, by omega⟩))ᶜ := by
    rw [railEq, ← trace _ (lowering (W' i)).1, (lowering (W' i)).2,
      Oint ⟨0, by omega⟩, Oint ⟨p - 1, by omega⟩,
      compl_compl, compl_compl, atFirst, atLast]
    exact (paths i).2.2.2.1
  have railApart : Pairwise fun i j => Disjoint (rail i).toSubgraph.verts (rail j).toSubgraph.verts := by
    intro i j ne
    simp only [railEq, Walk.toSubgraph_map, Subgraph.map_verts,
      Walk.verts_toSubgraph]
    exact (Set.disjoint_image_iff inj).2 (apartW ne)
  have meets (i : Fin p) (j : Fin q) : ∃ x y, ∃ U : G.Walk x y,
      U.IsPath ∧ U.toSubgraph = (ring i).toSubgraph ⊓ (rail j).toSubgraph := by
    obtain ⟨x, y, U, hU, eq⟩ := segments j (index i) (rangeIndex i).1 (rangeIndex i).2
    refine ⟨f x, f y, U.map f, hU.map inj, ?_⟩
    rw [railEq]
    change (U.map f).toSubgraph = ((C (index i)).map f).toSubgraph ⊓ ((W' j).map f).toSubgraph
    rw [Walk.toSubgraph_map, Walk.toSubgraph_map,
      Walk.toSubgraph_map, eq, receiver_map_subgraph_inf f inj]
  obtain ⟨A', e, rings, _, domains, pos, start, finish, injOn⟩ :=
    receiver_railed_annulus_of_surface_band surface sphere Γ
    host rest allV allE hole clear shared (by omega) hq odd O (fun j => (Odisc j).1) Hside Oorder
    (fun j => f (u (index j))) ring (fun j => ((cycles (index j)).1).map inj) Rl rTrace
    (f ∘ w) (f ∘ v) rail (fun j => (paths j).1.reverse.map inj) Wl railApart meets wTrace
  refine ⟨A', ?_, ?_, ?_⟩
  · intro i
    rw [start, rings, Function.comp_apply]
    change f (w i) ∈ ((C (index ⟨0, by omega⟩)).map f).toSubgraph.verts
    rw [atFirst, Walk.mem_verts_toSubgraph, Walk.support_map]
    exact List.mem_map_of_mem (paths i).2.2.1
  · intro i
    rw [finish, rings, Function.comp_apply]
    change f (v i) ∈ ((C (index ⟨p - 1, by omega⟩)).map f).toSubgraph.verts
    rw [atLast, Walk.mem_verts_toSubgraph, Walk.support_map]
    exact List.mem_map_of_mem (paths i).2.1
  · intro v
    obtain ⟨hv, point⟩ := pos v
    let y := (Γ.iso.vertexEquiv ⟨v.val, hv⟩).val
    have hy : y ∈ (interior H)ᶜ := clear (Γ.drawing.V_subset_U (Γ.iso.vertexEquiv ⟨v.val, hv⟩).property)
    have here := A'.within (A'.drawing.pt_mem_U v.2)
    rw [(domains _).1, (domains _).2, point, Oint, compl_compl, atFirst] at here
    have inChart {x : S} {j : Fin (p + q)} (hx : x ∈ box j) : x ∈ (interior H)ᶜ :=
      fun h => disjoint_left.1 apart (interior_subset h) (interior_subset ((boxes j).2.2 hx))
    obtain ⟨x, hx, eq⟩ := here.1
    have innerBox : y ∈ box hi := injOn (inChart hx) hy eq ▸ hx
    refine ⟨hv, (boxes hi).2.2 innerBox, fun near => ?_⟩
    have insideLo := (rawR lo).2.2.2 near
    apply here.2
    rw [Oint ⟨p - 1, by omega⟩, compl_compl, atLast]
    exact mem_image_of_mem e insideLo

/-- The selected junction-free band in the actual truncation supplies
the combing annulus. The DeVos--Seymour bound is applied to the original
protected set, and every compass label avoids the selected junctions. -/
theorem receiver_assemble_selected_annulus [ConnectedSpace S] [Finite V]
    (surface : IsClosedSurface S) (sphere : IsSphere S) (dkw : DKW2012_5_1) (ds : DS2003_disc)
    {G : SimpleGraph V} (degree : MinDegree G 6) {L K T R₀ : Graph V (Sym2 V)}
    (Γ : GraphDrawing L S) (inside : GraphDrawing K S)
    (host : L ≤ Graph.ofSimpleGraph G) (rest : T ≤ Graph.ofSimpleGraph G) (kL : K ≤ L)
    (allV : L.vertexSet ∪ T.vertexSet = univ)
    (allE : L.edgeSet ∪ T.edgeSet = (Graph.ofSimpleGraph G).edgeSet)
    (traceK : ∀ R ≤ K, graphDrawingSubgraphU Γ R = graphDrawingSubgraphU inside R)
    {p q : ℕ} (hp : 5 ≤ p) (hq : 3 ≤ q) (odd : Odd p)
    {N : Neighborhood V (Sym2 V)} (P : Presentation N) (nL : N.G ≤ L)
    (C : Fin (82 * (p + 2 * q + 15)) → Graph V (Sym2 V)) (nest : N.IsNest P C)
    (f : EuclideanPlane → S) (cont : ContinuousOn f P.Δ) (inj : InjOn f P.Δ)
    (traceN : ∀ R ≤ N.G, graphDrawingSubgraphU Γ R = f '' graphDrawingSubgraphU P.Γ R)
    (hole : IsClosedDisc (f '' P.Δ₀)) (clear : Γ.drawing.U ⊆ (interior (f '' P.Δ₀))ᶜ)
    (shared : ∀ v : L.vertexSet, v.val ∈ T.vertexSet → (Γ.iso.vertexEquiv v).val ∈ f '' P.Δ₀)
    (kOutside : Disjoint (graphDrawingSubgraphU Γ K) (interior (f '' P.Δ)))
    {A : Set S} (guard : IsClosedDisc A) (guardOutside : Disjoint A (interior (f '' P.Δ)))
    (r₀ : R₀ ≤ K) (rim₀ : discBd A = graphDrawingSubgraphU inside R₀)
    (Z : Set K.vertexSet) (connected : (K.toSimpleGraph.induce Z).Connected)
    (protect : ∀ v ∈ Z, (inside.iso.vertexEquiv v).val ∈ interior A)
    (k : ℕ) (large : k ≤ Z.ncard) (margin : (q - 1) ^ 2 + 6 * (q - 1) + 12 < 12 * k)
    (J : Set S) (finite : J.Finite) (size : J.ncard ≤ 80) :
    ∃ A' : RailedAnnulus G p q,
      (∀ i, A'.start i ∈ (A'.ring ⟨0, by omega⟩).toSubgraph.verts) ∧
      (∀ i, A'.finish i ∈ (A'.ring ⟨p - 1, by omega⟩).toSubgraph.verts) ∧
      (∀ v : A'.compass.verts, ∃ hv : v.val ∈ L.vertexSet, (Γ.iso.vertexEquiv ⟨v.val, hv⟩).val ∉ J) ∧
      ∀ u : V, (∀ hu : u ∈ L.vertexSet, (Γ.iso.vertexEquiv ⟨u, hu⟩).val ∈ J) →
        ∀ v ∈ A'.compass.verts, ¬ G.Adj u v := by
  obtain ⟨D, i, j, discs, strict, inner, outer, width, band⟩ :=
    receiver_select_transported_band Γ surface P p q C nest f cont inj traceN J finite size
  have ij : i < j := by change i.val < j.val; omega
  have inOuter {u : Fin (82 * (p + 2 * q + 15))} (hu : u ≤ j) : D u ⊆ interior (f '' P.Δ) := by
    rcases hu.lt_or_eq with h | rfl
    · exact (strict u j h).trans (interior_subset.trans outer)
    · exact outer
  obtain ⟨cap, capBd⟩ := sphere_exterior_disc surface sphere (discs i).1
  let Δ := (interior (D i))ᶜ
  have ap : Disjoint (f '' P.Δ₀) Δ := disjoint_left.2 fun _ hx hy => hy (inner hx)
  have guardOpposite {u : Fin (82 * (p + 2 * q + 15))} (hu : u ≤ j) : A ⊆ (D u)ᶜ :=
    fun _ hx hy => disjoint_left.1 guardOutside hx (inOuter hu hy)
  have guardCap : A ⊆ interior Δ := by
    rw [interior_receiver_complement surface sphere (discs i).1]
    exact guardOpposite ij.le
  have kSide : graphDrawingSubgraphU Γ K ⊆ (D i)ᶜ :=
    fun _ hx hy => disjoint_left.1 kOutside hx (inOuter ij.le hy)
  obtain ⟨X, Ψ, xL, drawn, r₀X, r₁, trace, retains, a, b, W, paths, away, _⟩ :=
    receiver_link_transported_protected_disc surface sphere ds degree Γ inside host rest allE kL traceK
      hole (discs i).1 guard clear inner shared ((nest.1 i).1.trans nL) (discs i).2 kSide r₀ rim₀ guardCap
      Z connected protect q k large margin
  have capRim : discBd Δ ⊆ Ψ.drawing.U := by
    rw [capBd, (discs i).2, ← trace (C i) r₁]
    exact graphDrawingSubgraphU_subset_drawing_U Ψ _
  let index (t : Fin (q + (p + q) + 3)) : Fin (82 * (p + 2 * q + 15)) := ⟨j.val - t.val, by
    exact (Nat.sub_le _ _).trans_lt j.isLt⟩
  have indexRange (t : Fin (q + (p + q) + 3)) : i < index t ∧ index t ≤ j := by
    change i.val < j.val - t.val ∧ j.val - t.val ≤ j.val
    have := t.isLt
    omega
  have atZero : index 0 = j := Fin.ext (Nat.sub_zero _)
  let A' (t : Fin (q + (p + q) + 3)) := (interior (D (index t)))ᶜ
  have aDisc (t : Fin (q + (p + q) + 3)) := sphere_exterior_disc surface sphere (discs (index t)).1
  have aInt (t : Fin (q + (p + q) + 3)) : interior (A' t) = (D (index t))ᶜ :=
    interior_receiver_complement surface sphere (discs (index t)).1
  have aNest (x y : Fin (q + (p + q) + 3)) (h : x < y) : A' x ⊆ interior (A' y) := by
    rw [aInt]
    exact compl_subset_compl.2 (strict _ _ (show index y < index x by
      change j.val - y.val < j.val - x.val
      have hx := (indexRange x).1
      have hy := (indexRange y).1
      change i.val < j.val - x.val at hx
      change i.val < j.val - y.val at hy
      exact by omega))
  have aCap (t : Fin (q + (p + q) + 3)) : A' t ⊆ interior Δ := by
    rw [interior_receiver_complement surface sphere (discs i).1]
    exact compl_subset_compl.2 (strict i _ (indexRange t).1)
  have aRim (t : Fin (q + (p + q) + 3)) : discBd (A' t) ⊆ Ψ.drawing.U := by
    have r := retains (C (index t)) ((nest.1 (index t)).1.trans nL) (by
      rw [← (discs (index t)).2]
      intro x hx hi
      exact ((GM14.IsClosedDisc.frontier_eq_discBd surface (discs (index t)).1).symm ▸ hx :
        x ∈ frontier (D (index t))).2 (strict i _ (indexRange t).1 hi))
    rw [(aDisc t).2, (discs (index t)).2, ← trace _ r]
    exact graphDrawingSubgraphU_subset_drawing_U Ψ _
  have aGuard : A ⊆ interior (A' 0) := by rw [aInt, atZero]; exact guardOpposite le_rfl
  have pointOnRim {R : Graph V (Sym2 V)} (v : X.vertexSet) (hv : v.val ∈ R.vertexSet) :
      (Ψ.iso.vertexEquiv v).val ∈ graphDrawingSubgraphU Ψ R :=
    graphDrawingVertexSet_subset_subgraphU_of_mem Ψ hv ⟨v.2, rfl⟩
  have aPoint (t : Fin q) : (Ψ.iso.vertexEquiv (a t)).val ∈ A := by
    apply discBd_subset A
    rw [rim₀, ← traceK R₀ r₀, ← trace R₀ r₀X]
    exact pointOnRim (a t) (paths t).1
  have bPoint (t : Fin q) : (Ψ.iso.vertexEquiv (b t)).val ∈ discBd Δ := by
    rw [capBd, (discs i).2, ← trace (C i) r₁]
    exact pointOnRim (b t) (paths t).2.1
  obtain ⟨E, start, finish, points⟩ := receiver_assemble_rerouted_annulus surface sphere dkw Γ Ψ host rest xL
    allV allE trace hole cap clear ap shared drawn capRim hp hq odd A' (fun t => (aDisc t).1)
    aNest aCap aRim aGuard a b W (fun t => (paths t).2.2) away aPoint bPoint
  have positions (v : E.compass.verts) : ∃ hv : v.val ∈ L.vertexSet,
      (Γ.iso.vertexEquiv ⟨v.val, hv⟩).val ∈ interior (D j) \ D i := by
    obtain ⟨hv, inCap, off⟩ := points v
    rw [interior_receiver_complement surface sphere (discs i).1] at inCap
    rw [show A' 0 = (interior (D j))ᶜ by rw [show A' 0 = (interior (D (index 0)))ᶜ from rfl, atZero]] at off
    exact ⟨hv, not_not.1 off, inCap⟩
  refine ⟨E, start, finish, ?_, ?_⟩
  · intro v
    obtain ⟨hv, hj, hi⟩ := positions v
    exact ⟨hv, fun h => disjoint_left.1 band ⟨interior_subset hj, fun hi' => hi (interior_subset hi')⟩ h⟩
  · intro u junction v hv adj
    obtain ⟨hvL, vj, vi⟩ := positions ⟨v, hv⟩
    let b : L.vertexSet := ⟨v, hvL⟩
    have vNotRest : v ∉ T.vertexSet := fun h => vi (interior_subset (inner (shared b h)))
    obtain ⟨hu, inBand⟩ := receiver_neighbor_of_strict_band_vertex surface Γ host rest allE
      ((nest.1 i).1.trans nL) ((nest.1 j).1.trans nL) (discs i).1 (discs j).1 (discs i).2 (discs j).2
      b vNotRest ⟨vj, vi⟩ adj
    exact disjoint_left.1 band inBand (junction hu)

end Paper2.HighTangle
