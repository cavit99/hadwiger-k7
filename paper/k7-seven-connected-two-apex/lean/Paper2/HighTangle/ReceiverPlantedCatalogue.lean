module

public import Paper2.HighTangle.ReceiverManyLayout
public import Paper2.HighTangle.ReceiverManyCatalogue
public import Paper2.HighTangle.ReceiverManyShellPlanting
public import Paper2.HighTangle.ReceiverShellCatalogue
public import Paper2.HighTangle.ReceiverSelectedCut
public import Paper2.HighTangle.ReceiverPlantedStems
import Paper2.HighTangle.ReceiverShellRails
import Paper2.HighTangle.ReceiverPlantedConfinement
import Paper2.HighTangle.CleanDiscSubdivisionOrder
import Paper2.HighTangle.CleanDiscWallAlternation
import Paper2.HighTangle.CleanDiscWallNest
import Paper2.HighTangle.FanPrefixTrace

@[expose] public section

namespace Paper2.HighTangle

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface

set_option maxHeartbeats 1200000 in
/-- Fix the finite catalogue and the dispersion thresholds before seeing
the host. Plant a separate marked copy in every hole, and select one
whose guarded working disc is clean. The selected copy has its
prescribed slot contacts and all its bags inside the innermost guard. -/
theorem receiver_plant_protected_catalogue (dt : DT2014_27)
    (faces depth guards q p bound : ℕ) (hq : 0 < q) (hp : 0 < p) (manyGuards : q + 1 ≤ guards) :
    ∃ (w : ℕ) (base : WallRectangle w) (column : Fin q ↪ ℕ)
      (U : Type) (_ : Finite U) (L : SimpleGraph U) (slot : Fin q ↪ U),
      (∀ i, base.left + 1 < column i) ∧ (∀ i, column i < base.right) ∧ StrictMono column ∧
      (∀ m ≤ bound, ∀ (K : SimpleGraph (Fin m)) (ports : Fin q → Option (Fin m)),
        HasPolygonalRegistration (interior base.receiverBox ∪ range (base.receiverSlotPoints column))
          (base.receiverSlotPoints column) K ports →
        ∃ S : TemplateSubdivision K L, ∀ i v, ports i = some v → S.vertex v = slot i) ∧
      ∃ d m : ℕ, 1 ≤ d ∧
        ∀ {n a₁ u₁ b h : ℕ} {G : SimpleGraph (Fin n)} {T : HostTangle G} {A₀ : Set (Fin n)}
          (cut : SphericalCut T A₀ a₁ u₁ b h)
          (C : TrackedClearing cut.coreDrawing.drawing cut.designated faces)
          {θ : ℕ} {t : Set (Hypergraph SphereSpace (Set SphereSpace) × Hypergraph SphereSpace (Set SphereSpace))}
          {dist : Set SphereSpace → Set SphereSpace → ℕ}, GM14.HasTangleMetric C.drawing θ t dist →
          d ≤ θ → ∀ a ∈ cut.major,
          (∀ c ∈ cut.major, c ≠ a → cut.apexNeighbours C.drawing c = ∅) →
          cut.ApexDispersed C.drawing dist d m a →
          let V := cut.coreDrawing.SurvivingVertices C.drawing
          let D := cut.coreDrawing.restrictDrawing C.subdrawing
          let X := ↥({a}ᶜ : Set (Fin n))
          ∃ (c : Fin (faces + 1)) (A : Fin (depth + 1 + guards + 1) → Set SphereSpace)
            (M : MinorModel (receiverCopiesGraph (Fin (faces + 1)) L) (cut.coreDrawing.restrictGraph C.drawing))
            (root : (Fin (faces + 1) × U) ↪ V) (gateway leaf : Fin q ↪ V)
            (K : Graph X (Sym2 X)) (E : Society X (Sym2 X)) (Γ : GraphDrawing K SphereSpace)
            (ν : X → SphereSpace)
            (φ : Circle ≃ₜ discBd (interior (A (receiverCutRing depth guards)))ᶜ),
            let B := A (receiverCutRing depth guards)
            let O := (interior B)ᶜ
            (∀ i, IsClosedDisc (A i)) ∧
            (∀ ⦃i j⦄, i < j → A j ⊆ interior (A i)) ∧
            (∀ f ∈ C.designated, Disjoint (A 0) f) ∧
            (∀ u, root u ∈ M.bag u ∧ G.Adj a (root u).val.val) ∧
            (∀ u x, x ∈ M.bag (c, u) → D.vertexPoint x ∈ interior (A (Fin.last (depth + 1 + guards)))) ∧
            (∀ i, ∃ y ∈ M.bag (c, slot i), (cut.coreDrawing.restrictGraph C.drawing).Adj (leaf i) y) ∧
            (∀ i, ∃ P : (cut.coreDrawing.restrictGraph C.drawing).Walk (gateway i) (leaf i), P.IsPath) ∧
            K ≤ Graph.ofSimpleGraph (delete G {a}) ∧ E.G ≤ Graph.ofSimpleGraph (delete G {a}) ∧
            K.vertexSet ∩ E.G.vertexSet = E.Ω.bar ∧ K.vertexSet ∪ E.G.vertexSet = univ ∧
            K.edgeSet ∪ E.G.edgeSet = (Graph.ofSimpleGraph (delete G {a})).edgeSet ∧
            Disjoint K.edgeSet E.G.edgeSet ∧ IsClosedDisc O ∧ Γ.drawing.U ⊆ B ∧ B ∩ O ⊆ discBd O ∧
            (∀ v : K.vertexSet, (Γ.iso.vertexEquiv v).val = ν v.val) ∧
            AgreesWithOArcHomeo ν E.Ω (discBd O) φ ∧ IsNestedSociety E depth ∧
            p ≤ (K.vertexSet \ E.G.vertexSet).ncard ∧
            (∀ i, receiverCutRing depth guards ≤ i →
              ∃ R, IsGraphCircuit K R ∧ frontier (A i) = graphDrawingSubgraphU Γ R) ∧
            (∃ P : Set K.vertexSet, p ≤ P.ncard ∧ (K.toSimpleGraph.induce P).Connected ∧
              ∀ v ∈ P, v.val ∉ E.G.vertexSet ∧ (Γ.iso.vertexEquiv v).val ∈ interior (A (Fin.last (depth + 1 + guards)))) ∧
            ∃ core : ReceiverRegisteredCore (cut.coreDrawing.restrictGraph C.drawing) D Γ B,
              (∀ v, (core.label v).val = v.val.val) ∧
              ∃ (z : Fin q → V) (P : ∀ i, (cut.coreDrawing.restrictGraph C.drawing).Walk (z i) (leaf i)),
                (∀ i, (P i).IsPath ∧ D.walkTrace (P i) ⊆ interior B) ∧
                (Pairwise fun i j => Disjoint (walkVertices (P i)) (walkVertices (P j))) ∧
                (∀ i u, Disjoint (walkVertices (P i)) (M.bag u)) ∧
                (∀ i j, receiverCutRing depth guards < j →
                    ∃ v ∈ (P i).support, D.vertexPoint v ∈ frontier (A j)) ∧
                let last := Fin.last (depth + 1 + guards)
                let previous : Fin (depth + 1 + guards + 1) := ⟨depth + guards, by omega⟩
                ∃ (foot : Fin q ↪ V)
                  (outer : ∀ i, (cut.coreDrawing.restrictGraph C.drawing).Walk (z i) (foot i))
                  (inner : ∀ i, (cut.coreDrawing.restrictGraph C.drawing).Walk (foot i) (leaf i)),
                  (∀ i, P i = (outer i).append (inner i)) ∧
                  (∀ i, D.walkTrace (outer i) ⊆ B \ interior (A last) ∧
                    D.walkTrace (outer i) ∩ frontier (A last) = {D.vertexPoint (foot i)} ∧
                    D.walkTrace (inner i) ⊆ interior (A previous)) ∧
                  ∀ i j, receiverCutRing depth guards < j → j < last →
                    ∃ v ∈ (outer i).support, D.vertexPoint v ∈ frontier (A j) := by
  classical
  let I := Fin (faces + 1)
  let rings := depth + 1 + guards + 1
  obtain ⟨w, base, hole, working, shift, start, width, translation, work, nest, apart⟩ :=
    exists_receiver_multihole_layout (faces + 1) rings q p
  obtain ⟨a, left, right, parity, _, _, _, _, _, cap, slotOrder⟩ := base.receiverShell_gateways width base.top le_rfl
  let column (c : I) : Fin q ↪ ℕ := ⟨fun j => a j + shift c, fun _ _ h => a.injective (Nat.add_right_cancel h)⟩
  have left' (c : I) (j : Fin q) : (hole c).left + 1 < column c j := by
    have eq := (translation c).2.1
    change (hole c).left + 1 < a j + shift c
    have := left j
    omega
  have right' (c : I) (j : Fin q) : column c j < (hole c).right := by
    rw [(translation c).2.2.1]
    exact Nat.add_lt_add_right (right j) _
  have cap' (c : I) (j : Fin q) : column c j + 1 < (hole c).right := by
    rw [(translation c).2.2.1]
    have := cap j
    change (a j + shift c) + 1 < _
    omega
  have slotOrder' (c : I) (i j : Fin q) (lt : i < j) : column c i + 1 < column c j := by
    have := slotOrder i j lt
    change (a i + shift c) + 1 < a j + shift c
    omega
  have sep : Pairwise fun i j : I => (hole i).right < (hole j).left ∨ (hole j).right < (hole i).left := by
    intro i j ne
    rcases lt_or_gt_of_ne ne with lt | lt
    · exact Or.inl ((apart lt).1.trans' (Nat.lt_succ_self _))
    · exact Or.inr ((apart lt).1.trans' (Nat.lt_succ_self _))
  have htop (i : I) : (hole i).top = base.top := (translation i).2.2.2.2
  have odd' (c : I) (j : Fin q) : ¬ Even (column c j + (hole c).top.val) := by
    change ¬ Even (a j + shift c + (hole c).top.val)
    rw [htop, show a j + shift c + base.top.val = a j + base.top.val + shift c by omega,
      Nat.even_add]
    simpa only [(translation c).1, iff_true] using parity j
  obtain ⟨U, fU, L, draw, slot, connected, below, atSlot, catalogue⟩ :=
    base.receiverCatalogue_in_hole a left right bound
  let : Finite U := fU
  let delta (c : I) : ℂ := ⟨shift c, 0⟩
  obtain ⟨family, _, support, atFamily⟩ := receiver_catalogue_at_translated_holes base hole a column delta
    (fun i => by
      change ((hole i).left : ℝ) = (base.left : ℝ) + (shift i : ℝ)
      exact_mod_cast (translation i).2.1)
    (fun i => by
      change ((hole i).right : ℝ) = (base.right : ℝ) + (shift i : ℝ)
      exact_mod_cast (translation i).2.2.1)
    (fun i => by simp [delta, (translation i).2.2.2.1]) (fun i => by simp [delta, htop i])
    (fun i j => by
      change ((a j + shift i : ℕ) : ℝ) = (a j : ℝ) + (shift i : ℝ)
      exact Nat.cast_add _ _) draw slot below atSlot
  obtain ⟨d, hd, plant⟩ := plant_receiver_many_shells hole column left' right' sep odd' family slot support atFamily dt
  refine ⟨w, base, a, U, fU, L, slot, left, right,
    (fun i j lt => (Nat.lt_succ_self _).trans (slotOrder i j lt)), catalogue, d, Nat.card (I × U), hd, ?_⟩
  intro n a₁ u₁ b h G T A₀ cut C θ t dist metric large x hx cleared dispersion V D X
  obtain ⟨Y, supply, size, separated⟩ := dispersion
  let Z : Set V := D.vertex.symm '' Y
  have zsize : Nat.card (I × U) ≤ Z.ncard := (ncard_image_of_injective _ D.vertex.symm.injective).symm ▸ size
  have zsep : Separated (fun u v : V => dist {D.vertexPoint u} {D.vertexPoint v}) (2 * d + 1) Z := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ ne
    simpa only [SurfaceGraphDrawing.vertexPoint, Equiv.apply_symm_apply] using
      separated hu hv (fun eq => ne (congrArg D.vertex.symm eq))
  obtain ⟨J, M, root, marked, disjoint, contact⟩ := plant D metric large Z zsize zsep
  let W := ↥(receiverMultiOutside hole)
  let K₀ := receiverManyCollar hole column left' right' sep
  let rank : W ⊕ (I × Fin q) ≃ Fin (Nat.card (W ⊕ (I × Fin q))) := Finite.equivFinOfCardEq rfl
  let collarOrder : LinearOrder (W ⊕ (I × Fin q)) := LinearOrder.lift' rank rank.injective
  let wallOrder : LinearOrder W := LinearOrder.lift' (rank ∘ Sum.inl) (rank.injective.comp Sum.inl_injective)
  let : LinearOrder (W ⊕ (I × Fin q)) := collarOrder
  let : LinearOrder W := wallOrder
  let wall : receiverMultiShell hole →g K₀ := ⟨Sum.inl, fun e => e⟩
  have mono : @StrictMono W (W ⊕ (I × Fin q)) wallOrder.toPreorder collarOrder.toPreorder wall := fun _ _ h => h
  let S := J.restrict wall Sum.inl_injective
  have contains (c : I) (j : Fin rings) := (work c j).1
  have space (c : I) (j : Fin rings) : base.top.val + 1 < (working c j).top.val :=
    htop c ▸ (work c j).2.1
  have startInside (c : I) := (work c (Fin.last (depth + 1 + guards))).2.2.1
  have endInside (c : I) : start c + p - 1 < (working c (Fin.last (depth + 1 + guards))).right := by
    have ha := (work c (Fin.last (depth + 1 + guards))).2.2.2
    have hc := (contains c (Fin.last (depth + 1 + guards))).2.1
    have hh := (hole c).width
    omega
  have columns ⦃i j : I⦄ (lt : i < j) (k l : Fin rings) :
      (working i k).right + 1 < (working j l).left := (apart lt).2 k l
  obtain ⟨c, A, K, E, Γ, ν, φ, nesting, clean, hK, hE, meet, allV, allE, apartE, closedO, inside, hBd,
    points, order, nested, ncardProt, hRings, protectedSet, _, core, coreLabel⟩ :=
    cut.select_protected_receiver_cut C x hx cleared hole working base.top
      htop contains space nest columns S hp start startInside endInside
  let gate : I × Fin q ↪ W := receiverMultiGateway hole column left' right' sep
  let spokeLeaf : I × Fin q ↪ (W ⊕ (I × Fin q)) := receiverManyLeaf hole q
  let addCopy : Fin q ↪ I × Fin q := ⟨Prod.mk c, fun _ _ e => congrArg Prod.snd e⟩
  let gateway := addCopy.trans (gate.trans S.vertex)
  let leaf := addCopy.trans (spokeLeaf.trans J.vertex)
  let j : Fin q := ⟨0, hq⟩
  have spoke (i : Fin q) : K₀.Adj (wall (gate (c, i))) (spokeLeaf (c, i)) :=
    ⟨(c, i), rfl, rfl⟩
  have gateInside : gate (c, j) ∈ (working c (Fin.last (depth + 1 + guards))).retainedUpperBox
      (receiverMultiOutside hole) base.top := by
    change (working c (Fin.last (depth + 1 + guards))).left + 1 < column c j ∧
      column c j < (working c (Fin.last (depth + 1 + guards))).right ∧
      base.top ≤ (hole c).top ∧ (hole c).top < (working c (Fin.last (depth + 1 + guards))).top
    have h := contains c (Fin.last (depth + 1 + guards))
    exact ⟨h.1.trans (Nat.lt_of_succ_lt (left' c j)), (right' c j).trans (Nat.lt_of_succ_lt h.2.1),
      (htop c).symm.le, h.2.2.2⟩
  let copy := range (Prod.mk c : U → I × U)
  let f : L →g (receiverCopiesGraph I L).induce copy :=
    ⟨fun u => ⟨(c, u), mem_range_self u⟩, fun e => ⟨rfl, e⟩⟩
  have copyConnected : ((receiverCopiesGraph I L).induce copy).Connected :=
    connected.map f (by rintro ⟨_, v, rfl⟩; exact ⟨v, rfl⟩)
  obtain ⟨confined, _⟩ := retained_wall_confines_planted_receiver J D wall mono
    (A (Fin.last (depth + 1 + guards))) gateInside (by rintro ⟨_, eq⟩; cases eq) (spoke j)
    M copy copyConnected (fun u _ => disjoint u) (mem_range_self (slot j)) (contact c j)
  have rootAdj (u : I × U) : G.Adj x (root u).val.val := by
    obtain ⟨y, hy, eq⟩ := (marked u).1
    obtain ⟨v, pos, adj⟩ := supply hy
    have point : y.val = (D.vertex (root u)).val := by
      simpa only [Equiv.apply_symm_apply] using congrArg (fun z : V => (D.vertex z).val) eq
    have same : v = (root u).val := cut.coreDrawing.vertex.injective (Subtype.ext (pos.trans point))
    exact same ▸ adj.symm
  refine ⟨c, fun i => (A i).disc, M, root, gateway, leaf, K, E, Γ, ν, φ, fun i => (A i).isClosedDisc,
    nesting, clean, fun u => ⟨(marked u).2, rootAdj u⟩, ?_, contact c, ?_, hK, hE, meet, allV, allE, apartE,
    closedO, inside, hBd, points, order, nested, ncardProt, hRings, protectedSet, core, coreLabel, ?_⟩
  · intro u y hy
    exact confined y ⟨(c, u), mem_range_self u, hy⟩
  · intro i
    exact ⟨J.liftWalk (spoke i).toWalk, J.liftWalk_isPath (spoke i).isPath_toWalk⟩

  · let firstGuard : Fin rings := ⟨depth + 2, by omega⟩
    let inner := receiverCutRing depth guards
    have first : inner < firstGuard := by change depth + 1 < depth + 2; omega
    have above : base.top ≤ (working c firstGuard).top := by
      have := space c firstGuard
      exact Nat.le_of_lt (Nat.lt_of_succ_lt this)
    obtain ⟨z, strip, hStrip, stripApart, stripBand, stripHits, stripMono⟩ :=
      receiver_planted_wall_strips hole column left' cap' slotOrder' sep base.top htop c
        (working c firstGuard).top above
    let Q (i : Fin q) : K₀.Walk (wall (z i)) (spokeLeaf (c, i)) :=
      (((strip i).reverse).map wall).append (spoke i).toWalk
    let P (i : Fin q) := J.liftWalk (Q i)
    have qEq (i : Fin q) : Q i = (((strip i).reverse).map wall).append (spoke i).toWalk := rfl
    have liftWall {x y : W} (P : (receiverMultiShell hole).Walk x y) :
        S.liftWalk P = J.liftWalk (P.map wall) :=
      J.restrict_liftWalk_of_strictMono wall mono P
    have support (i : Fin q) : walkVertices (Q i) =
        wall '' walkVertices (strip i) ∪ {spokeLeaf (c, i)} := by
      ext u
      change u ∈ (Q i).support ↔ _
      rw [qEq i, Walk.support_append, Walk.support_map, Walk.support_reverse, List.mem_append, List.mem_map]
      change ((∃ v ∈ (strip i).support.reverse, wall v = u) ∨ u ∈ [spokeLeaf (c, i)]) ↔ _
      rw [List.mem_singleton]
      simp only [List.mem_reverse, mem_union, mem_image, mem_singleton_iff, walkVertices, mem_ofPred_eq]
    have stripIn (i : Fin q) : walkVertices (strip i) ⊆ (working c inner).retainedUpperBox
        (receiverMultiOutside hole) base.top := by
      intro v hv
      have band := stripBand i v hv
      have h := contains c inner
      exact ⟨h.1.trans ((Nat.lt_of_succ_lt (left' c i)).trans_le band.1),
        band.2.1.trans_lt ((cap' c i).trans (Nat.lt_of_succ_lt h.2.1)), band.2.2.1,
        band.2.2.2.trans_lt ((nest c first).2.2.2)⟩
    have stripTrace (i : Fin q) : D.walkTrace (J.liftWalk (((strip i).reverse).map wall)) ⊆
        interior (A inner).disc := by
      rw [← liftWall ((strip i).reverse)]
      apply (A inner).inside
      intro v hv
      have h : v ∈ (strip i).reverse.support := hv
      exact stripIn i (List.mem_reverse.1 (Walk.support_reverse _ ▸ h))
    have gateIn (i : Fin q) (j : Fin rings) :
        D.vertexPoint (S.vertex (gate (c, i))) ∈ interior (A j).disc := by
      let v := gate (c, i)
      have col := contains c j
      have pos : v ∈ (working c j).retainedUpperBox (receiverMultiOutside hole) base.top :=
        ⟨col.1.trans (Nat.lt_of_succ_lt (left' c i)), (right' c i).trans (Nat.lt_of_succ_lt col.2.1),
          (htop c).symm.le, col.2.2.2⟩
      let N : (receiverMultiShell hole).Walk v v := .nil
      exact (A j).inside N (fun x hx => (List.mem_singleton.1 hx).symm ▸ pos)
        (S.drawnWalk_mem_of_mem_support D N N.start_mem_support)
    have spokeTrace (i : Fin q) (j : Fin rings) :
        D.walkTrace (J.liftWalk (spoke i).toWalk) ⊆ interior (A j).disc := by
      let R := (A j).circuit.map wall
      have front : frontier (A j).disc = D.walkTrace (J.liftWalk R) := by
        rw [(A j).frontier_eq]
        exact congrArg D.walkTrace (liftWall (A j).circuit)
      have apart : Disjoint (walkVertices (spoke i).toWalk) (walkVertices R) := by
        refine disjoint_left.2 ?_
        intro y hy hr
        change y ∈ [wall (gate (c, i)), spokeLeaf (c, i)] at hy
        have hr' : y ∈ (A j).circuit.support.map wall := (Walk.support_map wall (A j).circuit) ▸ hr
        obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hr'
        rcases List.mem_cons.1 hy with h | h
        · have eq := Sum.inl_injective (show Sum.inl v = Sum.inl (gate (c, i)) from h)
          exact ((show D.vertexPoint (S.vertex (gate (c, i))) ∈ frontier (A j).disc from
            (A j).frontier_eq.symm ▸ S.drawnWalk_mem_of_mem_support D (A j).circuit (eq ▸ hv)).2 (gateIn i j))
        · exact Sum.inl_ne_inr (List.mem_singleton.1 h)
      have traceApart := draw_disjoint_walks J D (spoke i).toWalk R apart
      exact trace_inside_guard D (J.liftWalk (spoke i).toWalk) (J.liftWalk R)
        (A j).isClosedDisc.isClosed front
        (disjoint_left.2 fun _ hx hy => disjoint_left.1 traceApart
          (D.vertex_mem_walkTrace _ hx) (D.vertex_mem_walkTrace _ hy)) (gateIn i j)
    have pathQ (i : Fin q) : (Q i).IsPath := by
      apply append_isPath ((hStrip i).1.reverse.map Sum.inl_injective) (spoke i).isPath_toWalk
      intro v hv hw
      change v ∈ [wall (gate (c, i)), spokeLeaf (c, i)] at hw
      rcases List.mem_cons.1 hw with h | h
      · exact h
      · have otherwise : v ∈ range wall := by
          rw [Walk.support_map, List.mem_map] at hv
          obtain ⟨u, _, rfl⟩ := hv
          exact mem_range_self u
        obtain ⟨u, hu⟩ := otherwise
        exact (Sum.inl_ne_inr (hu.trans (List.mem_singleton.1 h))).elim
    have apartQ : Pairwise fun i j => Disjoint (walkVertices (Q i)) (walkVertices (Q j)) := by
      intro i j ne
      rw [support, support]
      refine disjoint_union_left.2 ⟨disjoint_union_right.2 ⟨?_, ?_⟩, disjoint_union_right.2 ⟨?_, ?_⟩⟩
      · exact disjoint_image_of_injective Sum.inl_injective (stripApart ne)
      · exact disjoint_left.2 (by rintro _ ⟨u, _, rfl⟩ h; exact Sum.inl_ne_inr (mem_singleton_iff.1 h))
      · exact disjoint_left.2 (by rintro _ h ⟨u, _, rfl⟩; exact Sum.inl_ne_inr (mem_singleton_iff.1 h))
      · exact disjoint_singleton.2 (spokeLeaf.injective.ne (fun h => ne (congrArg Prod.snd h)))
    have totalTrace (i : Fin q) : D.walkTrace (P i) ⊆ interior (A inner).disc := by
      change D.walkTrace (J.liftWalk (Q i)) ⊆ _
      rw [qEq i, J.liftWalk_append, D.walkTrace_append]
      exact union_subset (stripTrace i) (spokeTrace i inner)
    refine ⟨fun i => J.vertex (wall (z i)), P, ?_, ?_, ?_, ?_, ?_⟩
    · exact fun i => ⟨J.liftWalk_isPath (pathQ i), totalTrace i⟩
    · intro i j ne
      have d := draw_disjoint_walks J D (Q i) (Q j) (apartQ ne)
      exact disjoint_left.2 fun _ hi hj => disjoint_left.1 d
        (D.vertex_mem_walkTrace _ hi) (D.vertex_mem_walkTrace _ hj)
    · exact fun i u => (disjoint u).mono_left (J.liftWalk_support_subset (Q i))
    · intro i j hj
      have top : (working c j).top ≤ (working c firstGuard).top := by
        have hi : firstGuard ≤ j := by change depth + 2 ≤ j.val; change depth + 1 < j.val at hj; omega
        rcases hi.lt_or_eq with hi | hi
        · exact (nest c hi).2.2.2.le
        · exact hi ▸ le_rfl
      have low : base.top ≤ (working c j).top := by
        have := space c j
        exact Nat.le_of_lt (Nat.lt_of_succ_lt this)
      obtain ⟨v, hv, onTop⟩ := stripHits i (working c j).top low top
      have bounds := stripBand i v hv
      have hC := contains c j
      have onCycle : v ∈ walkVertices (A j).circuit :=
        (A j).rows v (Or.inr onTop) (hC.1.le.trans ((Nat.lt_of_succ_lt (left' c i)).le.trans bounds.1))
          (bounds.2.1.trans ((cap' c i).le.trans (Nat.lt_of_succ_lt hC.2.1).le))
      have onQ : wall v ∈ (Q i).support := by
        change wall v ∈ walkVertices (Q i)
        rw [support]
        exact Or.inl (mem_image_of_mem _ hv)
      exact ⟨J.vertex (wall v), (J.branch_mem_liftWalk (Q i)).2 onQ,
        (A j).frontier_eq.symm ▸ S.drawnWalk_mem_of_mem_support D (A j).circuit onCycle⟩

    · let last := Fin.last (depth + 1 + guards)
      let previous : Fin rings := ⟨depth + guards, by omega⟩
      have hPrev : previous < last := by change depth + guards < depth + 1 + guards; omega
      have hLast : firstGuard < last := by change depth + 2 < depth + 1 + guards; omega
      have rowBelow (j : Fin rings) (hj : inner < j) : (working c j).top ≤ (working c firstGuard).top := by
        have hi : firstGuard ≤ j := by change depth + 2 ≤ j.val; change depth + 1 < j.val at hj; omega
        rcases hi.lt_or_eq with hi | hi
        · exact (nest c hi).2.2.2.le
        · exact hi ▸ le_rfl
      have rowAbove (j : Fin rings) : base.top ≤ (working c j).top := by
        have := space c j
        exact Nat.le_of_lt (Nat.lt_of_succ_lt this)
      have lastAbove (i : Fin q) : (working c last).top < (z i).val.2 :=
        (hStrip i).2.symm ▸ (nest c hLast).2.2.2
      have stripCols (i : Fin q) (v : W) (hv : v ∈ (strip i).support) :
          (working c last).left + 1 < v.val.1.val ∧ v.val.1.val < (working c last).right ∧
          base.top ≤ v.val.2 := by
        have bound := stripBand i v hv
        have place := contains c last
        exact ⟨place.1.trans ((Nat.lt_of_succ_lt (left' c i)).trans_le bound.1),
          bound.2.1.trans_lt ((cap' c i).trans (Nat.lt_of_succ_lt place.2.1)), bound.2.2.1⟩
      have atLast (i : Fin q) : ∃ v ∈ (strip i).support, v.val.2 = (working c last).top :=
        stripHits i _ (rowAbove last) (rowBelow last (first.trans hLast))
      choose foot up down paths upPath downPath footRow op border stay goesUp using fun i =>
        receiver_split_planted_strip D S (A last) (A previous) (nest c hPrev) (strip i) (hStrip i).1
          (stripMono i) (stripCols i) (atLast i) (lastAbove i)
      have footIn (i : Fin q) : foot i ∈ (strip i).support := by
        have h : foot i ∈ (strip i).reverse.support := (paths i).symm ▸
          Walk.support_subset_support_append_left (up i) (down i) (up i).end_mem_support
        exact List.mem_reverse.1 (Walk.support_reverse _ ▸ h)
      let whereTo : Fin q ↪ V := ⟨S.vertex ∘ foot, fun i j eq => by
        by_contra ne
        exact disjoint_left.1 (stripApart ne) (footIn i) (S.vertex.injective eq |>.symm ▸ footIn j)⟩
      let outer (i : Fin q) := S.liftWalk (up i)
      let innerPath (i : Fin q) := (S.liftWalk (down i)).append (J.liftWalk (spoke i).toWalk)
      have eqP (i : Fin q) : P i = (outer i).append (innerPath i) := by
        have along : (((strip i).reverse).map wall) = ((up i).map wall).append ((down i).map wall) :=
          (congrArg (Walk.map wall) (paths i)).trans (Walk.map_append ..)
        change J.liftWalk (Q i) = (S.liftWalk (up i)).append
          ((S.liftWalk (down i)).append (J.liftWalk (spoke i).toWalk))
        rw [qEq i, along, J.liftWalk_append, J.liftWalk_append, ← Walk.append_assoc,
          liftWall (up i), liftWall (down i)]
        rfl
      refine ⟨whereTo, outer, innerPath, eqP, ?_, ?_⟩
      · intro i
        have outIn : D.walkTrace (outer i) ⊆ (A inner).disc := by
          have all : D.walkTrace ((outer i).append (innerPath i)) ⊆ interior (A inner).disc :=
            eqP i ▸ totalTrace i
          have reg : D.walkTrace (outer i) ∪ D.walkTrace (innerPath i) ⊆ interior (A inner).disc :=
            (D.walkTrace_append (outer i) (innerPath i)) ▸ all
          exact (subset_union_left.trans reg).trans interior_subset
        exact ⟨fun p hp => ⟨outIn hp, op i hp⟩, border i, by
          have h := union_subset (stay i) (spokeTrace i previous)
          exact (D.walkTrace_append (S.liftWalk (down i)) (J.liftWalk (spoke i).toWalk)).symm ▸ h⟩
      · intro i j hj hLast'
        obtain ⟨v, hv, onTop⟩ := stripHits i _ (rowAbove j) (rowBelow j hj)
        have above : (working c last).top < v.val.2 := onTop.symm ▸ (nest c hLast').2.2.2
        have h := stripBand i v hv
        have place := contains c j
        have onCycle : v ∈ walkVertices (A j).circuit :=
          (A j).rows v (Or.inr onTop) (place.1.le.trans ((Nat.lt_of_succ_lt (left' c i)).le.trans h.1))
            (h.2.1.trans ((cap' c i).le.trans (Nat.lt_of_succ_lt place.2.1).le))
        exact ⟨S.vertex v, (S.branch_mem_liftWalk (up i)).2 (goesUp i v hv above),
          (A j).frontier_eq.symm ▸ S.drawnWalk_mem_of_mem_support D (A j).circuit onCycle⟩

end Paper2.HighTangle
