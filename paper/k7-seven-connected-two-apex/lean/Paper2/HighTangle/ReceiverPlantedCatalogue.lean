module

public import Paper2.HighTangle.ReceiverManyLayout
public import Paper2.HighTangle.ReceiverManyCatalogue
public import Paper2.HighTangle.ReceiverManyShellPlanting
public import Paper2.HighTangle.ReceiverShellCatalogue
public import Paper2.HighTangle.ReceiverSelectedCut
import Paper2.HighTangle.ReceiverShellRails
import Paper2.HighTangle.ReceiverPlantedConfinement

@[expose] public section

namespace Paper2.HighTangle

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 GraphMinor.HP25 GraphMinor.Surface

/-- Fix the finite catalogue and the dispersion thresholds before seeing
the host. Plant a separate marked copy in every hole, and select one
whose guarded working disc is clean. The selected copy has its
prescribed slot contacts and all its bags inside the innermost guard. -/
theorem receiver_plant_protected_catalogue (dt : DT2014_27)
    (faces depth guards q p bound : ℕ) (hq : 0 < q) (hp : 0 < p) :
    ∃ (w : ℕ) (base : WallRectangle w) (column : Fin q ↪ ℕ)
      (U : Type) (_ : Finite U) (L : SimpleGraph U) (slot : Fin q ↪ U),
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
            ∃ P : Set K.vertexSet, p ≤ P.ncard ∧ (K.toSimpleGraph.induce P).Connected ∧
              ∀ v ∈ P, v.val ∉ E.G.vertexSet ∧ (Γ.iso.vertexEquiv v).val ∈ interior (A (Fin.last (depth + 1 + guards))) := by
  classical
  let I := Fin (faces + 1)
  let rings := depth + 1 + guards + 1
  obtain ⟨w, base, hole, working, shift, start, width, translation, work, nest, apart⟩ :=
    exists_receiver_multihole_layout (faces + 1) rings q p
  obtain ⟨a, left, right, parity, _, _, _⟩ := base.receiverShell_gateways width base.top le_rfl
  let column (c : I) : Fin q ↪ ℕ := ⟨fun j => a j + shift c, fun _ _ h => a.injective (Nat.add_right_cancel h)⟩
  have left' (c : I) (j : Fin q) : (hole c).left + 1 < column c j := by
    have eq := (translation c).2.1
    change (hole c).left + 1 < a j + shift c
    have := left j
    omega
  have right' (c : I) (j : Fin q) : column c j < (hole c).right := by
    rw [(translation c).2.2.1]
    exact Nat.add_lt_add_right (right j) _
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
  refine ⟨w, base, a, U, fU, L, slot, catalogue, d, Nat.card (I × U), hd, ?_⟩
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
    points, order, nested, ncardProt, hRings, protectedSet, _⟩ :=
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
    closedO, inside, hBd, points, order, nested, ncardProt, hRings, protectedSet⟩
  · intro u y hy
    exact confined y ⟨(c, u), mem_range_self u, hy⟩
  · intro i
    exact ⟨J.liftWalk (spoke i).toWalk, J.liftWalk_isPath (spoke i).isPath_toWalk⟩

end Paper2.HighTangle
