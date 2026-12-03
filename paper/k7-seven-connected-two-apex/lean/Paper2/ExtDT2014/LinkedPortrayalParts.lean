module

public import Paper2.ExtDT2014.InternalCellLinks
public import Paper2.ExtDT2014.PortrayalCells
public import Paper2.ExtDT2014.PortrayalPartCentral
import GraphMinor.GM10.Section2Six
import GraphMinor.GM10.Section9
import GraphMinor.GM17.Section8Proved
import GraphMinor.Surface.Cuffs
import GraphMinor.Menger.Basic

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.Hypergraph GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface

variable {V E : Type} {G : Hypergraph V E}

private theorem split_at_rooted_clique {H : Hypergraph V E} {R : Set V}
    (hR : R.Nonempty) (M : MinorModel (⊤ : SimpleGraph R) H.skeleton)
    (hM : ∀ x, M.bag x ⊆ H.vertexSet) (hroot : ∀ x : R, x.val ∈ M.bag x) :
    ∃ C U : Hypergraph V E, C ≤ H ∧ U ≤ H ∧ C ∪ U = H ∧
      Disjoint C.vertexSet U.vertexSet ∧ Disjoint C.edgeSet U.edgeSet ∧
      R ⊆ C.vertexSet ∧ (C.skeleton.induce C.vertexSet).Connected ∧
      ∃ N : MinorModel (⊤ : SimpleGraph R) C.skeleton, ∀ x, N.bag x = M.bag x := by
  obtain ⟨a, ha⟩ := hR
  let C := componentOfVertex H a
  let U := H.deleteVertices C.vertexSet
  have hC : C ≤ H := componentOfVertex_le _ _
  have hU : U ≤ H := deleteVertices_le _ _
  have haC : a ∈ C.vertexSet := ⟨hM ⟨a, ha⟩ (hroot _), SimpleGraph.Reachable.refl _⟩
  have hEnds {e : E} {x : V} (hx : x ∈ C.vertexSet) (hxe : H.Inc e x) :
      H.ends e ⊆ C.vertexSet := by
    intro y hy
    refine ⟨H.vertex_mem_of_inc hy, ?_⟩
    by_cases hxy : x = y
    · exact hxy ▸ hx.2
    · exact hx.2.trans (SimpleGraph.Adj.reachable ⟨hxy, e, hxe, hy⟩)
  have hAdj {x y : V} (hx : x ∈ C.vertexSet) (hxy : H.skeleton.Adj x y) :
      C.skeleton.Adj x y := by
    obtain ⟨hne, e, hxe, hye⟩ := hxy
    exact ⟨hne, e, ⟨H.edge_mem_of_inc hxe, hEnds hx hxe, hxe⟩,
      ⟨H.edge_mem_of_inc hxe, hEnds hx hxe, hye⟩⟩
  have hUnion : C ∪ U = H := by
    apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq (union_le hC hU) le_rfl
    · apply subset_antisymm (union_le hC hU).vertexSet_subset
      intro x hx
      by_cases hxC : x ∈ C.vertexSet
      · exact Or.inl hxC
      · exact Or.inr ⟨hx, hxC⟩
    · apply subset_antisymm (union_le hC hU).edgeSet_subset
      intro e he
      by_cases h : ∃ x ∈ C.vertexSet, H.Inc e x
      · obtain ⟨x, hx, hxe⟩ := h
        exact Or.inl ⟨he, hEnds hx hxe, x, hxe⟩
      · exact Or.inr ⟨he, fun x hx hxe => h ⟨x, hx, hxe⟩⟩
  have hReach (i : R) {x y : V} (hx : x ∈ M.bag i) (hy : y ∈ M.bag i) :
      H.skeleton.Reachable x y := by
    obtain ⟨W⟩ := (M.connected i).preconnected ⟨x, hx⟩ ⟨y, hy⟩
    exact ⟨W.map ⟨Subtype.val, fun h => h⟩⟩
  have hRreach (x : R) : H.skeleton.Reachable a x.val := by
    by_cases h : (⟨a, ha⟩ : R) = x
    · rw [← h]
    · obtain ⟨s, hs, t, ht, hst⟩ := M.contact h
      exact (hReach _ (hroot _) hs).trans (hst.reachable.trans (hReach x ht (hroot x)))
  have hBag (i : R) : M.bag i ⊆ C.vertexSet := by
    intro x hx
    exact ⟨hM i hx, (hRreach i).trans (hReach i (hroot i) hx)⟩
  have hWalk {x y : V} (W : H.skeleton.Walk x y) : ∀ hx : x ∈ C.vertexSet,
      ∀ hy : y ∈ C.vertexSet, (C.skeleton.induce C.vertexSet).Reachable ⟨x, hx⟩ ⟨y, hy⟩ := by
    induction W with
    | nil => exact fun _ _ => SimpleGraph.Reachable.refl _
    | @cons x z y hxz _ ih =>
      intro hx hy
      have hz : z ∈ C.vertexSet := by
        obtain ⟨_, e, hxe, hze⟩ := hxz
        exact hEnds hx hxe hze
      exact (SimpleGraph.Adj.reachable (G := C.skeleton.induce C.vertexSet)
        (u := ⟨x, hx⟩) (v := ⟨z, hz⟩) (hAdj hx hxz)).trans (ih hz hy)
  refine ⟨C, U, hC, hU, hUnion, ?_, ?_, fun x hx => hBag ⟨x, hx⟩ (hroot _), ?_, ?_⟩
  · exact disjoint_left.mpr fun _ hx hy => hy.2 hx
  · refine disjoint_left.mpr fun e he hu => ?_
    obtain ⟨x, hx⟩ := he.2.2
    exact hu.2 x (he.2.1 hx) hx
  · let : Nonempty C.vertexSet := ⟨⟨a, haC⟩⟩
    refine ⟨?_⟩
    intro x y
    obtain ⟨Wx⟩ := x.2.2
    obtain ⟨Wy⟩ := y.2.2
    exact (hWalk Wx haC x.2).symm.trans (hWalk Wy haC y.2)
  · refine ⟨⟨M.bag, fun x => (M.connected x).mono (fun i j h => hAdj (hBag x i.2) h),
      M.disjoint, ?_⟩, fun _ => rfl⟩
    intro x y hxy
    obtain ⟨u, hu, v, hv, huv⟩ := M.contact hxy
    exact ⟨u, hu, v, hv, hAdj (hBag x hu) huv⟩

private theorem linked_internal_part (π : Portrayal G)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (c : {c : Set π.S // c ∈ π.Γ.C ∧ ¬ (c ∩ bd π.S).Nonempty}) :
    let R := portrayalPartBoundary π (.inl c)
    let H := π.cellsUnion (portrayalPartCells π (.inl c))
    R.Nonempty ∧ ∃ M : MinorModel (⊤ : SimpleGraph R) H.skeleton,
      (∀ x, M.bag x ⊆ H.vertexSet) ∧ ∀ x : R, x.val ∈ M.bag x := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  intro R H
  have hred' := hred.mono (z₁ := 2 * p + 3) (by unfold portrayalRedundancy; omega)
  have hBudget := hred.1
  unfold portrayalRedundancy at hBudget
  have hθ : 4 * p + 5 < θ := by omega
  have hdom := GM17.theorem_8_4_proof hT π htrue hred' hw hθ
  obtain ⟨_, hsize, _⟩ := GM17.theorem_8_2_proof hT π htrue hred' hw hθ
  have hN n (hn : n ∈ tilde c.val) : n ∈ π.domγ :=
    hdom.symm ▸ π.Γ.tilde_subset_N c.2.1 hn
  have hRoot (n : tilde c.val) : π.nodeVertex n.val ∈ R :=
    ⟨n.val, ⟨n.2, hN _ n.2⟩, rfl⟩
  let f (n : tilde c.val) : R := ⟨π.nodeVertex n.val, hRoot n⟩
  have hf : Function.Bijective f := by
    refine ⟨fun n m h => Subtype.ext
      (π.nodeVertex_injOn (hN _ n.2) (hN _ m.2) (congrArg Subtype.val h)), ?_⟩
    rintro ⟨x, n, hn, rfl⟩
    exact ⟨⟨n, hn.1⟩, rfl⟩
  let e := Equiv.ofBijective f hf
  obtain ⟨n, hn⟩ := (ncard_pos (π.Γ.finite_tilde_cell c.2.1)).mp
    (lt_of_lt_of_le (by decide : 0 < 2) (hsize c.val c.2.1))
  obtain ⟨M, hM, hrM⟩ := linkedModels_in_cell_of_redundant_portrayal hT π htrue hw hred c.2.1 c.2.2
  have hH : π.cellGraph c.val ≤ H := π.cellGraph_le_cellsUnion (mem_singleton _) c.2.1
  have hskel : (π.cellGraph c.val).skeleton ≤ H.skeleton := by
    rintro x y ⟨hxy, f, hx, hy⟩
    exact ⟨hxy, f, inc_of_le hH hx, inc_of_le hH hy⟩
  refine ⟨⟨_, hRoot ⟨n, hn⟩⟩, ⟨fun x => M.bag (e.symm x),
    fun x => (M.connected (e.symm x)).mono (fun _ _ h => hskel h),
    fun _ _ h => M.disjoint (e.symm.injective.ne h), ?_⟩, ?_, ?_⟩
  · intro x y hxy
    obtain ⟨u, hu, v, hv, huv⟩ := M.contact (e.symm.injective.ne hxy)
    exact ⟨u, hu, v, hv, hskel huv⟩
  · intro x
    exact (hM (e.symm x)).trans hH.vertexSet_subset
  · intro x
    have he : π.nodeVertex (e.symm x).val = x.val := congrArg Subtype.val (e.apply_symm_apply x)
    exact he ▸ hrM (e.symm x)


/-- Boundary of a part, with an empty boundary for the additional part. -/
def linkedPartBoundary (π : Portrayal G) (i : Option (PortrayalPart π)) : Set V :=
  i.elim ∅ (portrayalPartBoundary π)

/-- Original graph of a part, before moving the detached components. -/
def originalPartGraph (π : Portrayal G) (i : Option (PortrayalPart π)) : Hypergraph V E :=
  i.elim ⊥ (fun j => π.cellsUnion (portrayalPartCells π j))

private theorem large_side_not_le_small {T : Set (Hypergraph V E × Hypergraph V E)} {θ : ℕ}
    (hT : IsTangle G θ T) {A B C : Hypergraph V E} (hAB : (A, B) ∈ T)
    (hC : IsSmallWrt T C) : ¬ B ≤ C := by
  intro hBC
  have hs := hT.isSeparation hAB
  have hCG := hC.le_G hT
  have hle : A ∪ B ≤ A ∪ C := union_le (le_union_left hs.left_le hCG)
    (hBC.trans (le_union_right hs.left_le hCG))
  have hAll : A ∪ C = G := le_antisymm (union_le hs.left_le hCG) (hs.union_eq ▸ hle)
  obtain ⟨D, hCD⟩ := hC
  exact hT.axiom2 hAB hCD hCD (by rw [GM10.union_assoc, GM10.union_self, hAll])

private theorem original_part_central (π : Portrayal G)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p : ℕ}
    (hT : IsTangle G θ T) (hcentral : π.IsCentral T) (hw : π.warp ≤ p)
    (hθ : 4 * (2 * p + 2) ≤ θ) (i : Option (PortrayalPart π))
    {A B : Hypergraph V E} (hAB : (A, B) ∈ T) : ¬ B ≤ originalPartGraph π i := by
  rcases i with _ | (c | Θ)
  · intro hB
    have hs := hT.isSeparation hAB
    have hA : A ∪ B ≤ A := union_le le_rfl (hB.trans bot_le)
    apply hT.axiom3 hAB
    exact subset_antisymm hs.left_le.vertexSet_subset (hs.union_eq ▸ hA.vertexSet_subset)
  · have he : originalPartGraph π (some (.inl c)) = π.cellGraph c.val := by
      apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq (π.cellsUnion_le _)
        (π.cellGraph_le _ c.2.1)
      · simp [portrayalPartCells, Portrayal.cellsUnion, c.2.1]
      · simp [portrayalPartCells, Portrayal.cellsUnion, c.2.1]
    rw [he]
    exact large_side_not_le_small hT hAB (hcentral _ c.2.1)
  · exact cuff_part_central π hT hcentral hw hθ Θ hAB

private theorem large_side_not_le_with_detached {T : Set (Hypergraph V E × Hypergraph V E)}
    {θ : ℕ} (hT : IsTangle G θ T) {A B C U : Hypergraph V E} (hAB : (A, B) ∈ T)
    (hC : C ≤ G) (hU : IsSmallWrt T U) (hAtt : attachments G U = ∅)
    (hV : Disjoint U.vertexSet C.vertexSet) (hE : Disjoint U.edgeSet C.edgeSet)
    (hcentral : ∀ X Y, (X, Y) ∈ T → ¬ Y ≤ C) : ¬ B ≤ C ∪ U := by
  intro hB
  let A' := A ∪ U
  let B' := B ∩ C
  have hs := hT.isSeparation hAB
  have hUG := hU.le_G hT
  have hAG : A' ≤ G := union_le hs.left_le hUG
  have hBG : B' ≤ G := inter_le hs.right_le hC
  have hUord : (attachments G A').ncard ≤ (attachments G A).ncard := by
    have h : attachments G A' ⊆ attachments G A := by
      simpa [hAtt] using (attachments_union_subset (G := G) (A₁ := A) (A₂ := U))
    exact ncard_le_ncard h attachments_finite
  have hA' : IsSmallWrt T A' := (show IsSmallWrt T A from ⟨B, hAB⟩).union hT hU
    (hUord.trans_lt ((ncard_attachments_le_separationOrder hs).trans_lt (hT.order_lt hAB)))
  have hsep : G.IsSeparation A' B' := by
    rw [isSeparation_iff_of_le hAG hBG]
    refine ⟨?_, ?_, ?_⟩
    · apply subset_antisymm (union_le hAG hBG).vertexSet_subset
      intro x hx
      rcases (hs.vertexSet_union.symm ▸ hx : x ∈ A.vertexSet ∪ B.vertexSet) with hxA | hxB
      · exact Or.inl (Or.inl hxA)
      · rcases hB.vertexSet_subset hxB with hxC | hxU
        · exact Or.inr ⟨hxB, hxC⟩
        · exact Or.inl (Or.inr hxU)
    · apply subset_antisymm (union_le hAG hBG).edgeSet_subset
      intro e he
      rcases (hs.edgeSet_union.symm ▸ he : e ∈ A.edgeSet ∪ B.edgeSet) with heA | heB
      · exact Or.inl (Or.inl heA)
      · rcases hB.edgeSet_subset heB with heC | heU
        · exact Or.inr ⟨heB, heC⟩
        · exact Or.inl (Or.inr heU)
    · apply Set.eq_empty_iff_forall_notMem.mpr
      rintro e ⟨heA | heU, heB, heC⟩
      · exact (notMem_empty e) (hs.edgeSet_inter_eq ▸ ⟨heA, heB⟩)
      · exact disjoint_left.mp hE heU heC
  have hOrder : separationOrder A' B' ≤ separationOrder A B := by
    apply ncard_le_ncard _ (A ∩ B).vertexSet_finite
    rintro x ⟨hxA | hxU, hxB, hxC⟩
    · exact ⟨hxA, hxB⟩
    · exact (disjoint_left.mp hV hxU hxC).elim
  exact hcentral A' B' (theorem_4_1_i hT hA' hsep (hOrder.trans_lt (hT.order_lt hAB)))
    (inter_le_right hs.right_le hC)

/-- Move the components of internal cell graphs that miss their boundary
into a distinguished part, which may be the additional empty-boundary
part. All existing boundary sets are retained and every other internal
part is linked. -/
theorem exists_linked_portrayal_parts (π : Portrayal G)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p a r : ℕ}
    (hT : IsTangle G θ T) (htrue : π.IsTrue T)
    (hw : π.warp ≤ p) (hred : π.IsRedundant T θ (portrayalRedundancy p a r))
    (i₀ : Option (PortrayalPart π)) :
    ∃ (P : Option (PortrayalPart π) → Hypergraph V E) (U : Hypergraph V E),
      (∀ i, P i ≤ G) ∧ U ≤ G ∧
      (∀ x ∈ G.vertexSet, ∃ i, x ∈ (P i).vertexSet) ∧
      (∀ e ∈ G.edgeSet, ∃ i, e ∈ (P i).edgeSet) ∧
      Pairwise (fun i j => Disjoint (P i).edgeSet (P j).edgeSet) ∧
      (∀ i j, i ≠ j → ((P i) ∩ (P j)).vertexSet ⊆
        linkedPartBoundary π i ∩ linkedPartBoundary π j) ∧
      (∀ i, linkedPartBoundary π i ⊆ (P i).vertexSet) ∧
      (∀ i j, (P i).vertexSet ∩ linkedPartBoundary π j =
        (originalPartGraph π i).vertexSet ∩ linkedPartBoundary π j) ∧
      (∀ i (A B : Hypergraph V E), (A, B) ∈ T → ¬ B ≤ P i) ∧
      (i₀ ≠ none → P none = ⊥) ∧
      (∀ Θ : cuffs π.S, let i := some (Sum.inr Θ : PortrayalPart π)
        P i = (if i = i₀ then originalPartGraph π i ∪ U else originalPartGraph π i) ∧
        Disjoint U.vertexSet (originalPartGraph π i).vertexSet ∧
        Disjoint U.edgeSet (originalPartGraph π i).edgeSet) ∧
      ∀ c : {c : Set π.S // c ∈ π.Γ.C ∧ ¬ (c ∩ bd π.S).Nonempty}, some (Sum.inl c) ≠ i₀ →
        (P (some (.inl c))).vertexSet.Nonempty ∧
        ((P (some (.inl c))).skeleton.induce (P (some (.inl c))).vertexSet).Connected ∧
        ∃ M : MinorModel (⊤ : SimpleGraph (portrayalPartBoundary π (.inl c))) (P (some (.inl c))).skeleton,
          ∀ x : portrayalPartBoundary π (.inl c), x.val ∈ M.bag x := by
  classical
  let Old := originalPartGraph π
  let B := linkedPartBoundary π
  have hOldB (i) : B i ⊆ (Old i).vertexSet := by
    cases i with
    | none => exact empty_subset _
    | some i => exact portrayalPartBoundary_subset π i
  have hOldInter {i j} (hij : i ≠ j) : ((Old i) ∩ (Old j)).vertexSet ⊆ B i ∩ B j := by
    rcases i with _ | i <;> rcases j with _ | j
    · simp [Old, originalPartGraph, inter_vertexSet]
    · simp [Old, originalPartGraph, inter_vertexSet]
    · simp [Old, originalPartGraph, inter_vertexSet]
    · exact portrayalParts_inter_subset_boundary π (fun h => hij (congrArg some h))
  have hOldDis {i j} (hij : i ≠ j) : Disjoint (Old i).edgeSet (Old j).edgeSet := by
    rcases i with _ | i <;> rcases j with _ | j
    · simp [Old, originalPartGraph]
    · simp [Old, originalPartGraph]
    · simp [Old, originalPartGraph]
    · exact portrayalParts_disjoint_edges π (fun h => hij (congrArg some h))
  let Linked (i : Option (PortrayalPart π)) (H : Hypergraph V E) :=
    H.vertexSet.Nonempty ∧ (H.skeleton.induce H.vertexSet).Connected ∧
      ∃ M : MinorModel (⊤ : SimpleGraph (B i)) H.skeleton, ∀ x : B i, x.val ∈ M.bag x
  have hSplit (i : Option (PortrayalPart π)) :
      ∃ C U : Hypergraph V E, C ≤ Old i ∧ U ≤ Old i ∧ C ∪ U = Old i ∧
        Disjoint C.vertexSet U.vertexSet ∧ Disjoint C.edgeSet U.edgeSet ∧ B i ⊆ C.vertexSet ∧
        (∀ Θ : cuffs π.S, i = some (Sum.inr Θ) → C = Old i) ∧
          (∀ c, i = some (Sum.inl c) → i ≠ i₀ → Linked i C) := by
    have hwhole (h : ∀ c, i = some (Sum.inl c) → i ≠ i₀ → False) :
        ∃ C U : Hypergraph V E, C ≤ Old i ∧ U ≤ Old i ∧ C ∪ U = Old i ∧
          Disjoint C.vertexSet U.vertexSet ∧ Disjoint C.edgeSet U.edgeSet ∧ B i ⊆ C.vertexSet ∧
          (∀ Θ : cuffs π.S, i = some (Sum.inr Θ) → C = Old i) ∧
        (∀ c, i = some (Sum.inl c) → i ≠ i₀ → Linked i C) := by
      refine ⟨Old i, ⊥, le_rfl, bot_le, ?_, disjoint_empty _, disjoint_empty _,
        hOldB i, fun _ _ => rfl, fun c hi hne => (h c hi hne).elim⟩
      exact le_antisymm (union_le le_rfl bot_le) (le_union_left le_rfl bot_le)
    rcases i with _ | (c | Θ)
    · exact hwhole (fun _ heq _ => Option.some_ne_none _ heq.symm)
    · by_cases hi : some (Sum.inl c) = i₀
      · exact hwhole (fun _ _ hne => hne hi)
      · obtain ⟨hR, M, hM, hrM⟩ := linked_internal_part π hT htrue hw hred c
        obtain ⟨C, U, hC, hU, hCU, hXV, hXE, hB, hConn, N, hN⟩ :=
          split_at_rooted_clique hR M hM hrM
        exact ⟨C, U, hC, hU, hCU, hXV, hXE, hB, fun _ h => (Sum.inl_ne_inr (Option.some.inj h)).elim, fun _ _ _ =>
          ⟨hR.mono hB, hConn, N, fun x => (hN x).symm ▸ hrM x⟩⟩
    · exact hwhole (fun _ heq _ => Sum.inr_ne_inl (Option.some.inj heq))
  choose C U hC hU hCU hDisV hDisE hB hCuff hLinked using hSplit
  let : Finite {c : Set π.S // c ∈ π.Γ.C ∧ ¬ (c ∩ bd π.S).Nonempty} :=
    (π.Γ.finite_cells.subset (sep_subset π.Γ.C _)).to_subtype
  let : Finite (cuffs π.S) := (cuff_statement π.S π.isSurface).2.1.to_subtype
  let : Fintype (Option (PortrayalPart π)) := Fintype.ofFinite _
  let Extra := Hypergraph.biUnion Finset.univ U
  let P (i : Option (PortrayalPart π)) := if i = i₀ then C i ∪ Extra else C i
  have hOld (i) : Old i ≤ G := by
    cases i with
    | none => exact bot_le
    | some i => exact π.cellsUnion_le _
  have hCG (i) : C i ≤ G := (hC i).trans (hOld i)
  have hExtra : Extra ≤ G :=
    biUnion_le_of_le (fun i _ => (hU i).trans (hOld i))
  have hPG (i) : P i ≤ G := by
    by_cases hi : i = i₀
    · simpa [P, hi] using (union_le (hCG i) hExtra)
    · simpa [P, hi] using hCG i
  have hCP (i) : C i ≤ P i := by
    by_cases hi : i = i₀
    · simpa [P, hi] using (le_union_left (hCG i) hExtra)
    · simp [P, hi]
  have hUE (i) : U i ≤ Extra := by
    apply (le_iff_of_le ((hU i).trans (hOld i)) hExtra).2
    exact ⟨fun _ h => mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, h⟩,
      fun _ h => mem_iUnion₂.mpr ⟨i, Finset.mem_univ _, h⟩⟩
  have hEP : Extra ≤ P i₀ := by
    simpa [P] using le_union_right (hCG i₀) hExtra
  have hUoutside (i j : Option (PortrayalPart π)) (hij : i ≠ j) :
      Disjoint (U i).vertexSet (Old j).vertexSet := by
    refine disjoint_left.mpr fun x hxi hxj => ?_
    have hxB := hOldInter hij ⟨(hU i).vertexSet_subset hxi, hxj⟩
    exact disjoint_left.mp (hDisV i) (hB i hxB.1) hxi
  have hUB (i j : Option (PortrayalPart π)) : Disjoint (U i).vertexSet (B j) := by
    by_cases hij : i = j
    · subst j
      exact (hDisV i).symm.mono_right (hB i)
    · exact (hUoutside i j hij).mono_right (hOldB j)
  have hUCv (i j : Option (PortrayalPart π)) : Disjoint (U i).vertexSet (C j).vertexSet := by
    by_cases hij : i = j
    · subst j
      exact (hDisV i).symm
    · exact (hUoutside i j hij).mono_right (hC j).vertexSet_subset
  have hUCe (i j : Option (PortrayalPart π)) : Disjoint (U i).edgeSet (C j).edgeSet := by
    by_cases hij : i = j
    · subst j
      exact (hDisE i).symm
    · exact (hOldDis hij).mono
        (hU i).edgeSet_subset (hC j).edgeSet_subset
  have hExtraB (j) : Disjoint Extra.vertexSet (B j) := by
    refine disjoint_left.mpr fun v hv hvB => ?_
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hv
    exact disjoint_left.mp (hUB i j) hi hvB
  have hExtraV (j) : Disjoint Extra.vertexSet (C j).vertexSet := by
    refine disjoint_left.mpr fun v hv hvC => ?_
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp hv
    exact disjoint_left.mp (hUCv i j) hi hvC
  have hExtraE (j) : Disjoint Extra.edgeSet (C j).edgeSet := by
    refine disjoint_left.mpr fun e he heC => ?_
    obtain ⟨i, _, hi⟩ := mem_iUnion₂.mp he
    exact disjoint_left.mp (hUCe i j) hi heC
  have hBudget := hred.1
  unfold portrayalRedundancy at hBudget
  have hCentral (i) {A B} (hAB : (A, B) ∈ T) : ¬ B ≤ Old i :=
    original_part_central π hT htrue.1 hw (by omega) i hAB
  have hUatt (i) : attachments G (U i) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, e, ⟨heG, heU⟩, heInc⟩
    obtain ⟨j', hj'⟩ := (portrayalParts_cover π).2 e heG
    let j := some j'
    have hj : e ∈ (Old j).edgeSet := hj'
    have hxj := (Old j).vertex_mem_of_inc ((inc_iff_of_le (hOld j) hj).mpr heInc)
    by_cases hij : i = j
    · subst i
      have hu : e ∈ (C j ∪ U j).edgeSet := (hCU j).symm ▸ hj
      have hc := hu.resolve_right heU
      have hxC := (C j).vertex_mem_of_inc ((inc_iff_of_le (hCG j) hc).mpr heInc)
      exact disjoint_left.mp (hDisV j) hxC hx
    · exact disjoint_left.mp (hUoutside i j hij) hx hxj
  have hUSmall (i) : IsSmallWrt T (U i) := by
    have hle := (hU i).trans (hOld i)
    have hs := isSeparation_complSubhypergraph hle
    have ho : separationOrder (U i) (complSubhypergraph G (U i)) < θ := by
      rw [separationOrder_complSubhypergraph, hUatt, ncard_empty]
      exact lt_of_lt_of_le Nat.zero_lt_one hT.one_le
    exact ⟨_, (hT.axiom1 hs ho).resolve_right fun h => hCentral i h (hU i)⟩
  have hFAtt (F : Finset (Option (PortrayalPart π))) :
      attachments G (Hypergraph.biUnion F U) = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro x ⟨hx, e, ⟨heG, heF⟩, heInc⟩
    obtain ⟨i, hi, hxi⟩ := mem_iUnion₂.mp hx
    have hxatt : x ∈ attachments G (U i) :=
      ⟨hxi, e, ⟨heG, fun hei => heF (mem_iUnion₂.mpr ⟨i, hi, hei⟩)⟩, heInc⟩
    simp [hUatt i] at hxatt
  have hSmallF (F : Finset (Option (PortrayalPart π))) : IsSmallWrt T (Hypergraph.biUnion F U) := by
    induction F using Finset.induction_on with
    | empty =>
      let W := Hypergraph.biUnion (∅ : Finset (Option (PortrayalPart π))) U
      have hWB : W ≤ (⊥ : Hypergraph V E) := by
        have hWG : W ≤ G := biUnion_le_of_le (fun i _ => (hU i).trans (hOld i))
        apply (le_iff_of_le hWG bot_le).2
        simp [W, Hypergraph.biUnion]
      have hNone : U none = ⊥ := (hU none).antisymm bot_le
      rw [show Hypergraph.biUnion (∅ : Finset (Option (PortrayalPart π))) U = ⊥ from
        hWB.antisymm bot_le, ← hNone]
      exact hUSmall none
    | insert i F _ ih =>
      have hUF : Hypergraph.biUnion F U ≤ G := biUnion_le_of_le (fun j _ => (hU j).trans (hOld j))
      have hle : Hypergraph.biUnion (insert i F) U ≤ U i ∪ Hypergraph.biUnion F U := by
        apply (le_iff_of_le (biUnion_le_of_le (fun j _ => (hU j).trans (hOld j)))
          (union_le ((hU i).trans (hOld i)) hUF)).2
        constructor <;> intro x hx <;> obtain ⟨j, hj, hxj⟩ := mem_iUnion₂.mp hx
        all_goals
          rcases Finset.mem_insert.mp hj with rfl | hj
          · exact Or.inl hxj
          · exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, hxj⟩)
      exact theorem_4_1_ii hT (hUSmall i) ih hle
        (by rw [hFAtt, ncard_empty]; exact lt_of_lt_of_le Nat.zero_lt_one hT.one_le)
  have hSmallExtra : IsSmallWrt T Extra := hSmallF Finset.univ
  have hPartCentral (i) (A B : Hypergraph V E) (hAB : (A, B) ∈ T) : ¬ B ≤ P i := by
    by_cases hi : i = i₀
    · simp only [P, ite_eq_left hi]
      exact large_side_not_le_with_detached hT hAB (hCG i) hSmallExtra (hFAtt _)
        (hExtraV i) (hExtraE i) (fun _ _ h hle => hCentral i h (hle.trans (hC i)))
    · simp only [P, ite_eq_right hi]
      exact fun hle => hCentral i hAB (hle.trans (hC i))
  have hV (i) : (P i).vertexSet ⊆ (C i).vertexSet ∪ Extra.vertexSet := by
    by_cases hi : i = i₀
    · simp [P, hi, union_vertexSet]
    · simp [P, hi]
  have hE (i) : (P i).edgeSet ⊆ (C i).edgeSet ∪ Extra.edgeSet := by
    by_cases hi : i = i₀
    · simp [P, hi, union_edgeSet]
    · simp [P, hi]
  refine ⟨P, Extra, hPG, hExtra, ?_, ?_, ?_, ?_, fun i => (hB i).trans (hCP i).vertexSet_subset, ?_,
    hPartCentral, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨i', hi⟩ := (portrayalParts_cover π).1 x hx
    let i := some i'
    have hChoice : x ∈ (C i).vertexSet ∪ (U i).vertexSet :=
      (show x ∈ (C i ∪ U i).vertexSet from (hCU i).symm ▸ hi)
    exact hChoice.elim (fun h => ⟨i, (hCP i).vertexSet_subset h⟩)
      (fun h => ⟨i₀, (hEP.vertexSet_subset ((hUE i).vertexSet_subset h))⟩)
  · intro e he
    obtain ⟨i', hi⟩ := (portrayalParts_cover π).2 e he
    let i := some i'
    have hChoice : e ∈ (C i).edgeSet ∪ (U i).edgeSet :=
      (show e ∈ (C i ∪ U i).edgeSet from (hCU i).symm ▸ hi)
    exact hChoice.elim (fun h => ⟨i, (hCP i).edgeSet_subset h⟩)
      (fun h => ⟨i₀, (hEP.edgeSet_subset ((hUE i).edgeSet_subset h))⟩)
  · intro i j hij
    refine disjoint_left.mpr fun e hei hej => ?_
    have hEi : e ∈ (C i).edgeSet := by
      by_cases hi : i = i₀
      · have hj : j ≠ i₀ := fun h => hij (hi.trans h.symm)
        have heC : e ∈ (C j).edgeSet := by simpa [P, hj] using hej
        exact (hE i hei).resolve_right fun he => disjoint_left.mp (hExtraE j) he heC
      · simpa [P, hi] using hei
    have hEj : e ∈ (C j).edgeSet :=
      (hE j hej).resolve_right fun he => disjoint_left.mp (hExtraE i) he hEi
    exact disjoint_left.mp (hOldDis hij)
      ((hC i).edgeSet_subset hEi) ((hC j).edgeSet_subset hEj)
  · intro i j hij x ⟨hxi, hxj⟩
    have hXi : x ∈ (C i).vertexSet := by
      by_cases hi : i = i₀
      · have hj : j ≠ i₀ := fun h => hij (hi.trans h.symm)
        have hxC : x ∈ (C j).vertexSet := by simpa [P, hj] using hxj
        exact (hV i hxi).resolve_right fun hx => disjoint_left.mp (hExtraV j) hx hxC
      · simpa [P, hi] using hxi
    have hXj : x ∈ (C j).vertexSet :=
      (hV j hxj).resolve_right fun hx => disjoint_left.mp (hExtraV i) hx hXi
    exact hOldInter hij
      ⟨(hC i).vertexSet_subset hXi, (hC j).vertexSet_subset hXj⟩
  · intro i j
    ext x
    constructor
    · rintro ⟨hx, hxB⟩
      have hc := (hV i hx).resolve_right (fun he => disjoint_left.mp (hExtraB j) he hxB)
      exact ⟨(hC i).vertexSet_subset hc, hxB⟩
    · rintro ⟨hx, hxB⟩
      have hChoice : x ∈ (C i).vertexSet ∪ (U i).vertexSet :=
        (show x ∈ (C i ∪ U i).vertexSet from (hCU i).symm ▸ hx)
      exact ⟨(hCP i).vertexSet_subset
        (hChoice.resolve_right (fun he => disjoint_left.mp (hUB i j) he hxB)), hxB⟩
  · intro hi
    rw [show P none = C none by simp [P, hi.symm]]
    exact (hC none).antisymm bot_le
  · intro Θ i
    have hEq : C i = Old i := hCuff i Θ rfl
    exact ⟨by simp [P, hEq, Old], by simpa only [hEq] using hExtraV i,
      by simpa only [hEq] using hExtraE i⟩
  · intro c hi
    have he : P (some (.inl c)) = C (some (.inl c)) := by simp [P, hi]
    rw [he]
    exact hLinked (some (.inl c)) c rfl hi

/-- Adding the detached components to a cuff part preserves every
separation of a cyclic interval from its complement and its order. -/
theorem cuff_separation_with_detached (π : Portrayal G) {Θ : Set π.S} {k p m j : ℕ}
    (D : π.Γ.CuffEnumeration Θ k) (hj : j ≤ k) (hw : π.warp ≤ p) (hdom : π.domγ = π.Γ.N)
    {U : Hypergraph V E} (hU : U ≤ G)
    (hV : Disjoint U.vertexSet (π.cellsUnion {c ∈ π.Γ.C | (c ∩ Θ).Nonempty}).vertexSet)
    (hE : Disjoint U.edgeSet (π.cellsUnion {c ∈ π.Γ.C | (c ∩ Θ).Nonempty}).edgeSet) :
    let K := π.cellsUnion {c ∈ π.Γ.C | (c ∩ Θ).Nonempty}
    ∃ A B : Hypergraph V E, (K ∪ U).IsSeparation A B ∧ separationOrder A B ≤ 2 * p + 2 ∧
      (∀ i : Fin k, m ≤ i.val ∧ i.val < j → π.nodeVertex (D.node i) ∈ A.vertexSet) ∧
      (∀ i : Fin k, i.val < m ∨ j ≤ i.val → π.nodeVertex (D.node i) ∈ B.vertexSet) := by
  intro K
  obtain ⟨A, B, hs, ho, hA, hB⟩ := cuffCyclicInterval_separation (m := m) π D hj hw hdom
  have hKG : K ≤ G := π.cellsUnion_le _
  have hUL := le_union_right hKG hU
  have hKL := le_union_left hKG hU
  have hBound : ((A ∪ U) ∩ B).vertexSet ⊆ (A ∩ B).vertexSet := by
    rintro x ⟨hxA | hxU, hxB⟩
    · exact ⟨hxA, hxB⟩
    · exact (disjoint_left.mp hV hxU (hs.right_le.vertexSet_subset hxB)).elim
  refine ⟨A ∪ U, B, ?_, (ncard_le_ncard hBound (A ∩ B).vertexSet_finite).trans ho,
    fun i hi => Or.inl (hA i hi), hB⟩
  refine ⟨union_le (hs.left_le.trans hKL) hUL, hs.right_le.trans hKL, ?_, ?_⟩
  · calc
      A ∪ U ∪ B = A ∪ B ∪ U := by
        rw [GM10.union_assoc A U B, GM10.union_comm U B, ← GM10.union_assoc A B U]
      _ = K ∪ U := congrArg (fun H => H ∪ U) hs.union_eq
  · apply Set.eq_empty_iff_forall_notMem.mpr
    rintro e ⟨heA | heU, heB⟩
    · exact notMem_empty e (hs.edgeSet_inter_eq ▸ ⟨heA, heB⟩)
    · exact disjoint_left.mp hE heU (hs.right_le.edgeSet_subset heB)

/-- Detached components create no new disjoint path family crossing a
cyclic interval of the cuff boundary. -/
theorem cuff_vortex_with_detached (π : Portrayal G) {Θ : Set π.S} {k p m j : ℕ}
    (D : π.Γ.CuffEnumeration Θ k) (hj : j ≤ k) (hw : π.warp ≤ p) (hdom : π.domγ = π.Γ.N)
    {U : Hypergraph V E} (hU : U ≤ G)
    (hV : Disjoint U.vertexSet (π.cellsUnion {c ∈ π.Γ.C | (c ∩ Θ).Nonempty}).vertexSet)
    (hE : Disjoint U.edgeSet (π.cellsUnion {c ∈ π.Γ.C | (c ∩ Θ).Nonempty}).edgeSet) :
    let K := π.cellsUnion {c ∈ π.Γ.C | (c ∩ Θ).Nonempty}
    let X := (π.nodeVertex ∘ D.node) '' {i : Fin k | m ≤ i.val ∧ i.val < j}
    let Y := (π.nodeVertex ∘ D.node) '' {i : Fin k | i.val < m ∨ j ≤ i.val}
    ¬ HasDisjointPaths (K ∪ U).skeleton X Y (2 * p + 3) := by
  intro K X Y hpaths
  obtain ⟨A, B, hs, ho, hA, hB⟩ := cuff_separation_with_detached (m := m) π D hj hw hdom hU hV hE
  have hX : X ⊆ A.vertexSet := by
    rintro _ ⟨i, hi, rfl⟩
    exact hA i hi
  have hY : Y ⊆ B.vertexSet := by
    rintro _ ⟨i, hi, rfl⟩
    exact hB i hi
  have hBound := (menger (K ∪ U) X Y (hX.trans hs.left_le.vertexSet_subset)
    (hY.trans hs.right_le.vertexSet_subset) (2 * p + 3)).mpr hpaths A B hs hX hY
  omega

end Paper2.ExtDT2014
