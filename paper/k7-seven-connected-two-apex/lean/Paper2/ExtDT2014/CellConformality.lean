module

public import Paper2.ExtDT2014.CellTangle
public import Paper2.Basic
import GraphMinor.GM17.Section4
import GraphMinor.GM17.Section9

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface GraphMinor.Hypergraph

variable {V E : Type} {G : Hypergraph V E}

private theorem attachments_add_internalCells_subset (π : Portrayal G)
    (hborder : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty)
    {B : Hypergraph V E} {I : Set (Set π.S)} {Z : Set V}
    (hroot : ∀ c ∈ I, ∀ n ∈ tilde c, n ∈ π.domγ → π.nodeVertex n ∈ B.vertexSet ∪ Z) :
    attachments G (B ∪ π.cellsUnion I) ⊆ attachments G B ∪ Z := by
  intro x hx
  obtain ⟨hxV, e, he, hex⟩ := hx
  have hnB : e ∉ B.edgeSet := fun h => he.2 (Or.inl h)
  by_cases hxB : x ∈ B.vertexSet
  · exact Or.inl ⟨hxB, e, ⟨he.1, hnB⟩, hex⟩
  · have hxI : x ∈ (π.cellsUnion I).vertexSet := hxV.resolve_left hxB
    obtain ⟨c, ⟨hcI, hcC⟩, hxc⟩ := mem_iUnion₂.mp hxI
    obtain ⟨d, hdC, hed⟩ := π.p1_edge e he.1
    have hdI : d ∉ I := fun h => he.2
      (Or.inr ((π.cellGraph_le_cellsUnion h hdC).edgeSet_subset hed))
    have hxd := (π.cellGraph d).vertex_mem_of_inc
      ((inc_iff_of_le (π.cellGraph_le d hdC) hed).mpr hex)
    have ho : x ∈ π.otherVertices c := ⟨d, hdC, fun h => hdI (h.symm ▸ hcI), hxd⟩
    obtain ⟨n, hn, rfl⟩ := π.p5 c hcC (hborder c hcC) x hxc ho
    exact Or.inr ((hroot c hcI n hn.1 hn.2).resolve_left hxB)

/-- A small side of the cell tangle determines the host orientation if
the roots on the opposite side that are missing from the host's opposite
side fit within the host tangle's remaining attachment budget. -/
theorem host_orientation_of_cell_tangle (π : Portrayal G)
    (hborder : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ : ℕ} (hT : IsTangle G θ T)
    (hcentral : π.IsCentral T)
    {C D : Hypergraph π.S (Set π.S)} (hCD : (C, D) ∈ portrayalCellTangle π T θ)
    {A B : Hypergraph V E} (hsep : G.IsSeparation A B) (hord : separationOrder A B < θ)
    {Z : Set V} (hZ : Z.Finite) (hbudget : (attachments G B).ncard + Z.ncard < θ)
    (hroot : ∀ n ∈ D.vertexSet, π.nodeVertex n ∈ B.vertexSet ∪ Z) :
    (A, B) ∈ T := by
  classical
  rcases hT.axiom1 hsep hord with h | h
  · exact h
  exfalso
  have hD (c : Set π.S) (hc : c ∈ D.edgeSet) : c ∈ π.Γ.C := hCD.1.right_le.edgeSet_subset hc
  have hsmall : IsSmallWrt T (B ∪ π.cellsUnion D.edgeSet) := by
    have haux (F : Finset (Set π.S)) (hF : (F : Set (Set π.S)) ⊆ D.edgeSet) :
        IsSmallWrt T (B ∪ π.cellsUnion F) := by
      induction F using Finset.induction_on with
      | empty =>
        have he : π.cellsUnion ∅ = (⊥ : Hypergraph V E) := by
          apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq (π.cellsUnion_le _) (bot_le : ⊥ ≤ G)
          · simp [Portrayal.cellsUnion, bot_vertexSet]
          · simp [Portrayal.cellsUnion, bot_edgeSet]
        rw [Finset.coe_empty, he, show B ∪ ⊥ = B from
          le_antisymm (union_le le_rfl bot_le) (le_union_left le_rfl bot_le)]
        exact ⟨A, h⟩
      | insert c F _ ih =>
        have hc := hD c (hF (Finset.mem_insert_self c F))
        have hF' : (F : Set (Set π.S)) ⊆ D.edgeSet :=
          fun d hd => hF (Finset.mem_insert_of_mem hd)
        have hsingle : π.cellsUnion {c} = π.cellGraph c := by
          apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq (π.cellsUnion_le _) (π.cellGraph_le c hc)
          · simp [Portrayal.cellsUnion, hc]
          · simp [Portrayal.cellsUnion, hc]
        have hs : attachments G (B ∪ π.cellsUnion (insert c F : Finset (Set π.S))) ⊆
            attachments G B ∪ Z := by
          apply attachments_add_internalCells_subset π hborder
          intro d hd n hn _
          have hde := hF hd
          exact hroot n (D.vertex_mem_of_inc ((inc_iff_of_le hCD.1.right_le hde).2 ⟨hD d hde, hn⟩))
        have ha := ((ncard_le_ncard hs (attachments_finite.union hZ)).trans
          (ncard_union_le _ _)).trans_lt hbudget
        rw [Finset.coe_insert, ← singleton_union, Set.union_comm {c}, π.cellsUnion_union,
          hsingle, ← GM10.union_assoc] at ha ⊢
        exact (ih hF').union hT (hcentral c hc) ha
    simpa only [D.edgeSet_finite.coe_toFinset] using
      haux D.edgeSet_finite.toFinset (fun _ h => D.edgeSet_finite.mem_toFinset.mp h)
  obtain ⟨X, hX⟩ := hCD.2.2
  obtain ⟨Y, hY⟩ := hsmall
  apply hT.axiom2 hX hY hY
  have hCellCover : π.cellsUnion C.edgeSet ∪ π.cellsUnion D.edgeSet = G := by
    rw [← π.cellsUnion_union, hCD.1.edgeSet_union]
    exact π.cellsUnion_C
  have hAB : π.cellsUnion C.edgeSet ∪ (B ∪ π.cellsUnion D.edgeSet) = G := by
    rw [GM10.union_comm B, ← GM10.union_assoc, hCellCover]
    exact le_antisymm (union_le le_rfl hsep.right_le) (le_union_left le_rfl hsep.right_le)
  rw [GM10.union_assoc, GM10.union_self, hAB]

/-- Apply the host orientation criterion to the tangle on a cuff-free
skeleton. The hypothesis concerns roots alone and can be checked using
a chosen minor model and the host separator. -/
theorem host_orientation_of_skeleton_tangle (π : Portrayal G)
    (hborder : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ m : ℕ} (hT : IsTangle G θ T)
    (hcentral : π.IsCentral T) {S F : Type} {ι : π.S → S} {K C D : Hypergraph S F}
    (hCD : (C, D) ∈ GM19.skeletonTangle ι K (portrayalCellTangle π T θ) m)
    {A B : Hypergraph V E} (hsep : G.IsSeparation A B) (hord : separationOrder A B < θ)
    {Z : Set V} (hZ : Z.Finite) (hbudget : (attachments G B).ncard + Z.ncard < θ)
    (hroot : ∀ n, ι n ∈ D.vertexSet → π.nodeVertex n ∈ B.vertexSet ∪ Z) :
    (A, B) ∈ T := by
  obtain ⟨⟨C', D'⟩, h', _, hD⟩ := hCD.2.2
  exact host_orientation_of_cell_tangle π hborder hT hcentral h' hsep hord hZ hbudget
    (fun n hn => hroot n (hD ▸ mem_image_of_mem ι hn))

/-- For a rooted minor model of a cuff-free skeleton, a separation that
induces a small side in the skeleton tangle has the same host orientation.
Each exceptional root uses a different vertex of the host separator. -/
theorem host_orientation_of_rooted_model (π : Portrayal G)
    (hborder : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty) (hdom : π.domγ = π.Γ.N)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ m : ℕ} (hT : IsTangle G θ T)
    (hcentral : π.IsCentral T) (horder : 2 * m ≤ θ)
    {S F : Type} (ι : π.S ↪ S) {K C D : Hypergraph S F}
    (hVK : K.vertexSet = ι '' π.Γ.N)
    (hCD : (C, D) ∈ GM19.skeletonTangle ι K (portrayalCellTangle π T θ) m)
    {L : SimpleGraph K.vertexSet} (M : MinorModel L G.skeleton)
    (hroot : ∀ (n : π.S) (hn : n ∈ π.Γ.N),
      π.nodeVertex n ∈ M.bag ⟨ι n, hVK.symm ▸ mem_image_of_mem ι hn⟩)
    {A B : Hypergraph V E} (hsep : G.IsSeparation A B) (hord : separationOrder A B < m)
    (hside : ∀ v : K.vertexSet, v.val ∈ D.vertexSet → (M.bag v ∩ B.vertexSet).Nonempty) :
    (A, B) ∈ T := by
  classical
  let Z : Set π.S := {n | ι n ∈ D.vertexSet ∧ π.nodeVertex n ∉ B.vertexSet}
  have hZ : Z ⊆ π.Γ.N := by
    intro n hn
    have h : ι n ∈ ι '' π.Γ.N := hVK ▸ hCD.1.right_le.vertexSet_subset hn.1
    exact ι.injective.mem_set_image.mp h
  let node (n : π.S) (hn : n ∈ π.Γ.N) : K.vertexSet :=
    ⟨ι n, hVK.symm ▸ mem_image_of_mem ι hn⟩
  have hwitness (n : Z) :
      ∃ v ∈ (A ∩ B).vertexSet, v ∈ M.bag (node n.val (hZ n.2)) := by
    let w := node n.val (hZ n.2)
    have hnA : π.nodeVertex n.val ∈ A.vertexSet :=
      (hsep.vertexSet_union.symm ▸ π.nodeVertex_mem n.val (hdom.symm ▸ hZ n.2) :
        π.nodeVertex n.val ∈ A.vertexSet ∪ B.vertexSet).resolve_right n.2.2
    obtain ⟨b, hb, hbB⟩ := hside w n.2.1
    obtain ⟨W⟩ := (M.connected w).preconnected ⟨π.nodeVertex n.val, hroot n.val (hZ n.2)⟩ ⟨b, hb⟩
    let f : G.skeleton.induce (M.bag w) →g G.skeleton := ⟨Subtype.val, fun h => h⟩
    obtain ⟨v, hv, hvsep⟩ := walk_meets_separation hsep (W.map f) hnA hbB
    rw [SimpleGraph.Walk.support_map] at hv
    obtain ⟨z, _, rfl⟩ := List.mem_map.mp hv
    exact ⟨z.val, hvsep, z.2⟩
  choose f hfsep hfbag using hwitness
  have hfinj : Function.Injective f := by
    intro n k he
    apply Subtype.ext
    apply ι.injective
    have hne : node n.val (hZ n.2) = node k.val (hZ k.2) := by
      by_contra hne
      exact disjoint_left.mp (M.disjoint hne) (hfbag n) (he.symm ▸ hfbag k)
    exact congrArg Subtype.val hne
  have hZcard : Z.ncard ≤ separationOrder A B := by
    have hle := ncard_le_ncard_of_injOn (s := (univ : Set Z)) f (t := (A ∩ B).vertexSet)
      (fun n _ => hfsep n) hfinj.injOn (A ∩ B).vertexSet_finite
    rwa [ncard_univ, Nat.card_coe_set_eq] at hle
  have hb := ncard_attachments_le_separationOrder hsep.symm
  rw [separationOrder_comm B A] at hb
  have hfin := π.Γ.finite_N.subset hZ
  apply host_orientation_of_skeleton_tangle π hborder hT hcentral hCD hsep (by omega)
    (hfin.image π.nodeVertex) (Z := π.nodeVertex '' Z)
  · have hh := ncard_image_le hfin (f := π.nodeVertex)
    omega
  · intro n hn
    by_cases h : π.nodeVertex n ∈ B.vertexSet
    · exact Or.inl h
    · exact Or.inr (mem_image_of_mem _ (show n ∈ Z from ⟨hn, h⟩))

end Paper2.ExtDT2014
