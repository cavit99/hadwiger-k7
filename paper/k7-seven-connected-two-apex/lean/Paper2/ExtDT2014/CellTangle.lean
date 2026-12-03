module

public import Paper2.ExtDT2014.PortrayalSeparation
public import GraphMinor.GM19.SkeletonTangle
import GraphMinor.GM17.Section4
import GraphMinor.GM17.Section14

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.GM17 GraphMinor.Surface GraphMinor.Hypergraph

variable {V E : Type} {G : Hypergraph V E}

/-- The incidence hypergraph of the portrayal, with a hyperedge for each cell
and its painting nodes as ends. -/
def portrayalCellHypergraph (π : Portrayal G) : Hypergraph π.S (Set π.S) :=
  letI : T2Space π.S := π.isSurface.2.1
  { vertexSet := π.Γ.N
    edgeSet := π.Γ.C
    Inc := fun c n => c ∈ π.Γ.C ∧ n ∈ tilde c
    vertex_mem_of_inc := fun _ _ h => π.Γ.tilde_subset_N h.1 h.2
    edge_mem_of_inc := fun _ _ h => h.1
    vertexSet_finite := π.Γ.finite_N
    edgeSet_finite := π.Γ.finite_cells }

/-- Orient cell-hypergraph separations using the unions of represented cells
in the original tangle. -/
def portrayalCellTangle (π : Portrayal G) (T : Set (Hypergraph V E × Hypergraph V E)) (θ : ℕ) :
    Set (Hypergraph π.S (Set π.S) × Hypergraph π.S (Set π.S)) :=
  {q | (portrayalCellHypergraph π).IsSeparation q.1 q.2 ∧ separationOrder q.1 q.2 < θ ∧
    IsSmallWrt T (π.cellsUnion q.1.edgeSet)}

private theorem cellPartition_order_bound (π : Portrayal G)
    {p : ℕ} (hw : π.warp ≤ p)
    {I J : Set (Set π.S)} (hcov : I ∪ J = π.Γ.C) (hdisj : Disjoint I J)
    {X : Set π.S} (hX : X.Finite)
    (hcut : ∀ c ∈ I, ∀ d ∈ J, tilde c ∩ tilde d ⊆ X) :
    separationOrder (π.cellsUnion I) (π.cellsUnion J) ≤ X.ncard + X.ncard * p := by
  obtain ⟨_, h⟩ := cellPartition_separation_order π hw hcov hdisj hX hcut
    (Y := X ∩ π.Γ.N ∩ bd π.S) (inter_subset_inter_left _ inter_subset_right)
    (fun c hc d hd hb _ n hn => by
      have hcC : c ∈ π.Γ.C := hcov ▸ Or.inl hc
      obtain ⟨u, v, _, he, _, _, hu, hv⟩ := π.Γ.border_cell_exists_ends hcC hb
      exact ⟨⟨hcut c hc d hd hn, π.Γ.tilde_subset_N hcC hn.1⟩,
        pair_subset hu.2 hv.2 (he ▸ hn.1)⟩)
  exact h.trans (Nat.add_le_add_left (Nat.mul_le_mul_right p
    (ncard_le_ncard (inter_subset_left.trans inter_subset_left) hX)) _)

/-- A central portrayal transfers its host tangle to the cell incidence
hypergraph at an order accounting for the cuff warp. -/
theorem isTangle_portrayalCellTangle_of_warp (π : Portrayal G)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ m p : ℕ} (hT : IsTangle G θ T)
    (hcentral : π.IsCentral T) (hw : π.warp ≤ p) (hm : 1 ≤ m)
    (hbound : ∀ n < m, n + n * p < θ) :
    IsTangle (portrayalCellHypergraph π) m (portrayalCellTangle π T m) := by
  let H := portrayalCellHypergraph π
  have hle {A : Hypergraph π.S (Set π.S)} (hA : A ≤ H) {c : Set π.S}
      (hc : c ∈ A.edgeSet) : tilde c ⊆ A.vertexSet := by
    intro x hx
    exact A.vertex_mem_of_inc ((inc_iff_of_le hA hc).mpr ⟨hA.edgeSet_subset hc, hx⟩)
  refine ⟨hm, (fun {_ _} h => h.1), (fun {_ _} h => h.2.1), ?_, ?_, ?_⟩
  · intro A B hsep hab
    have hs := π.isSeparation_cellsUnion hsep.edgeSet_union (disjoint_iff_inter_eq_empty.mpr hsep.edgeSet_inter_eq)
    have ho := cellPartition_order_bound π hw hsep.edgeSet_union (disjoint_iff_inter_eq_empty.mpr hsep.edgeSet_inter_eq)
      (A.vertexSet_finite.inter_of_left _) (fun c hc d hd x hx =>
        ⟨hle hsep.left_le hc hx.1, hle hsep.right_le hd hx.2⟩)
    rcases hT.axiom1 hs (ho.trans_lt (hbound _ hab)) with h | h
    · exact Or.inl ⟨hsep, hab, ⟨_, h⟩⟩
    · exact Or.inr ⟨hsep.symm, by rwa [separationOrder_comm], ⟨_, h⟩⟩
  · intro A B C D F J hAB hCD hFJ hc
    obtain ⟨B', hB'⟩ := hAB.2.2
    obtain ⟨D', hD'⟩ := hCD.2.2
    obtain ⟨J', hJ'⟩ := hFJ.2.2
    apply hT.axiom2 hB' hD' hJ'
    have he := congrArg Hypergraph.edgeSet hc
    change A.edgeSet ∪ C.edgeSet ∪ F.edgeSet = π.Γ.C at he
    rw [← π.cellsUnion_union, ← π.cellsUnion_union, he, π.cellsUnion_C]
  · intro A B hAB hAV
    have hs : H.IsSeparation A B := hAB.1
    have hA := hs.left_le.edgeSet_subset
    have hlt : B.vertexSet.ncard < m := by
      have := hAB.2.1
      change (A.vertexSet ∩ B.vertexSet).ncard < m at this
      rw [hAV, inter_eq_right.mpr hs.right_le.vertexSet_subset] at this
      exact this
    have hI (P : Set (Set π.S)) (hAP : A.edgeSet ⊆ P) (hPC : P ⊆ π.Γ.C) :
        (attachments G (π.cellsUnion P)).ncard < θ := by
      have hcov : P ∪ (π.Γ.C \ P) = π.Γ.C := union_sdiff_cancel hPC
      have hd : Disjoint P (π.Γ.C \ P) := disjoint_sdiff_self_right
      have hsep := π.isSeparation_cellsUnion hcov hd
      have ho := cellPartition_order_bound π hw hcov hd B.vertexSet_finite
        (fun c _ d hd x hx => by
          have hB : d ∈ B.edgeSet := (hs.edgeSet_union.symm ▸ hd.1 : d ∈ A.edgeSet ∪ B.edgeSet).resolve_left
            (fun hn => hd.2 (hAP hn))
          exact hle hs.right_le hB hx.2)
      exact (ncard_attachments_le_separationOrder hsep).trans_lt (ho.trans_lt (hbound _ hlt))
    have hG := (cellPartition_small_iff π hT hcentral hA subset_rfl hI).mp hAB.2.2
    change IsSmallWrt T (π.cellsUnion π.Γ.C) at hG
    rw [π.cellsUnion_C] at hG
    exact hG.ne_G hT rfl

private theorem cellPartition_order_of_no_border (π : Portrayal G)
    (hborder : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty)
    {I J : Set (Set π.S)} (hcov : I ∪ J = π.Γ.C) (hdisj : Disjoint I J)
    {X : Set π.S} (hX : X.Finite)
    (hcut : ∀ c ∈ I, ∀ d ∈ J, tilde c ∩ tilde d ⊆ X) :
    separationOrder (π.cellsUnion I) (π.cellsUnion J) ≤ X.ncard := by
  have h := cellPartition_separation_order π le_rfl hcov hdisj hX hcut
    (Y := ∅) (empty_subset _) (fun c hc _ _ hb => (hborder c (hcov ▸ Or.inl hc) hb).elim)
  simpa using h.2

/-- On a portrayal with no border cells the host tangle induces a tangle of
the same order on the cell hypergraph. The orientation retains exactly the
cell unions that are small in the host tangle. -/
theorem isTangle_portrayalCellTangle (π : Portrayal G)
    (hborder : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ : ℕ} (hT : IsTangle G θ T)
    (hcentral : π.IsCentral T) :
    IsTangle (portrayalCellHypergraph π) θ (portrayalCellTangle π T θ) := by
  let H := portrayalCellHypergraph π
  have hle {A : Hypergraph π.S (Set π.S)} (hA : A ≤ H) {c : Set π.S}
      (hc : c ∈ A.edgeSet) : tilde c ⊆ A.vertexSet := by
    intro x hx
    exact A.vertex_mem_of_inc ((inc_iff_of_le hA hc).mpr ⟨hA.edgeSet_subset hc, hx⟩)
  refine ⟨hT.one_le, (fun {_ _} h => h.1), (fun {_ _} h => h.2.1), ?_, ?_, ?_⟩
  · intro A B hsep hab
    have hs := π.isSeparation_cellsUnion hsep.edgeSet_union (disjoint_iff_inter_eq_empty.mpr hsep.edgeSet_inter_eq)
    have ho := cellPartition_order_of_no_border π hborder hsep.edgeSet_union (disjoint_iff_inter_eq_empty.mpr hsep.edgeSet_inter_eq)
      (A.vertexSet_finite.inter_of_left _) (fun c hc d hd x hx =>
        ⟨hle hsep.left_le hc hx.1, hle hsep.right_le hd hx.2⟩)
    rcases hT.axiom1 hs (ho.trans_lt hab) with h | h
    · exact Or.inl ⟨hsep, hab, ⟨_, h⟩⟩
    · exact Or.inr ⟨hsep.symm, by rwa [separationOrder_comm], ⟨_, h⟩⟩
  · intro A B C D F J hAB hCD hFJ hc
    obtain ⟨B', hB'⟩ := hAB.2.2
    obtain ⟨D', hD'⟩ := hCD.2.2
    obtain ⟨J', hJ'⟩ := hFJ.2.2
    apply hT.axiom2 hB' hD' hJ'
    have he := congrArg Hypergraph.edgeSet hc
    change A.edgeSet ∪ C.edgeSet ∪ F.edgeSet = π.Γ.C at he
    rw [← π.cellsUnion_union, ← π.cellsUnion_union, he, π.cellsUnion_C]
  · intro A B hAB hAV
    have hs : H.IsSeparation A B := hAB.1
    have hA := hs.left_le.edgeSet_subset
    have hlt : B.vertexSet.ncard < θ := by
      have := hAB.2.1
      change (A.vertexSet ∩ B.vertexSet).ncard < θ at this
      rw [hAV, inter_eq_right.mpr hs.right_le.vertexSet_subset] at this
      exact this
    have hI (P : Set (Set π.S)) (hAP : A.edgeSet ⊆ P) (hPC : P ⊆ π.Γ.C) :
        (attachments G (π.cellsUnion P)).ncard < θ := by
      have hcov : P ∪ (π.Γ.C \ P) = π.Γ.C := union_sdiff_cancel hPC
      have hd : Disjoint P (π.Γ.C \ P) := disjoint_sdiff_self_right
      have hsep := π.isSeparation_cellsUnion hcov hd
      have ho := cellPartition_order_of_no_border π hborder hcov hd B.vertexSet_finite
        (fun c _ d hd x hx => by
          have hB : d ∈ B.edgeSet := (hs.edgeSet_union.symm ▸ hd.1 : d ∈ A.edgeSet ∪ B.edgeSet).resolve_left
            (fun hn => hd.2 (hAP hn))
          exact hle hs.right_le hB hx.2)
      exact (ncard_attachments_le_separationOrder hsep).trans_lt (ho.trans_lt hlt)
    have hG := (cellPartition_small_iff π hT hcentral hA subset_rfl hI).mp hAB.2.2
    change IsSmallWrt T (π.cellsUnion π.Γ.C) at hG
    rw [π.cellsUnion_C] at hG
    exact hG.ne_G hT rfl

/-- The induced tangle transfers from the cell hypergraph to any drawing
realising its clique adjacencies, at the order allowed by Graph Minors XVII
(14.1). -/
theorem exists_skeleton_tangle_of_no_border (π : Portrayal G)
    (hborder : ∀ c ∈ π.Γ.C, ¬ (c ∩ bd π.S).Nonempty)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ m : ℕ} (hT : IsTangle G θ T)
    (hcentral : π.IsCentral T) (hm : 1 ≤ m) (hord : 3 * m < 2 * θ + 3)
    {Z F : Type} (ι : π.S ↪ Z) (D : Hypergraph Z F) (hV : D.vertexSet = ι '' π.Γ.N)
    (hlink : ∀ c ∈ π.Γ.C, ∀ x ∈ tilde c, ∀ y ∈ tilde c, x ≠ y →
      ∃ e ∈ D.edgeSet, D.Inc e (ι x) ∧ D.Inc e (ι y)) :
    IsTangle D m (GM19.skeletonTangle ι D (portrayalCellTangle π T θ) m) := by
  have h := isTangle_portrayalCellTangle π hborder hT hcentral
  refine GM19.isTangle_skeletonTangle ι.injective hV ?_ (fun _ hq => h.isSeparation hq)
    (GM17.theorem_14_1_proof hm hord h)
  rintro x y ⟨hne, c, ⟨hc, hx⟩, ⟨_, hy⟩⟩
  exact hlink c hc x hx y hy hne

end Paper2.ExtDT2014
