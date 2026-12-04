module

public import Paper2.ExtKNTW18Nest.CutGraph
public import Paper2.ExtKNTW18Nest.CircuitExpansion
public import Paper2.ExtKNTW18Nest.EarConvexity
public import Paper2.ExtKNTW18Leaps.CleanCuff
import Mathlib.Order.PiLex
import Mathlib.Order.Preorder.Finite
import GraphMinor.GM09.Lawns

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {N : Neighborhood V E} {S U : Society V E}

/-- The unordered, distinct ends of ring edges on the frontier of the cut
for which the two discs occupy the same local side. -/
def ringBoundaryPairs (P : Presentation N) (D R : Set EuclideanPlane)
    (C : Graph V E) : Set (Sym2 V) :=
  {z | ∃ u v e, u ≠ v ∧ s(u, v) = z ∧ C.IsLink e u v ∧
    graphDrawingEdgeSet P.Γ e ⊆ frontier D ∧
    ∀ x ∈ graphDrawingEdgeSet P.Γ e, ∃ A, IsOpen A ∧ x ∈ A ∧ A ∩ D = A ∩ R}

private theorem ringBoundaryPairs_subset (P : Presentation N) (D R : Set EuclideanPlane)
    {C : Graph V E} (hC : C ≤ N.G) :
    ringBoundaryPairs P D R C ⊆ (fun p : V × V => s(p.1, p.2)) '' (V(N.G) ×ˢ V(N.G)) := by
  rintro _ ⟨u, v, e, _, rfl, hl, _, _⟩
  exact ⟨(u, v), ⟨hC.vertexSet_mono hl.left_mem, hC.vertexSet_mono hl.right_mem⟩, rfl⟩

/-- The value of the KNTW ring weight for a given pair of boundary
vertices. Ring numbering starts at one, and the empty maximum is zero. -/
noncomputable def ringWeight (P : Presentation N) {s : ℕ}
    (C : Fin s → Graph V E) (R : Fin s → Set EuclideanPlane)
    (D : Set EuclideanPlane) (z : Sym2 V) : ℕ := by
  classical
  exact (Finset.univ.filter fun i => z ∈ ringBoundaryPairs P D (R i) (C i)).sup (fun i => i.val + 1)

theorem ringWeight_le (P : Presentation N) {s : ℕ}
    (C : Fin s → Graph V E) (R : Fin s → Set EuclideanPlane)
    (D : Set EuclideanPlane) (z : Sym2 V) : ringWeight P C R D z ≤ s := by
  unfold ringWeight
  exact Finset.sup_le fun i _ => i.isLt

/-- On a nest, a counted pair has a unique ring index. -/
theorem ringWeight_eq_of_mem (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hdisj : Pairwise fun i j => Disjoint V(C i) V(C j))
    {D : Set EuclideanPlane} {z : Sym2 V} {i : Fin s}
    (hz : z ∈ ringBoundaryPairs P D (R i) (C i)) : ringWeight P C R D z = i.val + 1 := by
  classical
  unfold ringWeight
  suffices (Finset.univ.filter fun j => z ∈ ringBoundaryPairs P D (R j) (C j)) = {i} by
    rw [this, Finset.sup_singleton]
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  refine ⟨fun hj => ?_, fun h => h.symm ▸ hz⟩
  by_contra hji
  obtain ⟨a, b, _, _, ha, hab, _, _⟩ := hj
  obtain ⟨u, v, _, _, hu, huv, _, _⟩ := hz
  rcases Sym2.eq_iff.mp (ha.trans hu.symm) with ⟨h, _⟩ | ⟨h, _⟩
  · exact Set.disjoint_left.mp (hdisj hji) hab.left_mem (h.symm ▸ huv.left_mem)
  · exact Set.disjoint_left.mp (hdisj hji) hab.left_mem (h.symm ▸ huv.right_mem)

private theorem frontier_union_iff_of_notMem {D L : Set EuclideanPlane} (hL : IsClosed L)
    {x : EuclideanPlane} (hx : x ∉ L) : x ∈ frontier (D ∪ L) ↔ x ∈ frontier D := by
  have heq : (D ∪ L) ∩ Lᶜ = D ∩ Lᶜ := by
    ext z
    exact ⟨fun hz => ⟨hz.1.resolve_right hz.2, hz.2⟩, fun hz => ⟨Or.inl hz.1, hz.2⟩⟩
  have h := congrArg (fun T : Set EuclideanPlane => frontier T ∩ Lᶜ) heq
  rw [frontier_inter_open_inter hL.isOpen_compl, frontier_inter_open_inter hL.isOpen_compl] at h
  exact ⟨fun hp => (h ▸ (show x ∈ frontier (D ∪ L) ∩ Lᶜ from ⟨hp, hx⟩)).1,
    fun hp => (h.symm ▸ (show x ∈ frontier D ∩ Lᶜ from ⟨hp, hx⟩)).1⟩

private theorem agrees_locally_union_iff {D L T : Set EuclideanPlane} (hL : IsClosed L)
    {z : EuclideanPlane} (hz : z ∉ L) :
    (∃ W, IsOpen W ∧ z ∈ W ∧ W ∩ D = W ∩ T) ↔
      ∃ W, IsOpen W ∧ z ∈ W ∧ W ∩ (D ∪ L) = W ∩ T := by
  have hEq (W : Set EuclideanPlane) : W ∩ Lᶜ ∩ (D ∪ L) = W ∩ Lᶜ ∩ D := by
    ext w
    exact ⟨fun h => ⟨h.1, h.2.resolve_right h.1.2⟩, fun h => ⟨h.1, Or.inl h.2⟩⟩
  constructor
  · rintro ⟨W, hW, hzW, hW'⟩
    refine ⟨W ∩ Lᶜ, hW.inter hL.isOpen_compl, ⟨hzW, hz⟩, ?_⟩
    rw [hEq]
    simpa only [inter_right_comm _ Lᶜ] using congrArg (· ∩ Lᶜ) hW'
  · rintro ⟨W, hW, hzW, hW'⟩
    refine ⟨W ∩ Lᶜ, hW.inter hL.isOpen_compl, ⟨hzW, hz⟩, ?_⟩
    rw [← hEq]
    simpa only [inter_right_comm _ Lᶜ] using congrArg (· ∩ Lᶜ) hW'

/-- Every positively weighted edge that avoids the added disc keeps
its weight after the addition. The open edge is sufficient here. -/
theorem ringWeight_le_of_disjoint_edges (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ i, C i ≤ N.G) {D L : Set EuclideanPlane} (hL : IsClosed L) {u v : V}
    (havoid : ∀ e, N.G.IsLink e u v → graphDrawingEdgeSet P.Γ e ⊆ frontier D →
      Disjoint (graphDrawingEdgeSet P.Γ e) L) :
    ringWeight P C R D s(u, v) ≤ ringWeight P C R (D ∪ L) s(u, v) := by
  classical
  unfold ringWeight
  apply Finset.sup_mono
  intro i hi
  obtain ⟨a, b, e, hab, heq, he, hfront, hside⟩ := (Finset.mem_filter.mp hi).2
  have he' : N.G.IsLink e u v := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he.mono (hC i)
    · exact he.symm.mono (hC i)
  have hoff {p} (hp : p ∈ graphDrawingEdgeSet P.Γ e) :=
    Set.disjoint_left.mp (havoid e he' hfront) hp
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, e, hab, heq, he,
    fun p hp => (frontier_union_iff_of_notMem hL (hoff hp)).mpr (hfront hp),
    fun p hp => (agrees_locally_union_iff hL (hoff hp)).mp (hside p hp)⟩

/-- A positively weighted frontier edge disjoint from the removed disc
retains its weight after deletion. -/
theorem ringWeight_le_after_deletion (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ i, C i ≤ N.G) {K L : Set EuclideanPlane} (hL : IsClosed L) {u v : V}
    (havoid : ∀ e, N.G.IsLink e u v → graphDrawingEdgeSet P.Γ e ⊆ frontier (K ∪ L) →
      Disjoint (graphDrawingEdgeSet P.Γ e) L) :
    ringWeight P C R (K ∪ L) s(u, v) ≤ ringWeight P C R K s(u, v) := by
  classical
  unfold ringWeight
  apply Finset.sup_mono
  intro i hi
  obtain ⟨a, b, e, hab, heq, he, hfront, hside⟩ := (Finset.mem_filter.mp hi).2
  have hlink : N.G.IsLink e u v := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he.mono (hC i)
    · exact he.symm.mono (hC i)
  have hoff {z} (hz : z ∈ graphDrawingEdgeSet P.Γ e) : z ∉ L :=
    Set.disjoint_left.mp (havoid e hlink hfront) hz
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, a, b, e, hab, heq, he,
    fun z hz => (frontier_union_iff_of_notMem hL (hoff hz)).mp (hfront hz),
    fun z hz => (agrees_locally_union_iff hL (hoff hz)).mpr (hside z hz)⟩

/-- An edge on the old bank of a contained ear has smaller weight than
the new bank. This also applies to a pair without a boundary edge. -/
theorem ringWeight_lt_of_old_bank (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ i, C i ≤ N.G) (hR : ∀ i, IsClosedDisc (R i))
    (hbd : ∀ i, discBd (R i) = graphDrawingSubgraphU P.Γ (C i))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    {i : Fin s} (hL : L ⊆ R i) {u v : V}
    (hbank : ∀ e, N.G.IsLink e u v → graphDrawingEdgeSet P.Γ e ⊆ frontier D →
      graphDrawingEdgeSet P.Γ e ⊆ A) :
    ringWeight P C R D s(u, v) ≤ i.val := by
  classical
  unfold ringWeight
  apply Finset.sup_le
  intro j hj
  obtain ⟨a, b, e, _, heq, he, hfront, hside⟩ := (Finset.mem_filter.mp hj).2
  have hl : N.G.IsLink e u v := by
    rcases Sym2.eq_iff.mp heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he.mono (hC j)
    · exact he.symm.mono (hC j)
  obtain ⟨p, hp⟩ := (graphDrawingEdgeSet_mem P.Γ hl.edge_mem).2.2.1.isConnected.nonempty
  have hpL := H.A_subset_L (hbank e hl hfront hp)
  by_contra! h
  have hij : i ≤ j := Nat.le_of_lt_succ h
  rcases lt_or_eq_of_le hij with hij | rfl
  · have hpR : p ∈ discBd (R j) := (hbd j).symm ▸
      graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ he.edge_mem hp
    rw [← frontier_eq_discBd_plane (hR j), (hR j).isCompact.isClosed.frontier_eq] at hpR
    exact hpR.2 (hnest i j hij (hL hpL))
  · obtain ⟨O, hO, hpO, hEq⟩ := hside p hp
    obtain ⟨w, hwO, hwL⟩ := mem_closure_iff.mp
      ((closure_interior_of_isClosedDisc H.disc).symm ▸ hpL) O hO hpO
    exact Set.disjoint_left.mp H.disjoint_interior hwL
      (hEq.symm ▸ (show w ∈ O ∩ R i from ⟨hwO, hL (interior_subset hwL)⟩)).2

/-- Every edge on the new bank of a contained ear earns its ring's
weight, including the case of an ear consisting of a single edge. -/
theorem new_bank_pair_mem (P : Presentation N) {C : Graph V E} (hC : C ≤ N.G)
    {D L A B c R : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    (hR : IsClosedDisc R) (hL : L ⊆ R) (hc : c ⊆ discBd R) (hfeet : {x, y} ⊆ P.Γ.drawing.V)
    {u v : V} {e : E} (huv : u ≠ v) (he : C.IsLink e u v) (hec : graphDrawingEdgeSet P.Γ e ⊆ c) :
    s(u, v) ∈ ringBoundaryPairs P (D ∪ L) R C := by
  refine ⟨u, v, e, huv, rfl, he, ?_, ?_⟩
  · rw [frontier_eq_discBd_plane H.discW, H.bdW]
    exact hec.trans subset_union_right
  · intro z hz
    exact ear_inside_ring_agrees_near_bank H hR hL hc
      ⟨hec hz, fun h => edgeSet_disjoint_V P.Γ (hC.edgeSet_mono he.edge_mem) hz (hfeet h)⟩

/-- An exterior ear contained in ring `i` leaves every higher count
unchanged and strictly increases count `i` if its new bank supplies a
previously uncounted ring pair. -/
theorem exterior_ear_improves_score (P : Presentation N) {s : ℕ}
    (C : Fin s → Graph V E) (R : Fin s → Set EuclideanPlane)
    (hC : ∀ j, C j ≤ N.G) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData D c L A B x y)
    {i : Fin s} (hL : L ⊆ R i) (hc : c ⊆ discBd (R i)) (hfeet : {x, y} ⊆ P.Γ.drawing.V)
    {u v : V} {e : E} (huv : u ≠ v) (he : (C i).IsLink e u v)
    (hec : graphDrawingEdgeSet P.Γ e ⊆ c) (hnew : s(u, v) ∉ ringBoundaryPairs P D (R i) (C i)) :
    toColex (fun j : Fin s => (ringBoundaryPairs P D (R j) (C j)).ncard) <
      toColex (fun j : Fin s => (ringBoundaryPairs P (D ∪ L) (R j) (C j)).ncard) := by
  have heR {j : Fin s} {f : E} (hf : f ∈ E(C j)) : graphDrawingEdgeSet P.Γ f ⊆ discBd (R j) :=
    (hbd j).symm ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ hf
  have hdisj {j : Fin s} (hij : i < j) {f : E} (hf : f ∈ E(C j)) :
      Disjoint (graphDrawingEdgeSet P.Γ f) L :=
    Set.disjoint_left.mpr fun z hz hzL =>
      (((hR j).isCompact.isClosed.frontier_eq ▸
        ((frontier_eq_discBd_plane (hR j)).symm ▸ heR hf hz) : z ∈ R j \ interior (R j))).2
        (hnest _ _ hij (hL hzL))
  have hkeep {j : Fin s} (hij : i ≤ j) :
      ringBoundaryPairs P D (R j) (C j) ⊆ ringBoundaryPairs P (D ∪ L) (R j) (C j) := by
    rintro _ ⟨a, b, f, hab, rfl, hf, hfD, hfside⟩
    have hm {z} (hz : z ∈ graphDrawingEdgeSet P.Γ f) : z ∉ L := by
      rcases lt_or_eq_of_le hij with h | rfl
      · exact Set.disjoint_left.mp (hdisj h hf.edge_mem) hz
      · intro hzL
        obtain ⟨W, hW, hzW, hW'⟩ := hfside z hz
        obtain ⟨w, hwW, hwL⟩ := mem_closure_iff.mp
          ((closure_interior_of_isClosedDisc H.disc).symm ▸ hzL) W hW hzW
        exact Set.disjoint_left.mp H.disjoint_interior hwL
          (hW'.symm ▸ (show w ∈ W ∩ R i from ⟨hwW, hL (interior_subset hwL)⟩)).2
    exact ⟨a, b, f, hab, rfl, hf,
      fun z hz => (frontier_union_iff_of_notMem H.disc.isCompact.isClosed (hm hz)).mpr (hfD hz),
      fun z hz => (agrees_locally_union_iff H.disc.isCompact.isClosed (hm hz)).mp (hfside z hz)⟩
  have hsame (j : Fin s) (hij : i < j) :
      ringBoundaryPairs P D (R j) (C j) = ringBoundaryPairs P (D ∪ L) (R j) (C j) := by
    refine (hkeep hij.le).antisymm ?_
    rintro _ ⟨a, b, f, hab, rfl, hf, hfD, hfside⟩
    have hn {z} (hz : z ∈ graphDrawingEdgeSet P.Γ f) := Set.disjoint_left.mp (hdisj hij hf.edge_mem) hz
    exact ⟨a, b, f, hab, rfl, hf,
      fun z hz => (frontier_union_iff_of_notMem H.disc.isCompact.isClosed (hn hz)).mp (hfD hz),
      fun z hz => (agrees_locally_union_iff H.disc.isCompact.isClosed (hn hz)).mpr (hfside z hz)⟩
  have hpair := new_bank_pair_mem P (hC i) H (hR i) hL hc hfeet huv he hec
  refine ⟨i, fun j hj => congrArg Set.ncard (hsame j hj), ?_⟩
  exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hkeep le_rfl, fun hh => hnew (hh.symm ▸ hpair)⟩)
    (((N.finite_V.prod N.finite_V).image _).subset (ringBoundaryPairs_subset P _ _ (hC i)))

/-- In the no-edge case the ring disc itself strictly improves the score
when the ring has an edge with distinct ends. -/
theorem circuit_improves_score_of_no_edge (P : Presentation N) {s : ℕ}
    (C : Fin s → Graph V E) (R : Fin s → Set EuclideanPlane)
    (hC : ∀ j, IsGraphCircuit N.G (C j)) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    {D : Set EuclideanPlane} (hD : IsClosedDisc D) (hn : IsNormal P.Γ D) {i : Fin s}
    (hmeet : (interior D ∩ interior (R i)).Nonempty)
    (hno : ∀ e ∈ E(C i), ¬ graphDrawingEdgeSet P.Γ e ⊆ D)
    {u v : V} {e : E} (huv : u ≠ v) (he : (C i).IsLink e u v) :
    toColex (fun j : Fin s => (ringBoundaryPairs P D (R j) (C j)).ncard) <
      toColex (fun j : Fin s => (ringBoundaryPairs P (R i) (R j) (C j)).ncard) := by
  have hsub := (disc_inside_circuit_of_no_edge P.Γ (hC i) hD (hR i) hn (hbd i) hmeet hno).1
  have hmiss {T : Set EuclideanPlane} (hT : IsClosed T) (hTs : T ⊆ R i)
      {j : Fin s} (hij : i < j) : ringBoundaryPairs P T (R j) (C j) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro z ⟨a, b, f, _, _, hf, hfT, _⟩
    obtain ⟨x, hx⟩ := (graphDrawingEdgeSet_mem P.Γ ((hC j).1.edgeSet_mono hf.edge_mem)).2.2.1.isConnected.nonempty
    have hx' : x ∈ discBd (R j) := (hbd j).symm ▸
      graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ hf.edge_mem hx
    rw [← frontier_eq_discBd_plane (hR j), (hR j).isCompact.isClosed.frontier_eq] at hx'
    exact hx'.2 (hnest i j hij (hTs (hT.frontier_subset (hfT hx))))
  refine ⟨i, fun j hj => ?_, ?_⟩
  · rw [Pi.toColex_apply, Pi.toColex_apply, hmiss hD.isCompact.isClosed hsub hj,
      hmiss (hR i).isCompact.isClosed Subset.rfl hj]
  · have hzero : ringBoundaryPairs P D (R i) (C i) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      rintro z ⟨a, b, f, _, _, hf, hfD, _⟩
      exact hno f hf.edge_mem (hfD.trans hD.isCompact.isClosed.frontier_subset)
    have hpair : s(u, v) ∈ ringBoundaryPairs P (R i) (R i) (C i) := by
      refine ⟨u, v, e, huv, rfl, he, ?_, fun _ _ => ⟨univ, isOpen_univ, mem_univ _, rfl⟩⟩
      rw [frontier_eq_discBd_plane (hR i), hbd i]
      exact graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ he.edge_mem
    change (ringBoundaryPairs P D (R i) (C i)).ncard < (ringBoundaryPairs P (R i) (R i) (C i)).ncard
    rw [hzero, ncard_empty]
    exact (Set.ncard_pos (((N.finite_V.prod N.finite_V).image _).subset
      (ringBoundaryPairs_subset P _ _ (hC i).1))).mpr ⟨_, hpair⟩

/-- Removing a cap contained in a ring, at a bank of that ring, cannot
increase any ring count. The newly exposed bank faces the opposite way. -/
theorem score_le_after_removing_inner_cap (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, C j ≤ N.G) (hdisj : Pairwise fun i j => Disjoint V(C i) V(C j))
    {K L c : Set EuclideanPlane} (hK : IsClosedDisc K) (hL : IsClosedDisc L)
    {i : Fin s} (hLR : L ⊆ R i) (hKL : K ∩ L = c) (hsep : Disjoint (interior L) K)
    (hc : c ⊆ graphDrawingSubgraphU P.Γ (C i)) :
    toColex (fun j : Fin s => (ringBoundaryPairs P K (R j) (C j)).ncard) ≤
      toColex (fun j : Fin s => (ringBoundaryPairs P (K ∪ L) (R j) (C j)).ncard) := by
  apply Pi.toColex_monotone
  intro j
  have hf := ((N.finite_V.prod N.finite_V).image _).subset
    (ringBoundaryPairs_subset P (K ∪ L) (R j) (hC j))
  apply ncard_le_ncard _ hf
  rintro _ ⟨u, v, e, huv, rfl, he, heK, hside⟩
  have hoff {z} (hz : z ∈ graphDrawingEdgeSet P.Γ e) : z ∉ L := by
    intro hzL
    have hzc : z ∈ c := hKL ▸ ⟨hK.isCompact.isClosed.frontier_subset (heK hz), hzL⟩
    have heG := he.mono (hC j)
    have heC : e ∈ E(C i) := by
      rcases mem_subgraphU_cases P.Γ (hC i) (hc hzc) with
        ⟨w, hw, rfl⟩ | ⟨f, hf, hzf, _⟩
      · exact (edgeSet_disjoint_V P.Γ heG.edge_mem hz (vertexPt_mem_V P.Γ ((hC i).vertexSet_mono hw))).elim
      · exact (eq_of_mem_edgeSet P.Γ heG.edge_mem ((hC i).edgeSet_mono hf) hz hzf).symm ▸ hf
    have hei := ((hC i).isLink_iff heC).mpr heG
    have hji : j = i := by
      by_contra h
      exact Set.disjoint_left.mp (hdisj h) he.left_mem hei.left_mem
    subst j
    exact no_side_agreement_after_removing_inner_cap hL hLR hsep hzL (hside _ hz)
  exact ⟨u, v, e, huv, rfl, he,
    fun z hz => (frontier_union_iff_of_notMem hL.isCompact.isClosed (hoff hz)).mpr (heK hz),
    fun z hz => (agrees_locally_union_iff hL.isCompact.isClosed (hoff hz)).mp (hside _ hz)⟩

private theorem cap_retained_pairs_subset_old (P : Presentation N)
    {C : Graph V E} {T K L : Set EuclideanPlane} (hL : IsClosed L)
    (havoid : ∀ e ∈ E(C), Disjoint (graphDrawingEdgeSet P.Γ e) (K ∩ L))
    (hK : IsClosed K) : ringBoundaryPairs P K T C ⊆ ringBoundaryPairs P (K ∪ L) T C := by
  rintro _ ⟨u, v, e, huv, rfl, he, heK, hside⟩
  have hoff {z} (hz : z ∈ graphDrawingEdgeSet P.Γ e) : z ∉ L :=
    fun h => Set.disjoint_left.mp (havoid e he.edge_mem) hz ⟨hK.frontier_subset (heK hz), h⟩
  exact ⟨u, v, e, huv, rfl, he,
    fun z hz => (frontier_union_iff_of_notMem hL (hoff hz)).mpr (heK hz),
    fun z hz => (agrees_locally_union_iff hL (hoff hz)).mp (hside _ hz)⟩

private theorem disjoint_of_outside_bank {N : Neighborhood V E} (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    {K L c : Set EuclideanPlane} (hKL : K ∩ L = c) {i j : Fin s} (hij : i < j)
    (hc : c ⊆ discBd (R i)) {e : E} (he : e ∈ E(C j)) :
    Disjoint (graphDrawingEdgeSet P.Γ e) (K ∩ L) := by
  refine Set.disjoint_left.mpr fun z hz hzKL => ?_
  have hzR : z ∈ discBd (R j) :=
    (hbd j).symm ▸ graphDrawingEdgeSet_subset_subgraphU_of_mem P.Γ he hz
  have hzInt : z ∈ interior (R j) := hnest i j hij (discBd_subset _ (hc (hKL ▸ hzKL)))
  rw [interior_eq_discInt_plane (hR j)] at hzInt
  exact hzInt.2 hzR

/-- An old frontier edge meets the deleted cap precisely when it runs
along the deleted bank. A contact at a bank end does not meet the open edge. -/
theorem old_frontier_edge_meets_cap_iff (P : Presentation N)
    {K L c A B : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData K A L c B x y)
    (hfeet : {x, y} ⊆ P.Γ.drawing.V) {e : E} (he : e ∈ E(N.G))
    (hfront : graphDrawingEdgeSet P.Γ e ⊆ frontier (K ∪ L)) :
    (graphDrawingEdgeSet P.Γ e ∩ L).Nonempty ↔ graphDrawingEdgeSet P.Γ e ⊆ A := by
  have hbd : graphDrawingEdgeSet P.Γ e ⊆ discBd (K ∪ L) :=
    (frontier_eq_discBd_plane H.discW ▸ hfront)
  constructor
  · rintro ⟨z, hze, hzL⟩
    have hzA : z ∈ A := by
      rcases H.bdW ▸ hbd hze with hzB | hzA
      · have hzc : z ∈ c := H.L_inter ▸ ⟨hzL, discBd_subset _ (H.B_subset hzB)⟩
        exact (edgeSet_disjoint_V P.Γ he hze (hfeet (H.inter ▸ ⟨hzc, hzB⟩))).elim
      · exact hzA
    exact edge_in_bank P.Γ H.discW H.line H.ne
      (H.bdW.symm ▸ subset_union_right) hfeet he hbd ⟨z, hze, hzA⟩
  · intro h
    obtain ⟨z, hz⟩ := (graphDrawingEdgeSet_mem P.Γ he).2.2.1.isConnected.nonempty
    exact ⟨z, hz, H.c_subset_L (h hz)⟩

/-- The exposed ring edge counts on the frontier after deleting the
outside cap. -/
theorem outside_cap_pair_mem (P : Presentation N)
    {C : Graph V E} (hC : C ≤ N.G)
    {K R L c A B : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData K A L c B x y)
    (hR : IsClosedDisc R) (hc : c ⊆ discBd R) (hout : interior L ⊆ Rᶜ)
    (hfeet : {x, y} ⊆ P.Γ.drawing.V) {u v : V} {e : E}
    (hne : u ≠ v) (he : C.IsLink e u v) (hec : graphDrawingEdgeSet P.Γ e ⊆ c) :
    s(u, v) ∈ ringBoundaryPairs P K R C :=
  ⟨u, v, e, hne, rfl, he, hec.trans ((frontier_eq_discBd_plane H.disc₀).symm ▸ H.A_subset),
    fun _ hz => outside_cap_agrees_near_bank H hR hc hout
      ⟨hec hz, fun h => edgeSet_disjoint_V P.Γ (he.mono hC).edge_mem hz (hfeet h)⟩⟩

/-- Deleting an outside cap improves the ring score when the deletion
preserves every higher ring edge counted on the old frontier. -/
theorem outside_cap_improves_score (P : Presentation N) {s : ℕ} {C : Fin s → Graph V E}
    {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, C j ≤ N.G) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k)) (hsimple : IsSimpleGraph N.G)
    {K L c A B : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData K A L c B x y)
    {i : Fin s} (hc : c ⊆ discBd (R i)) (hout : interior L ⊆ (R i)ᶜ)
    (hfeet : {x, y} ⊆ P.Γ.drawing.V)
    (hprotect : ∀ j > i, ∀ e ∈ E(C j), graphDrawingEdgeSet P.Γ e ⊆ frontier (K ∪ L) →
      (∀ z ∈ graphDrawingEdgeSet P.Γ e, ∃ O, IsOpen O ∧ z ∈ O ∧ O ∩ (K ∪ L) = O ∩ R j) →
      Disjoint (graphDrawingEdgeSet P.Γ e) L)
    {u v : V} {e : E} (he : (C i).IsLink e u v) (hec : graphDrawingEdgeSet P.Γ e ⊆ c) :
    toColex (fun j : Fin s => (ringBoundaryPairs P (K ∪ L) (R j) (C j)).ncard) <
      toColex (fun j : Fin s => (ringBoundaryPairs P K (R j) (C j)).ncard) := by
  have hkeep {j : Fin s} (hij : i ≤ j) :
      ringBoundaryPairs P (K ∪ L) (R j) (C j) ⊆ ringBoundaryPairs P K (R j) (C j) := by
    rintro _ ⟨a, b, f, hab, rfl, hf, hfD, hside⟩
    have hm {z} (hz : z ∈ graphDrawingEdgeSet P.Γ f) : z ∉ L := by
      rcases lt_or_eq_of_le hij with h | rfl
      · exact Set.disjoint_left.mp (hprotect j h f hf.edge_mem hfD hside) hz
      · intro hzL
        obtain ⟨W, hW, hzW, heq⟩ := hside z hz
        obtain ⟨w, hwW, hwL⟩ := mem_closure_iff.mp
          ((closure_interior_of_isClosedDisc H.disc).symm ▸ hzL) W hW hzW
        exact hout hwL (heq ▸ (show w ∈ W ∩ (K ∪ L) from ⟨hwW, Or.inr (interior_subset hwL)⟩)).2
    exact ⟨a, b, f, hab, rfl, hf,
      fun z hz => (frontier_union_iff_of_notMem H.disc.isCompact.isClosed (hm hz)).mp (hfD hz),
      fun z hz => (agrees_locally_union_iff H.disc.isCompact.isClosed (hm hz)).mpr (hside z hz)⟩
  have heL := he.mono (hC i)
  have hne := hsimple.ne_of_isLink heL
  have hopen {z} (hz : z ∈ graphDrawingEdgeSet P.Γ e) : z ∈ c \ {x, y} :=
    ⟨hec hz, fun h => edgeSet_disjoint_V P.Γ heL.edge_mem hz (hfeet h)⟩
  have hpair : s(u, v) ∈ ringBoundaryPairs P K (R i) (C i) :=
    outside_cap_pair_mem P (hC i) H (hR i) hc hout hfeet hne he hec
  have hnew : s(u, v) ∉ ringBoundaryPairs P (K ∪ L) (R i) (C i) := by
    rintro ⟨a, b, f, _, hab, hf, hfD, _⟩
    have hfG : N.G.IsLink f u v := by
      rcases Sym2.eq_iff.mp hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hf.mono (hC i)
      · exact hf.symm.mono (hC i)
    have hfe := hsimple.2 f hfG.edge_mem e heL.edge_mem u v hfG heL
    obtain ⟨z, hz⟩ := (graphDrawingEdgeSet_mem P.Γ heL.edge_mem).2.2.1.isConnected.nonempty
    have hzK : z ∈ K := discBd_subset _ (H.A_subset (hec hz))
    have hzD := hfD (hfe.symm ▸ hz)
    rw [frontier_eq_discBd_plane H.discW, H.bdW] at hzD
    rcases hzD with hzD | hzD
    · exact (hopen hz).2 (H.inter ▸ ⟨hec hz, hzD⟩)
    · exact (hopen hz).2 (H.inter_c ⟨hzD, hzK⟩)
  refine ⟨i, fun j hj => congrArg Set.ncard ((hkeep hj.le).antisymm ?_), ?_⟩
  · exact cap_retained_pairs_subset_old P H.disc.isCompact.isClosed
      (fun _ he => disjoint_of_outside_bank P hR hbd hnest (inter_comm K L ▸ H.L_inter) hj hc he)
      H.disc₀.isCompact.isClosed
  · exact ncard_lt_ncard (ssubset_iff_subset_ne.mpr ⟨hkeep le_rfl, fun h => hnew (h.symm ▸ hpair)⟩)
      (((N.finite_V.prod N.finite_V).image _).subset (ringBoundaryPairs_subset P _ _ (hC i)))

/-- For an outside-cap deletion, higher scores are protected as soon as
the deleted bank has no counted edge of a higher ring. -/
theorem outside_cap_improves_score_of_no_higher_bank_edge (P : Presentation N) {s : ℕ}
    {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, C j ≤ N.G) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k)) (hsimple : IsSimpleGraph N.G)
    {K L c A B : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData K A L c B x y)
    {i : Fin s} (hc : c ⊆ discBd (R i)) (hout : interior L ⊆ (R i)ᶜ)
    (hfeet : {x, y} ⊆ P.Γ.drawing.V)
    (hbank : ∀ j > i, ∀ e ∈ E(C j), graphDrawingEdgeSet P.Γ e ⊆ A →
      ¬ ∀ z ∈ graphDrawingEdgeSet P.Γ e, ∃ O, IsOpen O ∧ z ∈ O ∧ O ∩ (K ∪ L) = O ∩ R j)
    {u v : V} {e : E} (he : (C i).IsLink e u v) (hec : graphDrawingEdgeSet P.Γ e ⊆ c) :
    toColex (fun j : Fin s => (ringBoundaryPairs P (K ∪ L) (R j) (C j)).ncard) <
      toColex (fun j : Fin s => (ringBoundaryPairs P K (R j) (C j)).ncard) := by
  apply outside_cap_improves_score P hC hR hbd hnest hsimple H hc hout hfeet _ he hec
  intro j hj f hf hfront hside
  rw [Set.disjoint_iff_inter_eq_empty, ← not_nonempty_iff_eq_empty,
    old_frontier_edge_meets_cap_iff P H hfeet ((hC j).edgeSet_mono hf) hfront]
  exact fun h => hbank j hj f hf h hside

/-- A normal disc with a clockwise boundary enumeration and occurrence
arcs that obey the ring-dependent budget at every cyclic gap. -/
structure WeightedCut (S U : Society V E) (P : Presentation N) {s : ℕ}
    (C : Fin s → Graph V E) (R : Fin s → Set EuclideanPlane) (d : ℕ) where
  disc : Set EuclideanPlane
  closedDisc : IsClosedDisc disc
  inner : P.Δ₀ ⊆ disc
  outer : disc ⊆ P.Δ
  normal : IsNormal P.Γ disc
  Ω : CyclicPerm V
  boundary : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier disc}
  param : Circle ≃ₜ subBd disc
  clockwiseParam : IsClockwiseDiscHomeo disc param
  agrees : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd disc) param
  n : ℕ
  t : Fin (n + 1) → V
  injective : Function.Injective t
  range_t : range t = Ω.bar
  clockwise : Ω.IsClockwiseSeq (List.ofFn t)
  arcs : BoundaryArcs V n
  covers : arcs.CoversEdges (coreInDisc S U P disc)
  root : ∀ i, i ∈ arcs.slots (t i)
  gap : ∀ i, (arcs.traversers V(coreInDisc S U P disc) i).ncard ≤
    d + 2 * ringWeight P C R disc s(t i, t (i + 1))

namespace WeightedCut

variable {P : Presentation N} {s d : ℕ} {C : Fin s → Graph V E}
  {R : Fin s → Set EuclideanPlane}

/-- Maximisation uses a finite set of score vectors, even though the
family of normal discs and decompositions can be infinite. -/
theorem exists_maximal (hC : ∀ i, C i ≤ N.G) (h : Nonempty (WeightedCut S U P C R d)) :
    ∃ W : WeightedCut S U P C R d,
      ∀ W' : WeightedCut S U P C R d,
        toColex (fun i : Fin s => (ringBoundaryPairs P W'.disc (R i) (C i)).ncard) ≤
          toColex (fun i : Fin s => (ringBoundaryPairs P W.disc (R i) (C i)).ncard) := by
  classical
  let A := (fun p : V × V => s(p.1, p.2)) '' (V(N.G) ×ˢ V(N.G))
  have hA : A.Finite := (N.finite_V.prod N.finite_V).image _
  let f (W : WeightedCut S U P C R d) : Colex (Fin s → ℕ) :=
    toColex (fun i => (ringBoundaryPairs P W.disc (R i) (C i)).ncard)
  let g (W : WeightedCut S U P C R d) : Fin s → Fin (A.ncard + 1) :=
    fun i => ⟨f W i, Nat.lt_succ_of_le
      (ncard_le_ncard (ringBoundaryPairs_subset P _ _ (hC i)) hA)⟩
  have hf : (range f).Finite := by
    refine ((Set.toFinite (range g)).image (fun v => toColex fun i => (v i).val)).subset ?_
    rintro _ ⟨W, rfl⟩
    exact ⟨g W, mem_range_self _, rfl⟩
  obtain ⟨W, hW⟩ := (show (f '' univ).Finite by simpa only [image_univ] using hf).exists_maximalFor'
    f univ (by obtain ⟨W⟩ := h; exact ⟨W, mem_univ W⟩)
  exact ⟨W, fun W' => le_of_not_gt fun hl =>
    hl.not_ge (hW.le_of_le (mem_univ W') hl.le)⟩

/-- A cut along a clean inner cuff has exactly the original core and
inherits the linear decomposition's budget, including its empty last gap. -/
theorem exists_on_clean_cuff (hcomp : S.IsComposition U N) (hinner : IsClosedDisc P.Δ₀)
    (hclean : P.Γ.drawing.U ∩ P.Δ₀ = ⋃ v ∈ N.Ω₀.bar, graphDrawingVertexSet P.Γ v)
    (hne : U.Ω.bar.Nonempty) (hd : U.HasLinearDecompositionOfDepthLE d) :
    ∃ W : WeightedCut S U P C R d, W.disc = P.Δ₀ ∧ W.Ω = U.Ω ∧
      coreInDisc S U P W.disc = U.G := by
  have hno (e : E) (he : e ∈ E(N.G)) : Disjoint (graphDrawingEdgeSet P.Γ e) P.Δ₀ := by
    rw [Set.disjoint_left]
    intro x hx he₀
    obtain ⟨v, hv, hxv⟩ := mem_iUnion₂.mp (hclean ▸
      (show x ∈ P.Γ.drawing.U ∩ P.Δ₀ from ⟨(graphDrawingEdgeSet_mem P.Γ he).2.1 hx |>.1, he₀⟩))
    exact edgeSet_disjoint_V P.Γ he hx
      ((mem_vertexSet_iff P.Γ (N.bar₀_subset hv)).mp hxv ▸ vertexPt_mem_V P.Γ (N.bar₀_subset hv))
  have hcore : coreInDisc S U P P.Δ₀ = U.G := by
    refine (Compatible.of_le_le (coreInDisc_le hcomp P _) hcomp.1.1.1).ext ?_ ?_
    · rw [coreInDisc, vertexSet_subgraphUnion, vertexSet_graphInDisc]
      apply union_eq_left.mpr
      rintro v ⟨hv, hvD⟩
      have hx : vertexPt P.Γ v ∈ P.Γ.drawing.U ∩ P.Δ₀ :=
        ⟨vertexPt_mem_U P.Γ hv, hvD ((mem_vertexSet_iff P.Γ hv).mpr rfl)⟩
      obtain ⟨w, hw, he⟩ := mem_iUnion₂.mp (hclean ▸ hx)
      have hvw := vertexPt_injOn P.Γ hv (N.bar₀_subset hw)
        ((mem_vertexSet_iff P.Γ (N.bar₀_subset hw)).mp he)
      exact U.bar_subset (hcomp.2.2.1 ▸ hvw.symm ▸ hw)
    · rw [coreInDisc, edgeSet_subgraphUnion hcomp.1.1.1
        ((graphInDisc_le P.Γ _).trans hcomp.1.1.2.1), edgeSet_graphInDisc P.Γ hinner.isCompact.isClosed]
      apply union_eq_left.mpr
      rintro e ⟨he, heD⟩
      obtain ⟨x, hx⟩ := (graphDrawingEdgeSet_mem P.Γ he).2.2.1.isConnected.nonempty
      exact (Set.disjoint_left.mp (hno e he) hx (heD hx)).elim
  obtain ⟨φ, hφ, hag⟩ : ∃ φ : Circle ≃ₜ subBd P.Δ₀, IsClockwiseDiscHomeo P.Δ₀ φ ∧
      DrawingAgreesWithOArcHomeo P.Γ N.Ω₀ (subBd P.Δ₀) φ := by
    rcases P.agrees_Δ₀ with h | ⟨_, h⟩
    · exact (hne.ne_empty (hcomp.2.2.1 ▸ h.2)).elim
    · exact h
  obtain ⟨n | n, t, X, hX, hdepth⟩ := hd
  · obtain ⟨v, hv⟩ := hne
    obtain ⟨i, _⟩ := hX.range_t ▸ hv
    exact Fin.elim0 i
  obtain ⟨a, b, hr, hedge, hgap, hlast⟩ := arcs_of_linear_decomposition hX hdepth
  refine ⟨⟨P.Δ₀, hinner, Subset.rfl, P.Δ₀_subset_Δ, ?_, U.Ω, ?_, φ, hφ,
    hcomp.2.2.1 ▸ hag, n, t, hX.injective_t, hX.range_t, hX.clockwise_t,
    ⟨a, b⟩, hcore.symm ▸ hedge, hr, ?_⟩, rfl, rfl, hcore⟩
  · rintro e he ⟨x, hx, hxF⟩
    exact (Set.disjoint_left.mp (hno e he) hx (hinner.isCompact.isClosed.frontier_subset hxF)).elim
  · rw [← hcomp.2.2.1, frontier_eq_discBd_plane hinner, ← subBd_eq_discBd_plane hinner]
    ext v
    exact ⟨fun hv => ⟨N.bar₀_subset hv, (P.mem_bd_Δ₀_iff v (N.bar₀_subset hv)).mpr hv⟩,
      fun hv => (P.mem_bd_Δ₀_iff v hv.1).mp hv.2⟩
  · change ∀ i, {v ∈ V(coreInDisc S U P P.Δ₀) | i ∈ arcGaps (a v) (b v)}.ncard ≤
      d + 2 * ringWeight P C R P.Δ₀ s(t i, t (i + 1))
    rw [hcore]
    intro i
    apply Nat.le_trans ?_ (Nat.le_add_right d _)
    by_cases hi : i = Fin.last n
    · rw [hi, hlast, ncard_empty]
      exact Nat.zero_le _
    · exact hgap (i.castPred hi)

/-- A bounded-depth core already carried by the nested presentation can
be used as the initial cut after shrinking its cuff. -/
theorem exists_initial_cut (hcomp : S.IsComposition U N) (hinner : IsClosedDisc P.Δ₀)
    (hC : N.IsNest P C) (hne : U.Ω.bar.Nonempty) (hd : U.HasLinearDecompositionOfDepthLE d) :
    ∃ Q : Presentation N, Q.Γ = P.Γ ∧ Q.Δ = P.Δ ∧ Q.Δ₀ ⊆ P.Δ₀ ∧
      IsClosedDisc Q.Δ₀ ∧ N.IsNest Q C ∧
      ∃ W : WeightedCut S U Q C R d, W.disc = Q.Δ₀ ∧ W.Ω = U.Ω ∧
        coreInDisc S U Q W.disc = U.G := by
  obtain ⟨Q, hΓ, hΔ, hsub, hdisc, hclean, hnest⟩ := shrink_presented_cuff P hinner hC
  exact ⟨Q, hΓ, hΔ, hsub, hdisc, hnest, exists_on_clean_cuff hcomp hdisc (hΓ.symm ▸ hclean) hne hd⟩

/-- Once all the rings lie inside the selected cut, reading its occurrence
arcs as linear bags gives the required bounded-depth nested truncation. -/
theorem restore (W : WeightedCut S U P C R d) (hcomp : S.IsComposition U N)
    (hinner : IsClosedDisc P.Δ₀) (hC : N.IsNest P C)
    (hrings : ∀ j, graphDrawingSubgraphU P.Γ (C j) ⊆ W.disc) :
    ∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧
      T.HasLinearDecompositionOfDepthLE (2 * (d + 2 * s)) :=
  restore_from_gap_assignment hcomp P hinner W.closedDisc W.inner W.outer W.normal
    W.clockwiseParam W.boundary W.agrees hC hrings W.injective W.range_t W.clockwise
    W.arcs W.covers W.root fun i => (W.gap i).trans
      (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (ringWeight_le _ _ _ _ _)) _)

/-- The global maximisation needs an improving admissible cut only for
the first omitted ring. The final conversion uses the same cut and nest. -/
theorem restore_of_improvement (hcomp : S.IsComposition U N)
    (hinner : IsClosedDisc P.Δ₀) (hC : N.IsNest P C) (hstart : Nonempty (WeightedCut S U P C R d))
    (himprove : ∀ (W : WeightedCut S U P C R d) (i : Fin s),
      (∀ j < i, graphDrawingSubgraphU P.Γ (C j) ⊆ W.disc) →
      ¬ graphDrawingSubgraphU P.Γ (C i) ⊆ W.disc →
      ∃ W' : WeightedCut S U P C R d,
        toColex (fun j : Fin s => (ringBoundaryPairs P W.disc (R j) (C j)).ncard) <
          toColex (fun j : Fin s => (ringBoundaryPairs P W'.disc (R j) (C j)).ncard)) :
    ∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧
      T.HasLinearDecompositionOfDepthLE (2 * (d + 2 * s)) := by
  obtain ⟨W, hW⟩ := exists_maximal (fun j => (hC.1 j).1) hstart
  apply W.restore hcomp hinner hC
  by_contra! h
  obtain ⟨i, hi, hmin⟩ := wellFounded_lt.has_min
    {j : Fin s | ¬ graphDrawingSubgraphU P.Γ (C j) ⊆ W.disc} h
  have hprior (j : Fin s) (hj : j < i) : graphDrawingSubgraphU P.Γ (C j) ⊆ W.disc := by
    by_contra hmiss
    exact hmin j hmiss hj
  obtain ⟨W', hlt⟩ := himprove W i hprior hi
  exact (hW W').not_gt hlt

end WeightedCut

end Paper2.ExtKNTW18Nest
