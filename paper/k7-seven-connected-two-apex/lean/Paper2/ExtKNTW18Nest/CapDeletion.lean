module

public import Paper2.ExtKNTW18Nest.WeightedEar
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

private theorem restrict_occurrence_arcs {G K : Graph V E} (hK : K ≤ G) (hfin : V(G).Finite)
    {n m : ℕ} {f : Fin (n + 1) → Fin (m + 1)} {g : Fin (m + 1) → Fin (n + 1)}
    (hfg : GaloisConnection f g) (a : BoundaryArcs V n) (ha : a.CoversEdges G) :
    ∃ b : BoundaryArcs V m, b.CoversEdges K ∧
      (∀ v, f '' a.slots v ⊆ b.slots v) ∧
      ∀ j, (b.traversers V(K) j).ncard ≤ (a.traversers V(G) (g j)).ncard := by
  choose lo hi hs hg using fun v : V => reindex_arc hfg (a.first v) (a.last v)
  let b : BoundaryArcs V m := ⟨lo, hi⟩
  refine ⟨b, ?_, hs, ?_⟩
  · intro e he
    obtain ⟨j, hj⟩ := ha e (hK.edgeSet_mono he)
    exact ⟨f j, fun v hv => hs v ⟨j, hj v (hv.mono hK), rfl⟩⟩
  · intro j
    refine ncard_le_ncard (fun _ hv => ⟨hK.vertexSet_mono hv.1, hg _ _ hv.2⟩)
      (hfin.subset fun _ hv => hv.1)

/-- A cap exposing a single ring edge uses only surviving old feet.
Collapse the deleted block towards its starting foot, then restrict
the reindexed arcs to the smaller core. -/
theorem delete_outside_cap_at_edge (hcomp : S.IsComposition U N) (P : Presentation N)
    (hsimple : IsSimpleGraph N.G) {s d : ℕ} {C : Fin s → Graph V E}
    {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, C j ≤ N.G) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hdisj : Pairwise fun j k => Disjoint V(C j) V(C k))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    {K L c A B : Set EuclideanPlane} {x y : EuclideanPlane} (H : EarData K A L c B x y)
    (hinner : P.Δ₀ ⊆ K) {i : Fin s} (hc : c ⊆ discBd (R i)) (hout : interior L ⊆ (R i)ᶜ)
    (hfeet : {x, y} ⊆ P.Γ.drawing.V)
    (hbank : ∀ j > i, ∀ e ∈ E(C j), graphDrawingEdgeSet P.Γ e ⊆ A →
      ¬ ∀ z ∈ graphDrawingEdgeSet P.Γ e, ∃ O, IsOpen O ∧ z ∈ O ∧ O ∩ (K ∪ L) = O ∩ R j)
    (W : WeightedCut S U P C R d) (hW : W.disc = K ∪ L)
    {p tail : ℕ} (hp : 0 < p) (hsize : 2 ≤ p + tail)
    (t : Fin (p + tail + 1) → V) (w : Fin (1 + tail + 1) → V)
    (ht : Function.Injective t) (htRange : range t = W.Ω.bar)
    (htClock : W.Ω.IsClockwiseSeq (List.ofFn t))
    (horder : ∀ j, vertexPt P.Γ (t j) ∈ A ↔ j.val ≤ p)
    (hx : vertexPt P.Γ (t 0) = x) (hy : vertexPt P.Γ (t (bankIndex tail (Fin.last p))) = y)
    (hfirst : t 0 = w 0)
    (htail : ∀ (j : Fin (p + tail + 1)) (k : Fin (1 + tail + 1)),
      p ≤ j.val → k.val = 1 + (j.val - p) → t j = w k)
    {Ω : CyclicPerm V} {φ : Circle ≃ₜ subBd K} (hφ : IsClockwiseDiscHomeo K φ)
    (hΩ : Ω.bar = {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier K})
    (hag : DrawingAgreesWithOArcHomeo P.Γ Ω (subBd K) φ)
    (hw : Function.Injective w) (hwRange : range w = Ω.bar) (hwClock : Ω.IsClockwiseSeq (List.ofFn w))
    {e : E} (he : (C i).IsLink e (w 0) (w 1)) (hec : graphDrawingEdgeSet P.Γ e ⊆ c) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = K ∧
      toColex (fun j : Fin s => (ringBoundaryPairs P W.disc (R j) (C j)).ncard) <
        toColex (fun j : Fin s => (ringBoundaryPairs P W'.disc (R j) (C j)).ncard) := by
  classical
  have hn := normal_of_ear_remainder P.Γ H (hR i) (hW ▸ W.normal)
    (normal_of_circuit_boundary P.Γ (hC i) (hR i) (hbd i)) hc hfeet
  have hcore := coreInDisc_mono hcomp P H.disc₀.isCompact.isClosed H.discW.isCompact.isClosed
    (subset_union_left : K ⊆ K ∪ L)
  have hfin := S.finite_V.subset (coreInDisc_le hcomp P (K ∪ L)).vertexSet_mono
  obtain ⟨a, ha, har, hgap⟩ := W.exists_arcs_for_enumeration t htRange htClock
  rw [hW] at ha hgap
  let b (j : Fin 2) : Fin (p + 1) := if j = 0 then 0 else Fin.last p
  have hb : Monotone b := by
    intro j k hj
    by_cases hk : k = 0
    · have he := le_antisymm (hk ▸ hj) (Fin.zero_le j)
      simp [b, hk, he]
    · simp [b, hk, Fin.le_last]
  have hbl : b (Fin.last 1) = Fin.last p := by simp [b]
  obtain ⟨f, g, hfg, hg, hgTail, hfTail, _⟩ := exists_band_reindex hp tail b hb hbl
  obtain ⟨a', ha', hs, htransfer⟩ := restrict_occurrence_arcs hcore hfin hfg a ha
  have hg₀ : g 0 = 0 := by
    apply Fin.ext
    rw [hg 0 (by simp)]
    simp [b]
  have hf₀ : f 0 = 0 := le_antisymm ((hfg 0 0).mpr (Fin.zero_le _)) (Fin.zero_le _)
  have hroot (k : Fin (1 + tail + 1)) : k ∈ a'.slots (w k) := by
    by_cases hk : k = 0
    · subst k
      simpa only [hf₀, hfirst] using hs (t 0) ⟨0, har 0, rfl⟩
    · have hk' : 1 ≤ k.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hk)
      let j : Fin (p + tail + 1) := ⟨p + (k.val - 1), by have := k.isLt; omega⟩
      have heq : f j = k := Fin.ext (by rw [hfTail j (by simp [j])]; dsimp [j]; omega)
      have hj := htail j k (by simp [j]) (by dsimp [j]; omega)
      simpa only [heq, hj] using hs (t j) ⟨j, har j, rfl⟩
  have hfront (j : Fin (p + tail + 1)) :
      t j ∈ V(N.G) ∧ graphDrawingVertexSet P.Γ (t j) ⊆ frontier (K ∪ L) := by
    have h : t j ∈ W.Ω.bar := htRange ▸ mem_range_self j
    rw [W.boundary, hW] at h
    exact h
  have hAB : A ∩ B = {x, y} := by
    refine subset_antisymm (fun z hz => H.inter_c ⟨hz.1, discBd_subset _ (H.B_subset hz.2)⟩) ?_
    exact pair_subset ⟨H.line.left_mem, H.lineB.left_mem⟩ ⟨H.line.right_mem, H.lineB.right_mem⟩
  have hclass := frontier_edge_of_bank_gap P.Γ H.discW H.line H.lineB
    ((union_comm A B).trans H.bdW.symm) hAB hfeet hsize t ht (fun j => (hfront j).1)
    (fun j => frontier_eq_discBd_plane H.discW ▸
      (hfront j).2 ((mem_vertexSet_iff P.Γ (hfront j).1).mpr rfl)) horder hx hy
  have hlink {j : Fin (p + tail + 1)} {k : Fin s} {u v : V} {e' : E}
      (hp : s(u, v) = s(t j, t (j + 1))) (hl : (C k).IsLink e' u v) :
      N.G.IsLink e' (t j) (t (j + 1)) := by
    rcases Sym2.eq_iff.mp hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hl.mono (hC k)
    · exact hl.symm.mono (hC k)
  have hweight₀ : ringWeight P C R (K ∪ L) s(t 0, t (0 + 1)) ≤ i.val + 1 := by
    unfold ringWeight
    apply Finset.sup_le
    intro k hk
    obtain ⟨u, v, f, _, hpair, hlf, hfront, hside⟩ := (Finset.mem_filter.mp hk).2
    have hfA := (hclass 0 (hlink hpair hlf) hfront).1 hp
    exact Nat.succ_le_succ (le_of_not_gt fun hik => hbank k hik f hlf.edge_mem hfA hside)
  have hweight_tail (j : Fin (p + tail + 1)) (hj : p ≤ j.val) :
      ringWeight P C R (K ∪ L) s(t j, t (j + 1)) ≤ ringWeight P C R K s(t j, t (j + 1)) := by
    apply ringWeight_le_after_deletion P hC H.disc.isCompact.isClosed
    intro f hl hfront
    have hfB := (hclass j hl hfront).2 hj
    refine Set.disjoint_left.mpr fun z hz hzL => ?_
    have hzc : z ∈ c := H.L_inter ▸ ⟨hzL, discBd_subset _ (H.B_subset (hfB hz))⟩
    exact edgeSet_disjoint_V P.Γ hl.edge_mem hz (hfeet (H.inter ▸ ⟨hzc, hfB hz⟩))
  have hne := hsimple.ne_of_isLink (he.mono (hC i))
  have hpair := outside_cap_pair_mem P (hC i) H (hR i) hc hout hfeet hne he hec
  let W' : WeightedCut S U P C R d :=
    ⟨K, H.disc₀, hinner, subset_union_left.trans (hW ▸ W.outer), hn,
      Ω, hΩ, φ, hφ, hag, 1 + tail, w, hw, hwRange, hwClock, a', ha', hroot, by
      intro j
      by_cases hj : j = 0
      · subst j
        rw [zero_add, ringWeight_eq_of_mem P hdisj hpair]
        have hle := htransfer 0
        rw [hg₀] at hle
        exact hle.trans ((hgap 0).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hweight₀) d))
      · have hj' : 1 ≤ j.val := Nat.one_le_iff_ne_zero.mpr (Fin.val_ne_of_ne hj)
        have hg' := hgTail j hj'
        rw [← matching_tail_pairs t w hfirst htail hj' hg']
        exact (htransfer j).trans ((hgap (g j)).trans
          (Nat.add_le_add_left (Nat.mul_le_mul_left 2 (hweight_tail (g j) (by omega))) d))⟩
  refine ⟨W', rfl, ?_⟩
  rw [hW]
  exact outside_cap_improves_score_of_no_higher_bank_edge P hC hR hbd hnest hsimple
    H hc hout hfeet hbank he hec

end Paper2.ExtKNTW18Nest
