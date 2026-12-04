module

public import Paper2.ExtKNTW18Nest.StartingCut
import Paper2.ExtKNTW18Leaps.RingConvexity

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.GM09 GraphMinor.Surface
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S : Society V E} {s : ℕ}

namespace StrictStartingCut

variable (K : StrictStartingCut S s)

/-- The inner bank of the annulus at ring `i` is the cuff for the first
ring, and otherwise the disc of the preceding ring. -/
def innerBank (i : Fin s) : Set EuclideanPlane :=
  if h : i.val = 0 then K.presentation.Δ₀ else K.ringDisc ⟨i.val - 1, by omega⟩

theorem innerBank_closedDisc (i : Fin s) : IsClosedDisc (K.innerBank i) := by
  unfold innerBank
  split
  · exact K.cuff
  · exact (K.discs _).1

theorem innerBank_subset_interior (i : Fin s) : K.innerBank i ⊆ interior (K.ringDisc i) := by
  unfold innerBank
  split
  · exact (K.encloses i).1
  · apply K.ordered
    change i.val - 1 < i.val
    omega

theorem cuff_subset_innerBank (i : Fin s) : K.presentation.Δ₀ ⊆ K.innerBank i := by
  unfold innerBank
  split
  · exact Subset.rfl
  · exact (K.encloses _).1.trans interior_subset

theorem prior_ring_subset_innerBank {i j : Fin s} (h : j < i) :
    K.ringDisc j ⊆ K.innerBank i := by
  have hi : i.val ≠ 0 := Nat.ne_of_gt (Nat.zero_le j.val |>.trans_lt h)
  let p : Fin s := ⟨i.val - 1, by omega⟩
  have hp : j ≤ p := by change j.val ≤ i.val - 1; omega
  rw [innerBank, dite_eq_right hi]
  change K.ringDisc j ⊆ K.ringDisc p
  rcases lt_or_eq_of_le hp with hj | hj
  · exact (K.ordered j p hj).trans interior_subset
  · exact hj ▸ Subset.rfl

/-- An internal chord of a tight ring must meet the inner bank of its
annulus, including when that bank is the cleaned cuff. -/
theorem no_annular_chord (i : Fin s) {Q : Graph V E} {u v : V}
    (hQ : IsGraphPathWithEnds K.exterior.G Q u v) (huv : u ≠ v)
    (hV : V(Q) ∩ V(K.ring i) = {u, v}) (hE : Disjoint E(Q) E(K.ring i))
    (hQR : graphDrawingSubgraphU K.presentation.Γ Q ⊆ K.ringDisc i)
    (hdisj : Disjoint (K.innerBank i) (graphDrawingSubgraphU K.presentation.Γ Q)) : False := by
  let A := interior (K.ringDisc i) \ graphDrawingSubgraphU K.presentation.Γ Q
  have hAc : IsOpen A := isOpen_interior.sdiff
    (isLineWithEnds_graphDrawingSubgraphU K.presentation.Γ hQ huv).1.isCompact.isClosed
  have hDA : K.innerBank i ⊆ A :=
    fun x hx => ⟨K.innerBank_subset_interior i hx, Set.disjoint_left.mp hdisj hx⟩
  have hD := K.innerBank_closedDisc i
  obtain ⟨z, hz⟩ := hD.nonempty_discInt
  let L := connectedComponentIn A z
  have hL : L ⊆ A := connectedComponentIn_subset A z
  have hpre : IsPreconnected (K.innerBank i) := by
    rw [← closure_interior_of_isClosedDisc hD, interior_eq_discInt_plane hD]
    exact hD.isPreconnected_discInt.closure
  have hDL : K.innerBank i ⊆ L :=
    hpre.subset_connectedComponentIn (discInt_subset _ hz) hDA
  obtain ⟨J, B, hJ, hB, hbd, hLB, hBR⟩ :=
    smaller_circuit_disc_of_internal_chord K.presentation.Γ (K.nest.1 i) (K.discs i).1 (K.discs i).2
      isPreconnected_connectedComponentIn (hL.trans (sdiff_subset.trans interior_subset))
      hQ huv hV hE hQR (Set.disjoint_left.mpr fun x hx => (hL hx).2)
  have hDB := hDL.trans (interior_maximal hLB hAc.connectedComponentIn)
  exact hBR.ne (K.tight i J B hJ hB hbd (K.cuff_subset_innerBank i |>.trans hDB)
    hBR.subset (fun j h => (K.prior_ring_subset_innerBank h).trans hDB))

/-- A cut with the same bound at every gap uses an empty ring family
in the weighted-cut interface. -/
abbrev UniformCut (d : ℕ) :=
  WeightedCut S K.core K.presentation (Fin.elim0 : Fin 0 → Graph V E)
    (Fin.elim0 : Fin 0 → Set EuclideanPlane) d

private theorem initial_uniform_cut :
    ∃ W : K.UniformCut 79, W.disc = K.presentation.Δ₀ := by
  have hz (z : Sym2 V) :
      ringWeight K.presentation K.ring K.ringDisc K.cut.disc z = 0 := by
    classical
    unfold ringWeight
    apply Nat.eq_zero_of_le_zero
    apply Finset.sup_le
    intro i hi
    obtain ⟨u, v, e, _, _, he, hfront, _⟩ := (Finset.mem_filter.mp hi).2
    have heN := (K.nest.1 i).1.edgeSet_mono he.edge_mem
    obtain ⟨x, hx⟩ := (graphDrawingEdgeSet_mem K.presentation.Γ heN).2.2.1.isConnected.nonempty
    have hi' : x ∈ interior (K.ringDisc i) := (K.encloses i).1
      (K.cut_eq ▸ K.cut.closedDisc.isCompact.isClosed.frontier_subset (hfront hx))
    rw [interior_eq_discInt_plane (K.discs i).1] at hi'
    exact (hi'.2 ((K.discs i).2.symm ▸
      graphDrawingEdgeSet_subset_subgraphU_of_mem K.presentation.Γ he.edge_mem hx)).elim
  let W : K.UniformCut 79 := {K.cut with
    gap := fun j => by
      have h := K.cut.gap j
      rw [hz, Nat.mul_zero, Nat.add_zero] at h
      exact h.trans (Nat.le_add_right _ _)}
  exact ⟨W, K.cut_eq⟩

/-- A uniform increase of two at each annulus suffices to restore the
whole nest by successive expansions in the fixed presentation. -/
theorem restore_of_annular_expansion
    (expand : ∀ (i : Fin s) (W : K.UniformCut (79 + 2 * i.val)),
      W.disc = K.innerBank i →
      ∃ W' : K.UniformCut (79 + 2 * (i.val + 1)), W'.disc = K.ringDisc i) :
    ∃ T O, IsPlanarTruncation S T O ∧ IsNestedSociety T s ∧
      T.HasLinearDecompositionOfDepthLE (2 * (79 + 2 * s)) := by
  have reach (i : Fin s) : ∃ W : K.UniformCut (79 + 2 * (i.val + 1)),
      W.disc = K.ringDisc i := by
    induction i using WellFoundedLT.induction with
    | ind i ih =>
      have hprev : ∃ W : K.UniformCut (79 + 2 * i.val), W.disc = K.innerBank i := by
        by_cases h : i.val = 0
        · have hd : 79 + 2 * i.val = 79 := by omega
          rw [hd, innerBank, dite_eq_left h]
          exact K.initial_uniform_cut
        · let j : Fin s := ⟨i.val - 1, by omega⟩
          have hj : j < i := by change i.val - 1 < i.val; omega
          have hv : j.val + 1 = i.val := by change i.val - 1 + 1 = i.val; omega
          have hd := congrArg (fun k : ℕ => 79 + 2 * k) hv
          rw [innerBank, dite_eq_right h, ← hd]
          exact ih j hj
      obtain ⟨W, hW⟩ := hprev
      exact expand i W hW
  obtain ⟨W, hall⟩ : ∃ W : K.UniformCut (79 + 2 * s),
      ∀ j, graphDrawingSubgraphU K.presentation.Γ (K.ring j) ⊆ W.disc := by
    by_cases hs : s = 0
    · obtain ⟨W, _⟩ : ∃ W : K.UniformCut (79 + 2 * s), W.disc = K.presentation.Δ₀ := by
        have hd : 79 + 2 * s = 79 := by omega
        rw [hd]
        exact K.initial_uniform_cut
      refine ⟨W, fun j => ?_⟩
      exact (not_lt_of_ge (Nat.zero_le j.val) (hs ▸ j.isLt)).elim
    · let i : Fin s := ⟨s - 1, by omega⟩
      have hi : i.val + 1 = s := by change s - 1 + 1 = s; omega
      obtain ⟨W, hW⟩ : ∃ W : K.UniformCut (79 + 2 * s), W.disc = K.ringDisc i := by
        have hd := congrArg (fun k : ℕ => 79 + 2 * k) hi
        rw [← hd]
        exact reach i
      refine ⟨W, fun j => ?_⟩
      have hji : j ≤ i := by change j.val ≤ s - 1; have := j.isLt; omega
      rw [hW, ← (K.discs j).2]
      refine (discBd_subset _).trans ?_
      rcases lt_or_eq_of_le hji with h | rfl
      · exact (K.ordered j i h).trans interior_subset
      · exact Subset.rfl
  refine restore_from_gap_assignment K.comp K.presentation K.cuff W.closedDisc W.inner W.outer
    W.normal W.clockwiseParam W.boundary W.agrees K.nest hall W.injective W.range_t W.clockwise
    W.arcs W.covers W.root (fun j => ?_)
  have hz := ringWeight_le K.presentation (Fin.elim0 : Fin 0 → Graph V E)
    Fin.elim0 W.disc s(W.t j, W.t (j + 1))
  have hg := W.gap j
  omega

end StrictStartingCut

end Paper2.ExtKNTW18Nest
