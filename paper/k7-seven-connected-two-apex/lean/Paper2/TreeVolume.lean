module

public import Paper2.LeanChain
public import Paper2.Elementary

@[expose] public section

namespace Paper2

open SimpleGraph

variable {V : Type} [Fintype V] [DecidableEq V]
variable (T : SimpleGraph V) [DecidableRel T.Adj]

private def walkLayer (root : V) : ℕ → Finset V
  | 0 => {root}
  | i + 1 => (walkLayer root i).biUnion (fun v => T.neighborFinset v)

private theorem walk_end_mem_layer {root x : V} (p : T.Walk root x) :
    x ∈ walkLayer T root p.length := by
  induction p using Walk.concatRec with
  | Hnil => simp [walkLayer]
  | Hconcat p h ih =>
    rw [Walk.length_concat]
    exact Finset.mem_biUnion.2 ⟨_, ih, (T.mem_neighborFinset _ _).2 h⟩

private theorem card_walkLayer_le {D : ℕ} (hdeg : ∀ x, degree T x ≤ D) (root : V) (i : ℕ) :
    (walkLayer T root i).card ≤ D ^ i := by
  induction i with
  | zero => simp [walkLayer]
  | succ i ih =>
    calc
      (walkLayer T root (i + 1)).card ≤
          ∑ x ∈ walkLayer T root i, (T.neighborFinset x).card := Finset.card_biUnion_le
      _ ≤ ∑ _ ∈ walkLayer T root i, D := by
        apply Finset.sum_le_sum
        intro x _
        simpa [degree, SimpleGraph.ncard_neighborSet] using hdeg x
      _ ≤ D ^ (i + 1) := by
        simp only [Finset.sum_const, nsmul_eq_mul, pow_succ]
        exact Nat.mul_le_mul_right D ih

/-- The geometric-series bound used in Lemma 5.1. The graph need only be
connected: if no path from the root has length `h`, every vertex lies in one
of the first `h` walk layers. -/
theorem order_le_geometric_of_no_long_path {D h : ℕ} (root : V) (hc : T.Connected)
    (hdeg : ∀ x, degree T x ≤ D)
    (hpath : ¬ ∃ (v : V) (p : T.Walk root v), p.IsPath ∧ p.length = h) :
    Fintype.card V ≤ ∑ i ∈ Finset.range h, D ^ i := by
  have hcover : (Finset.range h).biUnion (walkLayer T root) = Finset.univ := by
    ext v
    have ⟨p, hp⟩ := hc.exists_isPath root v
    have hlen : p.length < h := by
      by_contra! hle
      exact hpath ⟨_, p.take h, hp.take _, by simp [min_eq_left hle]⟩
    simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_biUnion.2 ⟨p.length, Finset.mem_range.2 hlen, walk_end_mem_layer T p⟩
  calc
    Fintype.card V = ((Finset.range h).biUnion (walkLayer T root)).card := by simp [hcover]
    _ ≤ ∑ i ∈ Finset.range h, (walkLayer T root i).card := Finset.card_biUnion_le
    _ ≤ ∑ i ∈ Finset.range h, D ^ i := Finset.sum_le_sum fun i _ => card_walkLayer_le T hdeg root i

/-- Subject to the local degree bound on the decomposition tree, the exact
order threshold in Lemma 5.1 forces a tree path of the required length. -/
theorem long_path_of_order {U : Type} (G : SimpleGraph U) {w m : ℕ}
    (D : GraphMinor.Thomas.TreeDecomp G Set.univ V) (hw : D.WidthLE w)
    (hdeg : ∀ t, degree D.T t ≤ 5 * (w + 1).choose 6)
    (horder : chainOrderBound w m < order U) :
    ∃ (a b : V) (p : D.T.Walk a b), p.IsPath ∧ p.length = m ^ (w - 6) := by
  classical
  have := D.isTree.connected.nonempty
  let a := Classical.choice this
  by_contra! h
  have hpaths : ¬ ∃ (b : V) (p : D.T.Walk a b), p.IsPath ∧ p.length = m ^ (w - 6) :=
    fun ⟨b, p, hp, hlen⟩ => (h a b p hp) hlen
  have hgeom := order_le_geometric_of_no_long_path D.T a D.isTree.connected hdeg hpaths
  have hbags := order_le_bag_count G D hw
  apply (not_lt_of_ge (hbags.trans ?_)) horder
  unfold chainOrderBound
  rw [Nat.mul_comm (w + 1)]
  exact Nat.mul_le_mul_right _ hgeom

end Paper2
