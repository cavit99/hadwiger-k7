module

public import Paper2.ExtHT2018.RimArcs

/-! Start a circuit traversal with a specified path on its rim. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V : Type} [Finite V] {G : SimpleGraph V} {C : G.Subgraph}

/-- A path in a circuit is the initial arc of an appropriately oriented
traversal starting at the first vertex of the path. -/
theorem IsCircuit.exists_cycle_starting_with_path (hC : IsCircuit C) {a b : V}
    (p : G.Walk a b) (hp : p.IsPath) (hpC : p.toSubgraph ≤ C) (hab : a ≠ b) :
    ∃ q : G.Walk b a, (p.append q).IsCycle ∧ (p.append q).toSubgraph = C := by
  classical
  have hC' := hC
  obtain ⟨r,w,hw,hwC⟩ := hC'
  have ha : a ∈ w.support := (Walk.mem_verts_toSubgraph w).mp
    (hwC.symm ▸ hpC.1 ((Walk.mem_verts_toSubgraph p).mpr p.start_mem_support))
  let R := w.rotate a ha
  have hR : R.IsCycle := hw.rotate ha
  have hRC : R.toSubgraph = C := (w.toSubgraph_rotate ha).trans hwC
  obtain ⟨h,hr,hp' | hp'⟩ := hC.path_eq_takeUntil_or_reverse R hR hRC p hp hpC hab
  · refine ⟨R.dropUntil b h,?_⟩
    rw [hp',R.take_spec h]
    exact ⟨hR,hRC⟩
  · refine ⟨R.reverse.dropUntil b hr,?_⟩
    rw [hp',R.reverse.take_spec hr,Walk.toSubgraph_reverse]
    exact ⟨hR.reverse,hRC⟩

omit [Finite V] in
/-- Among the distinct entries of a traversed circuit, membership in
its initial arc is exactly the index bound for that arc. -/
theorem cycle_initial_path_index {a b : V} (p : G.Walk a b) (q : G.Walk b a)
    (hR : (p.append q).IsCycle) (hab : a ≠ b) {i : ℕ} {t : V}
    (ht : (p.append q).support.dropLast[i]? = some t) :
    (t ∈ p.support ↔ i ≤ p.length) ∧ (i ≤ p.length → p.getVert i = t) := by
  obtain ⟨hi,ht'⟩ := List.getElem?_eq_some_iff.mp ht
  have hi' : i < (p.append q).length := by simpa [Walk.length_support] using hi
  have ht'' : (p.append q).getVert i = t := by
    simpa only [List.getElem_dropLast,Walk.support_getElem_eq_getVert] using ht'
  have hq : 0 < q.length := Walk.not_nil_iff_lt_length.mp (Walk.not_nil_of_ne hab.symm)
  have hpLen : p.length < (p.append q).length := by simp [Walk.length_append,hq]
  have index {j : ℕ} (hj : j ≤ p.length) : (p.append q).getVert j = p.getVert j := by
    rw [Walk.getVert_append',ite_eq_left hj]
  have get (hi : i ≤ p.length) := (index hi).symm.trans ht''
  refine ⟨⟨fun h => ?_,fun h => get h ▸ p.getVert_mem_support i⟩,get⟩
  obtain ⟨j,hj,hj'⟩ := Walk.mem_support_iff_exists_getVert.mp h
  have he := hR.getVert_injOn' (Nat.le_pred_of_lt hi')
    (Nat.le_pred_of_lt (hj'.trans_lt hpLen)) (ht''.trans ((index hj').trans hj).symm)
  exact he.symm ▸ hj'

end Paper2.Surfaces.HegdeThomas
