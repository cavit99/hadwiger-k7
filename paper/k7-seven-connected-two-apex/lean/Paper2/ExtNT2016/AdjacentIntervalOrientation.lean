module

public import Paper2.ExtNT2016.SameSegmentGeometry
public import Paper2.ExtNT2016.EscapeFaceGeometry

/-! Consecutive segments follow opposite directions at a common branch. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V}

theorem directedPath_getVert_mem_segment (S : LadderSubdivision G) (d : DirectedSegment) (k : ℕ) :
    (directedPath S d).getVert k ∈ segmentVerts S d.1 := by
  have h := (directedPath S d).getVert_mem_support k
  obtain ⟨e, r⟩ := d
  cases r
  · exact h
  · change (S.path e).reverse.getVert k ∈ (S.path e).reverse.support at h
    rw [Walk.support_reverse, List.mem_reverse] at h
    exact h

private theorem cycleAdvance_one_injective {n : ℕ} : Function.Injective (fun i : Fin n => cycleAdvance i 1) := by
  intro i j h
  have hn := Nat.zero_lt_of_lt i.isLt
  have he := congrArg (fun k => cycleAdvance k (n - 1)) h
  rw [cycleAdvance_add, cycleAdvance_add, show 1 + (n - 1) = n by omega] at he
  apply Fin.ext
  have hz := congrArg Fin.val he
  simpa only [cycleAdvance, Nat.add_mod_right, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hz

/-- Two distinct segment intervals with a common branch must enter
and leave that branch in the cyclic boundary order. -/
theorem face_intervals_meet_orientation (S : LadderSubdivision G) (F : LadderFace)
    {e f : LadderEdge} {v : LadderVertex} (hef : e ≠ f) (he : e.incidentTo v) (hf : f.incidentTo v)
    (r s : Bool) (o t : Fin (F.boundaryList S).length)
    (h₀ : ∀ k ≤ (directedPath S (e, r)).length,
      (F.boundaryList S).get (cycleAdvance o k) = (directedPath S (e, r)).getVert k)
    (h₁ : ∀ k ≤ (directedPath S (f, s)).length,
      (F.boundaryList S).get (cycleAdvance t k) = (directedPath S (f, s)).getVert k) :
    (DirectedSegment.finish (e, r) = v ∧ DirectedSegment.start (f, s) = v) ∨
      (DirectedSegment.finish (f, s) = v ∧ DirectedSegment.start (e, r) = v) := by
  let p := directedPath S (e, r)
  let q := directedPath S (f, s)
  have hinj := List.nodup_iff_injective_get.mp (F.boundaryList_nodup S)
  have hp : 0 < p.length := Nat.pos_of_ne_zero fun h =>
    directedPath_nonnil S (e, r) (Walk.length_eq_zero_iff.mp h)
  have hq : 0 < q.length := Nat.pos_of_ne_zero fun h =>
    directedPath_nonnil S (f, s) (Walk.length_eq_zero_iff.mp h)
  have hv₀ : S.vertex v ∈ segmentVerts S e := (branch_on_edge S v e).mpr he
  have hv₁ : S.vertex v ∈ segmentVerts S f := (branch_on_edge S v f).mpr hf
  have endpoint (g : LadderEdge) (u : Bool) (h : g.incidentTo v) :
      DirectedSegment.start (g, u) = v ∨ DirectedSegment.finish (g, u) = v := by
    cases u
    · exact h.imp Eq.symm Eq.symm
    · exact h.elim (fun h => Or.inr h.symm) (fun h => Or.inl h.symm)
  rcases endpoint e r he with he₀ | he₁ <;> rcases endpoint f s hf with hf₀ | hf₁
  · exfalso
    have hpo : p.getVert 0 = S.vertex v := (Walk.getVert_zero p).trans (congrArg S.vertex he₀)
    have hqo : q.getVert 0 = S.vertex v := (Walk.getVert_zero q).trans (congrArg S.vertex hf₀)
    have hot : o = t := hinj (by
      have h := (h₀ 0 (Nat.zero_le _)).trans (hpo.trans (hqo.symm.trans (h₁ 0 (Nat.zero_le _)).symm))
      simpa only [cycleAdvance_zero] using h)
    have hEq : p.getVert 1 = q.getVert 1 :=
      (h₀ 1 hp).symm.trans (hot.symm ▸ h₁ 1 hq)
    have hne : p.getVert 1 ≠ S.vertex v := fun hh => (p.adj_getVert_succ (i := 0) hp).ne
      (hpo.trans hh.symm)
    exact hef (segment_eq_of_two_common S hne
      (directedPath_getVert_mem_segment S (e, r) 1) hv₀
      (hEq.symm ▸ directedPath_getVert_mem_segment S (f, s) 1) hv₁)
  · exact Or.inr ⟨hf₁, he₀⟩
  · exact Or.inl ⟨he₁, hf₀⟩
  · exfalso
    have hpo : p.getVert p.length = S.vertex v := (Walk.getVert_length p).trans (congrArg S.vertex he₁)
    have hqo : q.getVert q.length = S.vertex v := (Walk.getVert_length q).trans (congrArg S.vertex hf₁)
    have hot : cycleAdvance o p.length = cycleAdvance t q.length :=
      hinj ((h₀ _ le_rfl).trans (hpo.trans (hqo.symm.trans (h₁ _ le_rfl).symm)))
    have hprev : cycleAdvance o (p.length - 1) = cycleAdvance t (q.length - 1) := by
      apply cycleAdvance_one_injective
      change cycleAdvance (cycleAdvance o (p.length - 1)) 1 =
        cycleAdvance (cycleAdvance t (q.length - 1)) 1
      rw [cycleAdvance_add, cycleAdvance_add, Nat.sub_add_cancel hp, Nat.sub_add_cancel hq]
      exact hot
    have hEq : p.getVert (p.length - 1) = q.getVert (q.length - 1) :=
      (h₀ _ (Nat.sub_le ..)).symm.trans (hprev.symm ▸ h₁ _ (Nat.sub_le ..))
    have hn : p.length - 1 < p.length := by omega
    have hne : p.getVert (p.length - 1) ≠ S.vertex v := fun hh => (p.adj_getVert_succ hn).ne
      (hh.trans ((congrArg p.getVert (Nat.sub_add_cancel hp)).trans hpo).symm)
    exact hef (segment_eq_of_two_common S hne
      (directedPath_getVert_mem_segment S (e, r) _) hv₀
      (hEq.symm ▸ directedPath_getVert_mem_segment S (f, s) _) hv₁)

end Paper2.ExtNT2016
