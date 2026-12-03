module

public import Paper2.ExtHT2018.ExpandedCircuits
public import Paper2.ExtHT2018.CrossCorners

/-! The two arcs of a circuit between prescribed vertices. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas

open SimpleGraph Set

variable {V : Type} [Finite V] {G : SimpleGraph V} {C : G.Subgraph}

private theorem circuit_next_eq (hc : IsCircuit C) {v a b c : V}
    (ha : C.Adj v a) (hb : C.Adj v b) (hc' : C.Adj v c) (hba : b ≠ a) (hca : c ≠ a) :
    b = c := by
  obtain ⟨x,y,_,h⟩ := exists_two_disk_neighbours hc v ha.fst_mem
  rcases (h a).mp ha with hax | hay
  · have hby := ((h b).mp hb).resolve_left (fun e => hba (e.trans hax.symm))
    have hcy := ((h c).mp hc').resolve_left (fun e => hca (e.trans hax.symm))
    exact hby.trans hcy.symm
  · have hbx := ((h b).mp hb).resolve_right (fun e => hba (e.trans hay.symm))
    have hcx := ((h c).mp hc').resolve_right (fun e => hca (e.trans hay.symm))
    exact hbx.trans hcx.symm

/-- Two simple paths through a circuit with the same ends and first
step coincide. -/
theorem IsCircuit.eq_path_of_snd_eq (hc : IsCircuit C) {a b : V} {p q : G.Walk a b}
    (hp : p.IsPath) (hq : q.IsPath) (hpC : p.toSubgraph ≤ C) (hqC : q.toSubgraph ≤ C)
    (hfirst : p.snd = q.snd) : p = q := by
  have equal (n : ℕ) (hn : n ≤ p.length) (hn' : n ≤ q.length) : p.getVert n = q.getVert n := by
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rcases n with _ | _ | n
      · simp
      · exact hfirst
      · have hprev := ih n (by omega) (by omega) (by omega)
        have hcur := ih (n+1) (by omega) (by omega) (by omega)
        have hOld := (hpC.2 (p.toSubgraph_adj_getVert (i := n) (by omega))).symm
        have hP := hpC.2 (p.toSubgraph_adj_getVert (i := n+1) (by omega))
        have hQ := hqC.2 (q.toSubgraph_adj_getVert (i := n+1) (by omega))
        have hpne : p.getVert (n+2) ≠ p.getVert n := fun e =>
          (by omega : n+2 ≠ n) (hp.getVert_injOn hn (show n ≤ p.length by omega) e)
        have hqne : q.getVert (n+2) ≠ p.getVert n := fun e =>
          (by omega : n+2 ≠ n) (hq.getVert_injOn hn' (show n ≤ q.length by omega) (e.trans hprev))
        exact circuit_next_eq hc hOld hP (hcur.symm ▸ hQ) hpne hqne
  have length_le {p q : G.Walk a b} (hq : q.IsPath)
      (hs : ∀ n, n ≤ p.length → n ≤ q.length → p.getVert n = q.getVert n) :
      q.length ≤ p.length := by
    by_contra! h
    have he : q.getVert p.length = q.getVert q.length := by
      rw [← hs p.length le_rfl h.le,Walk.getVert_length,Walk.getVert_length]
    exact h.ne (hq.getVert_injOn h.le (show q.length ≤ q.length from le_rfl) he)
  have hl := le_antisymm (length_le hp (fun n hn hn' => (equal n hn' hn).symm))
    (length_le hq equal)
  exact Walk.ext_getVert_le_length hl (fun n hn => equal n hn (hl ▸ hn))

/-- A simple path inside a circuit is a prefix of one of its two
orientations started at the initial vertex of the path. -/
theorem IsCircuit.path_eq_takeUntil_or_reverse [DecidableEq V] (hc : IsCircuit C)
    {a b : V} (c : G.Walk a a) (hcyc : c.IsCycle) (he : c.toSubgraph = C)
    (p : G.Walk a b) (hp : p.IsPath) (hsub : p.toSubgraph ≤ C) (hab : a ≠ b) :
    ∃ hb : b ∈ c.support, ∃ hb' : b ∈ c.reverse.support,
      p = c.takeUntil b hb ∨ p = c.reverse.takeUntil b hb' := by
  classical
  have hb : b ∈ c.support :=
    (Walk.mem_verts_toSubgraph c).mp (he.symm ▸ hsub.1 ((Walk.mem_verts_toSubgraph p).mpr p.end_mem_support))
  have hb' : b ∈ c.reverse.support := by rwa [Walk.support_reverse,List.mem_reverse]
  have h₁ : C.Adj a c.snd := he ▸ c.toSubgraph_adj_snd hcyc.not_nil
  have h₂ : C.Adj a c.reverse.snd := by
    have h := c.reverse.toSubgraph_adj_snd hcyc.reverse.not_nil
    rw [Walk.toSubgraph_reverse,he] at h
    exact h
  have hne : c.snd ≠ c.reverse.snd := by
    rw [Walk.snd_reverse]
    exact hcyc.snd_ne_penultimate
  have h₃ : C.Adj a p.snd := hsub.2 (p.toSubgraph_adj_snd (Walk.not_nil_of_ne hab))
  obtain ⟨x,y,_,h⟩ := exists_two_disk_neighbours hc a h₁.fst_mem
  have hcases : p.snd = c.snd ∨ p.snd = c.reverse.snd := by
    rcases (h _).mp h₁ with hx | hx
    · have hy := ((h _).mp h₂).resolve_left (fun e => hne (hx.trans e.symm))
      exact ((h _).mp h₃).imp (fun e => e.trans hx.symm) (fun e => e.trans hy.symm)
    · have hy := ((h _).mp h₂).resolve_right (fun e => hne (hx.trans e.symm))
      exact ((h _).mp h₃).elim (fun e => Or.inr (e.trans hy.symm)) (fun e => Or.inl (e.trans hx.symm))
  have take_sub (w : G.Walk a a) (h : w.toSubgraph = C) (hb : b ∈ w.support) :
      (w.takeUntil b hb).toSubgraph ≤ C := by
    calc
      _ ≤ ((w.takeUntil b hb).append (w.dropUntil b hb)).toSubgraph := by
        rw [Walk.toSubgraph_append]
        exact le_sup_left
      _ = C := congrArg Walk.toSubgraph (w.take_spec hb) |>.trans h
  refine ⟨hb,hb',hcases.imp (fun hs => ?_) (fun hs => ?_)⟩
  · exact hc.eq_path_of_snd_eq hp (hcyc.isPath_takeUntil hb) hsub (take_sub c he hb)
      (hs.trans (Walk.snd_takeUntil hab.symm c hb).symm)
  · exact hc.eq_path_of_snd_eq hp (hcyc.reverse.isPath_takeUntil hb') hsub
      (take_sub c.reverse (by rwa [Walk.toSubgraph_reverse]) hb')
      (hs.trans (Walk.snd_takeUntil hab.symm c.reverse hb').symm)

/-- Each arc between the ends of one leg contains exactly one foot of the
alternating leg. -/
theorem CyclicFour.path_contains_one_alternating_foot {a b c d : V}
    (h : CyclicFour C a b c d) (hc : IsCircuit C) (p : G.Walk a c)
    (hp : p.IsPath) (hpC : p.toSubgraph ≤ C) :
    (b ∈ p.support ∧ d ∉ p.support) ∨ (d ∈ p.support ∧ b ∉ p.support) := by
  classical
  obtain ⟨q,hq,hqC,i,j,k,hi,hij,hjk,hb,hm,hd⟩ := h
  have hi0 : 0 < i.val := hi
  have hij' : i.val < j.val := hij
  have hjk' : j.val < k.val := hjk
  have hne : a ≠ c := by
    intro he
    have hx : q.getVert 0 = q.getVert j.val := by simpa [hm] using he
    have hj := hq.getVert_injOn' (show 0 ≤ q.length - 1 by omega)
      (Nat.le_pred_of_lt j.isLt) hx
    omega
  have arc (w : G.Walk a a) (hw : w.IsCycle) {I J K : ℕ}
      (hIJ : I < J) (hJK : J < K) (hK : K < w.length) {b' d' : V}
      (hI : w.getVert I = b') (hJ : w.getVert J = c) (hK' : w.getVert K = d')
      (hmem : c ∈ w.support) :
      b' ∈ (w.takeUntil c hmem).support ∧ d' ∉ (w.takeUntil c hmem).support := by
    have ht := w.length_takeUntil_lt_length hmem hne.symm
    have hJ' : (w.takeUntil c hmem).length = J :=
      hw.getVert_injOn' (Nat.le_pred_of_lt ht) (Nat.le_pred_of_lt (by omega : J < w.length))
        ((w.getVert_length_takeUntil hmem).trans hJ.symm)
    have hIle : I ≤ (w.takeUntil c hmem).length := by omega
    refine ⟨Walk.mem_support_iff_exists_getVert.mpr ⟨I,(w.getVert_takeUntil hmem hIle).trans hI,hIle⟩,?_⟩
    intro hm'
    obtain ⟨n,hn,hn'⟩ := Walk.mem_support_iff_exists_getVert.mp hm'
    have he := hw.getVert_injOn' (show n ≤ w.length - 1 by omega) (Nat.le_pred_of_lt hK)
      ((w.getVert_takeUntil hmem hn').symm.trans (hn.trans hK'.symm))
    omega
  obtain ⟨h1,h2,hp' | hp'⟩ := hc.path_eq_takeUntil_or_reverse q hq hqC p hp hpC hne
  · exact Or.inl (hp'.symm ▸ arc q hq hij' hjk' k.isLt hb hm hd h1)
  · have get (n : ℕ) (hn : n ≤ q.length) :
        q.reverse.getVert (q.length - n) = q.getVert n := by
        rw [Walk.getVert_reverse,show q.length - (q.length - n) = n by omega]
    have hqr := q.length_reverse
    exact Or.inr (hp'.symm ▸ arc q.reverse hq.reverse
      (I := q.length - k.val) (J := q.length - j.val) (K := q.length - i.val)
      (by omega) (by omega) (by omega)
      ((get _ k.isLt.le).trans hd) ((get _ j.isLt.le).trans hm) ((get _ i.isLt.le).trans hb) h2)

end Paper2.Surfaces.HegdeThomas
