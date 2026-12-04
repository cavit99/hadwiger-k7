module

public import Paper2.ExtKNTW18Nest.WeightedEar
public import Paper2.ExtKNTW18Nest.RetainedEarSplice
import Paper2.ExtKNTW18Nest.EarOrder
import Paper2.ExtKNTW18Nest.RetainedEarWeights
import Mathlib.Algebra.Group.Fin.Basic

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Graph GraphMinor GraphMinor.Surface GraphMinor.GM09
open Paper2.ExtKNTW18 Paper2.ExtKNTW18Leaps

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

private theorem ear_swap_ends {D L A B c : Set EuclideanPlane} {x y : EuclideanPlane}
    (H : EarData D c L A B x y) : EarData D c L A B y x :=
  ⟨H.disc₀, H.line.symm, H.ne.symm, H.right_mem, H.left_mem, pair_comm x y ▸ H.inter_c,
    H.lineA.symm, H.lineB.symm, H.union, pair_comm x y ▸ H.inter,
    H.disc, H.bdL, H.L_inter, H.discW, H.bdW⟩

private theorem two_foot_arcs_of_length (G : Graph V E) {n : ℕ} (hn : n = 1)
    (t : Fin (n + 1) → V) : ∃ a : BoundaryArcs V n, a.CoversEdges G ∧
      (∀ j, j ∈ a.slots (t j)) ∧ ∀ j, (a.traversers V(G) j).ncard ≤ 1 := by
  subst n
  obtain ⟨a, hcover, h₀, h₁, hbound⟩ := two_foot_arcs G (t 0) (t 1)
  refine ⟨a, hcover, ?_, hbound⟩
  intro j
  fin_cases j
  · exact h₀
  · exact h₁

/-- Attaching a retained ear of the first missing tight ring preserves
the weighted budget and strictly increases the set of drawn ring edges
inside the cut. -/
theorem WeightedCut.improve_at_retained_ear (hcomp : S.IsComposition U N)
    (P : Presentation N) (hinner : IsClosedDisc P.Δ₀) (hsimple : IsSimpleGraph N.G)
    {s d : ℕ} {C : Fin s → Graph V E} {R : Fin s → Set EuclideanPlane}
    (hC : ∀ j, IsGraphCircuit N.G (C j)) (hR : ∀ j, IsClosedDisc (R j))
    (hbd : ∀ j, discBd (R j) = graphDrawingSubgraphU P.Γ (C j))
    (hdisj : Pairwise fun j k => Disjoint V(C j) V(C k))
    (hnest : ∀ j k, j < k → R j ⊆ interior (R k))
    (W : WeightedCut S U P C R d) (hd : 1 ≤ d)
    {ι : Type} {I : Set ι} {cs Ls As Bs : ι → Set EuclideanPlane} {xs ys : ι → EuclideanPlane}
    (F : EarFamily W.disc I cs Ls As Bs xs ys) {j : ι} (hj : j ∈ I)
    {i : Fin s} (hRc : R i ⊆ W.disc ∪ ⋃ k ∈ I, Ls k)
    (hcs : ∀ k ∈ I, cs k ⊆ discBd (R i)) (hLout : Ls j ⊆ P.Δ)
    (hfeet : {xs j, ys j} ⊆ P.Γ.drawing.V)
    (hconv : ∀ {Q : Graph V E} {u v : V}, IsGraphPathWithEnds N.G Q u v → u ≠ v →
      V(Q) ∩ V(C i) = {u, v} → Disjoint E(Q) E(C i) → graphDrawingSubgraphU P.Γ Q ⊆ R i →
      Disjoint W.disc (graphDrawingSubgraphU P.Γ Q \ {vertexPt P.Γ u, vertexPt P.Γ v}) → False) :
    ∃ W' : WeightedCut S U P C R d, W'.disc = W.disc ∪ Ls j ∧
      coreInDisc S U P W.disc < coreInDisc S U P W'.disc ∧
      retainedRingScore P C W.disc < retainedRingScore P C W'.disc := by
  let L := Ls j
  let A := As j
  let B := Bs j
  let c := cs j
  let x := xs j
  let y := ys j
  have H : EarData W.disc c L A B x y := F.ear j hj
  have hc := hcs j hj
  obtain ⟨n, m, t, w, p, q, Ω', ψ, hψ, hag', hΩ', ht, htr, htc, hw, hwr, hwc,
    hp, hq, hfirst, hends, htA, hwc', hadj, hsizeTail, htail,
    ΩL, ζ, hΩL, hagL, hbL, hcross₁, hcross₂⟩ :=
    exists_aligned_ear_enumerations P.Γ N.finite_V H W.clockwiseParam W.agrees W.boundary hfeet
  let tail := n - p.val
  have hn : p.val + tail = n := by have := p.isLt; dsimp [tail]; omega
  have hm : q.val + tail = m := by have := q.isLt; dsimp [tail]; omega
  let a (i : Fin (p.val + tail + 1)) := Fin.cast (congrArg (· + 1) hn) i
  let b (j : Fin (q.val + tail + 1)) := Fin.cast (congrArg (· + 1) hm) j
  let t' := t ∘ a
  let w' := w ∘ b
  have ha : Function.Bijective a := (Fin.castOrderIso (congrArg (· + 1) hn)).bijective
  have hb : Function.Bijective b := (Fin.castOrderIso (congrArg (· + 1) hm)).bijective
  have htr' : range t' = W.Ω.bar := by
    rw [show t' = t ∘ a from rfl, range_comp, ha.2.range_eq, image_univ, htr]
  have hwr' : range w' = Ω'.bar := by
    rw [show w' = w ∘ b from rfl, range_comp, hb.2.range_eq, image_univ, hwr]
  have htc' : W.Ω.IsClockwiseSeq (List.ofFn t') := by
    convert htc using 1
    exact List.ext_getElem (by simp [hn]) (by intros; simp only [List.getElem_ofFn]; rfl)
  have hwc'' : Ω'.IsClockwiseSeq (List.ofFn w') := by
    convert hwc using 1
    exact List.ext_getElem (by simp [hm]) (by intros; simp only [List.getElem_ofFn]; rfl)
  have hpA (j : Fin (p.val + 1)) :
      a (bankIndex tail j) = Fin.castLE (Nat.succ_le_of_lt p.isLt) j := rfl
  have hqC (j : Fin (q.val + 1)) :
      b (bankIndex tail j) = Fin.castLE (Nat.succ_le_of_lt q.isLt) j := rfl
  have hpEnd : a (bankIndex tail (Fin.last p.val)) = p := Fin.ext rfl
  have htail' (j : Fin (p.val + tail + 1)) (k : Fin (q.val + tail + 1))
      (hj : p.val ≤ j.val) (hk : k.val = q.val + (j.val - p.val)) :
      t' j = w' k := htail (a j) (b k) hj (by change q.val ≤ k.val; omega)
        (by change j.val - p.val = k.val - q.val; omega)
  have hlast : t p = w q := htail p q le_rfl le_rfl (by simp)
  have htV (j : Fin (n + 1)) : t j ∈ V(N.G) := (W.boundary ▸ htr ▸ mem_range_self j :
    t j ∈ {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier W.disc}).1
  have hwV (j : Fin (m + 1)) : w j ∈ V(N.G) := (hΩ' ▸ hwr ▸ mem_range_self j :
    w j ∈ {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier (W.disc ∪ L)}).1
  have hsv (j : Fin (n + 1)) : vertexPt P.Γ (t j) ∈ discBd W.disc :=
    frontier_eq_discBd_plane W.closedDisc ▸ (W.boundary ▸ htr ▸ mem_range_self j :
      t j ∈ {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ frontier W.disc}).2
      ((mem_vertexSet_iff P.Γ (htV j)).mpr rfl)
  have hr (v : V) (hv : v ∈ V(N.G)) (hvc : vertexPt P.Γ v ∈ c) : v ∈ range w :=
    hwr.symm ▸ hΩ'.symm ▸ ⟨hv, fun _ h => (mem_vertexSet_iff P.Γ hv).mp h ▸
      (frontier_eq_discBd_plane H.discW).symm ▸ H.bdW.symm ▸ Or.inr hvc⟩
  have hrangeC : range (w ∘ Fin.castLE (Nat.succ_le_of_lt q.isLt)) =
      {v ∈ V(N.G) | vertexPt P.Γ v ∈ c} := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨hwV _, (hwc' _).mpr (Nat.le_of_lt_succ j.isLt)⟩
    · rintro ⟨hv, hvc⟩
      obtain ⟨j, rfl⟩ := hr v hv hvc
      exact ⟨⟨j.val, Nat.lt_succ_of_le ((hwc' j).mp hvc)⟩, rfl⟩
  have hrangeA : range (t' ∘ bankIndex tail) =
      {v ∈ V(N.G) | graphDrawingVertexSet P.Γ v ⊆ A} := by
    ext v
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨htV _, fun _ h => (mem_vertexSet_iff P.Γ (htV _)).mp h ▸
        (htA _).mpr (Nat.le_of_lt_succ j.isLt)⟩
    · rintro ⟨hv, hvA⟩
      have hv' : v ∈ range t := htr.symm ▸ W.boundary.symm ▸
        ⟨hv, hvA.trans ((frontier_eq_discBd_plane H.disc₀).symm ▸ H.A_subset)⟩
      obtain ⟨j, rfl⟩ := hv'
      exact ⟨⟨j.val, Nat.lt_succ_of_le ((htA j).mp (hvA ((mem_vertexSet_iff P.Γ hv).mpr rfl)))⟩, rfl⟩
  let x' := vertexPt P.Γ (t 0)
  let y' := vertexPt P.Γ (t p)
  have hH : EarData W.disc c L A B x' y' := by
    change EarData W.disc c L A B (vertexPt P.Γ (t 0)) (vertexPt P.Γ (t p))
    rcases Set.pair_eq_pair_iff.mp hends with ⟨hx, hy⟩ | ⟨hx, hy⟩
    · exact hx.symm ▸ hy.symm ▸ H
    · exact hx.symm ▸ hy.symm ▸ ear_swap_ends H
  have hfeet' : {x', y'} ⊆ P.Γ.drawing.V := hends.symm ▸ hfeet
  have hends' : ({vertexPt P.Γ (w 0), vertexPt P.Γ (w q)} : Set EuclideanPlane) = {x', y'} := by
    rw [← hfirst, ← hlast]
  have hline : IsLineWithEnds c (vertexPt P.Γ (w 0)) (vertexPt P.Γ (w q)) :=
    hfirst ▸ hlast ▸ hH.line
  have hnew := consecutive_ring_edges_of_bank_order P.Γ hsimple (hC i) (hR i) (hbd i)
    hc w hw hwV q hq hline hwc' hr hadj
  obtain ⟨Qbank, f, aL, hQbank, hcQ, _, hf, hfLast, hcover, hroot, hport, hbudget, hzero, hreach⟩ :=
    schedule_retained_ear_from_banks P.Γ N.finite_V N.finite_E hsimple F W.closedDisc (hR i) W.normal
      hRc hcs hj (hC i) (hbd i) hfeet
      (fun hQ hne hV hE hR hD => hconv hQ hne hV hE hR (hD.mono_right sdiff_subset))
      (t ∘ Fin.castLE (Nat.succ_le_of_lt p.isLt)) (w ∘ Fin.castLE (Nat.succ_le_of_lt q.isLt))
      (ht.comp (Fin.castLE_injective _)) (hw.comp (Fin.castLE_injective _))
      hfirst hlast (hends'.trans hends) (fun j => (htA _).mpr (Nat.le_of_lt_succ j.isLt)) hrangeC
      (fun e j k hjk he hec => hadj e _ _ hjk he hec) hΩL hagL hbL hcross₁ hcross₂
  have hAnchors : ∀ j : Fin (q.val + 1), w' (bankIndex tail j) ∈ V(graphInDisc P.Γ L) := by
    intro j
    exact ⟨hwV _, fun _ h => (mem_vertexSet_iff P.Γ (hwV _)).mp h ▸
      H.c_subset_L ((hwc' _).mpr (Nat.le_of_lt_succ j.isLt))⟩
  have hEdges : ∀ j : Fin (q.val + tail + 1), j.val < q.val →
      ∃ e, (C i).IsLink e (w' j) (w' (j + 1)) ∧ graphDrawingEdgeSet P.Γ e ⊆ c := by
    intro j hj
    obtain ⟨e, he, hec⟩ := hnew (b j) hj
    have hstep : b (j + 1) = b j + 1 := by
      apply Fin.ext
      simp only [b, Fin.val_cast, Fin.val_add, Fin.val_one', hm]
    exact ⟨e, by simpa only [w', Function.comp_apply, hstep] using he, hec⟩
  have htCore : range t' ⊆ V(coreInDisc S U P W.disc) := by
    rintro v ⟨k, rfl⟩
    rw [coreInDisc, vertexSet_subgraphUnion, vertexSet_graphInDisc]
    exact Or.inr ⟨htV _, fun _ h => (mem_vertexSet_iff P.Γ (htV _)).mp h ▸
      discBd_subset _ (hsv _)⟩
  have hLocal : ∀ z ∈ c \ {x', y'}, ∃ O, IsOpen O ∧ z ∈ O ∧ O ∩ (W.disc ∪ L) = O ∩ R i := by
    intro z hz
    exact retained_ear_agrees_near_single_bank F W.closedDisc (hR i) hRc hcs hj (hends ▸ hz)
  have hArc : ∃ a : BoundaryArcs V (p.val + tail), a.CoversEdges (coreInDisc S U P W.disc) ∧
      (∀ j, j ∈ a.slots (t' j)) ∧
      (∀ (j : Fin q.val) (k : Fin (p.val + tail + 1)),
        k.val = min (f j.castSucc).val (p.val - 1) →
        (a.traversers V(coreInDisc S U P W.disc) k).ncard ≤ d + 2 * i.val) ∧
      ∀ (j : Fin (q.val + tail + 1)) (k : Fin (p.val + tail + 1)),
        q.val ≤ j.val → k.val = p.val + (j.val - q.val) →
        (a.traversers V(coreInDisc S U P W.disc) k).ncard ≤
          d + 2 * ringWeight P C R (W.disc ∪ L) s(w' j, w' (j + 1)) := by
    by_cases hsize : 2 ≤ p.val + tail
    · obtain ⟨arc, hcoverOld, hrootOld, hbudgetOld⟩ := W.exists_arcs_for_enumeration t' htr' htc'
      have htEnd : vertexPt P.Γ (t' (bankIndex tail (Fin.last p.val))) = y' := by
        change vertexPt P.Γ (t (a _)) = _
        rw [hpEnd]
      have hclasses := frontier_edge_of_bank_gap P.Γ H.disc₀ hH.lineA hH.lineB hH.union hH.inter
        hfeet' hsize t' (ht.comp ha.1) (fun j => htV _) (fun j => hsv _)
        (fun j => htA (a j)) rfl htEnd
      refine ⟨arc, hcoverOld, hrootOld, ?_, ?_⟩
      · intro j' k hk
        let r := w ∘ Fin.castLE (Nat.succ_le_of_lt q.isLt)
        have hrim (j' : Fin (q.val + 1)) (h₀ : j' ≠ 0) (hL : j' ≠ Fin.last q.val) :
            vertexPt P.Γ (r j') ∈ cs j \ {xs j, ys j} := by
          have hj' := (hrangeC ▸ mem_range_self j' : r j' ∈ {v ∈ V(N.G) | vertexPt P.Γ v ∈ c}).2
          refine ⟨hj', fun h => ?_⟩
          have he (a' b' : Fin (q.val + 1))
              (h : vertexPt P.Γ (r a') = vertexPt P.Γ (r b')) : a' = b' :=
            Fin.castLE_injective _ (hw (vertexPt_injOn P.Γ (hwV _) (hwV _) h))
          rcases (show vertexPt P.Γ (r j') ∈ {vertexPt P.Γ (r 0), vertexPt P.Γ (r (Fin.last q.val))}
            from (hends'.trans hends).symm ▸ h) with h | h
          · exact h₀ (he _ _ h)
          · exact hL (he _ _ h)
        have hlow := ringWeight_le_of_retained_ear_charge P (fun j => (hC j).1) hR hbd hnest
          F W.closedDisc W.normal hRc hcs hj hfeet hQbank hcQ hconv
          (show 0 < p.val from hp) t' r
          (fun j => (htA _).mpr (Nat.le_of_lt_succ j.isLt))
          (hends ▸ mem_insert _ _) (htEnd ▸ hends ▸ mem_insert_of_mem _ rfl) hrim
          (fun l hl e he hf => (hclasses l he hf).1 hl) hΩL hk (by
            refine (hreach j'.castSucc j'.castSucc_ne_last).imp_right ?_
            rintro ⟨k', Q, h₀, hL, _, hQ, hV, hQE⟩
            exact ⟨k', Q, h₀, hL, hQ, hV, hQE⟩)
        exact (hbudgetOld k).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 2 hlow) d)
      · exact retained_ear_unchanged_budget P (fun j => (hC j).1) hH hfeet' t' w' hfirst htail'
          (fun k e hk he hf => (hclasses k he hf).2 hk) arc hbudgetOld
    · have hlen : p.val + tail = 1 := by have : 0 < p.val := hp; omega
      obtain ⟨arc, hcoverOld, hrootOld, hbudgetOld⟩ :=
        two_foot_arcs_of_length (coreInDisc S U P W.disc) hlen t'
      exact ⟨arc, hcoverOld, hrootOld,
        fun _ k _ => (hbudgetOld k).trans (hd.trans (Nat.le_add_right _ _)),
        fun _ k _ _ => (hbudgetOld k).trans (hd.trans (Nat.le_add_right _ _))⟩
  obtain ⟨arc, hcoverOld, hrootOld, hselected, hunchanged⟩ := hArc
  exact weighted_splice_of_retained_ear hcomp P hinner hsimple (fun j => (hC j).1) hdisj
    hH W.inner (union_subset W.outer hLout) W.normal (hR i) (hbd i) hc hfeet' hLocal
    (show 0 < p.val from hp) (show 0 < q.val from hq) t' w' hrangeA htCore htail'
    hAnchors hEdges hψ hΩ' hag' (hw.comp hb.1) hwr' hwc'' arc hcoverOld hrootOld
    f hf hfLast aL hcover
    (fun j => by simpa only [w', Function.comp_apply, hqC] using hroot j)
    (fun j k h₁ h₂ => by simpa only [t', Function.comp_apply, hpA] using hport j k h₁ h₂)
    hbudget hzero hselected hunchanged

end Paper2.ExtKNTW18Nest
