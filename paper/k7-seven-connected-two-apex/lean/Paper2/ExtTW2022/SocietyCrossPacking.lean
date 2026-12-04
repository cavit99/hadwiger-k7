module

public import Paper2.ExtTW2022.OrderedCrossPacking
public import Paper2.ExtTW2022.TightBoundaryLinkage
import GraphMinor.GM09.Section2e
import GraphMinor.GM09.Restriction
import GraphMinor.Compute.Bridge13

public section

namespace Paper2.ExtTW2022

open GraphMinor GraphMinor.GM09 Paper2.Surfaces Set SimpleGraph

/-- The linear ranks obtained by cutting a cyclic order at a rim vertex. -/
structure RimLinearOrder {V : Type} (Ω : CyclicPerm V) where
  rank : V → ℕ
  injective : InjOn rank Ω.bar
  crosses_iff : ∀ ⦃a c b d⦄, a ∈ Ω.bar → c ∈ Ω.bar → b ∈ Ω.bar → d ∈ Ω.bar →
    rank a < rank c → rank b < rank d →
    (Ω.Crosses a c b d ↔
      (rank a < rank b ∧ rank b < rank c ∧ rank c < rank d) ∨
      (rank b < rank a ∧ rank a < rank d ∧ rank d < rank c))

/-- Enumerate the successor orbit starting at a specified rim vertex. -/
theorem exists_rim_linear_order_starting_at {V : Type} (Ω : CyclicPerm V) {v : V}
    (hv : v ∈ Ω.bar) : ∃ O : RimLinearOrder Ω, O.rank v = 0 := by
  classical
  obtain ⟨L, ⟨hNd, hNe, hBar, hNext⟩, hHead⟩ := Ω.exists_isOrbitList_starting_at hv
  let Ψ := CyclicPerm.ofNodupList L hNd hNe
  have hB : Ψ.bar = Ω.bar := hBar
  have hR : Ω.IsRestriction univ Ψ := by
    refine ⟨by rw [inter_univ]; exact hB, fun x hx => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hx
    have he : Ω (L[i]) = Ψ (L[i]) :=
      (hNext i hi).trans (CyclicPerm.ofNodupList_toFun_getElem L hNd hNe hi).symm
    exact ⟨1, le_rfl, by simpa using he, Ψ.bijOn.mapsTo hx, fun _ hj hlt => (by omega : False).elim⟩
  let rank (x : V) : ℕ := if hx : x ∈ L then CyclicPerm.indexOfMem L hx else 0
  have hRank {x : V} (hx : x ∈ L) : rank x = CyclicPerm.indexOfMem L hx := dite_eq_left hx
  have hGet {x : V} (hx : x ∈ L) : ∃ hi : rank x < L.length, L[rank x]'hi = x := by
    rw [hRank hx]
    exact ⟨CyclicPerm.indexOfMem_lt L hx, CyclicPerm.getElem_indexOfMem L hx⟩
  refine ⟨⟨rank, ?_, ?_⟩, ?_⟩
  · intro x hx y hy he
    obtain ⟨hi, hx'⟩ := hGet (hBar.symm ▸ hx)
    obtain ⟨_, hy'⟩ := hGet (hBar.symm ▸ hy)
    exact hx'.symm.trans (by simpa only [he] using hy')
  · intro a c b d ha hc hb hd hac hbd
    obtain ⟨ha', hA⟩ := hGet (hBar.symm ▸ ha)
    obtain ⟨hc', hC⟩ := hGet (hBar.symm ▸ hc)
    obtain ⟨hb', hB'⟩ := hGet (hBar.symm ▸ hb)
    obtain ⟨hd', hD⟩ := hGet (hBar.symm ▸ hd)
    have h := CyclicPerm.ofNodupList_crosses_iff L hNd hNe hac hc' hbd hd'
    rw [hA, hC, hB', hD, hR.crosses_iff, hB] at h
    simpa only [ha, hc, hb, hd, true_and] using h
  · have hZero : 0 < L.length := List.length_pos_iff.mpr hNe
    obtain ⟨_, he⟩ := hGet (hBar.symm ▸ hv)
    exact hNd.getElem_inj_iff.mp (he.trans (hHead hZero).symm)

/-- Enumerate the successor orbit and use its list indices as ranks. -/
theorem exists_rim_linear_order {V : Type} (Ω : CyclicPerm V) : Nonempty (RimLinearOrder Ω) := by
  by_cases h : Ω.bar.Nonempty
  · obtain ⟨v, hv⟩ := h
    obtain ⟨O, _⟩ := exists_rim_linear_order_starting_at Ω hv
    exact ⟨O⟩
  · exact ⟨fun _ => 0, fun _ hx => (h ⟨_, hx⟩).elim, fun _ _ _ _ ha => (h ⟨_, ha⟩).elim⟩

private theorem sorted_prefix_is_segment {V : Type} {Ω : CyclicPerm V}
    (O : RimLinearOrder Ω) (k : ℕ) : twSegment Ω {v ∈ Ω.bar | O.rank v < k} := by
  refine ⟨inter_subset_left, ?_⟩
  intro a b c d ha hc hb hd h
  have hCross : Ω.Crosses a c b d := Or.inl h
  obtain ⟨_, _, hb', hd', hac, hbd⟩ := Compute.crosses_mem_and_ne hCross
  have hrb : k ≤ O.rank b := by by_contra! ht; exact hb ⟨hb', ht⟩
  have hrd : k ≤ O.rank d := by by_contra! ht; exact hd ⟨hd', ht⟩
  have hContra {a c b d : V} (ha : a ∈ Ω.bar) (hc : c ∈ Ω.bar) (hb : b ∈ Ω.bar) (hd : d ∈ Ω.bar)
      (hac : O.rank a < O.rank c) (hbd : O.rank b < O.rank d)
      (h1 : O.rank c < k) (h2 : k ≤ O.rank b) (h : Ω.Crosses a c b d) : False := by
    rcases (O.crosses_iff ha hc hb hd hac hbd).mp h with h | h <;> omega
  rcases lt_or_gt_of_ne (O.injective.ne ha.1 hc.1 hac) with hac | hac <;>
    rcases lt_or_gt_of_ne (O.injective.ne hb' hd' hbd) with hbd | hbd
  · exact hContra ha.1 hc.1 hb' hd' hac hbd hc.2 hrb hCross
  · exact hContra ha.1 hc.1 hd' hb' hac hbd hc.2 hrd hCross.swap_right
  · exact hContra hc.1 ha.1 hb' hd' hac hbd ha.2 hrb hCross.swap_left
  · exact hContra hc.1 ha.1 hd' hb' hac hbd ha.2 hrd hCross.swap_left.swap_right

/-- A cross of `Ω` drawn by walks with all their vertices in `U`. -/
@[expose] def HasCrossIn {V : Type} (G : SimpleGraph V) (Ω : CyclicPerm V) (U : Set V) : Prop :=
  ∃ a c b d : V, ∃ p : G.Walk a c, ∃ q : G.Walk b d,
    p.IsPath ∧ q.IsPath ∧ Disjoint (twWalkVertices p) (twWalkVertices q) ∧
    Ω.Crosses a c b d ∧ twWalkVertices p ∪ twWalkVertices q ⊆ U

theorem OrderedCross.crosses {V : Type} {G : SimpleGraph V} {Ω : CyclicPerm V}
    (O : RimLinearOrder Ω) (C : OrderedCross G Ω.bar O.rank) : Ω.Crosses C.a C.c C.b C.d :=
  (O.crosses_iff C.a_mem C.c_mem C.b_mem C.d_mem (C.ab.trans C.bc) (C.bc.trans C.cd)).mpr
    (Or.inl ⟨C.ab, C.bc, C.cd⟩)

/-- Cyclic crosses can be oriented and labelled in increasing order. -/
theorem HasCrossIn.exists_orderedCross {V : Type} {G : SimpleGraph V} {Ω : CyclicPerm V} {U : Set V}
    (h : HasCrossIn G Ω U) (O : RimLinearOrder Ω) :
    ∃ C : OrderedCross G Ω.bar O.rank, C.vertices ⊆ U := by
  obtain ⟨a,c,b,d,p,q,hp,hq,hpq,hCross,hU⟩ := h
  have hSorted {a c b d : V} (p : G.Walk a c) (q : G.Walk b d) (hp : p.IsPath) (hq : q.IsPath)
      (hDis : Disjoint (twWalkVertices p) (twWalkVertices q)) (hCross : Ω.Crosses a c b d)
      (hU : twWalkVertices p ∪ twWalkVertices q ⊆ U)
      (hac : O.rank a < O.rank c) (hbd : O.rank b < O.rank d) :
      ∃ C : OrderedCross G Ω.bar O.rank, C.vertices ⊆ U := by
    obtain ⟨ha, hc, hb, hd, _, _⟩ := Compute.crosses_mem_and_ne hCross
    rcases (O.crosses_iff ha hc hb hd hac hbd).mp hCross with h | h
    · exact ⟨⟨a,b,c,d,p,q,hp,hq,hDis,ha,hb,hc,hd,h.1,h.2.1,h.2.2⟩, hU⟩
    · exact ⟨⟨b,a,d,c,q,p,hq,hp,hDis.symm,hb,ha,hd,hc,h.1,h.2.1,h.2.2⟩,
        union_subset (fun _ hx => hU (Or.inr hx)) (fun _ hx => hU (Or.inl hx))⟩
  have hRev {a b : V} (w : G.Walk a b) : twWalkVertices w.reverse = twWalkVertices w := by
    ext x
    change x ∈ w.reverse.support ↔ x ∈ w.support
    rw [Walk.support_reverse, List.mem_reverse]
  obtain ⟨ha, hc, hb, hd, hac, hbd⟩ := Compute.crosses_mem_and_ne hCross
  rcases lt_or_gt_of_ne (O.injective.ne ha hc hac) with hac | hac <;>
    rcases lt_or_gt_of_ne (O.injective.ne hb hd hbd) with hbd | hbd
  · exact hSorted p q hp hq hpq hCross hU hac hbd
  · exact hSorted p q.reverse hp hq.reverse (hRev q ▸ hpq) hCross.swap_right
      (hRev q ▸ hU) hac hbd
  · exact hSorted p.reverse q hp.reverse hq (hRev p ▸ hpq) hCross.swap_left
      (hRev p ▸ hU) hac hbd
  · exact hSorted p.reverse q.reverse hp.reverse hq.reverse (hRev p ▸ hRev q ▸ hpq)
      hCross.swap_left.swap_right (hRev p ▸ hRev q ▸ hU) hac hbd

/-- The inner graph of transaction depth `d` has `r+1` consecutive
crosses, or deleting at most `(2*d+1)*r` vertices makes it cross-free. -/
theorem consecutive_crosses_or_small_deletion {V : Type} [Finite V] {G : SimpleGraph V}
    {Ω : CyclicPerm V} {d : ℕ} (hDepth : twDepthAtMost G Ω d) (r : ℕ) (U : Set V) :
    (∃ Z : Set V, Z.ncard ≤ (2 * d + 1) * r ∧ ¬ HasCrossIn G Ω (U \ Z)) ∨
    ∃ O : RimLinearOrder Ω, ∃ C : Fin (r + 1) → OrderedCross G Ω.bar O.rank,
      (∀ i, (C i).vertices ⊆ U) ∧ Pairwise (fun i j => Disjoint (C i).vertices (C j).vertices) ∧
      ∀ ⦃i j⦄, i < j → ∀ ⦃x y⦄, x ∈ (C i).vertices → x ∈ Ω.bar →
        y ∈ (C j).vertices → y ∈ Ω.bar → O.rank x < O.rank y := by
  obtain ⟨O⟩ := exists_rim_linear_order Ω
  have hCut (k : ℕ) : ∃ Z : Set V, Z.ncard ≤ d ∧
      ∀ ⦃x y⦄, x ∈ Ω.bar → O.rank x < k → y ∈ Ω.bar → k ≤ O.rank y →
        ∀ p : G.Walk x y, (twWalkVertices p ∩ Z).Nonempty := by
    obtain ⟨Z, hSize, hSep⟩ := exists_interval_separator_of_twDepthAtMost hDepth
      (sorted_prefix_is_segment O k)
    exact ⟨Z, hSize, fun _ _ hx hx' hy hy' p => hSep ⟨hx, hx'⟩ ⟨hy, fun h =>
      (Nat.not_lt_of_ge hy') h.2⟩ p⟩
  rcases ordered_crosses_or_small_deletion G Ω.bar O.rank O.injective d hCut r U with h | h
  · obtain ⟨Z, hZ, hNo⟩ := h
    exact Or.inl ⟨Z, hZ, fun h => hNo (h.exists_orderedCross O)⟩
  · exact Or.inr ⟨O, h⟩

end Paper2.ExtTW2022
