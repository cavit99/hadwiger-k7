module

public import Paper2.ExtLinkages.CrossedPaths
public import Paper2.ExtLinkages.LargeSociety
import Paper2.ExtLinkages.CapDecomposition
import Paper2.ExtLinkages.SubdivisionMinor
import GraphMinor.GM01.PathLastEdgeCover
import GraphMinor.GM01.SubdivisionConnected
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section10e
import Mathlib.Data.List.FinRange

/-! The oriented separated doublecross with a disjoint connector, and
the cap contraction when the connector attaches to two combed bumps. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 SectionRailBoundary

private theorem insert_around {V : Type} {Ω : CyclicPerm V} {p x q a : V} {L R : List V}
    (h : Ω.IsClockwiseSeq (L ++ [p, x, q] ++ R))
    (ha : a ∈ Ω.interval p q) (hn : a ≠ x) :
    ∃ after : Bool, Ω.IsClockwiseSeq
      (L ++ [p] ++ (if after then [x, a] else [a, x]) ++ [q] ++ R) := by
  have hs : ([p, x, q] : List V).Sublist (L ++ [p, x, q] ++ R) :=
    (List.sublist_append_right _ _).trans (List.sublist_append_left _ _)
  have hpxq := h.sublist hs
  have hx : x ∈ Ω.interval p q :=
    Ω.mem_interval_of_lt hpxq (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp)
  rw [Ω.interval_eq_union_of_mem hx] at ha
  rcases ha with (ha | ha) | ha
  · exact ⟨false, by
      simpa only [Bool.false_eq_true, ↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        using insert_in_clockwise_gap (L := L) (R := q :: R)
          (show Ω.IsClockwiseSeq (L ++ p :: x :: q :: R) from by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using h) ha⟩
  · exact (hn ha).elim
  · exact ⟨true, by
      simpa only [↓reduceIte, List.append_assoc, List.cons_append, List.nil_append]
        using insert_in_clockwise_gap (L := L ++ [p]) (R := R)
          (show Ω.IsClockwiseSeq ((L ++ [p]) ++ x :: q :: R) from by
            simpa only [List.append_assoc, List.cons_append, List.nil_append] using h) ha⟩

private theorem clockwise_doublecross_slots {V : Type} {Ω : CyclicPerm V}
    {u v : Fin 4 → V} {a b : V}
    (h : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (ha : a ∈ Ω.interval (v 3) (u 1)) (hb : b ∈ Ω.interval (v 1) (u 3))
    (hna : a ≠ u 0) (hnb : b ≠ u 2) :
    ∃ first second : Bool, Ω.IsClockwiseSeq (List.ofFn
      (![if first then u 0 else a, if first then a else u 0, u 1, v 0, v 1,
        if second then u 2 else b, if second then b else u 2, u 3, v 2, v 3] : Fin 10 → V)) := by
  have hrot : Ω.IsClockwiseSeq [v 3, u 0, u 1, v 0, v 1, u 2, u 3, v 2] :=
    (show Ω.IsClockwiseSeq ([u 0, u 1, v 0, v 1, u 2, u 3, v 2] ++ [v 3]) from h).append_comm
  obtain ⟨first, hfirst⟩ := insert_around (L := []) (R := [v 0, v 1, u 2, u 3, v 2])
    hrot ha hna
  let A := if first then [u 0, a] else [a, u 0]
  have hin : Ω.IsClockwiseSeq (([v 3] ++ A ++ [u 1, v 0]) ++ [v 1, u 2, u 3] ++ [v 2]) := by
    simpa only [A, List.append_assoc, List.cons_append, List.nil_append] using hfirst
  obtain ⟨second, hsecond⟩ := insert_around hin hb hnb
  let B := if second then [u 2, b] else [b, u 2]
  have horder : Ω.IsClockwiseSeq
      ([v 3] ++ (A ++ [u 1, v 0, v 1] ++ B ++ [u 3, v 2])) := by
    simpa only [A, B, List.append_assoc, List.cons_append, List.nil_append] using hsecond
  refine ⟨first, second, ?_⟩
  cases first <;> cases second <;> exact horder.append_comm

/-- The orientation-consistent separated doublecross forces a minor
when its connector is disjoint from the four bumps. -/
theorem separated_doublecross_disjoint_connector_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      HasSeparatedDoublecrossOrientedDisjoint S → IsMinor (clique 6) G := by
  obtain ⟨L, hL, hm⟩ := gap_doublecross_minor_of_deep_nest
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hn ⟨Ω, u, v, P, Q, a, b, hΩ, hcw, hP, hd, hQ, ha, hb, hQP⟩
  have hQd (i : Fin 4) : Disjoint V(Q) V(P i) :=
    hQP.mono_right (subset_iUnion (fun j => V(P j)) i)
  have ha' : a ∈ Ω.interval (v 3) (u 1) := by
    rcases ha.1 with hp | ((rfl | rfl) | hi)
    · exact (Set.disjoint_left.mp (hQd 0) hQ.left_mem hp).elim
    · exact (ha.2 (Or.inr (Or.inr rfl))).elim
    · exact (ha.2 (Or.inl rfl)).elim
    · exact hi
  have hb' : b ∈ Ω.interval (v 1) (u 3) := by
    rcases hb.1 with hp | ((rfl | rfl) | hi)
    · exact (Set.disjoint_left.mp (hQd 2) hQ.right_mem hp).elim
    · exact (hb.2 (Or.inl rfl)).elim
    · exact (hb.2 (Or.inr (Or.inr rfl))).elim
    · exact hi
  have hna : a ≠ u 0 := fun he => Set.disjoint_left.mp (hQd 0) hQ.left_mem
    (he.symm ▸ (hP 0).1.1.left_mem)
  have hnb : b ≠ u 2 := fun he => Set.disjoint_left.mp (hQd 2) hQ.right_mem
    (he.symm ▸ (hP 2).1.1.left_mem)
  obtain ⟨first, second, horder⟩ := clockwise_doublecross_slots hcw ha' hb' hna hnb
  let t : Fin 10 → V := ![if first then u 0 else a, if first then a else u 0, u 1, v 0, v 1,
    if second then u 2 else b, if second then b else u 2, u 3, v 2, v 3]
  let F : Fin 5 → Graph V (Sym2 V) := ![P 0, P 1, P 2, P 3, Q]
  have hbar : Ω.bar = S.Ω.bar := by rcases hΩ with rfl | rfl <;> rfl
  have hab : a ≠ b := by
    have hi := (List.nodup_ofFn.mp horder.1).ne
      (show gapDoublecrossLeft first second 4 ≠ gapDoublecrossRight second 4 from by
        cases first <;> cases second <;> decide)
    change t (gapDoublecrossLeft first second 4) ≠ t (gapDoublecrossRight second 4) at hi
    cases first <;> cases second <;> exact hi
  have hends : S.IsOmegaPathWithEnds Q a b :=
    ⟨hQ, hab, hbar ▸ ha'.1.1, hbar ▸ hb'.1.1⟩
  refine hm first second Ω t F hs hSG hcomp hn hΩ horder ?_ ?_
  · intro i
    fin_cases i <;> cases first <;> cases second <;> first | exact (hP _).1 | exact hends
  · intro i j hij
    fin_cases i <;> fin_cases j <;>
      first | exact (hij rfl).elim | exact hd (by decide) |
        exact hQd _ | exact (hQd _).symm

private theorem prefix_contact {V : Type} {G : SimpleGraph V}
    {P : Graph V (Sym2 V)} {a b : V} (hP : IsGraphPathWithEnds (Graph.ofSimpleGraph G) P a b)
    (hab : a ≠ b) :
    (G.induce (V(P) \ {b})).Connected ∧
      ∃ z ∈ V(P) \ {b}, G.Adj z b := by
  obtain ⟨e, z, A, he, hAP, hA, hbA, hVP⟩ :=
    GM01.exists_last_edge_with_vertex_cover hP hab
  have hV : V(A) = V(P) \ {b} := by
    rw [hVP]
    ext x
    simp only [mem_sdiff, mem_insert_iff, mem_singleton_iff]
    exact ⟨fun hx => ⟨Or.inr hx, fun he => hbA (he ▸ hx)⟩,
      fun ⟨hx, hne⟩ => hx.resolve_left hne⟩
  have hAdj := he.mono hP.le
  rw [Graph.ofSimpleGraph_isLink] at hAdj
  have hzb : G.Adj z b := by simpa only [hAdj.1, SimpleGraph.mem_edgeSet] using hAdj.2
  exact ⟨hV ▸ connected_induced_of_graphConnected hA.le (GM01.graphConnected_of_isGraphPath hA),
    z, hV ▸ hA.right_mem, hzb⟩

private def crossFirst : Fin 4 → Fin 8 := ![0, 1, 4, 5]

private def crossLast : Fin 4 → Fin 8 := ![2, 3, 6, 7]

private def crossIndex : Fin 8 → Fin 4 := ![0, 1, 0, 1, 2, 3, 2, 3]

private theorem crossIndex_first : ∀ i : Fin 4, crossIndex (crossFirst i) = i := by decide

private theorem crossIndex_last : ∀ i : Fin 4, crossIndex (crossLast i) = i := by decide

private theorem crossIndex_classify :
    ∀ k : Fin 8, k = crossFirst (crossIndex k) ∨ k = crossLast (crossIndex k) := by decide

private theorem crossFirst_ne_last : ∀ i : Fin 4, crossFirst i ≠ crossLast i := by decide

/-- The eight feet are in the order of the two crossed pairs. The connector
may meet the first and third bumps or their first rim bags. This also
allows connector feet on extra rails already merged with their
neighbouring bump rails. -/
theorem separated_doublecross_minor_of_rooted_bumps {V : Type} {G : SimpleGraph V}
    (R : MinorModel (ringGrid 3 8) G) {X : Set V} (hR : ∀ k, R.bag k ⊆ X)
    (f : Fin 8 → V) (hf : ∀ k, f k ∈ R.bag (toLex (0, k)))
    (P : Fin 4 → Graph V (Sym2 V)) (Q : Graph V (Sym2 V)) (a b : V)
    (hP : ∀ i, IsGraphPathWithEnds (Graph.ofSimpleGraph G) (P i)
      (f (![0, 1, 4, 5] i)) (f (![2, 3, 6, 7] i)))
    (hPX : ∀ i, V(P i) ∩ X = {f (![0, 1, 4, 5] i), f (![2, 3, 6, 7] i)})
    (hPd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds (Graph.ofSimpleGraph G) Q a b)
    (ha : a ∈ (V(P 0) \ {f 2}) ∪ R.bag (toLex (0, 0)))
    (hb : b ∈ (V(P 2) \ {f 6}) ∪ R.bag (toLex (0, 4)))
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)))
    (hQX : Disjoint (V(Q) \ {a, b}) X) : IsMinor (clique 6) G := by
  classical
  have hfInj : Function.Injective f := by
    intro i j he
    by_contra hne
    exact Set.disjoint_left.mp (R.disjoint (i := toLex (0, i)) (j := toLex (0, j)) (fun h => hne
      (congrArg (fun x : CylinderCoordinate 3 8 => (ofLex x).2) h))) (hf i) (he ▸ hf j)
  let A (i : Fin 4) := V(P i) \ {f (crossLast i)}
  have hPX' (i : Fin 4) : A i ∩ X = {f (crossFirst i)} := by
    ext z
    constructor
    · rintro ⟨⟨hzP, hzLast⟩, hzX⟩
      have h : z ∈ ({f (crossFirst i), f (crossLast i)} : Set V) := hPX i ▸ ⟨hzP, hzX⟩
      exact h.elim id (fun he => (hzLast he).elim)
    · rintro rfl
      exact ⟨⟨(hP i).left_mem, hfInj.ne (crossFirst_ne_last i)⟩, hR _ (hf _)⟩
  have hAconn (i : Fin 4) := (prefix_contact (hP i) (hfInj.ne (crossFirst_ne_last i))).1
  let B (k : Fin 8) : Set V :=
    if k = crossFirst (crossIndex k) then A (crossIndex k) else {f k}
  have hBA (i : Fin 4) : B (crossFirst i) = A i := by
    simp [B, crossIndex_first]
  have hBB (i : Fin 4) : B (crossLast i) = {f (crossLast i)} := by
    simp [B, crossIndex_last, (crossFirst_ne_last i).symm]
  have hBsub (k : Fin 8) : B k ⊆ V(P (crossIndex k)) := by
    rcases crossIndex_classify k with h | h
    · rw [show B k = A (crossIndex k) from (congrArg B h).trans (hBA (crossIndex k))]
      exact sdiff_subset
    · rw [show B k = {f (crossLast (crossIndex k))} from (congrArg B h).trans (hBB (crossIndex k))]
      exact singleton_subset_iff.mpr (hP _).right_mem
  have hBdisc {i j : Fin 8} (hne : i ≠ j) : Disjoint (B i) (B j) := by
    by_cases he : crossIndex i = crossIndex j
    · rcases crossIndex_classify i with hi | hi <;> rcases crossIndex_classify j with hj | hj
      all_goals have hi' := hi; have hj' := he.symm ▸ hj
      · exact (hne (hi'.trans hj'.symm)).elim
      · rw [show B i = A (crossIndex i) from (congrArg B hi').trans (hBA (crossIndex i)),
          show B j = {f (crossLast (crossIndex i))} from (congrArg B hj').trans (hBB (crossIndex i))]
        exact disjoint_left.mpr fun _ hx hy => hx.2 hy
      · rw [show B j = A (crossIndex i) from (congrArg B hj').trans (hBA (crossIndex i)),
          show B i = {f (crossLast (crossIndex i))} from (congrArg B hi').trans (hBB (crossIndex i))]
        exact disjoint_left.mpr fun _ hx hy => hy.2 hx
      · exact (hne (hi'.trans hj'.symm)).elim
    · exact (hPd he).mono (hBsub i) (hBsub j)
  have hBX (k : Fin 8) : B k ∩ X = {f k} := by
    rcases crossIndex_classify k with h | h
    · rw [show B k = A (crossIndex k) from (congrArg B h).trans (hBA (crossIndex k)), hPX', ← h]
    · rw [show B k = {f (crossLast (crossIndex k))} from (congrArg B h).trans (hBB (crossIndex k)), ← h]
      exact inter_eq_left.mpr (singleton_subset_iff.mpr (hR _ (hf _)))
  have hBroot (k : Fin 8) : f k ∈ B k := by
    have h : f k ∈ B k ∩ X := (hBX k).symm ▸ mem_singleton _
    exact h.1
  let T (k : Fin 8) : Set V := B k ∪ R.bag (toLex (0, k))
  have hTX (k : Fin 8) : T k ∩ X ⊆ R.bag (toLex (0, k)) := by
    change (B k ∪ R.bag (toLex (0, k))) ∩ X ⊆ R.bag (toLex (0, k))
    rw [union_inter_distrib_right, hBX]
    exact union_subset (singleton_subset_iff.mpr (hf k)) inter_subset_left
  have hTR {i : Fin 8} {k : CylinderCoordinate 3 8} (hne : toLex (0, i) ≠ k) :
      Disjoint (T i) (R.bag k) := by
    apply Set.disjoint_left.mpr
    intro z hzT hzR
    exact Set.disjoint_left.mp (R.disjoint hne) (hTX i ⟨hzT, hR k hzR⟩) hzR
  have hTdisc {i j : Fin 8} (hne : i ≠ j) : Disjoint (T i) (T j) := by
    have h : (toLex (0, i) : CylinderCoordinate 3 8) ≠ toLex (0, j) := by
      intro he
      exact hne (congrArg (fun x : CylinderCoordinate 3 8 => (ofLex x).2) he)
    refine disjoint_union_right.mpr ⟨?_, hTR h⟩
    exact (disjoint_union_left.mpr ⟨hBdisc hne, (hTR h.symm).symm.mono_right subset_union_left⟩)
  have haT : a ∈ T 0 := ha.elim (fun h => Or.inl
    (show a ∈ B (crossFirst 0) from (hBA 0).symm ▸ h)) Or.inr
  have hbT : b ∈ T 4 := hb.elim (fun h => Or.inl
    (show b ∈ B (crossFirst 2) from (hBA 2).symm ▸ h)) Or.inr
  have hab : a ≠ b := fun he =>
    Set.disjoint_left.mp (hTdisc (show (0 : Fin 8) ≠ 4 by decide)) haT (he ▸ hbT)
  let D := V(Q) \ {b}
  obtain ⟨hDc, z, hzD, hzb⟩ := prefix_contact hQ hab
  have haD : a ∈ D := ⟨hQ.left_mem, hab⟩
  have hDinter {Y : Set V} {x : V} (hd : Disjoint (V(Q) \ {a, b}) Y)
      (hx : x ∈ D ∩ Y) : x = a := by
    by_contra h
    exact Set.disjoint_left.mp hd ⟨hx.1.1, fun hm => hm.elim h hx.1.2⟩ hx.2
  have hTD {k : Fin 8} (hk : k ≠ 0) : Disjoint D (T k) := by
    refine Set.disjoint_left.mpr fun x hxD hxT => ?_
    have haEq : x = a := by
      rcases hxT with hxB | hxR
      · exact hDinter hQi ⟨hxD, mem_iUnion.mpr ⟨crossIndex k, hBsub k hxB⟩⟩
      · exact hDinter hQX ⟨hxD, hR _ hxR⟩
    exact Set.disjoint_left.mp (hTdisc hk) hxT (haEq.symm ▸ haT)
  let C (k : Fin 8) : Set V := if k = 0 then T k ∪ D else T k
  have hTC (k : Fin 8) : T k ⊆ C k := by
    by_cases h : k = 0 <;> simp [C, h, subset_union_left]
  have hBC (k : Fin 8) : B k ⊆ C k := subset_union_left.trans (hTC k)
  let edges : List (Fin (8 + 0) × Fin (8 + 0)) := [(0, 2), (1, 3), (4, 6), (5, 7), (0, 4)]
  have hcontact (i : Fin 4) : ∃ x ∈ C (crossFirst i), ∃ y ∈ C (crossLast i), G.Adj x y := by
    obtain ⟨x, hx, hxy⟩ := (prefix_contact (hP i) (hfInj.ne (crossFirst_ne_last i))).2
    exact ⟨x, hBC _ ((hBA i).symm ▸ hx), f (crossLast i),
      hBC _ ((hBB i).symm ▸ mem_singleton _), hxy⟩
  have hconn (k : Fin 8) : (G.induce (B k)).Connected := by
    rcases crossIndex_classify k with h | h
    · rw [show B k = A (crossIndex k) from (congrArg B h).trans (hBA (crossIndex k))]
      exact hAconn _
    · rw [show B k = {f (crossLast (crossIndex k))} from (congrArg B h).trans (hBB (crossIndex k))]
      let : Nonempty ({f (crossLast (crossIndex k))} : Set V) := ⟨⟨_, rfl⟩⟩
      exact Connected.of_subsingleton
  have hTconn (k : Fin 8) : (G.induce (T k)).Connected :=
    G.induce_union_connected (hconn k).preconnected (R.connected _).preconnected
      ⟨f k, hBroot k, hf k⟩
  let M : MinorModel (capGraph edges) G := {
    bag := C
    connected := by
      intro k
      by_cases hk : k = 0
      · subst k
        change (G.induce (T 0 ∪ D)).Connected
        exact G.induce_union_connected (hTconn 0).preconnected hDc.preconnected ⟨a, haT, haD⟩
      · rw [show C k = T k from ite_eq_right hk]
        exact hTconn k
    disjoint := by
      intro i j hne
      by_cases hi : i = 0
      · subst i
        simpa only [C, ↓reduceIte, ite_eq_right hne.symm, disjoint_union_left] using
          And.intro (hTdisc hne) (hTD hne.symm)
      by_cases hj : j = 0
      · subst j
        simpa only [C, ↓reduceIte, ite_eq_right hi, disjoint_union_right] using
          And.intro (hTdisc hne) (hTD hi).symm
      · simpa only [C, ite_eq_right hi, ite_eq_right hj] using hTdisc hne
    contact := by
      intro i j hij
      have he : (i, j) ∈ edges ∨ (j, i) ∈ edges := hij.2
      have hc : ∀ {k l : Fin 8}, (k, l) ∈ edges →
          ∃ x ∈ C k, ∃ y ∈ C l, G.Adj x y := by
        intro k l h
        simp only [edges, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hcontact 0
        · exact hcontact 1
        · exact hcontact 2
        · exact hcontact 3
        · exact ⟨z, by simp only [C, ↓reduceIte]; exact Or.inr hzD,
            b, hTC 4 hbT, hzb⟩
      rcases he with he | he
      · exact hc he
      · obtain ⟨y, hy, x, hx, hyx⟩ := hc he
        exact ⟨x, hx, y, hy, hyx.symm⟩ }
  have hcap (i : Fin (8 + 0)) : capVertex (rails := 8) (junctions := 0) i =
      Sum.inl (toLex (0, i)) := by
    have he : i = (show Fin 8 from i).castAdd 0 := rfl
    conv_lhs => rw [he]
    simp only [capVertex, Fin.addCases_left]
  apply (eight_rail_doublecross_certificate 0 0).trans
  refine cappedCylinder_minor_of_models R M (fun i => ⟨f i, hf i, hTC i (Or.inr (hf i))⟩) ?_
  intro i k hne
  have hne' : toLex (0, i) ≠ k := fun he => hne ((hcap i).trans (congrArg Sum.inl he))
  by_cases hi : i = 0
  · subst i
    change Disjoint (R.bag k) (T 0 ∪ D)
    refine disjoint_union_right.mpr ⟨(hTR hne').symm, ?_⟩
    refine Set.disjoint_left.mpr fun x hxR hxD => ?_
    have he := hDinter hQX ⟨hxD, hR _ hxR⟩
    exact Set.disjoint_left.mp (hTR hne') haT (he ▸ hxR)
  · change Disjoint (R.bag k) (C i)
    rw [show C i = T i from ite_eq_right hi]
    exact (hTR hne').symm

/-- The two crossed pairs use eight rails. Each connector foot off the
bumps adds one rail next to the first rail of its pair. -/
def separatedDoublecrossRailCount (left right : Bool) : ℕ :=
  8 + left.toNat + right.toNat

/-- Merge an extra connector rail with the neighbouring first bump rail.
The two rails in such a group can occur in either order. -/
def separatedDoublecrossRailGroup (left right : Bool)
    (k : Fin (separatedDoublecrossRailCount left right)) : Fin 8 :=
  ((if left then [0, 0, 1, 2, 3] else [0, 1, 2, 3]) ++
    (if right then [4, 4, 5, 6, 7] else [4, 5, 6, 7]))[k.val]?.getD 0

private instance railAdjDecidable (n : ℕ) : DecidableRel (railCycle n).Adj := by
  intro i j
  unfold railCycle railCyclicNext railLinearNext
  dsimp
  infer_instance

private theorem separated_doublecross_groups (left right : Bool) :
    let group := separatedDoublecrossRailGroup left right
    (∀ i, ∃ j, group j = i) ∧
    (∀ i j, group i = group j → i ≠ j → (railCycle _).Adj i j) ∧
    ∀ i j, (railCycle 8).Adj i j →
      ∃ k l, group k = i ∧ group l = j ∧ (railCycle _).Adj k l := by
  cases left <;> cases right <;> decide

private def groupedRingModel {t : ℕ} (group : Fin t → Fin 8)
    (hcover : ∀ i, ∃ j, group j = i)
    (hwithin : ∀ i j, group i = group j → i ≠ j → (railCycle t).Adj i j)
    (hbetween : ∀ i j, (railCycle 8).Adj i j →
      ∃ k l, group k = i ∧ group l = j ∧ (railCycle t).Adj k l) :
    MinorModel (ringGrid 3 8) (ringGrid 3 t) where
  bag i := {j | (ofLex j).1 = (ofLex i).1 ∧ group (ofLex j).2 = (ofLex i).2}
  connected i := by
    obtain ⟨l, hl⟩ := hcover (ofLex i).2
    let S : Set (CylinderCoordinate 3 t) :=
      {j | (ofLex j).1 = (ofLex i).1 ∧ group (ofLex j).2 = (ofLex i).2}
    let lo := toLex ((ofLex i).1, l)
    let start : S := ⟨lo, rfl, hl⟩
    refine (connected_iff_exists_forall_reachable ((ringGrid 3 t).induce S)).mpr ⟨start, ?_⟩
    rintro ⟨k, hk, hkg⟩
    by_cases h : l = (ofLex k).2
    · have he : lo = k := ofLex.injective (Prod.ext hk.symm h)
      have hs : start = (⟨k, hk, hkg⟩ : S) := Subtype.ext he
      exact hs ▸ Reachable.rfl
    · exact Adj.reachable (G := (ringGrid 3 t).induce S)
        (Or.inl ⟨hk.symm, hwithin _ _ (hl.trans hkg.symm) h⟩)
  disjoint := by
    intro i j h
    refine Set.disjoint_left.mpr fun k hki hkj => h ?_
    exact ofLex.injective (Prod.ext (hki.1.symm.trans hkj.1) (hki.2.symm.trans hkj.2))
  contact := by
    intro i j hij
    rcases hij with ⟨hij, hrow⟩ | ⟨hij, hcol⟩
    · obtain ⟨k, l, hk, hl, hkl⟩ := hbetween _ _ hrow
      exact ⟨toLex ((ofLex i).1, k), ⟨rfl, hk⟩, toLex ((ofLex j).1, l), ⟨rfl, hl⟩,
        Or.inl ⟨hij, hkl⟩⟩
    · obtain ⟨k, hk⟩ := hcover (ofLex i).2
      exact ⟨toLex ((ofLex i).1, k), ⟨rfl, hk⟩, toLex ((ofLex j).1, k), ⟨rfl, hk.trans hij⟩,
        Or.inr ⟨rfl, hcol⟩⟩

/-- Lift the separated doublecross cap for all connector placements on a
combed, cyclically ordered cylinder. A connector end belongs either to
the allowed portion of a bump or to a rim bag in that bump's first group. -/
theorem separated_doublecross_minor_of_ordered_rooted_cap {V : Type} {G : SimpleGraph V}
    (left right : Bool) (R : MinorModel (ringGrid 3 (separatedDoublecrossRailCount left right)) G)
    {X : Set V} (hR : ∀ k, R.bag k ⊆ X)
    (f : Fin 8 → V) (rail : Fin 8 → Fin (separatedDoublecrossRailCount left right))
    (hrail : ∀ k, separatedDoublecrossRailGroup left right (rail k) = k)
    (hf : ∀ k, f k ∈ R.bag (toLex (0, rail k)))
    (P : Fin 4 → Graph V (Sym2 V)) (Q : Graph V (Sym2 V)) (a b : V)
    (hP : ∀ i, IsGraphPathWithEnds (Graph.ofSimpleGraph G) (P i)
      (f (![0, 1, 4, 5] i)) (f (![2, 3, 6, 7] i)))
    (hPX : ∀ i, V(P i) ∩ X = {f (![0, 1, 4, 5] i), f (![2, 3, 6, 7] i)})
    (hPd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds (Graph.ofSimpleGraph G) Q a b)
    (ha : a ∈ V(P 0) \ {f 2} ∨
      ∃ j, separatedDoublecrossRailGroup left right j = 0 ∧ a ∈ R.bag (toLex (0, j)))
    (hb : b ∈ V(P 2) \ {f 6} ∨
      ∃ j, separatedDoublecrossRailGroup left right j = 4 ∧ b ∈ R.bag (toLex (0, j)))
    (hQi : Disjoint (V(Q) \ {a, b}) (⋃ i, V(P i)))
    (hQX : Disjoint (V(Q) \ {a, b}) X) : IsMinor (clique 6) G := by
  let group := separatedDoublecrossRailGroup left right
  obtain ⟨hcover, hwithin, hbetween⟩ := separated_doublecross_groups left right
  let M := groupedRingModel group hcover hwithin hbetween
  let R' := M.comp R
  have hR' (k) : R'.bag k ⊆ X := by
    rintro z ⟨j, _, hz⟩
    exact hR j hz
  have hkeep {i : Fin 8} {j : Fin (separatedDoublecrossRailCount left right)}
      (h : group j = i) : R.bag (toLex (0, j)) ⊆ R'.bag (toLex (0, i)) :=
    fun _ hz => ⟨toLex (0, j), ⟨rfl, h⟩, hz⟩
  refine separated_doublecross_minor_of_rooted_bumps R' hR' f (fun i => hkeep (hrail i) (hf i))
    P Q a b hP hPX hPd hQ ?_ ?_ hQi hQX
  · rcases ha with ha | ⟨j, hj, ha⟩
    · exact Or.inl ha
    · exact Or.inr (hkeep hj ha)
  · rcases hb with hb | ⟨j, hj, hb⟩
    · exact Or.inl hb
    · exact Or.inr (hkeep hj hb)


/-- A path joining two toes of the component formed by joining bumps
zero and two cannot lie in the rural annulus while avoiding the other
two bumps. This also applies to a path that touches the inner cuff. -/
theorem separated_doublecross_joined_toes_leave_annulus {V E : Type}
    {S T : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    (hrural : N.IsRural) {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i)) (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    {A : Graph V E} (i j : Fin 4) (hij : i ≠ j)
    (hA : S.IsOmegaPathWithEnds A (![u 0, v 0, u 2, v 2] i) (![u 0, v 0, u 2, v 2] j))
    (hA₁ : Disjoint V(A) V(P 1)) (hA₃ : Disjoint V(A) V(P 3)) : ¬ A ≤ N.G := by
  let toe : Fin 4 → V := ![u 0, v 0, u 2, v 2]
  let near : Fin 4 → V := ![u 1, v 1, u 3, v 3]
  let far : Fin 4 → V := ![v 1, u 1, v 3, u 3]
  let side : Fin 4 → Fin 4 := ![1, 1, 3, 3]
  have move {a b c d : V} (h : Ω.Crosses a b c d) : S.Ω.Crosses a b c d := by
    rcases hΩ with rfl | rfl
    · exact h
    · exact crosses_reverse_iff.mp h
  have first {p q : Fin 4} (h : p ≠ q) (hc : Ω.Crosses (u p) (v p) (u q) (v q)) :
      ¬ P p ≤ N.G := by
    intro hp
    exact (isSeparatingOmegaPath_of_isRural hcomp hrural hp ⟨_, _, (hP p).1⟩).2
      ⟨P q, hd h.symm, _, _, _, _, (hP q).1, (hP p).1, (move hc).symm⟩
  have hn₁ : ¬ P 1 ≤ N.G := first (q := 0) (by decide) ((show Ω.Crosses (u 0) (v 0) (u 1) (v 1) from
    Or.inl (hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))).symm)
  have hn₃ : ¬ P 3 ≤ N.G := first (q := 2) (by decide) ((show Ω.Crosses (u 2) (v 2) (u 3) (v 3) from
    Or.inl (hcw.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil))).symm)
  have hb (k : Fin 4) : S.IsOmegaPathWithEnds (P (side k)) (near k) (far k) := by
    fin_cases k
    · exact (hP 1).1
    · exact ⟨(hP 1).1.1.symm, (hP 1).1.2.1.symm, (hP 1).1.2.2.2, (hP 1).1.2.2.1⟩
    · exact (hP 3).1
    · exact ⟨(hP 3).1.1.symm, (hP 3).1.2.1.symm, (hP 3).1.2.2.2, (hP 3).1.2.2.1⟩
  have hout (k : Fin 4) : ¬ P (side k) ≤ N.G := by
    fin_cases k <;> first | exact hn₁ | exact hn₃
  have hdA (k : Fin 4) : Disjoint V(A) V(P (side k)) := by
    fin_cases k <;> first | exact hA₁ | exact hA₃
  have horder {p q : Fin 4} (h : p < q) : Ω.Crosses (toe p) (toe q) (near p) (near q) := by
    refine Or.inl ?_
    fin_cases p <;> fin_cases q
    all_goals first
      | exact (not_lt_of_ge (by decide) h).elim
      | exact hcw.sublist (by
          repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)
  have hcr : Ω.Crosses (toe i) (toe j) (near i) (near j) := by
    rcases lt_or_gt_of_ne hij with h | h
    · exact horder h
    · exact (horder h).swap_left.swap_right
  intro hle
  exact not_both_not_le_right_of_crosses_in_rural hcomp hrural hle hA
    (hb i).1 (hb i).2.1 (hb i).2.2.1 (hb j).1 (hb j).2.1 (hb j).2.2.1
    (hdA i) (hdA j) (move hcr) (hout i) (hout j)

/-- When a connector joins both bumps and its first junction lies
outside the inner cuff, the joined component has a return containing
exactly one of the junctions in its interior. -/
theorem separated_doublecross_joined_bumps_have_special_return {V E : Type}
    {S T : Society V E} {N : Neighborhood V E} (hcomp : S.IsComposition T N)
    (hrural : N.IsRural) {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {u v : Fin 4 → V} {P : Fin 4 → Graph V E}
    (hcw : Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3])
    (hP : ∀ i, IsBump S (P i) (u i) (v i)) (hd : Pairwise fun i j => Disjoint V(P i) V(P j))
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (hQa : V(P 0) ∩ V(Q) = {a}) (hQb : V(P 2) ∩ V(Q) = {b})
    (hQ₁ : Disjoint V(Q) V(P 1)) (hQ₃ : Disjoint V(Q) V(P 3))
    (ha : a ∈ V(N.G) \ N.Ω₀.bar) :
    ∃ (R : Graph V E) (x y : V), x ∈ N.Ω₀.bar ∧ y ∈ N.Ω₀.bar ∧ x ≠ y ∧
      IsGraphPathWithEnds N.G R x y ∧ Disjoint (V(R) \ {x, y}) N.Ω₀.bar ∧
      ((a ∈ V(R) \ {x, y} ∧ b ∉ V(R) \ {x, y}) ∨
        (b ∈ V(R) \ {x, y} ∧ a ∉ V(R) \ {x, y})) ∧
      R ≤ subgraphUnion S.G (P 0) (subgraphUnion S.G Q (P 2)) := by
  classical
  obtain ⟨haP, _⟩ : a ∈ V(P 0) ∩ V(Q) := hQa.symm ▸ mem_singleton a
  obtain ⟨hbP, _⟩ : b ∈ V(P 2) ∩ V(Q) := hQb.symm ▸ mem_singleton b
  obtain ⟨A₀, A₁, hA₀, hA₁, hpA₀, hpA₁, heA, hiA, _⟩ := (hP 0).1.1.exists_split_at haP
  obtain ⟨B₀, B₁, hB₀, hB₁, hpB₀, hpB₁, heB, hiB, _⟩ := (hP 2).1.1.exists_split_at hbP
  let A : Fin 2 → Graph V E := ![A₀, A₁]
  let B : Fin 2 → Graph V E := ![B₀, B₁]
  let head : Fin 2 → Fin 4 := ![0, 1]
  let tail : Fin 2 → Fin 4 := ![2, 3]
  let toe : Fin 4 → V := ![u 0, v 0, u 2, v 2]
  have hA (i : Fin 2) : A i ≤ P 0 := by
    fin_cases i
    · exact hA₀
    · exact hA₁
  have hB (i : Fin 2) : B i ≤ P 2 := by
    fin_cases i
    · exact hB₀
    · exact hB₁
  have hAp (i : Fin 2) : IsGraphPathWithEnds S.G (A i) a (toe (head i)) := by
    fin_cases i
    · exact hpA₀.symm.mono (hP 0).1.1.le
    · exact hpA₁.mono (hP 0).1.1.le
  have hBp (i : Fin 2) : IsGraphPathWithEnds S.G (B i) b (toe (tail i)) := by
    fin_cases i
    · exact hpB₀.symm.mono (hP 2).1.1.le
    · exact hpB₁.mono (hP 2).1.1.le
  have hAn (i : Fin 2) : toe (head i) ∈ S.Ω.bar := by
    fin_cases i
    · exact (hP 0).1.2.2.1
    · exact (hP 0).1.2.2.2
  have hBn (i : Fin 2) : toe (tail i) ∈ S.Ω.bar := by
    fin_cases i
    · exact (hP 2).1.2.2.1
    · exact (hP 2).1.2.2.2
  have hAQ (i : Fin 2) : V(A i) ∩ V(Q) = {a} := subset_antisymm
    ((inter_subset_inter_left _ (hA i).vertexSet_mono).trans hQa.subset)
    (singleton_subset_iff.mpr ⟨(hAp i).left_mem, hQ.left_mem⟩)
  have hQB (i : Fin 2) : V(Q) ∩ V(B i) = {b} := by
    rw [inter_comm]
    exact subset_antisymm ((inter_subset_inter_left _ (hB i).vertexSet_mono).trans hQb.subset)
      (singleton_subset_iff.mpr ⟨(hBp i).left_mem, hQ.right_mem⟩)
  have hAB (i j : Fin 2) : Disjoint V(A i) V(B j) :=
    (hd (show (0 : Fin 4) ≠ 2 by decide)).mono (hA i).vertexSet_mono (hB j).vertexSet_mono
  have heA' : subgraphUnion S.G (A 0) (A 1) = P 0 := by
    apply (Compatible.of_le_le (subgraphUnion_le (hAp 0).le (hAp 1).le) (hP 0).1.1.le).ext
    · rw [← heA, vertexSet_subgraphUnion, vertexSet_subgraphUnion]
      simp [A]
    · rw [edgeSet_subgraphUnion (hAp 0).le (hAp 1).le, ← heA, edgeSet_subgraphUnion hA₀ hA₁]
      simp [A]
  have heB' : subgraphUnion S.G (B 0) (B 1) = P 2 := by
    apply (Compatible.of_le_le (subgraphUnion_le (hBp 0).le (hBp 1).le) (hP 2).1.1.le).ext
    · rw [← heB, vertexSet_subgraphUnion, vertexSet_subgraphUnion]
      simp [B]
    · rw [edgeSet_subgraphUnion (hBp 0).le (hBp 1).le, ← heB, edgeSet_subgraphUnion hB₀ hB₁]
      simp [B]
  have hout {R : Graph V E} :=
    separated_doublecross_joined_toes_leave_annulus hcomp hrural hΩ hcw hP hd (A := R)
  have houtA : ¬ subgraphUnion S.G (A 0) (A 1) ≤ N.G := by
    rw [heA']
    exact hout 0 1 (by decide) (hP 0).1 (hd (by decide)) (hd (by decide))
  have houtB : ¬ subgraphUnion S.G (B 0) (B 1) ≤ N.G := by
    rw [heB']
    exact hout 2 3 (by decide) (hP 2).1 (hd (by decide)) (hd (by decide))
  have houtAB (i j : Fin 2) : ¬ subgraphUnion S.G (A i) (subgraphUnion S.G Q (B j)) ≤ N.G := by
    have hQBpath := hQ.subgraphUnion (hBp j) (hQB j)
    have hjoin : V(A i) ∩ V(subgraphUnion S.G Q (B j)) = {a} := by
      rw [vertexSet_subgraphUnion, inter_union_distrib_left, hAQ, (hAB i j).inter_eq, union_empty]
    have hab := (hAp i).symm.subgraphUnion hQBpath hjoin
    have hne : toe (head i) ≠ toe (tail j) := fun h =>
      disjoint_left.mp (hAB i j) ((hAp i).right_mem) (h.symm ▸ (hBp j).right_mem)
    have hdab {k : Fin 4} (h₀ : (0 : Fin 4) ≠ k) (h₂ : (2 : Fin 4) ≠ k)
        (hq : Disjoint V(Q) V(P k)) :
        Disjoint V(subgraphUnion S.G (A i) (subgraphUnion S.G Q (B j))) V(P k) := by
      rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, disjoint_union_left, disjoint_union_left]
      exact ⟨(hd h₀).mono_left (hA i).vertexSet_mono, hq, (hd h₂).mono_left (hB j).vertexSet_mono⟩
    exact hout (head i) (tail j) (fun h => hne (congrArg toe h)) ⟨hab, hne, hAn i, hBn j⟩
      (hdab (by decide) (by decide) hQ₁) (hdab (by decide) (by decide) hQ₃)
  simpa only [heA', heB'] using
    special_return_of_joined_arms hcomp hAp hBp hQ hiA hiB hAQ hAB houtA houtB houtAB ha

end Paper2.ExtLinkages
