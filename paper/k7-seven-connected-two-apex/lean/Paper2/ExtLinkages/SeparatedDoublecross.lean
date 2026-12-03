module

public import Paper2.ExtLinkages.CrossedPaths
public import Paper2.ExtLinkages.LargeSociety
import Paper2.ExtLinkages.SubdivisionMinor
import GraphMinor.GM01.PathLastEdgeCover
import GraphMinor.GM01.SubdivisionConnected
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section10e
import Mathlib.Data.List.FinRange

/-! The oriented separated doublecross with a disjoint connector, and
the cap contraction when the connector attaches to two combed bumps. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09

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
      (∃ (Ω : CyclicPerm V) (u v : Fin 4 → V) (P : Fin 4 → Graph V (Sym2 V))
        (Q : Graph V (Sym2 V)) (a b : V),
        (Ω = S.Ω ∨ Ω = S.Ω.reverse) ∧
        Ω.IsClockwiseSeq [u 0, u 1, v 0, v 1, u 2, u 3, v 2, v 3] ∧
        (∀ i, IsBump S (P i) (u i) (v i)) ∧
        (Pairwise fun i j => Disjoint V(P i) V(P j)) ∧
        IsGraphPathWithEnds S.G Q a b ∧
        a ∈ (V(P 0) ∪ closedSocietyInterval Ω (v 3) (u 1)) \ {u 1, v 0, v 3} ∧
        b ∈ (V(P 2) ∪ closedSocietyInterval Ω (v 1) (u 3)) \ {v 1, v 2, u 3} ∧
        Disjoint V(Q) (⋃ i, V(P i))) → IsMinor (clique 6) G := by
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
may meet the first and third bumps at interior points or at their first
feet. Absorb its ends along the bumps while keeping all eight feet. -/
theorem separated_doublecross_minor_of_rooted_bumps {V : Type} {G : SimpleGraph V}
    (R : MinorModel (ringGrid 3 8) G) {X : Set V} (hR : ∀ k, R.bag k ⊆ X)
    (f : Fin 8 → V) (hf : ∀ k, f k ∈ R.bag (toLex (0, k)))
    (P : Fin 4 → Graph V (Sym2 V)) (Q : Graph V (Sym2 V)) (a b : V)
    (hP : ∀ i, IsGraphPathWithEnds (Graph.ofSimpleGraph G) (P i)
      (f (![0, 1, 4, 5] i)) (f (![2, 3, 6, 7] i)))
    (hPX : ∀ i, V(P i) ∩ X = {f (![0, 1, 4, 5] i), f (![2, 3, 6, 7] i)})
    (hPd : Pairwise fun i j => Disjoint V(P i) V(P j))
    (hQ : IsGraphPathWithEnds (Graph.ofSimpleGraph G) Q a b)
    (ha : a ∈ V(P 0) \ {f 2}) (hb : b ∈ V(P 2) \ {f 6})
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
  have haA : a ∈ A 0 := ha
  have hbA : b ∈ A 2 := hb
  have hab : a ≠ b := fun he => Set.disjoint_left.mp (hPd (show (0 : Fin 4) ≠ 2 by decide))
    ha.1 (he ▸ hb.1)
  let D := V(Q) \ {b}
  obtain ⟨hDc, z, hzD, hzb⟩ := prefix_contact hQ hab
  have haD : a ∈ D := ⟨hQ.left_mem, hab⟩
  have hDinter {Y : Set V} {x : V} (hd : Disjoint (V(Q) \ {a, b}) Y)
      (hx : x ∈ D ∩ Y) : x = a := by
    by_contra h
    exact Set.disjoint_left.mp hd ⟨hx.1.1, fun hm => hm.elim h hx.1.2⟩ hx.2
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
  have hBD {k : Fin 8} (hk : k ≠ 0) : Disjoint D (B k) := by
    refine Set.disjoint_left.mpr fun x hxD hxB => ?_
    have haEq := hDinter hQi ⟨hxD, mem_iUnion.mpr ⟨crossIndex k, hBsub k hxB⟩⟩
    have haB : a ∈ B 0 := show a ∈ B (crossFirst 0) from (hBA 0).symm ▸ haA
    exact Set.disjoint_left.mp (hBdisc hk) hxB (haEq.symm ▸ haB)
  let C (k : Fin 8) : Set V := if k = 0 then B k ∪ D else B k
  have hBC (k : Fin 8) : B k ⊆ C k := by
    by_cases h : k = 0 <;> simp [C, h, subset_union_left]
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
  let M : MinorModel (capGraph edges) G := {
    bag := C
    connected := by
      intro k
      by_cases hk : k = 0
      · subst k
        change (G.induce (B 0 ∪ D)).Connected
        apply G.induce_union_connected (hconn 0).preconnected hDc.preconnected
        exact ⟨a, show a ∈ B (crossFirst 0) from (hBA 0).symm ▸ haA, haD⟩
      · rw [show C k = B k from ite_eq_right hk]
        exact hconn k
    disjoint := by
      intro i j hne
      by_cases hi : i = 0
      · subst i
        simpa only [C, ↓reduceIte, ite_eq_right hne.symm, disjoint_union_left] using
          And.intro (hBdisc hne) (hBD hne.symm)
      by_cases hj : j = 0
      · subst j
        simpa only [C, ↓reduceIte, ite_eq_right hi, disjoint_union_right] using
          And.intro (hBdisc hne) (hBD hi).symm
      · simpa only [C, ite_eq_right hi, ite_eq_right hj] using hBdisc hne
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
            b, show b ∈ C (crossFirst 2) from hBC _ ((hBA 2).symm ▸ hbA), hzb⟩
      rcases he with he | he
      · exact hc he
      · obtain ⟨y, hy, x, hx, hyx⟩ := hc he
        exact ⟨x, hx, y, hy, hyx.symm⟩ }
  have hBX (k : Fin 8) : B k ∩ X = {f k} := by
    rcases crossIndex_classify k with h | h
    · rw [show B k = A (crossIndex k) from (congrArg B h).trans (hBA (crossIndex k)), hPX', ← h]
    · rw [show B k = {f (crossLast (crossIndex k))} from (congrArg B h).trans (hBB (crossIndex k)), ← h]
      exact inter_eq_left.mpr (singleton_subset_iff.mpr (hR _ (hf _)))
  have hCX (k : Fin 8) : C k ∩ X = {f k} := by
    by_cases hk : k = 0
    · subst k
      simp only [C, ↓reduceIte, union_inter_distrib_right, hBX]
      refine union_eq_left.mpr fun x hx => ?_
      have he := hDinter hQX hx
      have haX : a ∈ A 0 ∩ X := ⟨haA, he ▸ hx.2⟩
      exact he.symm ▸ (hPX' 0 ▸ haX)
    · simpa only [C, ite_eq_right hk] using hBX k
  exact minor_of_cap_on_rooted_model R M f hf hR hCX (fun i => Fin.elim0 i)
    (eight_rail_doublecross_certificate 0 0)

end Paper2.ExtLinkages
