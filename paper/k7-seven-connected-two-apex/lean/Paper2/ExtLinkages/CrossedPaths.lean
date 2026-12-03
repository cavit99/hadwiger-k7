module

public import Paper2.ExtLinkages.CombedCylinder
public import Paper2.ExtLinkages.BoundaryConfigurations
import GraphMinor.GM09.Section10e
import GraphMinor.GM09.Section9
import GraphMinor.HP25.Gap43

/-! The three-crossed-paths case of KNTWlarge Theorem 11.1. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM09 SectionRailBoundary

private def rimSupport {V : Type} {G : SimpleGraph V} {r : ℕ}
    (R : MinorModel (ringGrid 3 r) G) (l : List (Fin r)) : Set V :=
  {x | ∃ i ∈ l, x ∈ R.bag (toLex (0, i))}

private theorem connected_rimSupport {V : Type} {G : SimpleGraph V} {r : ℕ}
    (R : MinorModel (ringGrid 3 r) G) {l : List (Fin r)}
    (hne : l ≠ []) (hchain : l.IsChain (railCycle r).Adj) :
    (G.induce (rimSupport R l)).Connected := by
  induction l with
  | nil => exact (hne rfl).elim
  | cons i l ih =>
    have heq : rimSupport R (i :: l) = R.bag (toLex (0, i)) ∪ rimSupport R l := by
      ext x
      simp only [rimSupport, mem_ofPred_eq, mem_union, List.mem_cons]
      constructor
      · rintro ⟨j, rfl | hj, hx⟩
        · exact Or.inl hx
        · exact Or.inr ⟨j, hj, hx⟩
      · rintro (hx | ⟨j, hj, hx⟩)
        · exact ⟨i, Or.inl rfl, hx⟩
        · exact ⟨j, Or.inr hj, hx⟩
    rw [heq]
    cases l with
    | nil =>
      have hnil : rimSupport R [] = ∅ := by
        ext x
        simp [rimSupport, List.not_mem_nil]
      rw [hnil, union_empty]
      exact R.connected (toLex (0, i))
    | cons j l =>
      obtain ⟨hij, ht⟩ := List.isChain_cons_cons.mp hchain
      obtain ⟨x, hx, y, hy, hxy⟩ := R.contact (show
        (ringGrid 3 r).Adj (toLex (0, i)) (toLex (0, j)) from Or.inl ⟨rfl, hij⟩)
      exact G.connected_induce_union (R.connected _).preconnected
        (ih (List.cons_ne_nil _ _) ht).preconnected hx ⟨j, List.mem_cons_self, hy⟩ hxy

private theorem rural_path_of_rim_list {V : Type} {G : SimpleGraph V}
    {N : Neighborhood V (Sym2 V)} (hN : N.G ≤ Graph.ofSimpleGraph G) {r : ℕ}
    (R : MinorModel (ringGrid 3 r) (fromEdgeSet E(N.G))) {l : List (Fin r)}
    {a b : Fin r} {x y : V}
    (ha : l.head? = some a) (hb : l.getLast? = some b)
    (hchain : l.IsChain (railCycle r).Adj)
    (hx : x ∈ R.bag (toLex (0, a))) (hy : y ∈ R.bag (toLex (0, b))) (hne : x ≠ y) :
    ∃ P, IsGraphPathWithEnds N.G P x y ∧ V(P) ⊆ rimSupport R l := by
  classical
  let H := fromEdgeSet E(N.G)
  let X := rimSupport R l
  have hxX : x ∈ X := ⟨a, List.mem_of_head? ha, hx⟩
  have hyX : y ∈ X := ⟨b, List.mem_of_getLast? hb, hy⟩
  have hc : (H.induce X).Connected :=
    connected_rimSupport R (by rintro rfl; simp at ha) hchain
  obtain ⟨w⟩ := hc.preconnected ⟨x, hxX⟩ ⟨y, hyX⟩
  let emb : H.induce X →g H := ⟨Subtype.val, fun h => h⟩
  let p := w.map emb
  obtain ⟨P, hP, hV⟩ := HP25.exists_graphPath p.bypass p.bypass_isPath
  have hlink {e u v} (h : P.IsLink e u v) : N.G.IsLink e u v := by
    have he := h.mono hP.le
    rw [Graph.ofSimpleGraph_isLink] at he
    have hadj : s(u, v) ∈ H.edgeSet := he.1 ▸ he.2
    have hm := ((fromEdgeSet_adj _).mp hadj).1
    obtain ⟨a, b, hab⟩ := N.G.exists_isLink_of_mem_edgeSet (he.1 ▸ hm)
    have hab' := hab.mono hN
    rw [Graph.ofSimpleGraph_isLink] at hab'
    rcases Sym2.eq_iff.mp (he.1.symm.trans hab'.1) with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · rw [← hu, ← hv] at hab
      exact hab
    · rw [← hu, ← hv] at hab
      exact hab.symm
  have hPN : P ≤ N.G := by
    refine ⟨?_, fun _ _ _ h => hlink h⟩
    intro v hv
    obtain ⟨_, _, _, ht⟩ := hP.exists_inc_of_mem_of_ne hne hv
    exact (hlink ht).left_mem
  refine ⟨P, hP.of_le hPN, ?_⟩
  intro v hv
  have hmem : v ∈ {t | t ∈ p.bypass.support} := hV ▸ hv
  have hm : v ∈ p.support := p.support_bypass_subset_support hmem
  change v ∈ (w.map emb).support at hm
  rw [Walk.support_map] at hm
  obtain ⟨u, _, rfl⟩ := List.mem_map.mp hm
  exact u.property

private def forwardArc (a b : Fin 6) : List (Fin 6) :=
  (List.range ((b - a).val + 1)).map (fun i => a + Fin.ofNat 6 i)

private def rimArc (a b : Fin 6) (reverse : Bool) : List (Fin 6) :=
  if reverse then (forwardArc b a).reverse else forwardArc a b

private instance : DecidableRel (railCycle 6).Adj := by
  intro a b
  unfold railCycle railCyclicNext railLinearNext
  dsimp
  infer_instance

private theorem rimArc_spec : ∀ (a b : Fin 6) (reverse : Bool),
    (rimArc a b reverse).head? = some a ∧ (rimArc a b reverse).getLast? = some b ∧
    (rimArc a b reverse).IsChain (railCycle 6).Adj := by decide

private def RimSeparated (a b c d : Fin 6) : Prop :=
  ∃ x y : Bool, (rimArc a b x).Disjoint (rimArc c d y)

private instance (l p : List (Fin 6)) : Decidable (l.Disjoint p) :=
  List.decidableBAll (fun i => i ∉ p) l

private instance (a b c d : Fin 6) : Decidable (RimSeparated a b c d) := by
  unfold RimSeparated
  infer_instance

-- The shorter arc of a non-antipodal pair has at most one interior vertex.
-- Any pair avoiding that arc can be joined along its complement.
private def shortArcMiddle (a b : Fin 6) : Fin 6 :=
  if b = a + 2 then a + 1 else if a = b + 2 then b + 1 else a

private theorem avoid_short_arc : ∀ a b c d : Fin 6,
    a ≠ b → b ≠ a + 3 → c ≠ a → c ≠ b → c ≠ shortArcMiddle a b →
    d ≠ a → d ≠ b → d ≠ shortArcMiddle a b → RimSeparated a b c d := by
  decide

private theorem not_crosses_of_rimSeparated {V : Type} {G : SimpleGraph V}
    {N : Neighborhood V (Sym2 V)} (hN : N.G ≤ Graph.ofSimpleGraph G) (hr : N.IsRural)
    (R : MinorModel (ringGrid 3 6) (fromEdgeSet E(N.G))) {foot : Fin 6 → V}
    (hf : ∀ i, foot i ∈ R.bag (toLex (0, i))) (hb : ∀ i, foot i ∈ N.Ω₀.bar)
    {a b c d : Fin 6} (h₁ : foot a ≠ foot b) (h₂ : foot c ≠ foot d)
    (hs : RimSeparated a b c d) :
    ¬ N.Ω₀.Crosses (foot a) (foot b) (foot c) (foot d) := by
  obtain ⟨u, v, hd⟩ := hs
  obtain ⟨ha, hb', ht⟩ := rimArc_spec a b u
  obtain ⟨hc, hd', ht'⟩ := rimArc_spec c d v
  obtain ⟨P, hP, hPS⟩ := rural_path_of_rim_list hN R ha hb' ht (hf a) (hf b) h₁
  obtain ⟨Q, hQ, hQS⟩ := rural_path_of_rim_list hN R hc hd' ht' (hf c) (hf d) h₂
  refine not_crosses_inner_of_disjoint_paths hr hP (hb a) (hb b) hQ (hb c) (hb d) ?_
  refine Set.disjoint_left.mpr (fun w hwP hwQ => ?_)
  obtain ⟨i, hi, hwi⟩ := hPS hwP
  obtain ⟨j, hj, hwj⟩ := hQS hwQ
  have hne : i ≠ j := fun e => hd hi (e.symm ▸ hj)
  exact Set.disjoint_left.mp (R.disjoint (i := toLex (0, i)) (j := toLex (0, j)) (fun e => hne
    (congrArg (fun k : CylinderCoordinate 3 6 => (ofLex k).2) e))) hwi hwj

private def crossedCap : List (Fin (6 + 0) × Fin (6 + 0)) :=
  [(0, 3), (1, 4), (2, 5)]

private instance : DecidableRel (capGraph (r := 6) (j := 0) crossedCap).Adj := by
  intro a b
  unfold capGraph
  dsimp
  infer_instance

private theorem crossedCap_adj : ∀ a b : Fin 6,
    (capGraph (r := 6) (j := 0) crossedCap).Adj a b → b = a + 3 := by decide

private theorem fin_three_offsets : ∀ i : Fin 3,
    i + 1 ≠ i ∧ i + 2 ≠ i ∧ i + 1 ≠ i + 2 := by decide

/-- Three pairwise crossing paths on a combed nest supply the antipodal
attachments of the Figure 9 cylinder, with the paths as its cap. -/
theorem minor_of_three_perpendicular_crossed_paths {V : Type} {G : SimpleGraph V}
    {S : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hN : N.G ≤ S.G) {a b : Fin 3 → V}
    (hcross : ∀ i j, i ≠ j → N.Ω.Crosses (a i) (b i) (a j) (b j))
    (h : HasPerpendicularCrossedMatching S N a b) : IsMinor (clique 6) G := by
  classical
  obtain ⟨M, x, y, O, foot, R, hON, hrural, hbd, hM, hd, hcr, hfeet, hf, hout⟩ :=
    annular_grid_and_cap_of_perpendicular_matching (hN.trans hSG) (by decide : 0 < 2 * 3) h
  let X := ⋃ i, V(M i)
  have hroot (i : Fin 6) : foot i ∈ R.bag (toLex (0, i)) :=
    ((hf i).symm ▸ mem_singleton (foot i) : foot i ∈ R.bag (toLex (0, i)) ∩ X).1
  have hfoot : Function.Injective foot := by
    intro i j h
    by_contra hne
    exact Set.disjoint_left.mp (R.disjoint (i := toLex (0, i)) (j := toLex (0, j)) (fun e => hne
      (congrArg (fun k : CylinderCoordinate 3 6 => (ofLex k).2) e))) (hroot i) (h ▸ hroot j)
  have hex (i : Fin 3) : x i ∈ range foot := hfeet.symm ▸ Or.inl (mem_range_self i)
  have hey (i : Fin 3) : y i ∈ range foot := hfeet.symm ▸ Or.inr (mem_range_self i)
  choose A hA using hex
  choose B hB using hey
  have hAB (i : Fin 3) : A i ≠ B i :=
    fun e => (hM i).2 ((hA i).symm.trans ((congrArg foot e).trans (hB i)))
  have hAm (i : Fin 3) : foot (A i) ∈ V(M i) := (hA i).symm ▸ (hM i).1.left_mem
  have hBm (i : Fin 3) : foot (B i) ∈ V(M i) := (hB i).symm ▸ (hM i).1.right_mem
  have hdiff {i j : Fin 3} (hij : i ≠ j) {u v : Fin 6}
      (hu : foot u ∈ V(M i)) (hv : foot v ∈ V(M j)) : u ≠ v :=
    fun e => Set.disjoint_left.mp (hd hij) hu (e ▸ hv)
  have hanti (i : Fin 3) : B i = A i + 3 := by
    by_contra hbad
    let z := shortArcMiddle (A i) (B i)
    have hex : ∃ j : Fin 3, j ≠ i ∧ A j ≠ z ∧ B j ≠ z := by
      obtain ⟨h₁, h₂, h₁₂⟩ := fin_three_offsets i
      by_cases ha : A (i + 1) = z
      · exact ⟨i + 2, h₂,
          fun e => hdiff h₁₂ (hAm _) (hAm _) (ha.trans e.symm),
          fun e => hdiff h₁₂ (hAm _) (hBm _) (ha.trans e.symm)⟩
      by_cases hb : B (i + 1) = z
      · exact ⟨i + 2, h₂,
          fun e => hdiff h₁₂ (hBm _) (hAm _) (hb.trans e.symm),
          fun e => hdiff h₁₂ (hBm _) (hBm _) (hb.trans e.symm)⟩
      exact ⟨i + 1, h₁, ha, hb⟩
    obtain ⟨j, hji, ha, hb⟩ := hex
    have hsep := avoid_short_arc (A i) (B i) (A j) (B j) (hAB i) hbad
      (hdiff hji (hAm j) (hAm i)) (hdiff hji (hAm j) (hBm i)) ha
      (hdiff hji (hBm j) (hAm i)) (hdiff hji (hBm j) (hBm i)) hb
    have hno := not_crosses_of_rimSeparated ((hON.trans hN).trans hSG) hrural R hroot hbd
      (hfoot.ne (hAB i)) (hfoot.ne (hAB j)) hsep
    apply hno
    rw [hA, hB, hA, hB]
    exact (hcr i j hji.symm).mpr (hcross i j hji.symm)
  have hrev : ∀ i : Fin 6, i + 3 + 3 = i := by decide
  have hends {u v : Fin 6} (huv : v = u + 3) :
      ∃ i, (foot u = x i ∧ foot v = y i) ∨ (foot u = y i ∧ foot v = x i) := by
    have hu : foot u ∈ range x ∪ range y := hfeet ▸ mem_range_self u
    rcases hu with ⟨i, hi⟩ | ⟨i, hi⟩
    · have he := hfoot ((hA i).trans hi)
      exact ⟨i, Or.inl ⟨hi.symm, (huv.trans (he ▸ (hanti i).symm)) ▸ hB i⟩⟩
    · have he := hfoot ((hB i).trans hi)
      have hv : v = A i := calc
        v = u + 3 := huv
        _ = B i + 3 := congrArg (· + 3) he.symm
        _ = A i := by rw [hanti, hrev]
      exact ⟨i, Or.inr ⟨hi.symm, hv.symm ▸ hA i⟩⟩
  have hpath (e : (capGraph (r := 6) (j := 0) crossedCap).edgeSet) :
      ∃ (i : Fin 3) (u v : Fin 6), e.val = s(u, v) ∧
        IsGraphPathWithEnds (Graph.ofSimpleGraph G) (M i) (foot u) (foot v) := by
    obtain ⟨e, he⟩ := e
    induction e using Sym2.inductionOn with
    | _ u v =>
      obtain ⟨i, hends⟩ := hends (crossedCap_adj u v he)
      refine ⟨i, u, v, rfl, ?_⟩
      rcases hends with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · rw [hu, hv]
        exact (hM i).1.mono hSG
      · rw [hu, hv]
        exact ((hM i).1.mono hSG).symm
  choose m u v hedge hP using hpath
  let T := widenMinorModel (shadow_le_of_labelled_le ((hON.trans hN).trans hSG)) R
  let Y := ⋃ k, T.bag k
  have hfootX (i : Fin 6) : foot i ∈ X :=
    ((hf i).symm ▸ mem_singleton (foot i) : foot i ∈ R.bag (toLex (0, i)) ∩ X).2
  have hcap (i : Fin 3) : V(M i) ∩ range foot = {x i, y i} := by
    refine subset_antisymm ?_ ?_
    · rintro z ⟨hz, hzfoot⟩
      rcases hfeet ▸ hzfoot with ⟨j, rfl⟩ | ⟨j, rfl⟩
      · by_cases h : i = j
        · exact Or.inl (congrArg x h.symm)
        · exact (Set.disjoint_left.mp (hd h) hz (hM j).1.left_mem).elim
      · by_cases h : i = j
        · exact Or.inr (congrArg y h.symm)
        · exact (Set.disjoint_left.mp (hd h) hz (hM j).1.right_mem).elim
    · rintro _ (rfl | rfl)
      · exact ⟨(hM i).1.left_mem, ⟨A i, hA i⟩⟩
      · exact ⟨(hM i).1.right_mem, ⟨B i, hB i⟩⟩
  refine minor_of_subdivided_cap_on_rooted_model (r := 6) (j := 0) (edges := crossedCap)
    (X := X) (S := Y) T (subset_iUnion T.bag) foot hfoot hfootX
    foot (fun _ => rfl) hroot ?_ (fun e => M (m e)) (fun e => subset_iUnion (fun i => V(M i)) (m e)) ?_ ?_
    crossed_paths_cylinder_certificate
  · rintro z ⟨hzX, hzY⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hzY
    by_cases h0 : (ofLex k).1 = 0
    · have he : k = toLex (0, (ofLex k).2) := ofLex.injective (Prod.ext h0 rfl)
      have hz : z ∈ R.bag (toLex (0, (ofLex k).2)) ∩ X := ⟨he ▸ hk, hzX⟩
      exact ⟨_, (mem_singleton_iff.mp ((hf _).symm ▸ hz)).symm⟩
    · exact (Set.disjoint_left.mp (hout k h0) hk hzX).elim
  · intro e
    refine ⟨u e, v e, hedge e, hP e, ?_⟩
    rw [hcap, ← ((hM (m e)).1.mono hSG).pathEnds_eq, (hP e).pathEnds_eq]
  · intro e f hef
    have hmf : m e ≠ m f := by
      intro heq
      have hEnds := (hP e).ends_eq (heq.symm ▸ hP f)
      apply hef
      apply Subtype.ext
      rw [hedge e, hedge f]
      rcases hEnds with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
      · exact Sym2.eq_iff.mpr (Or.inl ⟨(hfoot h₁).symm, (hfoot h₂).symm⟩)
      · exact Sym2.eq_iff.mpr (Or.inr ⟨(hfoot h₂).symm, (hfoot h₁).symm⟩)
    rintro z ⟨hz₁, hz₂⟩
    exact (Set.disjoint_left.mp (hd hmf) hz₁ hz₂).elim

/-- A sufficiently deep nest with three pairwise crossing boundary paths
contains a `K₆` minor, at unrestricted ambient treewidth. -/
theorem three_crossed_paths_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      (a b : Fin 3 → V),
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (∀ i, a i ∈ N.Ω.bar) → (∀ i, b i ∈ N.Ω.bar) → (∀ i, a i ≠ b i) →
      (∀ i j, i ≠ j → N.Ω.Crosses (a i) (b i) (a j) (b j)) →
      (∃ P : Fin 3 → Graph V (Sym2 V), (∀ i, IsGraphPathWithEnds S.G (P i) (a i) (b i)) ∧
        Pairwise (fun i j => Disjoint V(P i) V(P j))) → IsMinor (clique 6) G := by
  obtain ⟨s₀, hs₀⟩ := perpendicular_crossed_matching_of_deep_nest 3
  refine ⟨max 1 s₀, le_max_left _ _, ?_⟩
  intro V _ G S S₀ N s a b hs hSG hcomp hnest ha hb hne hcross hpaths
  have hc (i : Fin 3) : ∃ j ≠ i, N.Ω.Crosses (a j) (b j) (a i) (b i) :=
    ⟨i + 1, (fin_three_offsets i).1, hcross _ _ (fin_three_offsets i).1⟩
  exact minor_of_three_perpendicular_crossed_paths hSG hcomp.1.1.2.1 hcross
    (hs₀ a b ((le_max_right _ _).trans hs) hSG hcomp hnest ha hb hne hc hpaths)

private theorem three_crossings_of_clockwise {V : Type} {Ω : CyclicPerm V} {a b : Fin 3 → V}
    (h : Ω.IsClockwiseSeq [a 0, a 1, a 2, b 0, b 1, b 2]) :
    ∀ i j, i ≠ j → Ω.Crosses (a i) (b i) (a j) (b j) := by
  have h01 : Ω.Crosses (a 0) (b 0) (a 1) (b 1) :=
    Or.inl (h.sublist (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
      exact List.Sublist.slnil))
  have h02 : Ω.Crosses (a 0) (b 0) (a 2) (b 2) :=
    Or.inl (h.sublist (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
      exact List.Sublist.slnil))
  have h12 : Ω.Crosses (a 1) (b 1) (a 2) (b 2) :=
    Or.inl (h.sublist (by repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
      exact List.Sublist.slnil))
  intro i j hne
  fin_cases i <;> fin_cases j <;>
    first | exact (hne rfl).elim | exact h01 | exact h02 | exact h12 |
      exact h01.symm | exact h02.symm | exact h12.symm

/-- Close the three-crossed-paths alternative of the clean configuration
disjunction using a sufficiently deep nest. -/
theorem three_crossed_paths_configuration_minor :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      ThreeCrossedPaths S → IsMinor (clique 6) G := by
  obtain ⟨L, hL, h⟩ := three_crossed_paths_minor_of_deep_nest
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hnest ⟨t, P, hcw, hP, hd⟩
  let a : Fin 3 → V := fun i => t (![0, 1, 2] i)
  let b : Fin 3 → V := fun i => t (![3, 4, 5] i)
  have hω (i : Fin 3) : S.IsOmegaPathWithEnds (P i) (a i) (b i) := (hP i).1
  have hcw' : S.Ω.IsClockwiseSeq [a 0, a 1, a 2, b 0, b 1, b 2] := by
    convert hcw using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  exact h a b hs hSG hcomp hnest (fun i => hcomp.2.1.symm ▸ (hω i).2.2.1)
    (fun i => hcomp.2.1.symm ▸ (hω i).2.2.2) (fun i => (hω i).2.1)
    (hcomp.2.1.symm ▸ three_crossings_of_clockwise hcw') ⟨P, fun i => (hω i).1, hd⟩

/-- A gridlet whose two adjacent attachments coincide gives three crossed
paths. The joined path runs through the shared attachment, which need not
be retained among the six marked feet. -/
theorem shared_terminal_gridlet_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      (u v : Fin 4 → V) (P : Fin 4 → Graph V (Sym2 V)),
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, v 0, v 3, v 2] →
      v 1 = u 3 → (∀ i, S.IsOmegaPathWithEnds (P i) (u i) (v i)) →
      (∀ i j, i ≠ j → ∀ w ∈ V(P i) ∩ V(P j),
        w = v 1 ∧ w = u 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) →
      IsMinor (clique 6) G := by
  obtain ⟨L, hL, hm⟩ := three_crossed_paths_minor_of_deep_nest
  refine ⟨L, hL, ?_⟩
  intro V _ G S S₀ N s u v P hs hSG hcomp hnest hcw he hP ht
  let Q := subgraphUnion S.G (P 1) (P 3)
  have hjoin : V(P 1) ∩ V(P 3) = {v 1} :=
    subset_antisymm (fun w hw => (ht 1 3 (by decide) w hw).1)
      (singleton_subset_iff.mpr ⟨(hP 1).1.right_mem, he.symm ▸ (hP 3).1.left_mem⟩)
  have hQ : IsGraphPathWithEnds S.G Q (u 1) (v 3) :=
    (hP 1).1.subgraphUnion (he.symm ▸ (hP 3).1) hjoin
  have hsep {i j : Fin 4} (hne : i ≠ j)
      (hallow : ¬ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) : Disjoint V(P i) V(P j) :=
    Set.disjoint_left.mpr fun w hi hj => hallow (ht i j hne w ⟨hi, hj⟩).2.2
  have h02 : Disjoint V(P 0) V(P 2) := hsep (by decide) (by decide)
  have h0Q : Disjoint V(P 0) V(Q) := by
    rw [show V(Q) = V(P 1) ∪ V(P 3) from vertexSet_subgraphUnion _ _ _]
    exact disjoint_union_right.mpr ⟨hsep (by decide) (by decide), hsep (by decide) (by decide)⟩
  have h2Q : Disjoint V(P 2) V(Q) := by
    rw [show V(Q) = V(P 1) ∪ V(P 3) from vertexSet_subgraphUnion _ _ _]
    exact disjoint_union_right.mpr ⟨hsep (by decide) (by decide), hsep (by decide) (by decide)⟩
  let a : Fin 3 → V := ![u 0, u 1, u 2]
  let b : Fin 3 → V := ![v 0, v 3, v 2]
  let F : Fin 3 → Graph V (Sym2 V) := ![P 0, Q, P 2]
  have hcw' : S.Ω.IsClockwiseSeq [a 0, a 1, a 2, b 0, b 1, b 2] := by
    apply hcw.sublist
    repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
  have hω (i : Fin 3) : S.IsOmegaPathWithEnds (F i) (a i) (b i) := by
    fin_cases i
    · exact hP 0
    · refine ⟨hQ, ?_, (hP 1).2.2.1, (hP 3).2.2.2⟩
      intro e
      change u 1 = v 3 at e
      have hw := (ht 1 3 (by decide) (u 1) ⟨(hP 1).1.left_mem, e.symm ▸ (hP 3).1.right_mem⟩).1
      exact (hP 1).2.1 hw
    · exact hP 2
  have hd : Pairwise fun i j => Disjoint V(F i) V(F j) := by
    intro i j hne
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | exact h02 | exact h02.symm | exact h0Q |
        exact h0Q.symm | exact h2Q | exact h2Q.symm
  exact hm a b hs hSG hcomp hnest (fun i => hcomp.2.1.symm ▸ (hω i).2.2.1)
    (fun i => hcomp.2.1.symm ▸ (hω i).2.2.2) (fun i => (hω i).2.1)
    (hcomp.2.1.symm ▸ three_crossings_of_clockwise hcw') ⟨F, fun i => (hω i).1, hd⟩

end Paper2.ExtLinkages
