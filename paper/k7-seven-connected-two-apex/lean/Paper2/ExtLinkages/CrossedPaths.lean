module

public import Paper2.ExtLinkages.CombedCylinder
public import Paper2.ExtLinkages.BoundaryConfigurations
import Paper2.ExtLinkages.CapCombing
import Paper2.ExtLinkages.LargeSociety
import GraphMinor.GM09.Section10e
import GraphMinor.GM09.Section9
import GraphMinor.HP25.Gap43

/-! Matching caps for KNTWlarge Theorem 11.2: three crossed paths,
gridlets, and the separated doublecross with ends in the open gaps. -/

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

private def forwardArc {r : ℕ} [NeZero r] (a b : Fin r) : List (Fin r) :=
  (List.range ((b - a).val + 1)).map (fun i => a + Fin.ofNat r i)

private def rimArc {r : ℕ} [NeZero r] (a b : Fin r) (reverse : Bool) : List (Fin r) :=
  if reverse then (forwardArc b a).reverse else forwardArc a b

private instance (r : ℕ) : DecidableRel (railCycle r).Adj := by
  intro a b
  unfold railCycle railCyclicNext railLinearNext
  dsimp
  infer_instance

private theorem rimArc_spec : ∀ (a b : Fin 6) (reverse : Bool),
    (rimArc a b reverse).head? = some a ∧ (rimArc a b reverse).getLast? = some b ∧
    (rimArc a b reverse).IsChain (railCycle 6).Adj := by decide

private def RimSeparated {r : ℕ} [NeZero r] (a b c d : Fin r) : Prop :=
  ∃ x y : Bool, (rimArc a b x).Disjoint (rimArc c d y)

private instance {r : ℕ} (l p : List (Fin r)) : Decidable (l.Disjoint p) :=
  List.decidableBAll (fun i => i ∉ p) l

private instance {r : ℕ} [NeZero r] (a b c d : Fin r) : Decidable (RimSeparated a b c d) := by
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
    {r : ℕ} [NeZero r]
    (arcs : ∀ (a b : Fin r) (reverse : Bool),
      (rimArc a b reverse).head? = some a ∧ (rimArc a b reverse).getLast? = some b ∧
      (rimArc a b reverse).IsChain (railCycle r).Adj)
    (R : MinorModel (ringGrid 3 r) (fromEdgeSet E(N.G))) {foot : Fin r → V}
    (hf : ∀ i, foot i ∈ R.bag (toLex (0, i))) (hb : ∀ i, foot i ∈ N.Ω₀.bar)
    {a b c d : Fin r} (h₁ : foot a ≠ foot b) (h₂ : foot c ≠ foot d)
    (hs : RimSeparated a b c d) :
    ¬ N.Ω₀.Crosses (foot a) (foot b) (foot c) (foot d) := by
  obtain ⟨u, v, hd⟩ := hs
  obtain ⟨ha, hb', ht⟩ := arcs a b u
  obtain ⟨hc, hd', ht'⟩ := arcs c d v
  obtain ⟨P, hP, hPS⟩ := rural_path_of_rim_list hN R ha hb' ht (hf a) (hf b) h₁
  obtain ⟨Q, hQ, hQS⟩ := rural_path_of_rim_list hN R hc hd' ht' (hf c) (hf d) h₂
  refine not_crosses_inner_of_disjoint_paths hr hP (hb a) (hb b) hQ (hb c) (hb d) ?_
  refine Set.disjoint_left.mpr (fun w hwP hwQ => ?_)
  obtain ⟨i, hi, hwi⟩ := hPS hwP
  obtain ⟨j, hj, hwj⟩ := hQS hwQ
  have hne : i ≠ j := fun e => hd hi (e.symm ▸ hj)
  exact Set.disjoint_left.mp (R.disjoint (i := toLex (0, i)) (j := toLex (0, j)) (fun e => hne
    (congrArg (fun k : CylinderCoordinate 3 r => (ofLex k).2) e))) hwi hwj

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
  obtain ⟨M, x, y, O, foot, R, hON, hrural, hbd, hM, hd, hcr, _, hfeet, hf, hout⟩ :=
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
    have hno := not_crosses_of_rimSeparated ((hON.trans hN).trans hSG) hrural rimArc_spec R hroot hbd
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

/-- The three antipodal pairs in a clockwise list of six ends cross pairwise. -/
theorem three_crossings_of_clockwise {V : Type} {Ω : CyclicPerm V} {a b : Fin 3 → V}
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

private theorem crossed_quadruple_of_clockwise {V : Type} {Ω : CyclicPerm V}
    {r : ℕ} {t : Fin r → V} (hcw : Ω.IsClockwiseSeq (List.ofFn t))
    {a b c d : Fin r} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    Ω.Crosses (t a) (t c) (t b) (t d) := by
  left
  apply hcw.sublist
  let f : Fin 4 → Fin r := ![a, b, c, d]
  have hf : StrictMono f := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    fin_cases i
    · exact hab
    · exact hbc
    · exact hcd
  refine List.sublist_iff_exists_fin_orderEmbedding_get_eq.mpr
    ⟨((OrderEmbedding.ofStrictMono f hf).trans
      (Fin.castOrderIso (List.length_ofFn).symm).toOrderEmbedding), ?_⟩
  intro i
  fin_cases i <;> simp [f]

private theorem nonadjacent_feet_cross {V : Type} {Ω : CyclicPerm V}
    {r : ℕ} {t : Fin r → V} (hcw : Ω.IsClockwiseSeq (List.ofFn t))
    {a b : Fin r} (hab : a ≠ b) (hn : ¬ (railCycle r).Adj a b) :
    ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
      Ω.Crosses (t a) (t b) (t c) (t d) := by
  suffices h : ∀ {a b : Fin r}, a < b → ¬ (railCycle r).Adj a b →
      ∃ c d, c ≠ a ∧ c ≠ b ∧ d ≠ a ∧ d ≠ b ∧ c ≠ d ∧
        Ω.Crosses (t a) (t b) (t c) (t d) by
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact h hlt hn
    · obtain ⟨c, d, hca, hcb, hda, hdb, hcd, hcr⟩ := h hgt (fun h => hn h.symm)
      exact ⟨c, d, hcb, hca, hdb, hda, hcd, hcr.swap_left⟩
  intro a b hab hn
  have hgap : a.val + 1 < b.val := by
    have hne : a.val + 1 ≠ b.val :=
      fun h => hn ⟨hab.ne, Or.inl (Or.inl h)⟩
    exact lt_of_le_of_ne hab hne
  let c : Fin r := ⟨a.val + 1, hgap.trans b.isLt⟩
  have hac : a < c := Nat.lt_succ_self _
  have hcb : c < b := hgap
  by_cases h : b.val + 1 < r
  · let d : Fin r := ⟨b.val + 1, h⟩
    have hbd : b < d := Nat.lt_succ_self _
    exact ⟨c, d, hac.ne', hcb.ne, (hab.trans hbd).ne', hbd.ne', (hcb.trans hbd).ne,
      crossed_quadruple_of_clockwise hcw hac hcb hbd⟩
  · have hlast : b.val + 1 = r := by have := b.isLt; omega
    let d : Fin r := ⟨0, Nat.zero_lt_of_lt a.isLt⟩
    have hda : d < a := Nat.pos_of_ne_zero
      (fun he => hn ⟨hab.ne, Or.inr (Or.inr ⟨hlast, he⟩)⟩)
    exact ⟨c, d, hac.ne', hcb.ne, hda.ne, (hda.trans hab).ne, (hda.trans hac).ne',
      (crossed_quadruple_of_clockwise hcw hda hac hcb).symm.swap_right⟩

private theorem rimArc_spec_eight : ∀ (a b : Fin 8) (rev : Bool),
    (rimArc a b rev).head? = some a ∧ (rimArc a b rev).getLast? = some b ∧
    (rimArc a b rev).IsChain (railCycle 8).Adj := by decide

private theorem separated_from_rim_edge : ∀ a b c d : Fin 8, (railCycle 8).Adj a b →
    c ≠ a → c ≠ b → d ≠ a → d ≠ b → RimSeparated a b c d := by decide

private theorem reflects_adj_of_perm {r : ℕ} (π : Equiv.Perm (Fin r))
    (h : ∀ i j, (railCycle r).Adj i j → (railCycle r).Adj (π i) (π j)) :
    ∀ i j, (railCycle r).Adj (π i) (π j) → (railCycle r).Adj i j := by
  let A := {p : Fin r × Fin r // (railCycle r).Adj p.1 p.2}
  let f : A → A := fun p => ⟨(π p.val.1, π p.val.2), h _ _ p.property⟩
  have hi : Function.Injective f := by
    intro p q he
    apply Subtype.ext
    exact Prod.ext (π.injective (congrArg (Prod.fst ∘ Subtype.val) he))
      (π.injective (congrArg (Prod.snd ∘ Subtype.val) he))
  have hs := Finite.surjective_of_injective hi
  intro i j hij
  obtain ⟨p, hp⟩ := hs ⟨(π i, π j), hij⟩
  have h₁ : p.val.1 = i := π.injective (congrArg (Prod.fst ∘ Subtype.val) hp)
  have h₂ : p.val.2 = j := π.injective (congrArg (Prod.snd ∘ Subtype.val) hp)
  simpa only [h₁, h₂] using p.property

private def orderedColumn {r : ℕ} (π : Equiv.Perm (Fin r)) :
    CylinderCoordinate 3 r → CylinderCoordinate 3 r :=
  fun k => toLex ((ofLex k).1, π.symm (ofLex k).2)

private def reorderColumns {V : Type} {G : SimpleGraph V} {r : ℕ}
    (R : MinorModel (ringGrid 3 r) G) (π : Equiv.Perm (Fin r))
    (hπ : ∀ i j, (railCycle r).Adj i j → (railCycle r).Adj (π.symm i) (π.symm j)) :
    MinorModel (ringGrid 3 r) G where
  bag k := R.bag (orderedColumn π k)
  connected k := R.connected (orderedColumn π k)
  disjoint := fun i j h => R.disjoint fun e => h (ofLex.injective
    (Prod.ext (congrArg (fun k => (ofLex k).1) e)
      (π.symm.injective (congrArg (fun k => (ofLex k).2) e))))
  contact := by
    rintro i j (⟨hr, hc⟩ | ⟨hc, hr⟩)
    · exact R.contact (Or.inl ⟨hr, hπ _ _ hc⟩)
    · exact R.contact (Or.inr ⟨congrArg π.symm hc, hr⟩)

private theorem matching_ends_injective {V : Type} {G : SimpleGraph V} {k : ℕ}
    {M : Fin k → Graph V (Sym2 V)} {x y : Fin k → V}
    (hM : ∀ i, IsGraphPathWithEnds (Graph.ofSimpleGraph G) (M i) (x i) (y i) ∧ x i ≠ y i)
    (hd : Pairwise fun i j => Disjoint V(M i) V(M j)) :
    Function.Injective (Sum.elim x y) := by
  have hsame {i j : Fin k} {u v : V} (hu : u ∈ V(M i)) (hv : v ∈ V(M j)) (h : u = v) :
      i = j := by
    by_contra hn
    exact Set.disjoint_left.mp (hd hn) hu (h ▸ hv)
  rintro (i | i) (j | j) he
  · exact congrArg Sum.inl (hsame (hM i).1.left_mem (hM j).1.left_mem he)
  · have e := hsame (hM i).1.left_mem (hM j).1.right_mem he
    subst j
    exact ((hM i).2 he).elim
  · have e := hsame (hM i).1.right_mem (hM j).1.left_mem he
    subst j
    exact ((hM i).2 he.symm).elim
  · exact congrArg Sum.inr (hsame (hM i).1.right_mem (hM j).1.right_mem he)

private theorem minor_of_clockwise_matching_cap {U V : Type} {F : SimpleGraph U}
    {G : SimpleGraph V} {S : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    {r : ℕ} [NeZero (2 * r)]
    (arcs : ∀ (a b : Fin (2 * r)) (rev : Bool),
      (rimArc a b rev).head? = some a ∧ (rimArc a b rev).getLast? = some b ∧
      (rimArc a b rev).IsChain (railCycle (2 * r)).Adj)
    (separate : ∀ a b c d : Fin (2 * r), (railCycle (2 * r)).Adj a b →
      c ≠ a → c ≠ b → d ≠ a → d ≠ b → RimSeparated a b c d)
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hN : N.G ≤ S.G)
    (t : Fin (2 * r) → V) (e : Fin r ⊕ Fin r ≃ Fin (2 * r))
    (Ω : CyclicPerm V) (hcw : Ω.IsClockwiseSeq (List.ofFn t))
    (hΩ : ∀ a b c d, Ω.Crosses a b c d → N.Ω.Crosses a b c d)
    (h : HasPerpendicularCrossedMatching S N (t ∘ e ∘ Sum.inl) (t ∘ e ∘ Sum.inr))
    (certificate : IsMinor F (cappedCylinder (rails := 2 * r) (junctions := 0)
      (List.ofFn (fun i => (e (Sum.inl i), e (Sum.inr i)))))) : IsMinor F G := by
  classical
  obtain ⟨M, x, y, O, foot, R, hON, hr, hbd, hM, hd, _, horder, hfeet, hf, hout⟩ :=
    annular_grid_and_cap_of_perpendicular_matching (hN.trans hSG) (Nat.pos_of_ne_zero (NeZero.ne _)) h
  let X := ⋃ i, V(M i)
  have hroot (i : Fin (2 * r)) : foot i ∈ R.bag (toLex (0, i)) :=
    ((hf i).symm ▸ mem_singleton (foot i) : foot i ∈ R.bag (toLex (0, i)) ∩ X).1
  have hfi : Function.Injective foot := by
    intro i j he
    by_contra hn
    exact Set.disjoint_left.mp (R.disjoint (i := toLex (0, i)) (j := toLex (0, j))
      (fun h => hn (congrArg (fun k : CylinderCoordinate 3 (2 * r) => (ofLex k).2) h)))
      (hroot i) (he ▸ hroot j)
  let w := Sum.elim x y ∘ e.symm
  have hwi : Function.Injective w :=
    (matching_ends_injective (fun i => ⟨(hM i).1.mono hSG, (hM i).2⟩) hd).comp e.symm.injective
  have hwleft (i : Fin r) : w (e (Sum.inl i)) = x i := by simp [w]
  have hwright (i : Fin r) : w (e (Sum.inr i)) = y i := by simp [w]
  have hw : range w = range foot := by
    rw [range_comp, e.symm.surjective.range_eq, image_univ, hfeet]
    ext v
    constructor
    · rintro ⟨i | i, rfl⟩
      · exact Or.inl (mem_range_self i)
      · exact Or.inr (mem_range_self i)
    · rintro (⟨i, rfl⟩ | ⟨i, rfl⟩)
      · exact ⟨Sum.inl i, rfl⟩
      · exact ⟨Sum.inr i, rfl⟩
  have hp (i : Fin (2 * r)) : foot i ∈ range w := hw.symm ▸ mem_range_self i
  choose p hpe using hp
  have hpi : Function.Injective p :=
    fun i j he => hfi ((hpe i).symm.trans ((congrArg w he).trans (hpe j)))
  let π : Equiv.Perm (Fin (2 * r)) := Equiv.ofBijective p ⟨hpi, Finite.surjective_of_injective hpi⟩
  have hπ (i : Fin (2 * r)) : w (π i) = foot i := hpe i
  have hπadj (i j : Fin (2 * r)) (hij : (railCycle (2 * r)).Adj i j) :
      (railCycle (2 * r)).Adj (π i) (π j) := by
    by_contra hn
    obtain ⟨c, d, hci, hcj, hdi, hdj, hcd, hcr⟩ :=
      nonadjacent_feet_cross hcw (π.injective.ne hij.ne) hn
    have hs := separate i j (π.symm c) (π.symm d) hij
      (fun he => hci (by simpa using congrArg π he))
      (fun he => hcj (by simpa using congrArg π he))
      (fun he => hdi (by simpa using congrArg π he))
      (fun he => hdj (by simpa using congrArg π he))
    have hno := not_crosses_of_rimSeparated ((hON.trans hN).trans hSG) hr arcs R hroot hbd
      (hfi.ne hij.ne) (hfi.ne (π.symm.injective.ne hcd)) hs
    apply hno
    have hnd : [π i, π j, c, d].Nodup := by
      simp [List.nodup_cons, π.injective.ne hij.ne, hci.symm, hdi.symm, hcj.symm, hdj.symm, hcd]
    have htransfer := (horder _ _ _ _ (hnd.map e.symm.injective)).mpr
    have houter (k : Fin (2 * r)) :
        Sum.elim (t ∘ e ∘ Sum.inl) (t ∘ e ∘ Sum.inr) (e.symm k) = t k := by
      have he (z : Fin r ⊕ Fin r) :
          Sum.elim (t ∘ e ∘ Sum.inl) (t ∘ e ∘ Sum.inr) z = t (e z) := by cases z <;> rfl
      rw [he, e.apply_symm_apply]
    simp only [houter] at htransfer
    have hinner : O.Ω₀.Crosses (w (π i)) (w (π j)) (w c) (w d) := htransfer (hΩ _ _ _ _ hcr)
    have hcw' (k : Fin (2 * r)) : w k = foot (π.symm k) := by simpa using hπ (π.symm k)
    rwa [hπ, hπ, hcw', hcw'] at hinner
  have hadj (i j : Fin (2 * r)) (hij : (railCycle (2 * r)).Adj i j) :
      (railCycle (2 * r)).Adj (π.symm i) (π.symm j) :=
    reflects_adj_of_perm π hπadj _ _ (by simpa using hij)
  let T := reorderColumns (widenMinorModel (shadow_le_of_labelled_le ((hON.trans hN).trans hSG)) R) π hadj
  let Y := ⋃ k, T.bag k
  have hTw (i : Fin (2 * r)) : w i ∈ T.bag (toLex (0, i)) := by
    change w i ∈ R.bag (toLex (0, π.symm i))
    have hw' := hπ (π.symm i)
    simpa only [Equiv.apply_symm_apply, ← hw'] using hroot (π.symm i)
  have hXw (i : Fin (2 * r)) : w i ∈ X := by
    have ht : w i ∈ range x ∪ range y := hfeet ▸ hw ▸ mem_range_self i
    rcases ht with ⟨j, hj⟩ | ⟨j, hj⟩
    · rw [← hj]
      exact mem_iUnion.mpr ⟨j, (hM j).1.left_mem⟩
    · rw [← hj]
      exact mem_iUnion.mpr ⟨j, (hM j).1.right_mem⟩
  let edges : List (Fin (2 * r + 0) × Fin (2 * r + 0)) :=
    List.ofFn (fun i => (e (Sum.inl i), e (Sum.inr i)))
  have hmatch (d : (capGraph (r := 2 * r) (j := 0) edges).edgeSet) :
      ∃ i : Fin r, d.val = s(e (Sum.inl i), e (Sum.inr i)) := by
    obtain ⟨d, hd⟩ := d
    induction d using Sym2.inductionOn with
    | _ a b =>
      have h : (capGraph (r := 2 * r) (j := 0) edges).Adj a b := hd
      rcases h.2 with h | h
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
        exact ⟨i, congrArg (fun q => s(q.1, q.2)) hi.symm⟩
      · obtain ⟨i, hi⟩ := List.mem_ofFn.mp h
        exact ⟨i, (Sym2.eq_swap).trans (congrArg (fun q => s(q.1, q.2)) hi.symm)⟩
  choose m hm using hmatch
  have : Nonempty (Fin (2 * r + 0)) := ⟨⟨0, Nat.pos_of_ne_zero (NeZero.ne (2 * r))⟩⟩
  refine minor_of_subdivided_cap_on_rooted_model (r := 2 * r) (j := 0) (edges := edges)
    (X := X) (S := Y) T (subset_iUnion _) w hwi hXw w (fun _ => rfl) hTw ?_
    (fun d => M (m d)) (fun d => subset_iUnion (fun i => V(M i)) (m d)) ?_ ?_ certificate
  · rintro v ⟨hvX, hvY⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hvY
    let l := orderedColumn π k
    change v ∈ R.bag l at hk
    by_cases h0 : (ofLex l).1 = 0
    · let j := (ofLex l).2
      have he : l = toLex (0, j) := ofLex.injective (Prod.ext h0 rfl)
      have hv : v ∈ R.bag (toLex (0, j)) ∩ X := ⟨he ▸ hk, hvX⟩
      exact ⟨π j, (hπ j).trans (mem_singleton_iff.mp (hf j ▸ hv)).symm⟩
    · exact (Set.disjoint_left.mp (hout l h0) hk hvX).elim
  · intro d
    refine ⟨e (Sum.inl (m d)), e (Sum.inr (m d)), hm d, ?_, ?_⟩
    · rw [hwleft, hwright]
      exact (hM (m d)).1.mono hSG
    · rw [hwleft, hwright, hw, hfeet]
      refine subset_antisymm ?_ ?_
      · rintro v ⟨hv, hv'⟩
        rcases hv' with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · by_cases he : m d = j
          · exact Or.inl (congrArg x he.symm)
          · exact (Set.disjoint_left.mp (hd he) hv (hM j).1.left_mem).elim
        · by_cases he : m d = j
          · exact Or.inr (congrArg y he.symm)
          · exact (Set.disjoint_left.mp (hd he) hv (hM j).1.right_mem).elim
      · rintro _ (rfl | rfl)
        · exact ⟨(hM _).1.left_mem, Or.inl (mem_range_self _)⟩
        · exact ⟨(hM _).1.right_mem, Or.inr (mem_range_self _)⟩
  · intro d₁ d₂ hne
    have hne' : m d₁ ≠ m d₂ := by
      intro h
      apply hne
      apply Subtype.ext
      rw [hm, hm, h]
    rintro v ⟨hv₁, hv₂⟩
    exact (Set.disjoint_left.mp (hd hne') hv₁ hv₂).elim

/-- On eight rails a combed matching cap can be attached using any
clockwise numbering of its original ends. -/
theorem minor_of_clockwise_eight_rail_matching_cap {U V : Type} {F : SimpleGraph U}
    {G : SimpleGraph V} {S : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hN : N.G ≤ S.G)
    (t : Fin 8 → V) (e : Fin 4 ⊕ Fin 4 ≃ Fin 8)
    (hcw : N.Ω.IsClockwiseSeq (List.ofFn t))
    (h : HasPerpendicularCrossedMatching S N (t ∘ e ∘ Sum.inl) (t ∘ e ∘ Sum.inr))
    (certificate : IsMinor F (cappedCylinder (rails := 8) (junctions := 0)
      (List.ofFn (fun i => (e (Sum.inl i), e (Sum.inr i)))))) : IsMinor F G :=
  minor_of_clockwise_matching_cap (r := 4) rimArc_spec_eight separated_from_rim_edge
    hSG hN t e N.Ω hcw (fun _ _ _ _ h => h) h certificate

private def gridletLeft (secondOrder : Bool) : Fin 4 → Fin 8 :=
  ![0, 1, 2, if secondOrder then 3 else 4]

private def gridletRight (secondOrder : Bool) : Fin 4 → Fin 8 :=
  ![5, if secondOrder then 4 else 3, 7, 6]

private noncomputable def gridletLabels (secondOrder : Bool) : Fin 4 ⊕ Fin 4 ≃ Fin 8 :=
  Equiv.ofBijective (Sum.elim (gridletLeft secondOrder) (gridletRight secondOrder)) (by
    unfold Function.Bijective Function.Injective Function.Surjective
    cases secondOrder <;> decide)

/-- Both gridlet orders with eight distinct terminals force a `K₆`
minor in a sufficiently deep nest. -/
theorem eight_terminal_gridlet_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      (secondOrder : Bool) (t : Fin 8 → V) (P : Fin 4 → Graph V (Sym2 V)),
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      S.Ω.IsClockwiseSeq (List.ofFn t) →
      (∀ i, S.IsOmegaPathWithEnds (P i)
        (t ((![0, 1, 2, if secondOrder then 3 else 4] : Fin 4 → Fin 8) i))
        (t ((![5, if secondOrder then 4 else 3, 7, 6] : Fin 4 → Fin 8) i))) →
      Pairwise (fun i j => Disjoint V(P i) V(P j)) → IsMinor (clique 6) G := by
  obtain ⟨s₀, hs₀⟩ := perpendicular_crossed_matching_of_deep_nest 4
  refine ⟨max 1 s₀, le_max_left _ _, ?_⟩
  intro V _ G S S₀ N s second t P hs hSG hcomp hn hcw hP hd
  let e := gridletLabels second
  let a : Fin 4 → V := t ∘ e ∘ Sum.inl
  let b : Fin 4 → V := t ∘ e ∘ Sum.inr
  have hP' (i : Fin 4) : S.IsOmegaPathWithEnds (P i) (a i) (b i) := hP i
  have hcw' : N.Ω.IsClockwiseSeq (List.ofFn t) := hcomp.2.1.symm ▸ hcw
  have h02 : N.Ω.Crosses (a 0) (b 0) (a 2) (b 2) :=
    crossed_quadruple_of_clockwise hcw' (by decide : (0 : Fin 8) < 2)
      (by decide : (2 : Fin 8) < 5) (by decide : (5 : Fin 8) < 7)
  have h12 : N.Ω.Crosses (a 1) (b 1) (a 2) (b 2) := by
    apply crossed_quadruple_of_clockwise hcw' (by decide : (1 : Fin 8) < 2)
      (c := gridletRight second 1) (d := 7) <;> cases second <;> decide
  have h03 : N.Ω.Crosses (a 0) (b 0) (a 3) (b 3) := by
    apply crossed_quadruple_of_clockwise hcw' (a := 0) (b := gridletLeft second 3)
      (c := 5) (d := 6) <;> cases second <;> decide
  have hc (i : Fin 4) : ∃ j ≠ i, N.Ω.Crosses (a j) (b j) (a i) (b i) := by
    fin_cases i
    · exact ⟨2, by decide, h02.symm⟩
    · exact ⟨2, by decide, h12.symm⟩
    · exact ⟨0, by decide, h02⟩
    · exact ⟨0, by decide, h03⟩
  have h := hs₀ a b ((le_max_right _ _).trans hs) hSG hcomp hn
    (fun i => hcomp.2.1.symm ▸ (hP' i).2.2.1)
    (fun i => hcomp.2.1.symm ▸ (hP' i).2.2.2) (fun i => (hP' i).2.1) hc
    ⟨P, fun i => (hP' i).1, hd⟩
  apply minor_of_clockwise_eight_rail_matching_cap hSG hcomp.1.1.2.1 t e hcw' h
  cases second
  · exact eight_rail_gridlet_certificate false
  · exact eight_rail_gridlet_certificate true

/-- All three gridlet attachment orders share a deep-nest threshold. -/
theorem gridlet_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      (u v : Fin 4 → V) (P : Fin 4 → Graph V (Sym2 V)),
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, u 3, v 0, v 3, v 2] ∨
        S.Ω.IsClockwiseSeq [u 0, u 1, u 2, u 3, v 1, v 0, v 3, v 2] ∨
        (v 1 = u 3 ∧ S.Ω.IsClockwiseSeq [u 0, u 1, u 2, v 1, v 0, v 3, v 2])) →
      (∀ i, S.IsOmegaPathWithEnds (P i) (u i) (v i)) →
      (∀ i j, i ≠ j → ∀ w ∈ V(P i) ∩ V(P j),
        w = v 1 ∧ w = u 3 ∧ ((i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) →
      IsMinor (clique 6) G := by
  obtain ⟨L₁, hL₁, hshared⟩ := shared_terminal_gridlet_minor_of_deep_nest
  obtain ⟨L₂, _, hDistinct⟩ := eight_terminal_gridlet_minor_of_deep_nest
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro V _ G S S₀ N s u v P hs hSG hcomp hn hcw hP hmeet
  have hdisj (hne : v 1 ≠ u 3) : Pairwise fun i j => Disjoint V(P i) V(P j) := by
    intro i j hij
    refine Set.disjoint_left.mpr (fun w hwi hwj => ?_)
    obtain ⟨h₁, h₂, _⟩ := hmeet i j hij w ⟨hwi, hwj⟩
    exact hne (h₁.symm.trans h₂)
  rcases hcw with hc | hc | ⟨he, hc⟩
  · have hl : ([v 1, u 3] : List V).Sublist [u 0, u 1, u 2, v 1, u 3, v 0, v 3, v 2] := by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
    have hne : v 1 ≠ u 3 := by simpa using (hc.sublist hl).1
    let t : Fin 8 → V := ![u 0, u 1, u 2, v 1, u 3, v 0, v 3, v 2]
    apply hDistinct false t P ((le_max_right _ _).trans hs) hSG hcomp hn _ _ (hdisj hne)
    · convert hc using 1
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    · intro i
      fin_cases i <;> exact hP _
  · have hl : ([u 3, v 1] : List V).Sublist [u 0, u 1, u 2, u 3, v 1, v 0, v 3, v 2] := by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil
    have hne : u 3 ≠ v 1 := by simpa using (hc.sublist hl).1
    let t : Fin 8 → V := ![u 0, u 1, u 2, u 3, v 1, v 0, v 3, v 2]
    apply hDistinct true t P ((le_max_right _ _).trans hs) hSG hcomp hn _ _ (hdisj hne.symm)
    · convert hc using 1
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    · intro i
      fin_cases i <;> exact hP _
  · exact hshared u v P ((le_max_left _ _).trans hs) hSG hcomp hn hc he hP hmeet

private theorem rimArc_spec_ten : ∀ (a b : Fin 10) (rev : Bool),
    (rimArc a b rev).head? = some a ∧ (rimArc a b rev).getLast? = some b ∧
    (rimArc a b rev).IsChain (railCycle 10).Adj := by decide

private theorem separated_from_rim_edge_ten : ∀ a b c d : Fin 10, (railCycle 10).Adj a b →
    c ≠ a → c ≠ b → d ≠ a → d ≠ b → RimSeparated a b c d := by decide

private noncomputable def openDoublecrossLabels : Fin 5 ⊕ Fin 5 ≃ Fin 10 :=
  Equiv.ofBijective (Sum.elim ![0, 1, 3, 4, 5] ![2, 9, 8, 6, 7]) (by
    unfold Function.Bijective Function.Injective Function.Surjective
    decide)

/-- The separated doublecross with ten distinct terminals in the two open
gaps forces a `K₆` minor. The connector separates the two crossed pairs,
which forces it to enter the core of every rural composition. -/
theorem open_separated_doublecross_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ},
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      OpenSeparatedDoublecross S → IsMinor (clique 6) G := by
  obtain ⟨s₀, hs₀⟩ := perpendicular_matching_entering_core_of_deep_nest 5
  refine ⟨max 1 s₀, le_max_left _ _, ?_⟩
  intro V _ G S S₀ N s hs hSG hcomp hnest ⟨z, P, hcw, hP, hd⟩
  let t : Fin 10 → V := ![z 6, z 7, z 8, z 9, z 0, z 1, z 2, z 3, z 4, z 5]
  let ix : Fin 5 → Fin 5 := ![3, 2, 4, 0, 1]
  let T := P ∘ ix
  let a := t ∘ openDoublecrossLabels ∘ Sum.inl
  let b := t ∘ openDoublecrossLabels ∘ Sum.inr
  have hinj : Function.Injective ix := by decide
  have hT (i : Fin 5) : S.IsOmegaPathWithEnds (T i) (a i) (b i) := by
    fin_cases i
    · exact (hP 3).1
    · exact (hP 2).1.symm S
    · exact (hP 4).1
    · exact (hP 0).1
    · exact (hP 1).1
  have hlist : S.Ω.IsClockwiseSeq ([z 0, z 1, z 2, z 3, z 4, z 5] ++ [z 6, z 7, z 8, z 9]) := by
    convert hcw using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  have hcw' : N.Ω.IsClockwiseSeq (List.ofFn t) := by
    rw [hcomp.2.1]
    convert hlist.append_comm using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  have h01 : N.Ω.Crosses (a 0) (b 0) (a 1) (b 1) :=
    crossed_quadruple_of_clockwise hcw' (by decide : (0 : Fin 10) < 1)
      (by decide : (1 : Fin 10) < 2) (by decide : (2 : Fin 10) < 9)
  have h34 : N.Ω.Crosses (a 3) (b 3) (a 4) (b 4) :=
    crossed_quadruple_of_clockwise hcw' (by decide : (4 : Fin 10) < 5)
      (by decide : (5 : Fin 10) < 6) (by decide : (6 : Fin 10) < 7)
  have hsep : N.Ω.Crosses (a 2) (b 2) (a 3) (a 0) :=
    (crossed_quadruple_of_clockwise hcw' (by decide : (0 : Fin 10) < 3)
      (by decide : (3 : Fin 10) < 4) (by decide : (4 : Fin 10) < 8)).symm.swap_right
  have hc : MatchingEntersCore N.Ω a b := by
    intro i
    fin_cases i
    · exact Or.inl ⟨1, by decide, h01.symm⟩
    · exact Or.inl ⟨0, by decide, h01⟩
    · exact Or.inr ⟨3, by decide, 0, by decide, ⟨4, by decide, h34.symm⟩,
        ⟨1, by decide, h01.symm⟩, hsep⟩
    · exact Or.inl ⟨4, by decide, h34.symm⟩
    · exact Or.inl ⟨3, by decide, h34⟩
  have h := hs₀ a b ((le_max_right _ _).trans hs) hSG hcomp hnest
    (fun i => hcomp.2.1.symm ▸ (hT i).2.2.1)
    (fun i => hcomp.2.1.symm ▸ (hT i).2.2.2) (fun i => (hT i).2.1) hc
    ⟨T, fun i => (hT i).1, fun _ _ hij => hd (hinj.ne hij)⟩
  exact minor_of_clockwise_matching_cap (r := 5) rimArc_spec_ten separated_from_rim_edge_ten
    hSG hcomp.1.1.2.1 t openDoublecrossLabels N.Ω hcw' (fun _ _ _ _ h => h)
    h separated_doublecross_cylinder_certificate

private noncomputable def gapDoublecrossLabels (first second : Bool) : Fin 5 ⊕ Fin 5 ≃ Fin 10 :=
  Equiv.ofBijective (Sum.elim (gapDoublecrossLeft first second) (gapDoublecrossRight second)) (by
    unfold Function.Bijective Function.Injective Function.Surjective
    cases first <;> cases second <;> decide)

/-- All placements of a disjoint connector at the ten boundary
attachments, in either orientation. -/
theorem gap_doublecross_minor_of_deep_nest :
    ∃ L : ℕ, 1 ≤ L ∧ ∀ {V : Type} [Finite V] {G : SimpleGraph V}
      {S S₀ : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)} {s : ℕ}
      (first second : Bool) (Ω : CyclicPerm V) (t : Fin 10 → V) (P : Fin 5 → Graph V (Sym2 V)),
      L ≤ s → S.G ≤ Graph.ofSimpleGraph G → S.IsComposition S₀ N → N.HasBreadthGe s →
      (Ω = S.Ω ∨ Ω = S.Ω.reverse) → Ω.IsClockwiseSeq (List.ofFn t) →
      (∀ i, S.IsOmegaPathWithEnds (P i) (t (gapDoublecrossLeft first second i))
        (t (gapDoublecrossRight second i))) →
      (Pairwise fun i j => Disjoint V(P i) V(P j)) → IsMinor (clique 6) G := by
  obtain ⟨s₀, hs₀⟩ := perpendicular_matching_entering_core_of_deep_nest 5
  refine ⟨max 1 s₀, le_max_left _ _, ?_⟩
  intro V _ G S S₀ N s first second Ω t P hs hSG hcomp hnest hΩ hcw hP hd
  let e := gapDoublecrossLabels first second
  let a : Fin 5 → V := t ∘ e ∘ Sum.inl
  let b : Fin 5 → V := t ∘ e ∘ Sum.inr
  have hΩcr (x y z w : V) (h : Ω.Crosses x y z w) : N.Ω.Crosses x y z w := by
    rw [hcomp.2.1]
    rcases hΩ with rfl | rfl
    · exact h
    · exact crosses_reverse_iff.mp h
  have h01 : N.Ω.Crosses (a 0) (b 0) (a 1) (b 1) := by
    apply hΩcr
    apply crossed_quadruple_of_clockwise hcw
      (a := gapDoublecrossLeft first second 0) (b := 2) (c := 3) (d := 4) <;>
      cases first <;> cases second <;> decide
  have h23 : N.Ω.Crosses (a 2) (b 2) (a 3) (b 3) := by
    apply hΩcr
    apply crossed_quadruple_of_clockwise hcw
      (a := gapDoublecrossLeft first second 2) (b := 7) (c := 8) (d := 9) <;>
      cases first <;> cases second <;> decide
  have hsep : N.Ω.Crosses (a 4) (b 4) (a 1) (a 3) := by
    apply hΩcr
    apply crossed_quadruple_of_clockwise hcw
      (a := gapDoublecrossLeft first second 4) (b := 2) (c := gapDoublecrossRight second 4)
      (d := 7) <;> cases first <;> cases second <;> decide
  have hc : MatchingEntersCore N.Ω a b := by
    intro i
    fin_cases i
    · exact Or.inl ⟨1, by decide, h01.symm⟩
    · exact Or.inl ⟨0, by decide, h01⟩
    · exact Or.inl ⟨3, by decide, h23.symm⟩
    · exact Or.inl ⟨2, by decide, h23⟩
    · exact Or.inr ⟨1, by decide, 3, by decide, ⟨0, by decide, h01⟩, ⟨2, by decide, h23⟩, hsep⟩
  have h := hs₀ a b ((le_max_right _ _).trans hs) hSG hcomp hnest
    (fun i => hcomp.2.1.symm ▸ (hP i).2.2.1)
    (fun i => hcomp.2.1.symm ▸ (hP i).2.2.2) (fun i => (hP i).2.1) hc
    ⟨P, fun i => (hP i).1, hd⟩
  exact minor_of_clockwise_matching_cap (r := 5) rimArc_spec_ten separated_from_rim_edge_ten
    hSG hcomp.1.1.2.1 t e Ω hcw hΩcr h (gap_doublecross_cylinder_certificate first second)


/-- On ten rails a combed matching cap can be attached using any
clockwise numbering of its original ends. -/
theorem minor_of_clockwise_ten_rail_matching_cap {U V : Type} {F : SimpleGraph U}
    {G : SimpleGraph V} {S : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hN : N.G ≤ S.G)
    (t : Fin 10 → V) (e : Fin 5 ⊕ Fin 5 ≃ Fin 10)
    (hcw : N.Ω.IsClockwiseSeq (List.ofFn t))
    (h : HasPerpendicularCrossedMatching S N (t ∘ e ∘ Sum.inl) (t ∘ e ∘ Sum.inr))
    (certificate : IsMinor F (cappedCylinder (rails := 10) (junctions := 0)
      (List.ofFn (fun i => (e (Sum.inl i), e (Sum.inr i)))))) : IsMinor F G :=
  minor_of_clockwise_matching_cap (r := 5) rimArc_spec_ten separated_from_rim_edge_ten
    hSG hN t e N.Ω hcw (fun _ _ _ _ h => h) h certificate


/-- The ten-rail rooted matching lift also permits reading the cyclic
order in the reverse direction. -/
theorem minor_of_oriented_ten_rail_matching_cap {U V : Type} {F : SimpleGraph U}
    {G : SimpleGraph V} {S : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hN : N.G ≤ S.G)
    (t : Fin 10 → V) (e : Fin 5 ⊕ Fin 5 ≃ Fin 10)
    (Ω : CyclicPerm V) (hΩ : Ω = N.Ω ∨ Ω = N.Ω.reverse)
    (hcw : Ω.IsClockwiseSeq (List.ofFn t))
    (h : HasPerpendicularCrossedMatching S N (t ∘ e ∘ Sum.inl) (t ∘ e ∘ Sum.inr))
    (certificate : IsMinor F (cappedCylinder (rails := 10) (junctions := 0)
      (List.ofFn (fun i => (e (Sum.inl i), e (Sum.inr i)))))) : IsMinor F G :=
  minor_of_clockwise_matching_cap (r := 5) rimArc_spec_ten separated_from_rim_edge_ten
    hSG hN t e Ω hcw (fun _ _ _ _ hc => by
      rcases hΩ with rfl | rfl
      · exact hc
      · exact crosses_reverse_iff.mp hc) h certificate

private theorem rimArc_spec_twelve : ∀ (a b : Fin 12) (rev : Bool),
    (rimArc a b rev).head? = some a ∧ (rimArc a b rev).getLast? = some b ∧
      (rimArc a b rev).IsChain (railCycle 12).Adj := by decide

private theorem separated_from_rim_edge_twelve : ∀ a b c d : Fin 12, (railCycle 12).Adj a b →
    c ≠ a → c ≠ b → d ≠ a → d ≠ b → RimSeparated a b c d := by decide

/-- The rooted matching lift on twelve rails. -/
theorem minor_of_clockwise_twelve_rail_matching_cap {U V : Type} {F : SimpleGraph U}
    {G : SimpleGraph V} {S : Society V (Sym2 V)} {N : Neighborhood V (Sym2 V)}
    (hSG : S.G ≤ Graph.ofSimpleGraph G) (hN : N.G ≤ S.G)
    (t : Fin 12 → V) (e : Fin 6 ⊕ Fin 6 ≃ Fin 12)
    (hcw : N.Ω.IsClockwiseSeq (List.ofFn t))
    (h : HasPerpendicularCrossedMatching S N (t ∘ e ∘ Sum.inl) (t ∘ e ∘ Sum.inr))
    (certificate : IsMinor F (cappedCylinder (rails := 12) (junctions := 0)
      (List.ofFn (fun i => (e (Sum.inl i), e (Sum.inr i)))))) : IsMinor F G :=
  minor_of_clockwise_matching_cap (r := 6) rimArc_spec_twelve separated_from_rim_edge_twelve
    hSG hN t e N.Ω hcw (fun _ _ _ _ hc => hc) h certificate

private theorem rimArc_spec_seven : ∀ (a b : Fin 7) (rev : Bool),
    (rimArc a b rev).head? = some a ∧ (rimArc a b rev).getLast? = some b ∧
    (rimArc a b rev).IsChain (railCycle 7).Adj := by decide

private theorem separated_from_rim_edge_seven : ∀ a b c d : Fin 7, (railCycle 7).Adj a b →
    c ≠ a → c ≠ b → d ≠ a → d ≠ b → RimSeparated a b c d := by decide

private theorem rimArc_spec_nine : ∀ (a b : Fin 9) (rev : Bool),
    (rimArc a b rev).head? = some a ∧ (rimArc a b rev).getLast? = some b ∧
    (rimArc a b rev).IsChain (railCycle 9).Adj := by decide

private theorem separated_from_rim_edge_nine : ∀ a b c d : Fin 9, (railCycle 9).Adj a b →
    c ≠ a → c ≠ b → d ≠ a → d ≠ b → RimSeparated a b c d := by decide

/-- Five rings disjoint from the cap and radial paths ordered at their outer
ends yield a three-ring cylinder rooted at the prescribed inner ends. -/
theorem rooted_ring_grid_of_clockwise_radials_avoiding_cap
    {V : Type} {G : SimpleGraph V} {N : Neighborhood V (Sym2 V)} (D : Presentation N)
    (hN : N.G ≤ Graph.ofSimpleGraph G) {r : ℕ} (hr : r = 7 ∨ r = 8 ∨ r = 9 ∨ r = 10)
    {C : Fin 5 → Graph V (Sym2 V)} {L : Fin r → Graph V (Sym2 V)} {t f : Fin r → V}
    {Ω : CyclicPerm V} (hΩ : Ω = N.Ω ∨ Ω = N.Ω.reverse)
    (hcw : Ω.IsClockwiseSeq (List.ofFn t))
    (hC : N.IsNest D C) (hCo : ∀ j, Disjoint V(C j) N.Ω.bar)
    (hCi : ∀ j, Disjoint V(C j) N.Ω₀.bar)
    (hL : ∀ i, IsFromToPathWithEnds N.G (L i) N.Ω.bar N.Ω₀.bar (t i) (f i))
    (hd : Pairwise fun i j => Disjoint V(L i) V(L j))
    (K : Set V) (hcK : ∀ j, Disjoint V(C j) K) (hlK : ∀ i, V(L i) ∩ K = {f i}) :
    ∃ R : MinorModel (ringGrid 3 r) G,
      (∀ i, f i ∈ R.bag (toLex (0, i))) ∧ K ∩ (⋃ k, R.bag k) = range f := by
  classical
  have hr' : 0 < r := by omega
  let _ : NeZero r := ⟨hr'.ne'⟩
  have arcs : ∀ (a b : Fin r) (rev : Bool),
      (rimArc a b rev).head? = some a ∧ (rimArc a b rev).getLast? = some b ∧
      (rimArc a b rev).IsChain (railCycle r).Adj := by
    rcases hr with rfl | rfl | rfl | rfl
    · exact rimArc_spec_seven
    · exact rimArc_spec_eight
    · exact rimArc_spec_nine
    · exact rimArc_spec_ten
  have separate : ∀ a b c d : Fin r, (railCycle r).Adj a b →
      c ≠ a → c ≠ b → d ≠ a → d ≠ b → RimSeparated a b c d := by
    rcases hr with rfl | rfl | rfl | rfl
    · exact separated_from_rim_edge_seven
    · exact separated_from_rim_edge
    · exact separated_from_rim_edge_nine
    · exact separated_from_rim_edge_ten
  have hto (i : Fin r) : t i ∈ N.Ω.bar :=
    ((hL i).2.1 ▸ mem_singleton (t i) : t i ∈ V(L i) ∩ N.Ω.bar).2
  have hfi (i : Fin r) : f i ∈ N.Ω₀.bar :=
    ((hL i).2.2 ▸ mem_singleton (f i) : f i ∈ V(L i) ∩ N.Ω₀.bar).2
  have hRural : N.IsRural := ⟨D.Γ, D.Δ, D.Δ₀, D.isClosedDisc_Δ, D.Δ₀_subset_Δ,
    D.U_subset, D.mem_bd_Δ_iff, D.mem_bd_Δ₀_iff, D.agrees_Δ, D.agrees_Δ₀⟩
  obtain ⟨N', D', C', L', u, v, hNG, hNC, _, _, _, hv, _, hΩ₀, hC'K, hL', hd', hMeet, _⟩ :=
    combing_avoiding_cap (p := 0) D hC hCo hCi hL hd K hcK hlK
  have hNG' : N'.G ≤ Graph.ofSimpleGraph G := hNG.trans hN
  have hshadow : N'.G ≤ Graph.ofSimpleGraph (fromEdgeSet E(N'.G)) := by
    refine ⟨subset_univ _, ?_⟩
    intro e x y he
    have hh := he.mono hNG'
    rw [Graph.ofSimpleGraph_isLink] at hh ⊢
    obtain ⟨rfl, hab⟩ := hh
    exact ⟨rfl, (fromEdgeSet_adj _).mpr ⟨he.edge_mem, (show G.Adj x y from hab).ne⟩⟩
  have hvi (i : Fin r) : v i ∈ N'.Ω₀.bar :=
    (((hL' i).1.2.2) ▸ mem_singleton (v i) : v i ∈ V(L' i) ∩ N'.Ω₀.bar).2
  obtain ⟨σ, R, hroot, hsub⟩ := rooted_ring_grid_of_combed_rails hshadow
    hr' (by decide : 0 < 3) (by decide : 2 ≤ 3) hNC hd' (fun i => (hL' i).1.1) hvi hMeet
  let foot := v ∘ σ
  have hfootRange : range foot = range f := by
    change range (v ∘ σ) = _
    rw [range_comp, σ.surjective.range_eq, image_univ]
    exact hv
  have hfootinj : Function.Injective foot := by
    intro i j he
    by_contra hij
    apply Set.disjoint_left.mp (R.disjoint (i := toLex (0, i)) (j := toLex (0, j))
      (fun h => hij (congrArg (fun k : CylinderCoordinate 3 r => (ofLex k).2) h)))
      (show foot i ∈ R.bag (toLex (0, i)) from hroot i)
    rw [he]
    exact hroot j
  have hp (i : Fin r) : foot i ∈ range f := hfootRange ▸ mem_range_self i
  choose p hpe using hp
  have hpi : Function.Injective p := fun i j he =>
    hfootinj ((hpe i).symm.trans ((congrArg f he).trans (hpe j)))
  let π : Equiv.Perm (Fin r) := Equiv.ofBijective p ⟨hpi, Finite.surjective_of_injective hpi⟩
  have hπ (i : Fin r) : f (π i) = foot i := hpe i
  have hπsymm (i : Fin r) : f i = foot (π.symm i) := by simpa using hπ (π.symm i)
  have hRural' : N'.IsRural := ⟨D'.Γ, D'.Δ, D'.Δ₀, D'.isClosedDisc_Δ, D'.Δ₀_subset_Δ,
    D'.U_subset, D'.mem_bd_Δ_iff, D'.mem_bd_Δ₀_iff, D'.agrees_Δ, D'.agrees_Δ₀⟩
  have hπadj (i j : Fin r) (hij : (railCycle r).Adj i j) :
      (railCycle r).Adj (π i) (π j) := by
    by_contra hn
    obtain ⟨c, d, hci, hcj, hdi, hdj, hcd, hcr⟩ :=
      nonadjacent_feet_cross hcw (π.injective.ne hij.ne) hn
    have hs := separate i j (π.symm c) (π.symm d) hij
      (fun e => hci (by simpa using congrArg π e))
      (fun e => hcj (by simpa using congrArg π e))
      (fun e => hdi (by simpa using congrArg π e))
      (fun e => hdj (by simpa using congrArg π e))
    apply not_crosses_of_rimSeparated hNG' hRural' arcs R hroot (fun i => hvi (σ i))
      (hfootinj.ne hij.ne) (hfootinj.ne (π.symm.injective.ne hcd)) hs
    have hcr' : N.Ω.Crosses (t (π i)) (t (π j)) (t c) (t d) := by
      rcases hΩ with rfl | rfl
      · exact hcr
      · exact crosses_reverse_iff.mp hcr
    have hi := crosses_outer_iff_crosses_inner_of_disjoint_paths hRural
      (hL (π i)).1 (hto _) (hfi _) (hL c).1 (hto _) (hfi _)
      (hL (π j)).1 (hto _) (hfi _) (hL d).1 (hto _) (hfi _)
      (hd hci.symm) (hd (π.injective.ne hij.ne)) (hd hdi.symm) (hd hcj) (hd hcd) (hd hdj.symm)
    have hc : N'.Ω₀.Crosses (f (π i)) (f (π j)) (f c) (f d) := by
      rw [hΩ₀, CyclicPerm.crosses_restrict_iff]
      simp only [mem_range_self, true_and]
      exact hi.mp hcr'
    rwa [hπ, hπ, hπsymm c, hπsymm d] at hc
  have hadj (i j : Fin r) (hij : (railCycle r).Adj i j) :
      (railCycle r).Adj (π.symm i) (π.symm j) :=
    reflects_adj_of_perm π hπadj _ _ (by simpa using hij)
  let T := reorderColumns (widenMinorModel (shadow_le_of_labelled_le hNG') R) π hadj
  have hTroot (i : Fin r) : f i ∈ T.bag (toLex (0, i)) := by
    change f i ∈ R.bag (toLex (0, π.symm i))
    rw [hπsymm]
    exact hroot (π.symm i)
  refine ⟨T, hTroot, subset_antisymm ?_ ?_⟩
  · rintro z ⟨hzK, hz⟩
    obtain ⟨k, hk⟩ := mem_iUnion.mp hz
    change z ∈ R.bag (orderedColumn π k) at hk
    rcases hsub _ hk with hi | hi
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      exact (Set.disjoint_left.mp (hC'K j) hj hzK).elim
    · obtain ⟨j, hj⟩ := mem_iUnion.mp hi
      exact hv ▸ ⟨j, (mem_singleton_iff.mp ((hL' j).2 ▸ ⟨hj, hzK⟩)).symm⟩
  · rintro _ ⟨i, rfl⟩
    exact ⟨((hlK i).symm ▸ mem_singleton (f i) : f i ∈ V(L i) ∩ K).2,
      mem_iUnion.mpr ⟨toLex (0, i), hTroot i⟩⟩

end Paper2.ExtLinkages
