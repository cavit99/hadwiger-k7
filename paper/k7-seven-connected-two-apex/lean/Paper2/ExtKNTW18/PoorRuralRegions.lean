module

public import Paper2.ExtKNTW18.OrderedRegionClassification
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section2d
import Mathlib.Combinatorics.Pigeonhole

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S T : Society V E}

private theorem OrderedMinimumBumpRegions.roots_nonempty {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) : (R.roots i).Nonempty := by
  obtain ⟨P, a, _, hP, _, hd⟩ := R.interior_bump i
  exact ⟨a, by
    by_contra ha
    exact Set.disjoint_left.mp hd hP.1.1.left_mem (R.complement_right i ⟨hP.1.2.2.1, ha⟩)⟩

theorem OrderedMinimumBumpRegions.disjoint_roots {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) :
    Pairwise fun i j => Disjoint (R.roots i) (R.roots j) := by
  classical
  choose a ha using R.roots_nonempty
  intro i j hij
  refine Set.disjoint_left.mpr fun v hi hj => ?_
  let f := Function.update (Function.update a i v) j v
  have hf (l : Fin r) : f l ∈ R.roots l := by
    by_cases hlj : l = j
    · subst l
      simpa [f] using hj
    by_cases hli : l = i
    · subst l
      simpa [f, Function.update_of_ne hlj] using hi
    · simpa [f, Function.update_of_ne hlj, Function.update_of_ne hli] using ha l
  have he : f i = f j := by simp [f, Function.update_of_ne hij]
  exact hij (List.nodup_ofFn.mp (R.clockwise f hf).1 he)

/-- A minimum left side meets another left side only in their interfaces. -/
theorem OrderedMinimumBumpRegions.left_vertices_in_other_right {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {i j : Fin r} (hij : i ≠ j) :
    V(R.left i) ⊆ V(R.right j) := by
  let A := R.left i
  let B := R.right i
  let C := R.left j
  let D := R.right j
  let L := subgraphInter T.G A D
  let H := subgraphUnion T.G B C
  let L' := subgraphInter T.G B C
  let H' := subgraphUnion T.G A D
  have h₁ : IsGraphSeparation T.G L H :=
    Society.isGraphSeparation_inter_union (R.separation i) (IsGraphSeparation.symm (R.separation j))
  have h₂ : IsGraphSeparation T.G L' H' :=
    IsGraphSeparation.symm
      (Society.isGraphSeparation_union_inter (R.separation i) (IsGraphSeparation.symm (R.separation j)))
  have hroots {a b : Fin r} (hab : a ≠ b) : R.roots a ⊆ T.Ω.bar \ R.roots b :=
    fun v hv => ⟨R.roots_boundary a hv, fun h => Set.disjoint_left.mp (R.disjoint_roots hab) hv h⟩
  have hL : R.roots i ⊆ V(L) :=
    subset_inter (R.roots_left i) ((hroots hij).trans (R.complement_right j))
  have hH : T.Ω.bar \ R.roots i ⊆ V(H) := (R.complement_right i).trans subset_union_left
  have hL' : R.roots j ⊆ V(L') :=
    subset_inter ((hroots hij.symm).trans (R.complement_right i)) (R.roots_left j)
  have hH' : T.Ω.bar \ R.roots j ⊆ V(H') := (R.complement_right j).trans subset_union_right
  have hle := R.minimum i L H h₁ hL hH
  have hle' := R.minimum j L' H' h₂ hL' hH'
  have hsum := Society.ncard_separator_inter_union_add_le T.finite_V
    (R.separation i) (IsGraphSeparation.symm (R.separation j))
  change (V(L) ∩ V(H)).ncard + (V(H') ∩ V(L')).ncard ≤ (V(A) ∩ V(B)).ncard +
    (V(D) ∩ V(C)).ncard at hsum
  rw [inter_comm V(H'), inter_comm V(D)] at hsum
  change (V(A) ∩ V(B)).ncard ≤ (V(L) ∩ V(H)).ncard at hle
  change (V(C) ∩ V(D)).ncard ≤ (V(L') ∩ V(H')).ncard at hle'
  have hcard : (V(L) ∩ V(H)).ncard = (V(A) ∩ V(B)).ncard := by omega
  have he := R.minimal_left i L H h₁ hL hH hcard
    (subgraphInter_le_left (R.separation i).1 (R.separation j).2.1)
  intro v hv
  have hvL : v ∈ V(L) := he.symm ▸ hv
  exact hvL.2

private theorem path_to_region_interface {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (i : Fin r) {w a : V} {P : Graph V E}
    (hP : IsFromToPathWithEnds (R.left i) P (R.roots i)
      (V(R.left i) ∩ V(R.right i)) a w) :
    IsGraphPathWithEnds T.G P a w ∧ a ∈ R.roots i ∧
      V(P) \ {w} ⊆ V(R.left i) \ V(R.right i) ∧ V(P) ∩ T.Ω.bar ⊆ {a, w} := by
  refine ⟨hP.1.mono (R.separation i).1, hP.left_mem_X, ?_, ?_⟩
  · rintro v ⟨hv, hne⟩
    refine ⟨hP.1.le.vertexSet_mono hv, fun hvR => hne ?_⟩
    exact hP.eq_right_of_mem_Y hv ⟨hP.1.le.vertexSet_mono hv, hvR⟩
  · rintro v ⟨hv, hvbar⟩
    by_cases hvr : v ∈ R.roots i
    · exact Or.inl (hP.eq_left_of_mem_X hv hvr)
    · exact Or.inr (hP.eq_right_of_mem_Y hv
        ⟨hP.1.le.vertexSet_mono hv, R.complement_right i ⟨hvbar, hvr⟩⟩)

private theorem bump_in_original_society {Z : Set V} (hTG : T.G = deleteVertices S.G Z)
    (hΩ : S.Ω.IsRestriction Zᶜ T.Ω) {P : Graph V E} {a b : V} (hP : IsBump T P a b) :
    IsBump S P a b := by
  refine ⟨⟨hP.1.1.mono (hTG ▸ deleteVertices_le _ _), hP.1.2.1,
    hΩ.bar_subset hP.1.2.2.1, hΩ.bar_subset hP.1.2.2.2⟩, ?_⟩
  rintro v ⟨hv, hvbar⟩
  exact hP.2 ⟨hv, hΩ.1.symm ▸ ⟨hvbar,
    (show v ∈ V(deleteVertices S.G Z) from hTG ▸ hP.1.1.le.vertexSet_mono hv).2⟩⟩

/-- An interface vertex gives an exiting bump disjoint from all
the spokes. At the first other region it reaches, the bump can finish
along that region's interior linkage. -/
theorem OrderedMinimumBumpRegions.exiting_bump_avoiding_spokes {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z : V} (hz : z ∈ Z) (J : Set (Fin r)) (Q : Fin r → Graph V E)
    (hQ : ∀ j ∈ J, V(Q j) \ {z} ⊆ V(R.left j) \ V(R.right j))
    (hlink : ∀ j ∈ J, ∀ w ∈ V(R.left j) ∩ V(R.right j),
      ∃ (a : V) (P : Graph V E), IsFromToPathWithEnds (R.left j) P (R.roots j)
          (V(R.left j) ∩ V(R.right j)) a w ∧ Disjoint V(P) V(Q j))
    {i : Fin r} (hi : i ∈ J) {w : V} (hw : w ∈ V(R.left i) ∩ V(R.right i)) :
    ∃ a ∈ R.roots i, ∃ b ∉ R.roots i, ∃ P, IsBump S P a b ∧ P ≤ T.G ∧
      ∀ j ∈ J, Disjoint V(P) V(Q j) := by
  classical
  have hzT : z ∉ V(T.G) := hTG ▸ fun h => h.2 hz
  have disjointOther {l j : Fin r} (hlj : l ≠ j) (hj : j ∈ J)
      {P : Graph V E} (hPT : P ≤ T.G) (hPl : V(P) ⊆ V(R.left l)) :
      Disjoint V(P) V(Q j) := by
    refine Set.disjoint_left.mpr fun v hv hq => ?_
    have hvz : v ≠ z := fun he => hzT (he ▸ hPT.vertexSet_mono hv)
    exact (hQ j hj ⟨hq, hvz⟩).2 (R.left_vertices_in_other_right hlj (hPl hv))
  let Y := T.Ω.bar \ R.roots i
  let U : Society V E := ⟨T.G, T.Ω.restrict Y sdiff_subset, T.finite_V, T.finite_E,
    (T.Ω.restrict_bar sdiff_subset).symm ▸ sdiff_subset.trans T.bar_subset⟩
  have hU : U.Ω.bar = Y := T.Ω.restrict_bar sdiff_subset
  let D := Y ∪ ⋃ j : {j // j ∈ J ∧ j ≠ i}, V(R.left j.val)
  obtain ⟨f, L, hL, _⟩ := exterior_linkage_of_minimum_separation
    (U := U) (R.separation i) (R.roots_left i) (R.complement_right i) hU.symm.subset (R.minimum i)
  have hwD : w ∈ V(R.left i) ∩ (V(R.right i) ∪ U.Ω.bar) := ⟨hw.1, Or.inl hw.2⟩
  let N := L w
  have hN := (hL w hwD).2.1
  have hNA := (hL w hwD).2.2
  obtain ⟨b, ⟨_, hbD⟩, M, hMN, hm, hMD, _⟩ :=
    hN.exists_first_hit (show (V(N) ∩ D).Nonempty from
      ⟨f w, hN.right_mem, Or.inl (hU ▸ (hL w hwD).1)⟩)
  have hM := hm.mono hN.le
  have hfirst {v : V} (hv : v ∈ V(M)) (hvD : v ∈ D) : v = b :=
    mem_singleton_iff.mp (hMD ▸ ⟨hv, hvD⟩)
  have hMleft {v : V} (hv : v ∈ V(M)) (hvA : v ∈ V(R.left i)) : v = w :=
    mem_singleton_iff.mp (hNA ▸ ⟨hMN.vertexSet_mono hv, hvA⟩)
  have start : ∃ a ∈ R.roots i, ∃ P, IsGraphPathWithEnds T.G P a w ∧
      V(P) ⊆ V(R.left i) ∧ V(P) ∩ T.Ω.bar ⊆ {a, w} ∧ Disjoint V(P) V(Q i) ∧
      (w ∈ R.roots i → w = a) := by
    by_cases hwi : w ∈ R.roots i
    · let P := walkSubgraph (GraphWalk.nil (T.bar_subset (R.roots_boundary i hwi)))
      have hPv : V(P) = {w} := by simp [P, vertexSet_walkSubgraph, GraphWalk.support]
      refine ⟨w, hwi, P, isGraphPathWithEnds_walkSubgraph (List.nodup_singleton w), ?_, ?_, ?_,
        fun _ => rfl⟩
      · rw [hPv]
        exact singleton_subset_iff.mpr hw.1
      · rw [hPv]
        exact inter_subset_left.trans (by simp)
      · rw [hPv, disjoint_singleton_left]
        intro h
        have hwz : w ≠ z := fun he => hzT (he ▸ (R.separation i).1.vertexSet_mono hw.1)
        exact (hQ i hi ⟨h, hwz⟩).2 hw.2
    · obtain ⟨a, P, hp, hPQ⟩ := hlink i hi w hw
      obtain ⟨hP, ha, _, hPbar⟩ := path_to_region_interface R i hp
      exact ⟨a, ha, P, hP, hp.1.le.vertexSet_mono, hPbar, hPQ, fun h => (hwi h).elim⟩
  obtain ⟨a, ha, P, hP, hPl, hPbar, hPQ, hwa⟩ := start
  have hPM : V(P) ∩ V(M) = {w} :=
    subset_antisymm (fun v hv => hMleft hv.2 (hPl hv.1))
      (singleton_subset_iff.mpr ⟨hP.right_mem, hM.left_mem⟩)
  let C := subgraphUnion T.G P M
  have hC := hP.subgraphUnion hM hPM
  have hCv : V(C) = V(P) ∪ V(M) := vertexSet_subgraphUnion _ _ _
  have hMb {v : V} (hv : v ∈ V(M)) (hvbar : v ∈ T.Ω.bar) :
      v ∈ ({a, b} : Set V) := by
    by_cases hvi : v ∈ R.roots i
    · have he := hMleft hv (R.roots_left i hvi)
      exact Or.inl (he.trans (hwa (he ▸ hvi)))
    · exact Or.inr (hfirst hv (Or.inl ⟨hvbar, hvi⟩))
  have hCbar : V(C) ∩ T.Ω.bar ⊆ {a, b} := by
    rw [hCv]
    rintro v ⟨hv | hv, hvbar⟩
    · rcases hPbar ⟨hv, hvbar⟩ with he | he
      · exact Or.inl he
      · exact he.symm ▸ hMb hM.left_mem (he ▸ hvbar)
    · exact hMb hv hvbar
  have hCQ (j : Fin r) (hj : j ∈ J) : Disjoint V(C) V(Q j) := by
    rw [hCv, disjoint_union_left]
    refine ⟨?_, ?_⟩
    · by_cases he : i = j
      · exact he ▸ hPQ
      · exact disjointOther he hj hP.le hPl
    · apply Set.disjoint_left.mpr
      intro v hv hq
      have hvz : v ≠ z := fun he => hzT (he ▸ hM.le.vertexSet_mono hv)
      have hstrict := hQ j hj ⟨hq, hvz⟩
      by_cases he : j = i
      · subst j
        exact hstrict.2 ((hMleft hv hstrict.1).symm ▸ hw.2)
      · let j' : {j // j ∈ J ∧ j ≠ i} := ⟨j, hj, he⟩
        have hvb := hfirst hv (Or.inr (mem_iUnion.mpr ⟨j', hstrict.1⟩))
        have hsep : ∃ x, x ∈ V(M) ∧ x ∈ V(R.left j) ∩ V(R.right j) :=
          exists_mem_inter_of_isGraphPathWithEnds (R.separation j) hM.symm
            (hvb ▸ hstrict.1) (R.left_vertices_in_other_right (Ne.symm he) hw.1)
        obtain ⟨x, hx, hxj⟩ := hsep
        have hxb := hfirst hx (Or.inr (mem_iUnion.mpr ⟨j', hxj.1⟩))
        exact hstrict.2 (hvb.symm ▸ hxb ▸ hxj.2)
  by_cases hbY : b ∈ Y
  · exact ⟨a, ha, b, hbY.2, C, bump_in_original_society hTG hΩ
      ⟨⟨hC, fun he => hbY.2 (he ▸ ha), R.roots_boundary i ha, hbY.1⟩, hCbar⟩, hC.le, hCQ⟩
  obtain ⟨j, hbj⟩ := mem_iUnion.mp (hbD.resolve_left hbY)
  have hjb {v : V} (hv : v ∈ V(M)) (hvj : v ∈ V(R.left j.val)) : v = b :=
    hfirst hv (Or.inr (mem_iUnion.mpr ⟨j, hvj⟩))
  obtain ⟨v, hvM, hvj⟩ := exists_mem_inter_of_isGraphPathWithEnds (R.separation j.val) hM.symm hbj
    (R.left_vertices_in_other_right (Ne.symm j.property.2) hw.1)
  have hbK : b ∈ V(R.left j.val) ∩ V(R.right j.val) := hjb hvM hvj.1 ▸ hvj
  obtain ⟨c, F, hf, hFQ⟩ := hlink j.val j.property.1 b hbK
  obtain ⟨hF, hc, hFstrict, hFbar⟩ := path_to_region_interface R j.val hf
  have hCF : V(C) ∩ V(F) = {b} := by
    refine subset_antisymm ?_ (singleton_subset_iff.mpr ⟨hC.right_mem, hF.right_mem⟩)
    rw [hCv]
    rintro v ⟨hv | hv, hvF⟩
    · by_contra hne
      exact (hFstrict ⟨hvF, hne⟩).2
        (R.left_vertices_in_other_right (Ne.symm j.property.2) (hPl hv))
    · exact hjb hv (hf.1.le.vertexSet_mono hvF)
  let B := subgraphUnion T.G C F
  have hB := hC.subgraphUnion hF.symm hCF
  have hBc : c ∉ R.roots i :=
    fun hi' => Set.disjoint_left.mp (R.disjoint_roots j.property.2) hc hi'
  have hba (hbbar : b ∈ T.Ω.bar) : b = a := by
    have hbi : b ∈ R.roots i := by_contra fun hn => hbY ⟨hbbar, hn⟩
    have he := hMleft hM.right_mem (R.roots_left i hbi)
    exact he.trans (hwa (he ▸ hbi))
  refine ⟨a, ha, c, hBc, B, bump_in_original_society hTG hΩ
    ⟨⟨hB, fun he => hBc (he ▸ ha), R.roots_boundary i ha, R.roots_boundary j.val hc⟩, ?_⟩, hB.le, ?_⟩
  · rw [vertexSet_subgraphUnion]
    rintro v ⟨hv | hv, hvbar⟩
    · rcases hCbar ⟨hv, hvbar⟩ with he | he
      · exact Or.inl he
      · exact Or.inl (he.trans (hba (he ▸ hvbar)))
    · rcases hFbar ⟨hv, hvbar⟩ with he | he
      · exact Or.inr he
      · exact Or.inl (he.trans (hba (he ▸ hvbar)))
  · intro l hl
    rw [vertexSet_subgraphUnion, disjoint_union_left]
    refine ⟨hCQ l hl, ?_⟩
    by_cases he : j.val = l
    · exact he ▸ hFQ
    · exact disjointOther he hl hF.le hf.1.le.vertexSet_mono

/-- Regions sharing an attachment and having nonempty interfaces give
simultaneous spokes and exiting bumps. Every bump avoids every spoke.
Each spoke, away from its hub, stays in the strict interior of its region. -/
theorem OrderedMinimumBumpRegions.exiting_bumps_and_spokes {k r : ℕ}
    (R : OrderedMinimumBumpRegions T k r) {Z : Set V}
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    {z : V} (hz : z ∈ Z) (J : Set (Fin r))
    (hattach : ∀ i ∈ J, z ∈ regionInteriorAttachments S (R.left i) (R.right i) Z)
    (hinterface : ∀ i ∈ J, (V(R.left i) ∩ V(R.right i)).Nonempty) :
    ∃ (a b c : Fin r → V) (P Q : Fin r → Graph V E),
      (∀ i ∈ J, a i ∈ R.roots i ∧ b i ∉ R.roots i ∧ c i ∈ R.roots i ∧
        IsBump S (P i) (a i) (b i) ∧ P i ≤ T.G ∧ IsGraphPathWithEnds S.G (Q i) z (c i) ∧
        V(Q i) ∩ S.Ω.bar ⊆ {z, c i} ∧ V(Q i) \ {z} ⊆ V(R.left i) \ V(R.right i)) ∧
      (∀ i ∈ J, ∀ j ∈ J, Disjoint V(P i) V(Q j)) ∧
      J.Pairwise (fun i j => Disjoint (V(Q i) \ {z}) (V(Q j) \ {z})) := by
  classical
  have spokes (i : J) := R.spoke_and_interface_linkage i.val hTG hΩ (hattach i.val i.property)
  choose c Q L hc hQ hQbar hQloc hlink _ using spokes
  let Q' (i : Fin r) := if hi : i ∈ J then Q ⟨i, hi⟩ else T.G
  have hQ' (i : J) : Q' i.val = Q i := dite_eq_left i.property
  have hloc (i : Fin r) (hi : i ∈ J) : V(Q' i) \ {z} ⊆ V(R.left i) \ V(R.right i) :=
    hQ' ⟨i, hi⟩ ▸ hQloc ⟨i, hi⟩
  have hex (i : J) : ∃ a ∈ R.roots i.val, ∃ b ∉ R.roots i.val, ∃ P,
      IsBump S P a b ∧ P ≤ T.G ∧ ∀ j ∈ J, Disjoint V(P) V(Q' j) := by
    obtain ⟨w, hw⟩ := hinterface i.val i.property
    refine R.exiting_bump_avoiding_spokes hTG hΩ hz J Q' hloc ?_ i.property hw
    intro j hj v hv
    obtain ⟨⟨a, hL⟩, hd⟩ := hlink ⟨j, hj⟩ v hv
    exact ⟨a, L ⟨j, hj⟩ v, hL.2, hQ' ⟨j, hj⟩ ▸ hd.symm⟩
  choose a ha b hb P hP hPT hd using hex
  let extend {α : Type} (f : J → α) (x : α) (i : Fin r) :=
    if hi : i ∈ J then f ⟨i, hi⟩ else x
  have ext_apply {α : Type} (f : J → α) (x : α) (i : J) : extend f x i.val = f i :=
    dite_eq_left i.property
  refine ⟨extend a z, extend b z, extend c z, extend P T.G, Q', ?_, ?_, ?_⟩
  · intro i hi
    let j : J := ⟨i, hi⟩
    change _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ V(Q' j.val) \ {z} ⊆ _
    rw [ext_apply a z j, ext_apply b z j, ext_apply c z j, ext_apply P T.G j, hQ' j]
    exact ⟨ha j, hb j, hc j, hP j, hPT j, hQ j, hQbar j, hQloc j⟩
  · intro i hi j hj
    exact ext_apply P T.G ⟨i, hi⟩ ▸ hd ⟨i, hi⟩ j hj
  · intro i hi j hj hne
    exact (R.disjoint_interiors hne).mono (hloc i hi) (hloc j hj)

private theorem OrderedMinimumBumpRegions.clockwise_selected_roots {k r m : ℕ}
    (R : OrderedMinimumBumpRegions T k r) (e : Fin m ↪o Fin r)
    (f : Fin m → V) (hf : ∀ i, f i ∈ R.roots (e i)) :
    T.Ω.IsClockwiseSeq (List.ofFn f) := by
  classical
  choose g hg using R.roots_nonempty
  let a := Function.extend e f g
  have ha (i : Fin m) : a (e i) = f i := e.injective.extend_apply f g i
  have hab (j : Fin r) : a j ∈ R.roots j := by
    by_cases hj : ∃ i, e i = j
    · obtain ⟨i, rfl⟩ := hj
      rw [ha]
      exact hf i
    · rw [show a j = g j from Function.extend_apply' f g j hj]
      exact hg j
  have hcw := clockwise_sublist_of_strictMono (R.clockwise a hab) e.strictMono
  rwa [show a ∘ e = f from funext ha] at hcw

/-- A large ordered family of the poor rural regions either contains many
regions without an attachment or without an interface, or gives a common
hub with simultaneous spokes and exiting bumps. The two feet chosen in
each source region retain the order of the original boundary blocks. -/
theorem OrderedMinimumBumpRegions.poor_regions_or_exiting_bumps_and_spokes {d r n m : ℕ}
    (R : OrderedMinimumBumpRegions T (4 * d) r) {Z : Set V}
    (hZ : Z ⊆ V(S.G)) (hZcard : Z.ncard ≤ 8 * d)
    (hTG : T.G = deleteVertices S.G Z) (hΩ : S.Ω.IsRestriction Zᶜ T.Ω)
    (hm : (m - 1) * (8 * d + 1) < n)
    (hpoor : ∃ e : Fin n ↪o Fin r, ∀ i,
      (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z).ncard ≤ 1 ∧
      ∃ A : Society V E, A.G = R.left (e i) ∧
        A.Ω.bar = V(R.left (e i)) ∩ (V(R.right (e i)) ∪ T.Ω.bar) ∧ A.IsRuralSociety) :
    ∃ e : Fin m ↪o Fin r,
      (∀ i, (regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z = ∅ ∨
          V(R.left (e i)) ∩ V(R.right (e i)) = ∅) ∧
        ∃ A : Society V E, A.G = R.left (e i) ∧
          A.Ω.bar = V(R.left (e i)) ∩ (V(R.right (e i)) ∪ T.Ω.bar) ∧ A.IsRuralSociety) ∨
      ∃ z ∈ Z, ∃ (a b c : Fin m → V) (P Q : Fin m → Graph V E),
        (∀ i, a i ∈ R.roots (e i) ∧ b i ∉ R.roots (e i) ∧ c i ∈ R.roots (e i) ∧
          IsBump S (P i) (a i) (b i) ∧ P i ≤ T.G ∧ IsGraphPathWithEnds S.G (Q i) z (c i) ∧
          V(Q i) ∩ S.Ω.bar ⊆ {z, c i} ∧
          V(Q i) \ {z} ⊆ V(R.left (e i)) \ V(R.right (e i))) ∧
        (∀ f : Fin m → V, (∀ i, f i = a i ∨ f i = c i) → S.Ω.IsClockwiseSeq (List.ofFn f)) ∧
        (∀ i j, Disjoint V(P i) V(Q j)) ∧
        (Pairwise fun i j => Disjoint (V(Q i) \ {z}) (V(Q j) \ {z})) := by
  classical
  obtain ⟨e, he⟩ := hpoor
  let A (i : Fin n) := regionInteriorAttachments S (R.left (e i)) (R.right (e i)) Z
  let K (i : Fin n) := V(R.left (e i)) ∩ V(R.right (e i))
  let key (i : Fin n) : Option V :=
    if h : (A i).Nonempty ∧ (K i).Nonempty then some h.1.choose else none
  let hfin := S.finite_V.subset hZ
  let keys := insert none (hfin.toFinset.image some)
  have hkeys (i : Fin n) (_ : i ∈ (Finset.univ : Finset (Fin n))) : key i ∈ keys := by
    unfold key
    split
    · rename_i h
      exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
        ⟨_, hfin.mem_toFinset.mpr h.1.choose_spec.1, rfl⟩)
    · exact Finset.mem_insert_self _ _
  have hc : keys.card ≤ 8 * d + 1 := by
    refine (Finset.card_insert_le _ _).trans ?_
    rw [Finset.card_image_of_injective _ (Option.some_injective V), ← ncard_coe_finset, Finite.coe_toFinset]
    exact Nat.add_le_add_right hZcard 1
  have hcount : keys.card * (m - 1) < (Finset.univ : Finset (Fin n)).card := by
    rw [Finset.card_univ, Fintype.card_fin]
    exact (Nat.mul_le_mul_right _ hc).trans_lt (by simpa only [mul_comm] using hm)
  obtain ⟨p, hp, hpcard⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to hkeys hcount
  let I := (Finset.univ : Finset (Fin n)).filter fun i => key i = p
  have hmI : m ≤ I.card := by change m - 1 < I.card at hpcard; omega
  let f := I.orderEmbOfCardLe hmI
  have hf (i : Fin m) : key (f i) = p :=
    (Finset.mem_filter.mp (I.orderEmbOfCardLe_mem hmI i)).2
  refine ⟨f.trans e, ?_⟩
  cases p with
  | none =>
    left
    intro i
    have hnone : ¬ ((A (f i)).Nonempty ∧ (K (f i)).Nonempty) := by
      intro h
      have hh := hf i
      rw [show key (f i) = some h.1.choose from dite_eq_left h] at hh
      cases hh
    refine ⟨?_, (he (f i)).2⟩
    exact (eq_empty_or_nonempty (A (f i))).elim Or.inl (fun ha =>
      Or.inr ((eq_empty_or_nonempty (K (f i))).resolve_right fun hk => hnone ⟨ha, hk⟩))
  | some z =>
    right
    have hz : z ∈ Z := by
      rcases Finset.mem_insert.mp hp with h | h
      · cases h
      · obtain ⟨w, hw, h⟩ := Finset.mem_image.mp h
        exact Option.some.inj h ▸ hfin.mem_toFinset.mp hw
    have hdata (i : Fin m) : z ∈ A (f i) ∧ (K (f i)).Nonempty := by
      have h : (A (f i)).Nonempty ∧ (K (f i)).Nonempty := by
        by_contra hn
        have hh := hf i
        rw [show key (f i) = none from dite_eq_right hn] at hh
        cases hh
      have hh := hf i
      rw [show key (f i) = some h.1.choose from dite_eq_left h] at hh
      exact ⟨Option.some.inj hh ▸ h.1.choose_spec, h.2⟩
    let J := range (e ∘ f)
    have hmem (i : Fin m) : e (f i) ∈ J := mem_range_self i
    obtain ⟨a, b, c, P, Q, hloc, hdis, hd⟩ := R.exiting_bumps_and_spokes hTG hΩ hz J
      (by rintro _ ⟨i, rfl⟩; exact (hdata i).1)
      (by rintro _ ⟨i, rfl⟩; exact (hdata i).2)
    refine ⟨z, hz, a ∘ e ∘ f, b ∘ e ∘ f, c ∘ e ∘ f, P ∘ e ∘ f, Q ∘ e ∘ f,
      fun i => hloc _ (hmem i), ?_, fun i j => hdis _ (hmem i) _ (hmem j), ?_⟩
    · intro g hg
      apply (hΩ.isClockwiseSeq_iff.mp (R.clockwise_selected_roots (f.trans e) g ?_)).2
      intro i
      rcases hg i with hi | hi
      · exact hi.symm ▸ (hloc _ (hmem i)).1
      · exact hi.symm ▸ (hloc _ (hmem i)).2.2.1
    · intro i j hij
      exact hd (hmem i) (hmem j) ((e.injective.comp f.injective).ne hij)

end Paper2.ExtKNTW18
