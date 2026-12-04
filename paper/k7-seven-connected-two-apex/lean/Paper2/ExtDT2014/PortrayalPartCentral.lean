module

public import Paper2.ExtDT2014.CuffAdhesion
public import Paper2.ExtDT2014.PortrayalCells
import GraphMinor.GM17.Section4
import GraphMinor.GM17.CellPartitionFace
import GraphMinor.Surface.Cuffs

@[expose] public section

namespace Paper2.ExtDT2014

open Set GraphMinor GraphMinor.GM10 GraphMinor.Hypergraph GraphMinor.GM17 GraphMinor.Surface

variable {V E : Type} {G : Hypergraph V E}

private theorem small_bot {T : Set (Hypergraph V E × Hypergraph V E)} {θ : ℕ}
    (hT : IsTangle G θ T) : IsSmallWrt T (⊥ : Hypergraph V E) := by
  have hs : G.IsSeparation ⊥ G := by
    rw [isSeparation_iff_of_le bot_le le_rfl]
    simp
  have ho : separationOrder (⊥ : Hypergraph V E) G < θ := by
    simpa [separationOrder] using (lt_of_lt_of_le Nat.zero_lt_one hT.one_le)
  exact ⟨G, (hT.axiom1 hs ho).resolve_right fun h => hT.axiom3 h rfl⟩

private theorem equal_bot {H : Hypergraph V E} (hV : H.vertexSet = ∅) (hE : H.edgeSet = ∅) :
    H = ⊥ := by
  apply eq_of_le_of_vertexSet_eq_of_edgeSet_eq (G := H) le_rfl bot_le hV hE

private theorem cellUnion_mono (π : Portrayal G) {X Y : Set (Set π.S)} (h : X ⊆ Y) :
    π.cellsUnion X ≤ π.cellsUnion Y := by
  apply (le_iff_of_le (π.cellsUnion_le _) (π.cellsUnion_le _)).2
  refine ⟨?_, ?_⟩
  all_goals
    intro x hx
    obtain ⟨c, ⟨hc, hc'⟩, hx⟩ := mem_iUnion₂.mp hx
    exact mem_iUnion₂.mpr ⟨c, ⟨h hc, hc'⟩, hx⟩

private theorem att_inter_le {A B L R K : Hypergraph V E}
    (hAB : G.IsSeparation A B) (hBK : B ≤ K)
    (_hL : L ≤ G) (hR : R ≤ G) (hLR : L ∪ R = K) :
    (attachments G (L ∩ B)).ncard ≤
      ((L ∩ B).vertexSet ∩ A.vertexSet).ncard + (L ∩ R).vertexSet.ncard := by
  have hAtt : attachments G (L ∩ B) ⊆ ((L ∩ B).vertexSet ∩ A.vertexSet) ∪ (L ∩ R).vertexSet := by
    rintro x ⟨⟨hxL, hxB⟩, e, ⟨heG, hen⟩, hinc⟩
    by_cases heB : e ∈ B.edgeSet
    · have heR : e ∈ R.edgeSet := by
        have hu : e ∈ (L ∪ R).edgeSet := hLR.symm ▸ hBK.edgeSet_subset heB
        exact hu.resolve_left fun heL => hen ⟨heL, heB⟩
      exact Or.inr ⟨hxL, R.vertex_mem_of_inc ((inc_iff_of_le hR heR).mpr hinc)⟩
    · have heA := (hAB.edgeSet_union.symm ▸ heG : e ∈ A.edgeSet ∪ B.edgeSet).resolve_right heB
      exact Or.inl ⟨⟨hxL, hxB⟩, A.vertex_mem_of_inc ((inc_iff_of_le hAB.left_le heA).mpr hinc)⟩
  have hfin := ((L ∩ B).vertexSet_finite.inter_of_left A.vertexSet).union (L ∩ R).vertexSet_finite
  exact (ncard_le_ncard hAtt hfin).trans (ncard_union_le _ _)

private theorem borderCell_attachments_bound (π : Portrayal G) {p : ℕ} (hw : π.warp ≤ p)
    {c : Set π.S} (hc : c ∈ π.Γ.C) (hb : (c ∩ bd π.S).Nonempty) :
    (attachments G (π.cellGraph c)).ncard ≤ 2 * p + 2 := by
  let : T2Space π.S := π.isSurface.2.1
  obtain ⟨a, b, _, hpair, _, _, ha, hb'⟩ := π.Γ.border_cell_exists_ends hc hb
  have hAtt : attachments G (π.cellGraph c) ⊆ π.borderPlus a ∪ π.borderPlus b := by
    intro x hx
    obtain ⟨n, hn, hxP⟩ := π.p6_borderPlus hc hb hx.1
      (π.attachments_cellGraph_subset_otherVertices hc hx).2
    rcases (hpair ▸ hn : n ∈ ({a, b} : Set π.S)) with h | h
    · exact Or.inl (h ▸ hxP)
    · exact Or.inr (mem_singleton_iff.mp h ▸ hxP)
  have hc (x : π.S) (hx : x ∈ π.Γ.N ∩ bd π.S) :
      (π.borderPlus x).ncard ≤ p + 1 :=
    (π.ncard_borderPlus_le hx).trans (Nat.add_le_add_right
      ((π.ncard_borderSet_le_warp hx).trans hw) 1)
  exact (ncard_le_ncard hAtt ((π.borderPlus_finite ha).union (π.borderPlus_finite hb'))).trans
    ((ncard_union_le _ _).trans (by have ha' := hc a ha; have hb'' := hc b hb'; omega))

private theorem inter_split_le {A B C D : Hypergraph V E}
    (hA : A ≤ G) (hB : B ≤ G) (hC : C ≤ G) (hD : D ≤ G) (hEq : C = A ∪ B) :
    C ∩ D ≤ (A ∩ D) ∪ B := by
  subst C
  apply (le_iff_of_le (inter_le (union_le hA hB) hD) (union_le (inter_le hA hD) hB)).2
  exact ⟨fun _ ⟨h, hd⟩ => h.elim (fun ha => Or.inl ⟨ha, hd⟩) Or.inr,
    fun _ ⟨h, hd⟩ => h.elim (fun ha => Or.inl ⟨ha, hd⟩) Or.inr⟩

/-- No large side of the host tangle is contained in the part belonging
to a cuff. The proof splits the cuff where its share of the separator
first exceeds the budget, keeping the next whole cell on the prefix side. -/
theorem cuff_part_central (π : Portrayal G)
    {T : Set (Hypergraph V E × Hypergraph V E)} {θ p : ℕ}
    (hT : IsTangle G θ T) (hcentral : π.IsCentral T) (hw : π.warp ≤ p)
    (hθ : 4 * (2 * p + 2) ≤ θ) (Θ : cuffs π.S)
    {A B : Hypergraph V E} (hAB : (A, B) ∈ T) :
    ¬ B ≤ π.cellsUnion (portrayalPartCells π (.inr Θ)) := by
  classical
  let : T2Space π.S := π.isSurface.2.1
  let b := 2 * p + 2
  have hb : b = 2 * p + 2 := rfl
  let K := π.cellsUnion (portrayalPartCells π (.inr Θ))
  intro hBK
  have hs := hT.isSeparation hAB
  let k := (π.Γ.N ∩ Θ.val).ncard
  obtain ⟨C⟩ : Nonempty (π.Γ.CuffEnumeration Θ.val k) :=
    π.Γ.exists_cuffEnumeration Θ.2 ((cuff_statement π.S π.isSurface).2.2 Θ.val Θ.2)
  let I (j : ℕ) : Set (Set π.S) := {c | ∃ i : Fin k, i.val < j ∧ C.cell i = c}
  let J (j : ℕ) : Set (Set π.S) := {c | ∃ i : Fin k, j ≤ i.val ∧ C.cell i = c}
  let L (j) := π.cellsUnion (I j)
  let R (j) := π.cellsUnion (J j)
  let X (j) := L j ∩ B
  let Y (j) := R j ∩ B
  let s (H : Hypergraph V E) := H.vertexSet ∩ A.vertexSet
  have hKL (j) : L j ∪ R j = K := by
    rw [← π.cellsUnion_union]
    congr 1
    change I j ∪ J j = {c ∈ π.Γ.C | (c ∩ Θ.val).Nonempty}
    rw [← C.range_cell]
    ext c
    constructor
    · rintro (⟨i, _, rfl⟩ | ⟨i, _, rfl⟩) <;> exact mem_range_self _
    · rintro ⟨i, rfl⟩
      exact (lt_or_ge i.val j).imp (fun h => ⟨i, h, rfl⟩) (fun h => ⟨i, h, rfl⟩)
  have hCut (j) : ((L j) ∩ (R j)).vertexSet.ncard ≤ b :=
    (cuffInterval_adhesion (j := j) π C hw).2
  have hLs (j) : L j ≤ G := π.cellsUnion_le _
  have hRs (j) : R j ≤ G := π.cellsUnion_le _
  have hXs (j) : X j ≤ G := inter_le (hLs j) hs.right_le
  have hYs (j) : Y j ≤ G := inter_le (hRs j) hs.right_le
  have hAx (j) : (attachments G (X j)).ncard ≤ (s (X j)).ncard + b :=
    (att_inter_le hs hBK (hLs j) (hRs j) (hKL j)).trans (Nat.add_le_add_left (hCut j) _)
  have hAy (j) : (attachments G (Y j)).ncard ≤ (s (Y j)).ncard + b := by
    have hCut' : ((R j) ∩ (L j)).vertexSet.ncard ≤ b := by
      rw [GM10.inter_comm]
      exact hCut j
    exact (att_inter_le hs hBK (hRs j) (hLs j) ((GM10.union_comm _ _).trans (hKL j))).trans
      (Nat.add_le_add_left hCut' _)
  have hXzero : X 0 = ⊥ := by
    apply equal_bot <;> simp [X, L, I, Portrayal.cellsUnion, inter_vertexSet, inter_edgeSet]
  have hYlast : Y k = ⊥ := by
    have hJ : J k = ∅ := by
      ext c
      exact ⟨fun ⟨i, hi, _⟩ => (not_le_of_gt i.isLt hi).elim, False.elim⟩
    apply equal_bot <;> simp [Y, R, hJ, Portrayal.cellsUnion, inter_vertexSet, inter_edgeSet]
  have hCell (j : Fin k) : C.cell j ∈ π.Γ.C ∧ (C.cell j ∩ bd π.S).Nonempty := by
    have hj : C.cell j ∈ {c ∈ π.Γ.C | (c ∩ Θ.val).Nonempty} := C.range_cell ▸ mem_range_self j
    obtain ⟨x, hxC, hxΘ⟩ := hj.2
    exact ⟨hj.1, x, hxC, cuff_subset Θ.2 hxΘ⟩
  have hSingle (j : Fin k) : π.cellsUnion {C.cell j} = π.cellGraph (C.cell j) := by
    apply le_antisymm _ (π.cellGraph_le_cellsUnion (mem_singleton _) (hCell j).1)
    apply (le_iff_of_le (π.cellsUnion_le _) (π.cellGraph_le _ (hCell j).1)).2
    constructor <;> intro x hx <;> obtain ⟨c, ⟨hc, _⟩, hx⟩ := mem_iUnion₂.mp hx <;>
      obtain rfl : c = C.cell j := hc <;> exact hx
  have hAddL (j : Fin k) : L (j.val + 1) = L j ∪ π.cellGraph (C.cell j) := by
    change π.cellsUnion (I (j.val + 1)) = π.cellsUnion (I j) ∪ π.cellGraph (C.cell j)
    rw [← hSingle, ← π.cellsUnion_union]
    congr 1
    ext c
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h : i.val < j.val
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr (mem_singleton_iff.mpr (congrArg C.cell (Fin.ext (by omega))))
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨j, by omega, rfl⟩
  have hAddR (j : Fin k) : R j = R (j.val + 1) ∪ π.cellGraph (C.cell j) := by
    change π.cellsUnion (J j) = π.cellsUnion (J (j.val + 1)) ∪ π.cellGraph (C.cell j)
    rw [← hSingle, ← π.cellsUnion_union]
    congr 1
    ext c
    constructor
    · rintro ⟨i, hi, rfl⟩
      by_cases h : j.val + 1 ≤ i.val
      · exact Or.inl ⟨i, h, rfl⟩
      · exact Or.inr (mem_singleton_iff.mpr (congrArg C.cell (Fin.ext (by omega))))
    · rintro (⟨i, hi, rfl⟩ | rfl)
      · exact ⟨i, by omega, rfl⟩
      · exact ⟨j, le_rfl, rfl⟩
  have hsX (j : ℕ) (hj : j ≤ k) :
      (s (X j)).ncard + b < θ → IsSmallWrt T (X j) := by
    induction j with
    | zero => rw [hXzero]; exact fun _ => small_bot hT
    | succ j ih =>
      intro ho
      let i : Fin k := ⟨j, hj⟩
      have hsub : s (X j) ⊆ s (X (j + 1)) := fun _ hx => by
        refine ⟨⟨?_, hx.1.2⟩, hx.2⟩
        exact (hAddL i).symm ▸ (show _ ∈ (L j ∪ π.cellGraph (C.cell i)).vertexSet from Or.inl hx.1.1)
      have hfin := (X (j + 1)).vertexSet_finite.inter_of_left A.vertexSet
      have hPrev := ih (by omega) (lt_of_le_of_lt
        (Nat.add_le_add_right (ncard_le_ncard hsub hfin) b) ho)
      exact theorem_4_1_ii hT hPrev (hcentral _ (hCell i).1)
        (inter_split_le (hLs j) (π.cellGraph_le _ (hCell i).1) (hLs _) hs.right_le (hAddL i))
        ((hAx _).trans_lt ho)
  have hsY (j : ℕ) (hj : j ≤ k) :
      (s (Y j)).ncard + b < θ → IsSmallWrt T (Y j) := by
    induction hj using Nat.decreasingInduction with
    | self => rw [hYlast]; exact fun _ => small_bot hT
    | of_succ j hj ih =>
      intro ho
      let i : Fin k := ⟨j, hj⟩
      have hsub : s (Y (j + 1)) ⊆ s (Y j) := fun _ hx => by
        refine ⟨⟨?_, hx.1.2⟩, hx.2⟩
        exact (hAddR i).symm ▸ (show _ ∈ (R (j + 1) ∪ π.cellGraph (C.cell i)).vertexSet from Or.inl hx.1.1)
      have hfin := (Y j).vertexSet_finite.inter_of_left A.vertexSet
      have hPrev := ih (lt_of_le_of_lt (Nat.add_le_add_right (ncard_le_ncard hsub hfin) b) ho)
      exact theorem_4_1_ii hT hPrev (hcentral _ (hCell i).1)
        (inter_split_le (hRs (j + 1)) (π.cellGraph_le _ (hCell i).1) (hRs _) hs.right_le (hAddR i))
        ((hAy _).trans_lt ho)
  have hcover (j) : B ≤ X j ∪ Y j := by
    apply (le_iff_of_le hs.right_le (union_le (hXs j) (hYs j))).2
    refine ⟨?_, ?_⟩
    · intro x hx
      have hu : x ∈ (L j ∪ R j).vertexSet := (hKL j).symm ▸ hBK.vertexSet_subset hx
      exact hu.imp (fun h => ⟨h, hx⟩) (fun h => ⟨h, hx⟩)
    · intro e he
      have hu : e ∈ (L j ∪ R j).edgeSet := (hKL j).symm ▸ hBK.edgeSet_subset he
      exact hu.imp (fun h => ⟨h, he⟩) (fun h => ⟨h, he⟩)
  have hNoSmall : ¬ IsSmallWrt T B := by
    rintro ⟨B', hB'⟩
    exact hT.axiom2 hAB hB' hB' (by rw [GM10.union_assoc, GM10.union_self, hs.union_eq])
  have hLast : θ ≤ (s (X k)).ncard + 2 * b := by
    by_contra! h
    have hX := hsX k le_rfl (by omega)
    have hCov := hcover k
    rw [hYlast, show X k ∪ ⊥ = X k from le_antisymm (union_le le_rfl bot_le)
      (le_union_left le_rfl bot_le)] at hCov
    exact hNoSmall (hX.mono hT hCov ((ncard_attachments_le_separationOrder hs.symm).trans_lt
      (by rw [separationOrder_comm]; exact hT.order_lt hAB)))
  have hBad : ∃ j, θ ≤ (s (X j)).ncard + 2 * b := ⟨k, hLast⟩
  let j' := Nat.find hBad
  have hjk : j' ≤ k := Nat.find_min' hBad hLast
  have hj' : θ ≤ (s (X j')).ncard + 2 * b := Nat.find_spec hBad
  have hpos : 0 < j' := by
    by_contra! h
    have he : j' = 0 := by omega
    rw [he, hXzero] at hj'
    have hEmpty : (s (⊥ : Hypergraph V E)).ncard = 0 := by simp [s]
    rw [hEmpty] at hj'
    omega
  let j : Fin k := ⟨j' - 1, by omega⟩
  have hnext : j.val + 1 = j' := by dsimp [j]; omega
  have hPrev : (s (X j)).ncard + 2 * b < θ := Nat.lt_of_not_ge
    (Nat.find_min hBad (show j.val < j' by omega))
  have hYcut : (s (Y j')).ncard + b < θ := by
    have hU : s (X j') ∪ s (Y j') ⊆ (A ∩ B).vertexSet :=
      union_subset (fun _ h => ⟨h.2, h.1.2⟩) (fun _ h => ⟨h.2, h.1.2⟩)
    have hI : s (X j') ∩ s (Y j') ⊆ ((L j') ∩ (R j')).vertexSet :=
      fun _ h => ⟨h.1.1.1, h.2.1.1⟩
    have hFin (H : Hypergraph V E) : (s H).Finite := H.vertexSet_finite.inter_of_left _
    have hcard := ncard_union_add_ncard_inter (s (X j')) (s (Y j')) (hFin _) (hFin _)
    have hU' := ncard_le_ncard hU (A ∩ B).vertexSet_finite
    have hI' := (ncard_le_ncard hI (L j' ∩ R j').vertexSet_finite).trans (hCut _)
    have hOrd : (A ∩ B).vertexSet.ncard < θ := hT.order_lt hAB
    omega
  let W := X j ∪ π.cellGraph (C.cell j)
  have hW : IsSmallWrt T W := by
    have hsmall := hsX j (by omega) (by omega)
    have h1 := hAx j
    have h2 := borderCell_attachments_bound π hw (hCell j).1 (hCell j).2
    have h3' : (attachments G W).ncard ≤
        (attachments G (X j) ∪ attachments G (π.cellGraph (C.cell j))).ncard :=
      ncard_le_ncard attachments_union_subset (attachments_finite.union attachments_finite)
    have h3 := h3'.trans (ncard_union_le (attachments G (X j))
      (attachments G (π.cellGraph (C.cell j))))
    have hBound : (attachments G W).ncard < θ := by omega
    exact hsmall.union hT (hcentral _ (hCell j).1) hBound
  have hY := hsY j' hjk hYcut
  have hWX : X j' ≤ W := by
    rw [← hnext]
    exact inter_split_le (hLs _) (π.cellGraph_le _ (hCell j).1) (hLs _) hs.right_le (hAddL j)
  have hB' := (hcover j').trans (union_le
    (hWX.trans (le_union_left (hW.le_G hT) (hYs j'))) (le_union_right (hW.le_G hT) (hYs j')))
  have hAll : A ∪ W ∪ Y j' = G := by
    rw [GM10.union_assoc]
    have hWY := union_le (hW.le_G hT) (hYs j')
    have hle : A ∪ B ≤ A ∪ (W ∪ Y j') := union_le
      (le_union_left hs.left_le hWY) (hB'.trans (le_union_right hs.left_le hWY))
    exact le_antisymm (union_le hs.left_le hWY) (hs.union_eq ▸ hle)
  obtain ⟨_, hW'⟩ := hW
  obtain ⟨_, hY'⟩ := hY
  exact hT.axiom2 hAB hW' hY' hAll

end Paper2.ExtDT2014
