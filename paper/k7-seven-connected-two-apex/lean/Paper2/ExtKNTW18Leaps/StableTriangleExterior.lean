module

public import Paper2.ExtKNTW18Leaps.TriangleCrossElimination
public import Paper2.ExtKNTW18Leaps.TunnelSections

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

/-- Exact adjacent-strip contacts exclude a tunnel after deletion of
the exposure triangle, for every ordinary bump of a length-four leap. -/
theorem Leap.CircuitFrame.Arcs.no_rail_tunnel_after_triangle_deletion
    {L : Leap S 4} {F : L.CircuitFrame} (A : F.Arcs)
    (hs : S.G.Simple) (hC : IsTriangle S.G F.cycle) (hL : L.path 0 = A.crossingBump)
    (hno : ¬ HasSocietyObstruction S) (hnd : ∀ M : Leap S 4, ¬ M.IsDiverse)
    {U : Society V E} (hG : U.G = S.G.deleteEdges E(F.cycle)) (hΩ : U.Ω = S.Ω)
    (hp : ∀ i : Fin 4, IsBump U (L.path i.succ) (L.left i.succ) (L.right i.succ))
    (ho : ∀ i j : Fin 4, i < j → U.Ω.IsClockwiseSeq
      [L.left i.succ,L.left j.succ,L.right j.succ,L.right i.succ])
    {j : Fin 4} {a b : V}
    (T : RailTunnel U.G (L.path j.succ) L.ordinaryFrame (L.left j.succ) (L.right j.succ) a b)
    (haOff : a ∉ V(L.path j.succ)) (hbOff : b ∉ V(L.path j.succ))
    (ha : a ∈ stripOrbit hp j.castSucc) (hb : b ∈ stripOrbit hp j.succ) :
    False := by
  have hFrame {i : Fin 5} (hi : i ≠ 0) : V(L.path i) ⊆ L.ordinaryFrame :=
    fun _ h => Or.inr (mem_iUnion.mpr ⟨⟨i,hi⟩,h⟩)
  have hd : Pairwise fun i j : Fin 4 => Disjoint V(L.path i.succ) V(L.path j.succ) :=
    fun _ _ h => L.disjoint ((Fin.succ_injective _).ne h)
  have hStubFrame : U.Ω.bar ∪ ⋃ l : Fin 4, V(L.path l.succ) ⊆ L.ordinaryFrame := by
    rintro z (h | h)
    · exact Or.inl (hΩ ▸ h)
    · obtain ⟨i,hi⟩ := mem_iUnion.mp h
      exact hFrame (Fin.succ_ne_zero _) hi
  have hx := T.middleSection.property.le.vertexSet_mono T.firstInside.1
  have hy := T.middleSection.property.le.vertexSet_mono T.secondInside.1
  have hpRail := T.leftSection.property.le.vertexSet_mono T.leftSection.property.right_mem
  have hqRail := T.rightSection.property.le.vertexSet_mono T.rightSection.property.left_mem
  have hMidBar : Disjoint (V(T.middleSection.val) \ {T.p,T.q}) S.Ω.bar := by
    refine Set.disjoint_left.mpr fun z hz hzbar => ?_
    rcases (L.bump j.succ).2 ⟨T.middleSection.property.le.vertexSet_mono hz.1,hzbar⟩ with e | e
    · exact hz.2 (Or.inl (show z ∈ ({T.p} : Set V) from T.meetPrefix ▸
        ⟨e.symm ▸ T.leftSection.property.left_mem,hz.1⟩))
    · exact hz.2 (Or.inr (show z ∈ ({T.q} : Set V) from T.meetSuffix ▸
        ⟨hz.1,e.symm ▸ T.rightSection.property.right_mem⟩))
  have hTrunk : Disjoint (V(T.trunk.val) \ {T.p,T.q}) L.ordinaryFrame :=
    Set.disjoint_left.mpr fun _ hz hf => hz.2 (T.cleanTrunk _ hz.1 hf)
  have clean_rail {Q : Graph V E} {x z : V}
      (hQ : ∀ w ∈ V(Q), w ∈ L.ordinaryFrame → w = x ∨ w = z)
      (hz : z ∉ V(L.path j.succ)) : V(Q) ∩ V(L.path j.succ) ⊆ {x} :=
    fun _ h => (hQ _ h.1 (hFrame (Fin.succ_ne_zero _) h.2)).resolve_right (fun e => hz (e ▸ h.2))
  have hFirstRail := clean_rail T.cleanFirst haOff
  have hSecondRail := clean_rail T.cleanSecond hbOff
  have clean_boundary {Q : Graph V E} {x z : V}
      (hQ : ∀ w ∈ V(Q), w ∈ L.ordinaryFrame → w = x ∨ w = z)
      (hx : x ∉ S.Ω.bar) : V(Q) ∩ S.Ω.bar ⊆ {z} :=
    fun _ h => (hQ _ h.1 (Or.inl h.2)).resolve_left (fun e => hx (e ▸ h.2))
  have hFirstBar := clean_boundary T.cleanFirst (Set.disjoint_left.mp hMidBar T.firstInside)
  have hSecondBar := clean_boundary T.cleanSecond (Set.disjoint_left.mp hMidBar T.secondInside)
  have clean_other {Q : Graph V E} {x z : V}
      (hQ : ∀ w ∈ V(Q), w ∈ L.ordinaryFrame → w = x ∨ w = z)
      (hx : x ∈ V(L.path j.succ)) (i : Fin 5) (hi : i ≠ 0) (hij : i ≠ j.succ) :
      Disjoint (V(Q) \ {z}) V(L.path i) :=
    Set.disjoint_left.mpr fun _ h hi' => (hQ _ h.1 (hFrame hi hi')).elim
      (fun e => Set.disjoint_left.mp (L.disjoint hij.symm) hx (e ▸ hi')) (fun e => h.2 e)
  have full_other {Q : Graph V E} {x z : V}
      (hQ : ∀ w ∈ V(Q), w ∈ L.ordinaryFrame → w = x ∨ w = z)
      (hx : x ∈ V(L.path j.succ)) (i : Fin 5) (hi : i ≠ 0) (hij : i ≠ j.succ)
      (hz : z ∉ V(L.path i)) : Disjoint V(Q) V(L.path i) :=
    Set.disjoint_left.mpr fun _ h hi' =>
      Set.disjoint_left.mp (clean_other hQ hx i hi hij) ⟨h,fun e => hz (e ▸ hi')⟩ hi'
  have hFirst : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T.firstLeg.val T.x a := by
    rw [← hG]
    exact T.firstLeg.property
  have hSecond : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T.secondLeg.val T.y b := by
    rw [← hG]
    exact T.secondLeg.property
  have hQ₀ : IsGraphPathWithEnds (S.G.deleteEdges E(F.cycle)) T.trunk.val T.p T.q := by
    rw [← hG]
    exact T.trunk.property
  have all_bumps {z : V} (h : ∀ i : Fin 4, z ∉ V(L.path i.succ))
      (i : Fin 5) (hi : i ≠ 0) : z ∉ V(L.path i) :=
    i.cases (fun h => (h rfl).elim) (fun k _ => h k) hi
  by_cases hj₀ : j = 0
  · subst j
    rcases strip_attachment_before hp ho ha haOff with ⟨_,hA⟩ | ⟨l,hl,_⟩
    · have hA' : a ∈ S.Ω.interval (L.right 1) (L.left 1) := by
        simpa only [hΩ,show (0 : Fin 4).succ = (1 : Fin 5) by decide] using hA
      have hAavoid := all_bumps (outer_gap_avoids_bumps hp ho rfl hA)
      have hFirstOrd : ∀ i, i ≠ 0 → i ≠ (1 : Fin 5) → Disjoint V(T.firstLeg.val) V(L.path i) :=
        fun i hi hi₁ => full_other T.cleanFirst hx i hi hi₁ (hAavoid i hi)
      rcases strip_attachment_after hp ho hb hbOff with ⟨h,_⟩ | ⟨l,hl,hB⟩
      · omega
      · have e : l = 1 := Fin.ext hl
        subst l
        rcases hB with hB | hB
        · exact A.no_triangle_deleted_tunnel_under_outer_bump_with_adjacent_contact hs hC hL hno hnd
            T.leftSection.property T.middleSection.property T.rightSection.property
            T.meetPrefix T.meetSuffix T.disjointEnds hQ₀ hFirst.symm hSecond hTrunk hFirstRail hSecondRail
            T.trunkFirst.symm T.trunkSecond.symm hFirstOrd (clean_other T.cleanSecond hy)
            hFirstBar hSecondBar T.firstInside T.secondInside hA' hB
        · have hBavoid := all_bumps (middle_gap_avoids_bumps hp ho (by decide : (0 : Fin 4).val + 1 = (1 : Fin 4).val)
            ((nested_gap_iff U.Ω (ho 0 1 (by decide))).mp hB))
          exact A.no_triangle_deleted_tunnel_under_outer_bump hs hC hL hno hnd
            T.leftSection.property T.middleSection.property T.rightSection.property
            T.meetPrefix T.meetSuffix T.disjointEnds hQ₀ hFirst.symm hSecond hTrunk hFirstRail hSecondRail
            T.trunkFirst.symm T.trunkSecond.symm hFirstOrd
            (fun i hi hi₁ => full_other T.cleanSecond hy i hi hi₁ (hBavoid i hi))
            hFirstBar hSecondBar T.firstInside T.secondInside hA' (hΩ ▸ hB)
    · omega
  by_cases hj₃ : j = 3
  · subst j
    rcases strip_attachment_after hp ho hb hbOff with ⟨_,hB⟩ | ⟨l,hl,_⟩
    · have hB' : b ∈ S.Ω.interval (L.left 4) (L.right 4) := by
        simpa only [hΩ,show (3 : Fin 4).succ = (4 : Fin 5) by decide] using hB
      have hBavoid := all_bumps (inner_gap_avoids_bumps hp ho rfl hB)
      have hSecondOrd : ∀ i, i ≠ 0 → i ≠ (4 : Fin 5) → Disjoint V(T.secondLeg.val) V(L.path i) :=
        fun i hi hi₄ => full_other T.cleanSecond hy i hi hi₄ (hBavoid i hi)
      rcases strip_attachment_before hp ho ha haOff with ⟨h,_⟩ | ⟨l,hl,hA⟩
      · omega
      · have e : l = 2 := Fin.ext (by omega)
        subst l
        rcases hA with hA | hA
        · exact A.no_triangle_deleted_tunnel_under_inner_bump_with_adjacent_contact hs hC hL hno hnd
            T.leftSection.property T.middleSection.property T.rightSection.property
            T.meetPrefix T.meetSuffix T.disjointEnds hQ₀ hSecond.symm hFirst hTrunk hSecondRail hFirstRail
            T.trunkSecond.symm T.trunkFirst.symm hSecondOrd (clean_other T.cleanFirst hx)
            hSecondBar hFirstBar T.secondInside T.firstInside hB' hA
        · have hAavoid := all_bumps (middle_gap_avoids_bumps hp ho (by decide : (2 : Fin 4).val + 1 = (3 : Fin 4).val)
            ((nested_gap_iff U.Ω (ho 2 3 (by decide))).mp hA))
          exact A.no_triangle_deleted_tunnel_under_inner_bump hs hC hL hno hnd
            T.leftSection.property T.middleSection.property T.rightSection.property
            T.meetPrefix T.meetSuffix T.disjointEnds hQ₀ hSecond.symm hFirst hTrunk hSecondRail hFirstRail
            T.trunkSecond.symm T.trunkFirst.symm hSecondOrd
            (fun i hi hi₄ => full_other T.cleanFirst hx i hi hi₄ (hAavoid i hi))
            hSecondBar hFirstBar T.secondInside T.firstInside hB' (hΩ ▸ hA)
    · have := l.isLt
      omega
  have jmiddle : 1 < j.succ ∧ j.succ < Fin.last 4 := by
    have h₀ : j.val ≠ 0 := fun e => hj₀ (Fin.ext e)
    have h₃ : j.val ≠ 3 := fun e => hj₃ (Fin.ext e)
    have := j.isLt
    constructor
    · change 1 < j.val + 1
      omega
    · change j.val + 1 < 4
      omega
  obtain ⟨P,u,hP,hu,hPF,hPrail,_⟩ := exists_boundary_stub_before_strip hp hd ho ha haOff
  obtain ⟨Q,v,hQ,hv,hQF,hQrail,_⟩ := exists_boundary_stub_after_strip hp hd ho hb hbOff
  obtain ⟨P',hP',_,hPR,hPT⟩ := RailTunnel.extend_leg T.firstLeg.property hP
    T.cleanFirst T.cleanTrunk (hPF.trans hStubFrame) hPrail hx hpRail hqRail hFirstRail T.trunkFirst.symm
  obtain ⟨Q',hQ',_,hQR,hQT⟩ := RailTunnel.extend_leg T.secondLeg.property hQ
    T.cleanSecond T.cleanTrunk (hQF.trans hStubFrame) hQrail hy hpRail hqRail hSecondRail T.trunkSecond.symm
  exact A.no_triangle_deleted_tunnel_under_middle_bump (by decide) hC hs hL hno hnd jmiddle.1 jmiddle.2
    T.leftSection.property T.middleSection.property T.rightSection.property T.meetPrefix T.meetSuffix T.disjointEnds
    hQ₀ (hG ▸ hP'.symm) (hG ▸ hQ') hTrunk hPR hQR hPT.1 hQT.1 T.firstInside T.secondInside
    (hΩ ▸ hu) (hΩ ▸ hv)

end Paper2.ExtKNTW18Leaps
