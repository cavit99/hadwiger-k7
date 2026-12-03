module

public import Paper2.CapPanelClosure
public import Paper2.CapPanelReflection
public import Paper2.ExtremeStripData

/-! Ordinary cap crosses on the actual marked path component. -/

@[expose] public section

namespace Paper2.GroupedRailSections.RepeatedExtremeTriple

open Set SimpleGraph SectionRailBoundary CapModels

variable {V : Type} {G : SimpleGraph V} {q n groups g w : ℕ}
variable {D : GroupedRailSections G q n groups g} {j : Fin n}
variable (T : RepeatedExtremeTriple D j w)

abbrev ExteriorCross [Finite V] :=
  StripCross (hab := T.first_lt_last.le) T.triple_actual.2.1 T.moving T.advances

/-- The group at the start of the interior strip supplies every
consecutive adjacency in the selected path. -/
def capReference : Fin groups :=
  ⟨T.first.val,Nat.lt_of_lt_of_le T.first_lt_last (Nat.le_of_lt_succ T.last.isLt)⟩

theorem cap_adjacent (i k : Fin T.t) (h : i.val + 1 = k.val) :
    D.grouped.BridgeAdjacent T.capReference.castSucc_le_succ (T.rail i) (T.rail k) := by
  have hstep := D.increasing T.capReference.castSucc_lt_succ
  change D.fine.BridgeAdjacent hstep.le (T.rail i) (T.rail k)
  exact D.homogeneous.bridgeAdjacent_in_slab hstep j ((T.path i k).mpr (Or.inl h))

theorem active_card_ge_twelve : 12 ≤ T.active.card := by
  have h := T.frequency
  have hbase : 1 ≤ (w + 2) ^ 2 := Nat.succ_le_of_lt (by positivity)
  have hf : 10 ^ 4 ≤ pathBlockFrequency w := Nat.le_mul_of_pos_right _ hbase
  omega

theorem collar_available (hqw : q ≤ w) : 6 * T.t ^ 2 ≤ sectionGroupSize w := by
  have htq : T.t ≤ q := by simpa using Fintype.card_le_of_injective T.rail T.rail.injective
  have hp : T.t ^ 2 ≤ (w + 2) ^ 2 := Nat.pow_le_pow_left (by omega) _
  unfold sectionGroupSize
  omega

theorem k7_of_cap_panel {r l k κ : ℕ} {P : Template r} (layout : PanelLayout P l k)
    (bottom : P.bottom.rev.val = 0) (hP : HasK7Minor P.graph) (hr : r ≤ T.t)
    (side : T.side = 0)
    {a b : Fin (groups + 1)} (hab : a < b)
    (E : PortalOrder D.grouped T.rail a b κ)
    (X : RimCrossIn G E.boundary (D.grouped.stripExteriorVertices (hab := hab.le) T.rail T.triple))
    (leftSpace : ∀ i, a.val + 6*T.t^2 ≤ (T.left i).val)
    (rightSpace : ∀ i, (T.right i).val + 6*T.t^2 ≤ b.val)
    (cutoff : ∀ i, (X.ends i).val < T.t ↔ i.val < l)
    (ordinary : ∀ i, (X.ends i).val < T.t + T.t) : HasK7Minor G := by
  have hbottom : bottomRows T.rail hr P.bottom = T.rail (sideRail T.width T.side) := by
    apply congrArg T.rail
    apply Fin.ext
    simpa [side, sideRail, bottomRows] using bottom
  obtain ⟨C,M,hM,hleft,hright,hretained,hcarrier⟩ :=
    marked_cells_from_repeated_triple T.rail T.width hr T.side hbottom D.grouped_homogeneous T.moving
      T.capReference T.cap_adjacent T.active T.active_card_ge_twelve T.left T.right T.block_nonempty
      (fun _ _ h => T.separation h) T.a T.b T.c
      (fun i hi => T.marked i hi (T.block_nonempty i))
  obtain ⟨i,_,hleft⟩ := hleft
  obtain ⟨k,_,hright⟩ := hright
  have hl : a.val + 6*T.t^2 ≤ C.start.val := hleft ▸ leftSpace i
  have hb : C.finish.val + 6*T.t^2 ≤ b.val := hright ▸ rightSpace k
  have pos : 0 < 6*T.t^2 := by have := T.width; positivity
  have hlt : a < C.start := by
    change a.val < C.start.val
    omega
  have hrt : C.finish < b := by
    change C.finish.val < b.val
    omega
  have hTriple (i : Fin 3) : M.stationary i ∈ T.triple := by
    rw [hM]
    fin_cases i
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr rfl)
  exact layout.k7_of_marked_exterior T.triple_actual.2.1 E X T.moving
    (fun i => RailDecomp.neq_of_not_stationary D.grouped_homogeneous hab (T.moving i)) cutoff ordinary
    hP hr D.grouped_homogeneous T.capReference T.cap_adjacent C M (by omega) (by omega)
    hlt hrt hretained hcarrier hTriple

/-- Close the cap panels using the marked blocks in any window which
retains space for two shifting collars. -/
theorem k7_of_window_cross (side : T.side = 0)
    {a b : Fin (groups + 1)} (hab : a < b) {κ : ℕ}
    (E : PortalOrder D.grouped T.rail a b κ)
    (X : RimCrossIn G E.boundary (D.grouped.stripExteriorVertices (hab := hab.le) T.rail T.triple))
    (leftSpace : ∀ i, a.val + 6*T.t^2 ≤ (T.left i).val)
    (rightSpace : ∀ i, (T.right i).val + 6*T.t^2 ≤ b.val)
    (ordinary : ∀ i, (X.ends i).val < T.t + T.t) : HasK7Minor G := by
  obtain ⟨l,hcap,cutoff⟩ := ordered_end_cutoff (t := T.t) X.ordered
  interval_cases l
  · let f := RailPortalPositions.right fourLayout.count X.ordered cutoff ordinary
    have hr : 4 ≤ T.t := by simpa using Fintype.card_le_of_injective f f.injective
    exact T.k7_of_cap_panel fourLayout (by decide) fourRight_hasK7Minor hr side hab E X leftSpace rightSpace cutoff ordinary
  · let f := RailPortalPositions.right threeLayout.count X.ordered cutoff ordinary
    have hr : 3 ≤ T.t := by simpa using Fintype.card_le_of_injective f f.injective
    exact T.k7_of_cap_panel threeLayout (by decide) threeRight_hasK7Minor hr side hab E X leftSpace rightSpace cutoff ordinary
  · exact T.k7_of_cap_panel twoLayout (by decide) twoRight_hasK7Minor T.width side hab E X leftSpace rightSpace cutoff ordinary
  · let f := RailPortalPositions.left threeLayout.flip.count X.ordered cutoff
    have hr : 3 ≤ T.t := by simpa using Fintype.card_le_of_injective f f.injective
    exact T.k7_of_cap_panel threeLayout.flip (by decide) (Template.flip_k7 threeRight_hasK7Minor)
      hr side hab E X leftSpace rightSpace cutoff ordinary
  · let f := RailPortalPositions.left fourLayout.flip.count X.ordered cutoff
    have hr : 4 ≤ T.t := by simpa using Fintype.card_le_of_injective f f.injective
    exact T.k7_of_cap_panel fourLayout.flip (by decide) (Template.flip_k7 fourRight_hasK7Minor)
      hr side hab E X leftSpace rightSpace cutoff ordinary

/-- An ordinary cap cross contradicts minor exclusion when the recurring
extreme triple is marked on the first rail. Either end may carry the
larger number of cross endpoints. -/
theorem k7_of_ordinary_cross_from_zero [Finite V] (hqw : q ≤ w) (side : T.side = 0)
    (X : T.ExteriorCross) (ordinary : ∀ i, (X.ends i).val < T.t + T.t) : HasK7Minor G := by
  have hp := T.collar_available hqw
  have leftSpace (i : Fin T.blocks) : T.first.val + 6*T.t^2 ≤ (T.left i).val := by
    have h := (T.collars i).1
    change T.start + 1 + 6*T.t^2 ≤ (T.left i).val
    omega
  have rightSpace (i : Fin T.blocks) : (T.right i).val + 6*T.t^2 ≤ T.last.val := by
    have h := (T.collars i).2
    change (T.right i).val + 6*T.t^2 ≤ T.start + cleanSectionCount w - 1
    omega
  exact T.k7_of_window_cross side T.first_lt_last
    (PortalOrder.literal (hab := T.first_lt_last.le) T.triple_actual.2.1 T.moving T.advances)
    X leftSpace rightSpace ordinary

end Paper2.GroupedRailSections.RepeatedExtremeTriple
