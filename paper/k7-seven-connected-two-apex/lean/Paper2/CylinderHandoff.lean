module

public import Paper2.RootedCylinderMinor

/-! The explicit four-bag handoff on three consecutive cylinder rings. -/

@[expose] public section

namespace Paper2.CylinderHandoff

open SimpleGraph Set SectionRailBoundary

variable {t : ℕ}

private def railZero (ht : 3 ≤ t) : Fin t := ⟨0, by omega⟩
private def railOne (ht : 3 ≤ t) : Fin t := ⟨1, by omega⟩
private def railTwo (ht : 3 ≤ t) : Fin t := ⟨2, by omega⟩

private abbrev Cell (t : ℕ) := CylinderCoordinate 3 t
private def cell (r : Fin 3) (c : Fin t) : Cell t := toLex (r, c)

private theorem lateral_forward {x y : Fin t} (h : x.val + 1 = y.val) (r : Fin 3) :
    (ringGrid 3 t).Adj (cell r x) (cell r y) := by
  refine Or.inl ⟨rfl, ?_⟩
  exact ⟨fun he => by
    have hv := congrArg Fin.val he
    change x.val = y.val at hv
    omega, Or.inl (Or.inl h)⟩

private theorem vertical_forward {i j : Fin 3} (h : i.val + 1 = j.val) (x : Fin t) :
    (ringGrid 3 t).Adj (cell i x) (cell j x) :=
  Or.inr ⟨rfl, Or.inl h⟩

private theorem wrap_edge (ht : 3 ≤ t) {x : Fin t} (h : x.val + 1 = t) :
    (ringGrid 3 t).Adj (cell 0 (railZero ht)) (cell 0 x) := by
  have hne : railZero ht ≠ x := by
    intro he
    have hv := congrArg Fin.val he
    change 0 = x.val at hv
    omega
  exact Or.inl ⟨rfl, ⟨hne, Or.inr (Or.inr ⟨h, rfl⟩)⟩⟩

private def handoffBag (ht : 3 ≤ t) (i : Fin 4) : Set (Cell t) :=
  if i.val = 0 then {x | ((ofLex x).1 = 0 ∧ (ofLex x).2 ≠ railOne ht) ∨ (ofLex x).2 = railTwo ht}
  else if i.val = 1 then {x | (ofLex x).1 ≠ 2 ∧ (ofLex x).2 = railOne ht}
  else if i.val = 2 then {x | (ofLex x).1 ≠ 0 ∧ (ofLex x).2 = railZero ht}
  else {x | (ofLex x).1 = 2 ∧ (ofLex x).2 = railOne ht}

private theorem rails_differ (ht : 3 ≤ t) :
    railZero ht ≠ railOne ht ∧ railZero ht ≠ railTwo ht ∧ railOne ht ≠ railTwo ht := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> have he := congrArg Fin.val h <;>
    simp [railZero, railOne, railTwo] at he

private def xLeft (ht : 3 ≤ t) : handoffBag ht 0 :=
  ⟨cell 0 (railZero ht), Or.inl ⟨rfl, (rails_differ ht).1⟩⟩

private def outerVertex (ht : 3 ≤ t) (k : Fin t) (hk : 2 ≤ k.val) : handoffBag ht 0 :=
  ⟨cell 0 k, Or.inl ⟨rfl, fun he => by
    have h := congrArg Fin.val he
    change k.val = 1 at h
    omega⟩⟩

private theorem first_bag_reachable (ht : 3 ≤ t) (k : Fin t) (hk : 2 ≤ k.val) :
    ((ringGrid 3 t).induce (handoffBag ht 0)).Reachable (xLeft ht) (outerVertex ht k hk) := by
  let H := (ringGrid 3 t).induce (handoffBag ht 0)
  have descend (d : ℕ) (hd : d + 2 < t) :
      H.Reachable (xLeft ht) (outerVertex ht ⟨t - 1 - d, by omega⟩
        (by change 2 ≤ t - 1 - d; omega)) := by
    induction d with
    | zero =>
      exact Adj.reachable (wrap_edge ht (show (t - 1 - 0) + 1 = t by omega))
    | succ d ih =>
      have hh := ih (show d + 2 < t by omega)
      have he : t - 1 - (d + 1) + 1 = t - 1 - d := by omega
      exact hh.trans (Adj.reachable ((lateral_forward
        (x := ⟨t - 1 - (d + 1), by omega⟩) (y := ⟨t - 1 - d, by omega⟩) he 0).symm))
  have hk' := k.isLt
  have hw := descend (t - 1 - k.val) (by omega)
  have he : (⟨t - 1 - (t - 1 - k.val), by omega⟩ : Fin t) = k :=
    Fin.ext (by change t - 1 - (t - 1 - k.val) = k.val; omega)
  have hf : outerVertex ht ⟨t - 1 - (t - 1 - k.val), by omega⟩
      (by change 2 ≤ t - 1 - (t - 1 - k.val); omega) = outerVertex ht k hk :=
    Subtype.ext (congrArg (cell 0) he)
  rw [← hf]
  exact hw

private theorem first_bag_connected (ht : 3 ≤ t) :
    ((ringGrid 3 t).induce (handoffBag ht 0)).Connected := by
  refine (connected_iff_exists_forall_reachable (G := (ringGrid 3 t).induce (handoffBag ht 0))).mpr
    ⟨xLeft ht, ?_⟩
  rintro ⟨x, hx⟩
  change ((ofLex x).1 = 0 ∧ (ofLex x).2 ≠ railOne ht) ∨ (ofLex x).2 = railTwo ht at hx
  rcases hx with ⟨hr, hc⟩ | hc
  · by_cases hzero : (ofLex x).2 = railZero ht
    · have he : x = cell 0 (railZero ht) := ofLex.injective (Prod.ext hr hzero)
      have hf : (⟨x, Or.inl ⟨hr, hc⟩⟩ : handoffBag ht 0) = xLeft ht := Subtype.ext he
      rw [hf]
    · have h₂ : 2 ≤ (ofLex x).2.val := by
        by_contra! h
        have hh : (ofLex x).2.val = 0 ∨ (ofLex x).2.val = 1 := by omega
        exact hh.elim (fun he => hzero (Fin.ext he)) (fun he => hc (Fin.ext he))
      have he : cell 0 (ofLex x).2 = x := ofLex.injective (Prod.ext hr.symm rfl)
      have hf : outerVertex ht (ofLex x).2 h₂ = (⟨x, Or.inl ⟨hr, hc⟩⟩ : handoffBag ht 0) :=
        Subtype.ext he
      rw [← hf]
      exact first_bag_reachable ht _ h₂
  · let vert (i : Fin 3) : handoffBag ht 0 := ⟨cell i (railTwo ht), Or.inr rfl⟩
    have hstart : ((ringGrid 3 t).induce (handoffBag ht 0)).Reachable (xLeft ht) (vert 0) :=
      first_bag_reachable ht _ le_rfl
    have hnext : ((ringGrid 3 t).induce (handoffBag ht 0)).Reachable (vert 0) (vert 1) :=
      Adj.reachable (vertical_forward (i := 0) (j := 1) rfl (railTwo ht))
    have hlast : ((ringGrid 3 t).induce (handoffBag ht 0)).Reachable (vert 1) (vert 2) :=
      Adj.reachable (vertical_forward (i := 1) (j := 2) rfl (railTwo ht))
    have he : vert (ofLex x).1 = (⟨x, Or.inr hc⟩ : handoffBag ht 0) :=
      Subtype.ext (ofLex.injective (Prod.ext rfl hc.symm))
    rw [← he]
    have hc : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := by decide
    rcases hc (ofLex x).1 with h | h | h
    · rw [h]; exact hstart
    · rw [h]; exact hstart.trans hnext
    · rw [h]; exact hstart.trans (hnext.trans hlast)

private theorem two_cells_connected (r s : Fin 3) (h : r.val + 1 = s.val) (j : Fin t) :
    ((ringGrid 3 t).induce ({cell r j, cell s j} : Set (Cell t))).Connected := by
  apply (connected_iff_exists_forall_reachable (G := (ringGrid 3 t).induce _)).mpr
  refine ⟨⟨cell r j, Or.inl rfl⟩, ?_⟩
  rintro ⟨x, rfl | hx⟩
  · exact Reachable.rfl
  · obtain rfl := Set.mem_singleton_iff.mp hx
    exact Adj.reachable (vertical_forward h j)

private theorem handoffBag_connected (ht : 3 ≤ t) (i : Fin 4) :
    ((ringGrid 3 t).induce (handoffBag ht i)).Connected := by
  fin_cases i
  · exact first_bag_connected ht
  · have he : handoffBag ht 1 = {cell 0 (railOne ht), cell 1 (railOne ht)} := by
      ext x
      have hr : ∀ i : Fin 3, i ≠ 2 ↔ i = 0 ∨ i = 1 := by decide
      change ((ofLex x).1 ≠ 2 ∧ (ofLex x).2 = railOne ht) ↔ _
      rw [hr]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hr | hr, hj⟩
        · exact Or.inl (ofLex.injective (Prod.ext hr hj))
        · exact Or.inr (ofLex.injective (Prod.ext hr hj))
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr rfl, rfl⟩
    change ((ringGrid 3 t).induce (handoffBag ht 1)).Connected
    rw [he]
    exact two_cells_connected 0 1 rfl (railOne ht)
  · have he : handoffBag ht 2 = {cell 1 (railZero ht), cell 2 (railZero ht)} := by
      ext x
      have hr : ∀ i : Fin 3, i ≠ 0 ↔ i = 1 ∨ i = 2 := by decide
      change ((ofLex x).1 ≠ 0 ∧ (ofLex x).2 = railZero ht) ↔ _
      rw [hr]
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · rintro ⟨hr | hr, hj⟩
        · exact Or.inl (ofLex.injective (Prod.ext hr hj))
        · exact Or.inr (ofLex.injective (Prod.ext hr hj))
      · rintro (rfl | rfl)
        · exact ⟨Or.inl rfl, rfl⟩
        · exact ⟨Or.inr rfl, rfl⟩
    change ((ringGrid 3 t).induce (handoffBag ht 2)).Connected
    rw [he]
    exact two_cells_connected 1 2 rfl (railZero ht)
  · apply (connected_iff_exists_forall_reachable (G := (ringGrid 3 t).induce _)).mpr
    refine ⟨⟨cell 2 (railOne ht), rfl, rfl⟩, ?_⟩
    rintro ⟨x, hr, hc⟩
    have he : x = cell 2 (railOne ht) := ofLex.injective (Prod.ext hr hc)
    have hf : (⟨x, ⟨hr, hc⟩⟩ : handoffBag ht 3) = ⟨cell 2 (railOne ht), rfl, rfl⟩ := Subtype.ext he
    rw [hf]

private theorem handoffBag_disjoint (ht : 3 ≤ t) (i j : Fin 4) (h : i < j) :
    Disjoint (handoffBag ht i) (handoffBag ht j) := by
  rw [Set.disjoint_left]
  intro x hi hj
  fin_cases i <;> fin_cases j <;> norm_num at h
  · rcases hi with ⟨h0, hn⟩ | h2
    · exact hn hj.2
    · exact (rails_differ ht).2.2 (hj.2.symm.trans h2)
  · rcases hi with ⟨h0, hn⟩ | h2
    · exact hj.1 h0
    · exact (rails_differ ht).2.1 (hj.2.symm.trans h2)
  · rcases hi with ⟨h0, hn⟩ | h2
    · exact hn hj.2
    · exact (rails_differ ht).2.2 (hj.2.symm.trans h2)
  · exact (rails_differ ht).1 (hj.2.symm.trans hi.2)
  · exact hi.1 hj.1
  · exact (rails_differ ht).1 (hi.2.symm.trans hj.2)

private theorem handoffBag_contact (ht : 3 ≤ t) (i j : Fin 4) (h : i < j) :
    ∃ x ∈ handoffBag ht i, ∃ y ∈ handoffBag ht j, (ringGrid 3 t).Adj x y := by
  fin_cases i <;> fin_cases j <;> norm_num at h
  · exact ⟨cell 0 (railZero ht), (xLeft ht).property, cell 0 (railOne ht), ⟨by change (0 : Fin 3) ≠ 2; decide, rfl⟩,
      lateral_forward (x := railZero ht) (y := railOne ht) rfl 0⟩
  · exact ⟨cell 0 (railZero ht), (xLeft ht).property, cell 1 (railZero ht), ⟨by change (1 : Fin 3) ≠ 0; decide, rfl⟩,
      vertical_forward (i := 0) (j := 1) rfl (railZero ht)⟩
  · exact ⟨cell 2 (railTwo ht), Or.inr rfl, cell 2 (railOne ht), ⟨rfl, rfl⟩,
      (lateral_forward (x := railOne ht) (y := railTwo ht) rfl 2).symm⟩
  · exact ⟨cell 1 (railOne ht), ⟨by change (1 : Fin 3) ≠ 2; decide, rfl⟩, cell 1 (railZero ht),
      ⟨by change (1 : Fin 3) ≠ 0; decide, rfl⟩,
      (lateral_forward (x := railZero ht) (y := railOne ht) rfl 1).symm⟩
  · exact ⟨cell 1 (railOne ht), ⟨by change (1 : Fin 3) ≠ 2; decide, rfl⟩, cell 2 (railOne ht), ⟨rfl, rfl⟩,
      vertical_forward (i := 1) (j := 2) rfl (railOne ht)⟩
  · exact ⟨cell 2 (railZero ht), ⟨by change (2 : Fin 3) ≠ 0; decide, rfl⟩, cell 2 (railOne ht), ⟨rfl, rfl⟩,
      lateral_forward (x := railZero ht) (y := railOne ht) rfl 2⟩

/-- The handoff gives four mutually adjacent bags with two nominated
roots on each end of the three-ring window. -/
theorem four_bag_handoff (ht : 3 ≤ t) :
    ∃ M : MinorModel (clique 4) (ringGrid 3 t),
      toLex (0, (⟨0, by omega⟩ : Fin t)) ∈ M.bag 0 ∧
      toLex (0, (⟨1, by omega⟩ : Fin t)) ∈ M.bag 1 ∧
      toLex (2, (⟨0, by omega⟩ : Fin t)) ∈ M.bag 2 ∧
      toLex (2, (⟨1, by omega⟩ : Fin t)) ∈ M.bag 3 := by
  refine ⟨{
    bag := handoffBag ht
    connected := handoffBag_connected ht
    disjoint := by
      intro i j hne
      exact (lt_or_gt_of_ne hne).elim (handoffBag_disjoint ht i j)
        (fun h => (handoffBag_disjoint ht j i h).symm)
    contact := by
      intro i j hne
      rcases lt_or_gt_of_ne hne with h | h
      · exact handoffBag_contact ht i j h
      · obtain ⟨y, hy, x, hx, he⟩ := handoffBag_contact ht j i h
        exact ⟨x, hx, y, hy, he.symm⟩ },
    (xLeft ht).property, ⟨by change (0 : Fin 3) ≠ 2; decide, rfl⟩,
    ⟨by change (2 : Fin 3) ≠ 0; decide, rfl⟩, ⟨rfl, rfl⟩⟩

end Paper2.CylinderHandoff
