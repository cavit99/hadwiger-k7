module

public import Paper2.ExtKNTW18Leaps.VertexUpgrade
public import Paper2.ExtKNTW18Leaps.VertexTunnelPreparation

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E}

private theorem Leap.before_tunnel_foot (L : Leap S 5) {r i : Fin 6}
    (hr : r ≠ 0) (hri : r < i) {a : V}
    (ha : (a = L.left r ∨ a ∈ S.Ω.interval (L.left r) (L.left i)) ∨
      (a ∈ S.Ω.interval (L.right i) (L.right r) ∨ a = L.right r)) :
    a ∈ S.Ω.interval (L.right i) (L.left i) := by
  have order := L.ordinary_nested_feet hr hri
  have hul : L.left r ∈ S.Ω.interval (L.right i) (L.left i) :=
    S.Ω.mem_interval_rotate_right (S.Ω.mem_interval_of_lt order
      (i₁ := 0) (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by simp))
  have hvr : L.right r ∈ S.Ω.interval (L.right i) (L.left i) :=
    S.Ω.mem_interval_rotate_left (S.Ω.mem_interval_of_lt order
      (i₁ := 1) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp))
  rcases ha with (rfl | h) | (h | rfl)
  · exact hul
  · exact S.Ω.interval_subset_interval_right hul h
  · exact S.Ω.interval_subset_interval_left hvr h
  · exact hvr

private theorem Leap.after_tunnel_foot (L : Leap S 5) {i s : Fin 6}
    (hi : i ≠ 0) (his : i < s) {b : V}
    (hb : (b ∈ S.Ω.interval (L.left i) (L.left s) ∨ b = L.left s) ∨
      (b = L.right s ∨ b ∈ S.Ω.interval (L.right s) (L.right i))) :
    b ∈ S.Ω.interval (L.left i) (L.right i) := by
  have order := L.ordinary_nested_feet hi his
  have hul : L.left s ∈ S.Ω.interval (L.left i) (L.right i) :=
    S.Ω.mem_interval_of_lt order (i₁ := 0) (i₂ := 1) (i₃ := 3) (by decide) (by decide) (by simp)
  have hvr : L.right s ∈ S.Ω.interval (L.left i) (L.right i) :=
    S.Ω.mem_interval_of_lt order (i₁ := 0) (i₂ := 2) (i₃ := 3) (by decide) (by decide) (by simp)
  rcases hb with (h | rfl) | (rfl | h)
  · exact S.Ω.interval_subset_interval_left hul h
  · exact hul
  · exact hvr
  · exact S.Ω.interval_subset_interval_right hvr h

/-- Every near or middle tunnel of a stable selected-vertex deletion
has the terminal sections needed for its exclusion. -/
theorem nearVertexTunnelExclusion
    (hno : ¬ HasSocietyObstruction S)
    (hone : ∀ M : Leap S 4, ∀ x y, M.ExposedAt x → M.ExposedAt y → x = y) :
    NearVertexTunnelExclusion S := by
  intro L v hv hChoice hJump hp j z w hj₄ hzOff hwOff hz hw ⟨T⟩
  classical
  let U := S.deleteBarVertex v
  let P (i : Fin 5) := L.path i.succ
  let u (i : Fin 5) := L.left i.succ
  let t (i : Fin 5) := L.right i.succ
  let Frame := U.Ω.bar ∪ ⋃ i : Fin 5, V(P i)
  have hRest : S.Ω.IsRestriction ({v}ᶜ : Set V) U.Ω :=
    ⟨S.Ω.restrict_bar sdiff_subset,(S.Ω.isRestriction_restrict sdiff_subset).2⟩
  have ho (i l : Fin 5) (h : i < l) : U.Ω.IsClockwiseSeq [u i,u l,t l,t i] := by
    apply hRest.isClockwiseSeq_iff.mpr
    refine ⟨?_,L.ordinary_nested_feet (Fin.succ_ne_zero i) (Fin.succ_lt_succ_iff.mpr h)⟩
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    rintro a (rfl | rfl | rfl | rfl)
    · exact (hp i).1.2.2.1
    · exact (hp l).1.2.2.1
    · exact (hp l).1.2.2.2
    · exact (hp i).1.2.2.2
  have hX := T.middleSection.property.le.vertexSet_mono T.firstInside.1
  have hY := T.middleSection.property.le.vertexSet_mono T.secondInside.1
  have hP := T.leftSection.property.le.vertexSet_mono T.leftSection.property.right_mem
  have hQ := T.rightSection.property.le.vertexSet_mono T.rightSection.property.left_mem
  have mid_not_bar : Disjoint (V(T.middleSection.val) \ {T.p,T.q}) S.Ω.bar := by
    refine Set.disjoint_left.mpr fun s hs hBar => ?_
    rcases (L.bump j.succ).2 ⟨T.middleSection.property.le.vertexSet_mono hs.1,hBar⟩ with h | h
    · exact hs.2 (Or.inl (show s ∈ ({T.p} : Set V) from T.meetPrefix ▸
        ⟨h.symm ▸ T.leftSection.property.left_mem,hs.1⟩))
    · exact hs.2 (Or.inr (show s ∈ ({T.q} : Set V) from T.meetSuffix ▸
        ⟨hs.1,h.symm ▸ T.rightSection.property.right_mem⟩))
  have hXB := Set.disjoint_left.mp mid_not_bar T.firstInside
  have hYB := Set.disjoint_left.mp mid_not_bar T.secondInside
  have frame_bar {R : Graph V E} (hR : R ≤ U.G) {a : V} (ha : a ∈ V(R))
      (hBar : a ∈ S.Ω.bar) : a ∈ Frame :=
    Or.inl (hRest.1.symm ▸ ⟨hBar,(hR.vertexSet_mono ha).2⟩)
  have frame_ordinary {i : Fin 6} (hi : i ≠ 0) {a : V} (ha : a ∈ V(L.path i)) : a ∈ Frame := by
    obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact Or.inr (mem_iUnion.mpr ⟨l,ha⟩)
  have hTrunk : Disjoint (V(T.trunk.val) \ {T.p,T.q}) L.ordinaryFrame := by
    refine Set.disjoint_left.mpr fun a ha hF => ha.2 (T.cleanTrunk a ha.1 ?_)
    rcases hF with hBar | hOrd
    · exact frame_bar T.trunk.property.le ha.1 hBar
    · obtain ⟨⟨i,hi⟩,h⟩ := mem_iUnion.mp hOrd
      exact frame_ordinary hi h
  have ordinary_avoidance {l : Fin 5} {a : V} (h : ∀ i, i ≠ l → a ∉ V(P i))
      (i : Fin 6) (hi : i ≠ 0) (hil : i ≠ l.succ) : a ∉ V(L.path i) := by
    obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
    exact h k (fun e => hil (congrArg Fin.succ e))
  have loc_before {r : Fin 5} (hr : r.val + 1 = j.val) {a : V}
      (ha : a ∈ V(P r) ∨ a ∈ U.Ω.interval (u r) (u j) ∪ U.Ω.interval (t j) (t r)) :
      (a ∈ V(P r) ∨ a ∈ U.Ω.bar) ∧ ∀ i : Fin 6, i ≠ 0 → i ≠ j.succ → i ≠ r.succ → a ∉ V(L.path i) := by
    rcases ha with h | h
    · exact ⟨Or.inl h,fun i hi _ hir => ordinary_avoidance
        (fun l hne => Set.disjoint_left.mp (L.disjoint ((Fin.succ_injective _).ne hne.symm)) h) i hi hir⟩
    · have hlt : r < j := by change r.val < j.val; omega
      have hAvoid := middle_gap_avoids_bumps hp ho hr ((nested_gap_iff U.Ω (ho r j hlt)).mp h)
      exact ⟨Or.inr (h.elim (fun h => h.1.1) (fun h => h.1.1)),
        fun i hi _ hir => ordinary_avoidance (fun l _ => hAvoid l) i hi hir⟩
  have loc_after {s : Fin 5} (hs : s.val = j.val + 1) {a : V}
      (ha : a ∈ V(P s) ∨ a ∈ U.Ω.interval (u j) (u s) ∪ U.Ω.interval (t s) (t j)) :
      (a ∈ V(P s) ∨ a ∈ U.Ω.bar) ∧ ∀ i : Fin 6, i ≠ 0 → i ≠ j.succ → i ≠ s.succ → a ∉ V(L.path i) := by
    rcases ha with h | h
    · exact ⟨Or.inl h,fun i hi _ his => ordinary_avoidance
        (fun l hne => Set.disjoint_left.mp (L.disjoint ((Fin.succ_injective _).ne hne.symm)) h) i hi his⟩
    · have hlt : j < s := by change j.val < s.val; omega
      have hAvoid := middle_gap_avoids_bumps hp ho hs.symm ((nested_gap_iff U.Ω (ho j s hlt)).mp h)
      exact ⟨Or.inr (h.elim (fun h => h.1.1) (fun h => h.1.1)),
        fun i hi _ his => ordinary_avoidance (fun l _ => hAvoid l) i hi his⟩
  have before_order {r : Fin 5} {a : V}
      (hz : z ∈ V(P r) ∨ z ∈ U.Ω.interval (u r) (u j) ∪ U.Ω.interval (t j) (t r))
      (ha : (a = u r ∨ a = t r) ∨ (a = z ∧ z ∉ V(P r))) :
      (a = u r ∨ a ∈ S.Ω.interval (u r) (u j)) ∨
      (a ∈ S.Ω.interval (t j) (t r) ∨ a = t r) := by
    rcases ha with (h | h) | ⟨he,h⟩
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inr h)
    · rw [he]
      rcases hz.resolve_left h with h | h
      · have h' := ((hRest.interval_eq (hp r).1.2.2.1 (hp j).1.2.2.1) ▸ h :
          z ∈ S.Ω.interval (u r) (u j) ∩ U.Ω.bar).1
        exact Or.inl (Or.inr h')
      · have h' := ((hRest.interval_eq (hp j).1.2.2.2 (hp r).1.2.2.2) ▸ h :
          z ∈ S.Ω.interval (t j) (t r) ∩ U.Ω.bar).1
        exact Or.inr (Or.inl h')
  have after_order {s : Fin 5} {b : V}
      (hw : w ∈ V(P s) ∨ w ∈ U.Ω.interval (u j) (u s) ∪ U.Ω.interval (t s) (t j))
      (hb : (b = u s ∨ b = t s) ∨ (b = w ∧ w ∉ V(P s))) :
      (b ∈ S.Ω.interval (u j) (u s) ∨ b = u s) ∨
      (b = t s ∨ b ∈ S.Ω.interval (t s) (t j)) := by
    rcases hb with (h | h) | ⟨he,h⟩
    · exact Or.inl (Or.inr h)
    · exact Or.inr (Or.inl h)
    · rw [he]
      rcases hw.resolve_left h with h | h
      · have h' := ((hRest.interval_eq (hp j).1.2.2.1 (hp s).1.2.2.1) ▸ h :
          w ∈ S.Ω.interval (u j) (u s) ∩ U.Ω.bar).1
        exact Or.inl (Or.inl h')
      · have h' := ((hRest.interval_eq (hp s).1.2.2.2 (hp j).1.2.2.2) ▸ h :
          w ∈ S.Ω.interval (t s) (t j) ∩ U.Ω.bar).1
        exact Or.inr (Or.inr h')
  obtain ⟨s,hs,hw'⟩ : ∃ s : Fin 5, s.val = j.val + 1 ∧
      (w ∈ V(P s) ∨ w ∈ U.Ω.interval (u j) (u s) ∪ U.Ω.interval (t s) (t j)) :=
    (strip_attachment_after hp ho hw hwOff).resolve_left (fun h => hj₄ (Fin.ext (by omega)))
  have hjs : j ≠ s := fun e => (by omega : j.val ≠ s.val) (congrArg Fin.val e)
  obtain ⟨B,b,hB,hBR,hBT,hBbar,hBord,hBco,hBend,_⟩ := L.prepare_vertex_tunnel_leg v hp hjs
    T.secondLeg.property T.cleanSecond T.cleanTrunk T.trunkSecond.symm hY hP hQ hYB hwOff
    (loc_after hs hw').1 (loc_after hs hw').2
  have hBorder := after_order hw' hBend
  by_cases hj₀ : j = 0
  · subst j
    have hs' : s = 1 := Fin.ext hs
    subst s
    have hzExt := ((strip_attachment_before hp ho hz hzOff).resolve_right (fun ⟨i,hi,_⟩ => (by omega : False))).2
    have hzOrd := outer_gap_avoids_bumps hp ho rfl hzExt
    have hzOld := ((hRest.interval_eq (hp 0).1.2.2.2 (hp 0).1.2.2.1) ▸ hzExt :
      z ∈ S.Ω.interval (t 0) (u 0) ∩ U.Ω.bar).1
    have hFirst := T.firstLeg.property.symm
    have hFirstRail : V(T.firstLeg.val) ∩ V(P 0) ⊆ {T.x} := fun _ h =>
      (T.cleanFirst _ h.1 (frame_ordinary (Fin.succ_ne_zero _) h.2)).resolve_right
        (fun e => hzOff (e ▸ h.2))
    have hFirstBar : V(T.firstLeg.val) ∩ S.Ω.bar ⊆ {z} := fun _ h =>
      (T.cleanFirst _ h.1 (frame_bar T.firstLeg.property.le h.1 h.2)).resolve_left
        (fun e => hXB (e ▸ h.2))
    have hFirstOrd (i : Fin 6) (hi : i ≠ 0) (hi₁ : i ≠ 1) :
        Disjoint V(T.firstLeg.val) V(L.path i) := by
      refine Set.disjoint_left.mpr fun y hy hiY => ?_
      rcases T.cleanFirst y hy (frame_ordinary hi hiY) with e | e
      · exact Set.disjoint_left.mp (L.disjoint hi₁.symm) hX (e ▸ hiY)
      · obtain ⟨l,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
        exact hzOrd l (e ▸ hiY)
    exact L.no_outer_tunnel_with_adjacent_stub_after_deletion hno hone hv hChoice hJump
      T.leftSection.property T.middleSection.property T.rightSection.property
      T.meetPrefix T.meetSuffix T.disjointEnds T.trunk.property hFirst hB hTrunk
      hFirstRail hBR T.trunkFirst.symm hBT T.firstInside T.secondInside hFirstBar hBbar
      hFirstOrd hBord hBco hzOld hBorder
  obtain ⟨r,hr,hz'⟩ : ∃ r : Fin 5, r.val + 1 = j.val ∧
      (z ∈ V(P r) ∨ z ∈ U.Ω.interval (u r) (u j) ∪ U.Ω.interval (t j) (t r)) :=
    (strip_attachment_before hp ho hz hzOff).resolve_left (fun h => hj₀ (Fin.ext h.1))
  have hjr : j ≠ r := fun e => (by omega : j.val ≠ r.val) (congrArg Fin.val e)
  obtain ⟨A,a,hA,hAR,hAT,hAbar,hAord,hAco,hAend,_⟩ := L.prepare_vertex_tunnel_leg v hp hjr
    T.firstLeg.property T.cleanFirst T.cleanTrunk T.trunkFirst.symm hX hP hQ hXB hzOff
    (loc_before hr hz').1 (loc_before hr hz').2
  have hAorder := before_order hz' hAend
  have hFirstSide : a ∈ S.Ω.interval (t j) (u j) :=
    L.before_tunnel_foot (Fin.succ_ne_zero r) (by change r.val + 1 < j.val + 1; omega) hAorder
  have hSecondSide : b ∈ S.Ω.interval (u j) (t j) :=
    L.after_tunnel_foot (Fin.succ_ne_zero j) (by change j.val + 1 < s.val + 1; omega) hBorder
  have hab : a ≠ b := fun e => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _)
    hFirstSide (e.symm ▸ hSecondSide)
  have hleft : 1 < j.succ := by
    have h₀ : j.val ≠ 0 := fun e => hj₀ (Fin.ext e)
    change 1 < j.val + 1
    omega
  have hright : j.succ < Fin.last 5 := by
    have h₄ : j.val ≠ 4 := fun e => hj₄ (Fin.ext e)
    have := j.isLt
    change j.val + 1 < 5
    omega
  exact L.no_middle_tunnel_with_adjacent_stubs_after_deletion hno hv hJump hleft hright
    (r := r.succ) (s := s.succ) (by change r.val + 1 + 1 = j.val + 1; omega)
    (by change s.val + 1 = j.val + 1 + 1; omega)
    T.leftSection.property T.middleSection.property T.rightSection.property
    T.meetPrefix T.meetSuffix T.disjointEnds T.trunk.property hA.symm hB hTrunk hAR hBR
    hAT hBT T.firstInside T.secondInside hAbar hBbar hAord hBord (coterminal_swap hAco) hBco
    hab hAorder hBorder

end Paper2.ExtKNTW18Leaps
