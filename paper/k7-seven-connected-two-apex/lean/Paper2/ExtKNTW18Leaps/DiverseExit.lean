module

public import Paper2.ExtKNTW18Leaps.TerminalExchange
public import Paper2.ExtKNTW18Leaps.Exposure
import GraphMinor.GM09.Section2c
import GraphMinor.GM09.Section3c
import GraphMinor.GM09.Section11b

@[expose] public section

namespace Paper2.ExtKNTW18Leaps

open Set Graph GraphMinor.GM09 GraphMinor.Surface Paper2.ExtKNTW18

variable {V E : Type} {S : Society V E} {k : ℕ} {L : Leap S k}

theorem Leap.CircuitFrame.isDiverse (F : L.CircuitFrame) (hC : 4 ≤ V(F.cycle).ncard) :
    L.IsDiverse := by
  have hF : V(F.cycle) ∩ L.ordinaryFrame ⊆ {F.tip 0, F.tip 1, F.tip 2} := by
    intro z hz
    obtain ⟨i, rfl⟩ := F.cycle_contact hz
    fin_cases i <;> simp
  exact ⟨F.cycle, F.spoke 0, F.spoke 1, F.spoke 2, F.tip 0, F.tip 1, F.tip 2, F.root 2,
    F.circuit, hC, hF, F.root_zero ▸ F.path 0, F.root_one ▸ F.path 1, F.path 2, F.root_two,
    F.disjoint (by decide), F.disjoint (by decide), F.disjoint (by decide)⟩

/-- The final construction of KNTW Lemma 4.16. The two disjoint circuit
arcs enable a crossing-bump rerouting and a bridge between the extreme
ordinary bumps. Only the section of the third spoke from the circuit
to the bridge is used, so its middle-region root is avoided. -/
theorem Leap.CircuitFrame.Arcs.obstruction_of_bridge_to_third_spoke_at_inner_bump
    {F : L.CircuitFrame} (A : F.Arcs) {j l : Fin (k + 1)}
    (h₁ : (0 : Fin (k + 1)) < 1) (hj : 1 < j) (hjl : j < l)
    {B D Q : Graph V E} {c x a b : V}
    (hB : IsGraphPathWithEnds F.cycle B c (F.tip 2))
    (hAB : Disjoint V(A.crossing) V(B)) (hD : F.Ray D c x)
    (hQ : IsGraphPathWithEnds S.G Q a b) (ha : a ∈ V(L.path l))
    (hb : b ∈ V(F.spoke 2)) (hb₀ : b = F.root 2 → b = a)
    (hQi : Disjoint (V(Q) \ {a, b}) (L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i))) :
    HasSocietyObstruction S := by
  obtain ⟨M, _, hP₀, hpaths⟩ := A.exists_crossing_reroute
  let W := V(F.spoke 0) ∪ V(A.crossing) ∪ V(F.spoke 1)
  have hPW : V(M.path 0) = W := by rw [hP₀, A.crossingBump_vertices]
  have hA := A.crossing_path
  have hOrd {i : Fin (k + 1)} (hi : i ≠ 0) : V(L.path i) ⊆ L.ordinaryFrame :=
    fun _ hv => Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hv⟩)
  obtain ⟨U, T, _, hTS, hU, hT, _, hUT, _⟩ := (F.path 2).1.exists_split_at hb

  have hTF : V(T) ∩ L.ordinaryFrame ⊆ {a} := by
    rintro z ⟨hz, hf⟩
    have he := (F.path 2).eq_left_of_mem_X (hTS.vertexSet_mono hz) hf
    have hed : z ∈ ({b} : Set V) := hUT ▸ ⟨he.symm ▸ hU.left_mem, hz⟩
    exact hed.trans (hb₀ (hed.symm.trans he))

  have hBF : V(B) ∩ L.ordinaryFrame ⊆ {a} := by
    rintro z ⟨hz, hf⟩
    obtain ⟨i, rfl⟩ := F.cycle_contact ⟨hB.le.vertexSet_mono hz, hf⟩
    fin_cases i
    · exact (Set.disjoint_left.mp hAB hA.left_mem hz).elim
    · exact (Set.disjoint_left.mp hAB hA.right_mem hz).elim
    · exact hTF ⟨hT.right_mem, hf⟩
  have hDW : Disjoint V(D) W := by
    refine (hD.disjoint 0 |>.union_right ?_).union_right (hD.disjoint 1)
    exact Set.disjoint_left.mpr fun z hz hv => Set.disjoint_left.mp hAB hv
      ((hD.path.eq_left_of_mem_X hz (hA.le.vertexSet_mono hv)).symm ▸ hB.left_mem)
  have hBW : Disjoint V(B) W := by
    have avoid {i : Fin 3} (htip : F.tip i ∈ V(A.crossing)) : Disjoint V(B) V(F.spoke i) :=
      Set.disjoint_left.mpr fun z hz hp => Set.disjoint_left.mp hAB
        ((F.path i).eq_right_of_mem_Y hp (hB.le.vertexSet_mono hz) ▸ htip : z ∈ V(A.crossing)) hz
    exact (avoid hA.left_mem |>.union_right hAB.symm).union_right (avoid hA.right_mem)
  have hTW : Disjoint V(T) W := by
    refine ((F.disjoint (by decide : (2 : Fin 3) ≠ 0)).mono_left hTS.vertexSet_mono
      |>.union_right ?_).union_right ((F.disjoint (by decide : (2 : Fin 3) ≠ 1)).mono_left hTS.vertexSet_mono)
    exact Set.disjoint_left.mpr fun z hz hv => Set.disjoint_left.mp hAB hv
      (((F.path 2).eq_right_of_mem_Y (hTS.vertexSet_mono hz) (hA.le.vertexSet_mono hv)).symm ▸ hB.right_mem)
  have hQW : Disjoint V(Q) W := by
    refine Set.disjoint_left.mpr fun z hz hw => ?_
    by_cases he : z ∈ ({a, b} : Set V)
    · rcases he with rfl | rfl
      · have hne := (h₁.trans (hj.trans hjl)).ne
        exact Set.disjoint_left.mp (M.disjoint hne) (hPW.symm ▸ hw) (hpaths _ hne.symm ▸ ha)
      · exact Set.disjoint_left.mp hTW hT.left_mem hw
    · apply Set.disjoint_left.mp hQi ⟨hz, he⟩
      rcases hw with (hw | hw) | hw
      · exact Or.inr (mem_iUnion.mpr ⟨0, hw⟩)
      · exact Or.inl (Or.inr (hA.le.vertexSet_mono hw))
      · exact Or.inr (mem_iUnion.mpr ⟨1, hw⟩)
  have hDhit : V(D) ∩ L.ordinaryFrame ⊆ {x} := fun _ hz =>
    hD.path.eq_right_of_mem_Y hz.1 hz.2
  have hQhit : V(Q) ∩ L.ordinaryFrame ⊆ {a} := by
    intro z hz
    by_contra hn
    have hnot : z ≠ b := by
      rintro rfl
      exact hn (hTF ⟨hT.left_mem, hz.2⟩)
    exact Set.disjoint_left.mp hQi ⟨hz.1, fun h => h.elim hn hnot⟩ (Or.inl (Or.inl hz.2))
  have hit : (V(D) ∪ V(B) ∪ V(T) ∪ V(Q)) ∩ L.ordinaryFrame ⊆ {x, a} := by
    rintro z ⟨((hz | hz) | hz) | hz, hf⟩
    · exact Or.inl (hDhit ⟨hz, hf⟩)
    · exact Or.inr (hBF ⟨hz, hf⟩)
    · exact Or.inr (hTF ⟨hz, hf⟩)
    · exact Or.inr (hQhit ⟨hz, hf⟩)
  have h₁ₖ := hj.trans hjl
  have hx := hD.outside
  refine M.obstruction_of_circuit_exit h₁ hj hjl hD.path.1.symm (hB.mono F.circuit.1)
    (hT.symm.mono (F.path 2).1.le) hQ.symm (hpaths _ h₁.ne' ▸ hx)
    (hpaths _ (h₁.trans h₁ₖ).ne' ▸ ha) ?_ ?_ ?_
    (fun _ hz => hit ⟨hz.1, Or.inl hz.2⟩)
  · rw [hpaths _ (h₁.trans hj).ne', hPW]
    refine (((hDW.union_left hBW).union_left hTW).union_left hQW).union_right ?_
    refine Set.disjoint_left.mpr fun z hz hv => ?_
    rcases hit ⟨hz, hOrd (h₁.trans hj).ne' hv⟩ with rfl | rfl
    · exact Set.disjoint_left.mp (L.disjoint hj.ne) hx hv
    · exact Set.disjoint_left.mp (L.disjoint hjl.ne.symm) ha hv
  · rw [hpaths _ h₁.ne']
    intro z hz
    exact (hit ⟨hz.1, hOrd h₁.ne' hz.2⟩).resolve_right
      (fun e => Set.disjoint_left.mp (L.disjoint h₁ₖ.ne) hz.2 (e.symm ▸ ha))
  · rw [hpaths _ (h₁.trans h₁ₖ).ne']
    intro z hz
    exact (hit ⟨hz.1, hOrd (h₁.trans h₁ₖ).ne' hz.2⟩).resolve_left
      (fun e => Set.disjoint_left.mp (L.disjoint h₁ₖ.ne.symm) hz.2 (e.symm ▸ hx))

/-- The final construction of KNTW Lemma 4.16 when the first bridge
starts on the innermost bump and reaches the third spoke above its root. -/
theorem Leap.CircuitFrame.Arcs.obstruction_of_bridge_to_third_spoke
    {F : L.CircuitFrame} (A : F.Arcs) {j : Fin (k + 1)}
    (h₁ : (0 : Fin (k + 1)) < 1) (hj : 1 < j) (hjk : j < Fin.last k)
    {B D Q : Graph V E} {c x a b : V}
    (hB : IsGraphPathWithEnds F.cycle B c (F.tip 2))
    (hAB : Disjoint V(A.crossing) V(B)) (hD : F.Ray D c x)
    (hQ : IsGraphPathWithEnds S.G Q a b) (ha : a ∈ V(L.path (Fin.last k)))
    (hb : b ∈ V(F.spoke 2)) (hb₀ : b ≠ F.root 2)
    (hQi : Disjoint (V(Q) \ {a, b}) (L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i))) :
    HasSocietyObstruction S :=
  A.obstruction_of_bridge_to_third_spoke_at_inner_bump h₁ hj hjk hB hAB hD hQ ha hb
    (fun h => (hb₀ h).elim) hQi

/-- An exterior ray and the third spoke cannot join two ordinary bumps
that are separated by a retained bump. -/
theorem Leap.CircuitFrame.third_root_avoids_later_bumps
    {F : L.CircuitFrame} (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S)
    {j l : Fin (k + 1)} (hj : 1 < j) (hjl : j < l)
    {D : Graph V E} {c x : V} (hD : F.Ray D c x) :
    F.root 2 ∉ V(L.path l) := by
  intro hr
  obtain ⟨A⟩ := F.exists_arcs
  obtain ⟨B, hB, hAB⟩ := A.outside_ray_to_third_tip hk hno hD
  let W : GraphWalk S.G (F.root 2) (F.root 2) :=
    .nil ((F.path 2).1.le.vertexSet_mono (F.path 2).1.left_mem)
  have hW : W.IsSimple := List.nodup_singleton _
  have hV : V(walkSubgraph W) = {F.root 2} := by
    rw [vertexSet_walkSubgraph]
    exact Set.ext (by simp [W])
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    change 0 < 1 % (k + 1)
    rw [Nat.mod_eq_of_lt (by omega)]
    decide
  exact hno (A.obstruction_of_bridge_to_third_spoke_at_inner_bump h₁ hj hjl hB hAB.symm hD
    (isGraphPathWithEnds_walkSubgraph hW) hr (F.path 2).1.left_mem (fun h => h) (by
      rw [hV]
      simp))

/-- A first bridge from the middle region cannot reach one of the
crossing spokes. The complementary attachment from the other
crossing spoke to the third root is disjoint from that bridge. -/
theorem Leap.CircuitFrame.Arcs.no_middle_bridge_to_crossing_spoke
    {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S)
    (hzero : L.path 0 = A.crossingBump)
    {Q : Graph V E} {a b : V} (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : L.MiddleContact 1 (Fin.last k) a) (haOrd : a ∈ L.ordinaryFrame)
    (haS : ∀ i, a ∉ V(F.spoke i)) (haRoot : a ≠ F.root 2)
    (hQi : Disjoint (V(Q) \ {a, b}) (L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i)))
    (hb : b ∈ V(F.spoke 0) ∨ b ∈ V(F.spoke 1))
    (hreserve : 4 ≤ k ∨ ∃ j, 1 < j ∧ j < Fin.last k ∧
      a ∉ V(L.path j) ∧ F.root 2 ∉ V(L.path j)) : False := by
  have frame_split : L.frame ⊆ L.ordinaryFrame ∪ V(A.crossingBump) := by
    rintro z (hz | h)
    · exact Or.inl (Or.inl hz)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp h
      rcases eq_or_ne i 0 with rfl | hn
      · exact Or.inr (hzero ▸ hi)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hn⟩, hi⟩))
  have hspan : L.frame ⊆ L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i) := by
    apply frame_split.trans
    rw [A.crossingBump_vertices]
    rintro z (h | (h | h) | h)
    · exact Or.inl (Or.inl h)
    · exact Or.inr (mem_iUnion.mpr ⟨0, h⟩)
    · exact Or.inl (Or.inr (A.crossing_path.le.vertexSet_mono h))
    · exact Or.inr (mem_iUnion.mpr ⟨1, h⟩)
  have use {H C : Graph V E} {i j : Fin 3}
      (hb : b ∈ V(F.spoke i)) (hj : F.tip j ∈ V(L.path 0))
      (hi : V(F.spoke i) ⊆ V(L.path 0))
      (hC : C ≤ F.cycle) (hc : F.tip i ∉ V(C)) (h₂ : i ≠ 2)
      (hH : IsGraphPathWithEnds S.G H (F.tip j) (F.root 2))
      (hHV : V(H) ⊆ V(C) ∪ V(F.spoke 2))
      (hHF : V(H) ∩ (L.ordinaryFrame ∪ V(A.crossingBump)) ⊆ {F.tip j, F.root 2}) : False := by
    have hQH : Disjoint V(Q) V(H) := by
      refine disjoint_left.mpr fun z hz hw => ?_
      by_cases hzA : z = a
      · rcases hHF ⟨hw, Or.inl (hzA.symm ▸ haOrd)⟩ with e | e
        · exact haS j ((hzA.symm.trans e).symm ▸ (F.path j).1.right_mem)
        · exact haRoot (hzA.symm.trans e)
      by_cases hzB : z = b
      · rcases hHV hw with h | h
        · exact hc (((F.path i).eq_right_of_mem_Y (hzB.symm ▸ hb) (hC.vertexSet_mono h)) ▸ h)
        · exact disjoint_left.mp (F.disjoint h₂) (hzB.symm ▸ hb) h
      · apply disjoint_left.mp hQi ⟨hz, fun h => h.elim hzA hzB⟩
        exact (hHV hw).elim (fun h => Or.inl (Or.inr (hC.vertexSet_mono h)))
          (fun h => Or.inr (mem_iUnion.mpr ⟨2, h⟩))
    have hH' : Disjoint (V(H) \ {F.tip j, F.root 2}) L.frame :=
      disjoint_left.mpr fun _ hz hf => hz.2 (hHF ⟨hz.1, frame_split hf⟩)
    have hQ' : Disjoint (V(Q) \ {b, a}) L.frame := by
      rw [pair_comm]
      exact hQi.mono_right hspan
    rcases hreserve with h₄ | ⟨t, h₁t, htk, hat, hrt⟩
    · exact L.not_disjoint_central_contacts h₄ hno (hi hb) hj hQ.symm hH hQ' hH'
        ha F.root_two hQH
    · exact L.not_disjoint_central_contacts_of_retained_bump hk hno (hi hb) hj hQ.symm hH hQ' hH'
        ha F.root_two h₁t htk hat hrt hQH
  have h₀ : V(F.spoke 0) ⊆ V(L.path 0) := by
    rw [hzero, A.crossingBump_vertices]
    exact fun _ h => Or.inl (Or.inl h)
  have h₁ : V(F.spoke 1) ⊆ V(L.path 0) := by
    rw [hzero, A.crossingBump_vertices]
    exact subset_union_right
  rcases hb with h | h
  · obtain ⟨H, hH, hHV, hHF⟩ := A.rightAttachment
    exact use h (h₁ (F.path 1).1.right_mem) h₀ A.right_path.le A.first_tip_not_mem_right
      (by decide) hH hHV hHF
  · obtain ⟨H, hH, hHV, hHF⟩ := A.leftAttachment
    exact use h (h₀ (F.path 0).1.right_mem) h₁ A.left_path.le A.second_tip_not_mem_left
      (by decide) hH hHV hHF

/-- Claims (10) and the final contradiction of KNTW Lemma 4.16.
The first bridge starts on the innermost bump. If it ends on the second
spoke, the next bridge must go from that spoke to the outermost bump. -/
theorem Leap.CircuitFrame.Arcs.no_forward_bridges_at_extremes
    {F : L.CircuitFrame} (A : F.Arcs) (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S)
    {j : Fin (k + 1)} (hj : 1 < j) (hjk : j < Fin.last k)
    {D Q : Graph V E} {c x a b : V}
    (hD : F.Ray D c x) (hQ : IsGraphPathWithEnds S.G Q a b)
    (ha : a ∈ V(L.path (Fin.last k))) (hb₀ : b ≠ F.root 2)
    (hQi : Disjoint (V(Q) \ {a, b}) (L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i)))
    (hb : b ∈ V(L.path 1) ∪ V(F.spoke 0) ∪ V(F.spoke 1) ∪ V(F.spoke 2))
    (hnext : b ∈ V(F.spoke 1) → ∃ (T : Graph V E) (p q : V),
      IsGraphPathWithEnds S.G T p q ∧ p ∈ V(F.spoke 1) ∧ q ∈ V(L.path 1) ∧
      Disjoint (V(T) \ {p, q}) (L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i))) :
    False := by
  have h₁ : (0 : Fin (k + 1)) < 1 := by
    have hv : (1 : Fin (k + 1)).val = 1 := by
      change 1 % (k + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    change 0 < (1 : Fin (k + 1)).val
    omega
  obtain ⟨M, hfeet, hcross, hpaths⟩ := A.exists_crossing_reroute
  obtain ⟨X, hX, hXs, hXi⟩ := A.leftAttachment
  obtain ⟨Y, hY, hYs, hYi⟩ := A.rightAttachment
  let span := L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i)
  have hM : M.frame ⊆ L.ordinaryFrame ∪ V(A.crossingBump) := by
    rintro z (h | h)
    · exact Or.inl (Or.inl h)
    · obtain ⟨i, hp⟩ := mem_iUnion.mp h
      rcases eq_or_ne i 0 with rfl | hi
      · exact Or.inr (hcross ▸ hp)
      · exact Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨i, hi⟩, hpaths i hi ▸ hp⟩))
  have hspan : L.ordinaryFrame ∪ V(A.crossingBump) ⊆ span := by
    intro v hv
    rw [A.crossingBump_vertices] at hv
    rcases hv with hv | (hv | hv) | hv
    · exact Or.inl (Or.inl hv)
    · exact Or.inr (mem_iUnion.mpr ⟨0, hv⟩)
    · exact Or.inl (Or.inr (A.crossing_path.le.vertexSet_mono hv))
    · exact Or.inr (mem_iUnion.mpr ⟨1, hv⟩)
  have clean {P : Graph V E} {u v : V}
      (h : V(P) ∩ (L.ordinaryFrame ∪ V(A.crossingBump)) ⊆ {u, v}) :
      Disjoint (V(P) \ {u, v}) M.frame :=
    Set.disjoint_left.mpr fun _ hz hf => hz.2 (h ⟨hz.1, hM hf⟩)
  have disj {P H T : Graph V E} {u v : V}
      (hP : Disjoint (V(P) \ {u, v}) span) (hH : V(H) ⊆ V(T) ∪ V(F.spoke 2))
      (hT : T ≤ F.cycle) : Disjoint (V(P) \ {u, v}) V(H) := by
    exact hP.mono_right (hH.trans (fun _ hz => hz.elim
      (fun ht => Or.inl (Or.inr (hT.vertexSet_mono ht))) (fun hs => Or.inr (mem_iUnion.mpr ⟨2, hs⟩))))
  have hArc := A.crossing_path.le.trans F.circuit.1
  have hS₀ := (F.path 0).1.le
  have hS₁ := (F.path 1).1.le
  have hs₀ : F.spoke 0 ≤ M.path 0 := by
    rw [hcross]
    exact (le_subgraphUnion_left hS₀ hArc).trans (le_subgraphUnion_left (subgraphUnion_le hS₀ hArc) hS₁)
  have hs₁ : F.spoke 1 ≤ M.path 0 := by
    rw [hcross]
    exact le_subgraphUnion_right (subgraphUnion_le hS₀ hArc) hS₁
  have hroot₀ : F.root 0 = M.left 0 := F.root_zero.trans (congrFun hfeet _).symm
  have hroot₁ : F.root 1 = M.right 0 := F.root_one.trans (congrFun hfeet _).symm
  have hR₀ : IsGraphPathWithEnds (M.path 0) (F.spoke 0) (M.left 0) (F.tip 0) := by
    rw [← hroot₀]
    obtain ⟨_, W, hW, hV, hE⟩ := (F.path 0).1
    exact ⟨hs₀, W, hW, hV, hE⟩
  have hR₁ : IsGraphPathWithEnds (M.path 0) (F.spoke 1) (M.right 0) (F.tip 1) := by
    rw [← hroot₁]
    obtain ⟨_, W, hW, hV, hE⟩ := (F.path 1).1
    exact ⟨hs₁, W, hW, hV, hE⟩
  have hw : M.MiddleContact 1 (Fin.last k) (F.root 2) := by
    rcases F.root_two with h | ⟨i, hi, hil, hz⟩
    · exact Or.inl (by simpa only [Leap.middleBoundary, Leap.left, Leap.right, hfeet] using h)
    · exact Or.inr ⟨i, hi, hil, hpaths i (h₁.trans hi).ne' ▸ hz⟩
  have hbM : b ∈ V(M.path 1) ∪ V(F.spoke 0) ∪ V(F.spoke 1) ∪ V(F.spoke 2) := hpaths _ h₁.ne' ▸ hb
  have hb₂ : b ∈ V(F.spoke 2) := M.first_forward_meets_third_spoke hk hno hR₀ hR₁
    (F.disjoint (by decide)) hX hY hw (clean hXi) (clean hYi) hQ
    (hpaths _ (h₁.trans (hj.trans hjk)).ne' ▸ ha) (hQi.mono_right (hM.trans hspan))
    (disj hQi hYs A.right_path.le) hbM (fun hb₁ => by
      obtain ⟨T, p, q, hT, hp, hq, hTi⟩ := hnext hb₁
      exact ⟨T, p, q, hT, hp, hpaths _ h₁.ne' ▸ hq, hTi.mono_right (hM.trans hspan),
        disj hTi hXs A.left_path.le⟩)
  obtain ⟨B, hB, hd⟩ := A.outside_ray_to_third_tip hk hno hD
  exact hno (A.obstruction_of_bridge_to_third_spoke h₁ hj hjk hB hd.symm hD hQ ha hb₂ hb₀ hQi)

/-- An augmentation is impossible once its unused source lies on the
innermost bump, its unused target lies on the outermost bump, and no
bridge has both ends among the three circuit spokes. -/
theorem Leap.CircuitFrame.RayPair.no_chain_of_extreme_terminals
    {F : L.CircuitFrame} (R : F.RayPair) (hk : 3 ≤ k) (hno : ¬ HasSocietyObstruction S)
    {Λ : OrderedLinkage S.G L.augmentationSources R.targets 5}
    (hΛ : ∀ i, range (Λ.vertex i) = V(R.paths i))
    {x y : V} {l : List (V × V)} (hl : Λ.BridgeChain x y l)
    (hx : x ∈ V(L.path (Fin.last k))) (hy : y ∈ V(L.path 1))
    (hends : ∀ t ∈ l, ∀ i j : Fin 3, t.1 ∈ V(F.spoke i) → t.2 ∉ V(F.spoke j)) :
    False := by
  have h₁ : (1 : Fin (k + 1)).val = 1 := by
    change 1 % (k + 1) = 1
    exact Nat.mod_eq_of_lt (by omega)
  have h₂ : (2 : Fin (k + 1)).val = 2 := by
    change 2 % (k + 1) = 2
    exact Nat.mod_eq_of_lt (by omega)
  have h₁₂ : (1 : Fin (k + 1)) < 2 := by change (1 : Fin (k + 1)).val < _; omega
  have h₂k : (2 : Fin (k + 1)) < Fin.last k := by change (2 : Fin (k + 1)).val < k; omega
  obtain ⟨A⟩ := F.exists_arcs
  have hcover := R.covers_circuit_frame hΛ
  have clean {Q : Graph V E} {a b : V}
      (h : ∀ v ∈ V(Q), v ≠ a → v ≠ b → v ∉ Λ.frame) :
      Disjoint (V(Q) \ {a, b}) (L.ordinaryFrame ∪ V(F.cycle) ∪ ⋃ i, V(F.spoke i)) :=
    Set.disjoint_left.mpr fun v hv hf => h v hv.1 (fun e => hv.2 (Or.inl e))
      (fun e => hv.2 (Or.inr e)) (hcover hf)
  have placed {v w : V} (h : Λ.Back v w) :
      v ∈ V(L.path 1) ∪ V(F.spoke 0) ∪ V(F.spoke 1) ∪ V(F.spoke 2) ∧
      v ∉ L.augmentationSources := by
    obtain ⟨i, p, q, hpq, rfl, _⟩ := h
    have hv : Λ.vertex i q ∈ V(R.paths i) := hΛ i ▸ mem_range_self q
    refine ⟨?_, fun h => (not_lt_of_ge (Fin.zero_le p)) (((Λ.mem_source _ _).mp h) ▸ hpq)⟩
    fin_cases i
    · exact Or.inl (Or.inl (Or.inr hv))
    · exact Or.inl (Or.inr hv)
    · exact Or.inr hv
    · exact Or.inl (Or.inl (Or.inl (R.left_path.le.vertexSet_mono hv)))
    · exact Or.inl (Or.inl (Or.inl (R.right_path.le.vertexSet_mono hv)))
  rcases l with _ | ⟨⟨a, b⟩, l⟩
  · simpa using hl.first
  have ha : a = x := by simpa using hl.first
  subst a
  obtain ⟨Q, hQ, hQi⟩ := hl.paths (x, b) (by simp)
  have hr : F.root 2 ∈ L.augmentationSources := (R.fromTo hk 2).left_mem_X
  rcases l with _ | ⟨⟨c, d⟩, l⟩
  · have hb : b = y := by simpa using hl.last
    subst b
    apply A.no_forward_bridges_at_extremes hk hno h₁₂ h₂k R.left_ray hQ hx
      (fun e => Set.disjoint_left.mp (F.spoke_disjoint_outside hk 2) (F.path 2).1.left_mem (e ▸ hy))
      (clean hQi) (Or.inl (Or.inl (Or.inl hy)))
    exact fun hc => (Set.disjoint_left.mp (F.spoke_disjoint_outside hk 1) hc hy).elim
  have hb : Λ.Back b c := (List.isChain_cons_cons.mp hl.backwards).1
  obtain ⟨hbpos, hbs⟩ := placed hb
  apply A.no_forward_bridges_at_extremes hk hno h₁₂ h₂k R.left_ray hQ hx
    (fun e => hbs ((show b = F.root 2 from e).symm ▸ hr))
    (clean hQi) hbpos
  intro hb₁
  have hc₁ : c ∈ V(F.spoke 1) := by
    obtain ⟨i, p, q, _, rfl, rfl⟩ := hb
    have hi : i = 1 := by
      by_contra hn
      exact Set.disjoint_left.mp (R.disjoint hk hn) (hΛ i ▸ mem_range_self q) hb₁
    subst i
    exact hΛ 1 ▸ mem_range_self p
  have hm : (c, d) ∈ (x, b) :: (c, d) :: l := by simp
  obtain ⟨T, hT, hTi⟩ := hl.paths (c, d) hm
  refine ⟨T, c, d, hT, hc₁, ?_, clean hTi⟩
  have hrestrict (j : Fin 3) := hends (c, d) hm 1 j hc₁
  rcases l with _ | ⟨⟨p, q⟩, l⟩
  · have he : d = y := by simpa using hl.last
    exact he.symm ▸ hy
  · have hd : Λ.Back d p := (List.isChain_cons_cons.mp (List.isChain_cons_cons.mp hl.backwards).2).1
    rcases (placed hd).1 with ((h | h) | h) | h
    · exact h
    · exact (hrestrict 0 h).elim
    · exact (hrestrict 1 h).elim
    · exact (hrestrict 2 h).elim

end Paper2.ExtKNTW18Leaps
