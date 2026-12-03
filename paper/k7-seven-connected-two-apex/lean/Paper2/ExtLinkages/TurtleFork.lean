module

public import Paper2.ExtLinkages.CuffChord
public import Paper2.ExtLinkages.LargeSocietyMinors

/-! A chord through the two arms of a turtle fork changes the boundary
so that the remaining paths give a triple cross or a gridlet. -/

@[expose] public section

namespace Paper2.ExtLinkages

open Set Graph SimpleGraph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

private theorem clockwise_tail_pairs {V : Type} {Ω : CyclicPerm V} {x : V} {L : List V}
    (h : Ω.IsClockwiseSeq (x :: L)) : L.Pairwise (Ω.IsClockwise3 x) := by
  refine List.pairwise_iff_getElem.mpr ?_
  intro i j hi hj hij
  exact (Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := i + 1) (i₃ := j + 1)
    (by omega) (by omega) (by simpa)).2

private theorem clockwise_cons_of_tail_pairs {V : Type} {Ω : CyclicPerm V} {x : V} {L : List V}
    (hn : (x :: L).Nodup) (hm : ∀ v ∈ x :: L, v ∈ Ω.bar)
    (h : L.Pairwise (Ω.IsClockwise3 x)) : Ω.IsClockwiseSeq (x :: L) := by
  let X : Set V := {v | v ∈ x :: L}
  have hx : x ∈ X := by simp [X]
  obtain ⟨M, _, hM, h₀, hc⟩ := Ω.exists_isClockwiseSeq_of_subset_bar (fun v hv => hm v hv) hx
  rcases M with _ | ⟨z, K⟩
  · have he : x ∈ {v | v ∈ ([] : List V)} := by rw [hM]; exact hx
    exact (List.not_mem_nil he).elim
  have hz : z = x := h₀ (by simp)
  subst z
  have hp : List.Perm (x :: L) (x :: K) := (List.perm_ext_iff_of_nodup hn hc.1).mpr (fun v =>
    show v ∈ X ↔ v ∈ {w | w ∈ x :: K} from Iff.of_eq (congrArg (v ∈ ·) hM.symm))
  have he := List.Perm.eq_of_pairwise (fun _ _ _ _ huv hvu => by
    obtain ⟨hxu, hxv, huv', hx, hu, hv, _⟩ := Ω.isClockwise3_iff.mp huv
    rcases Ω.isClockwise3_trichotomy hx hu hv hxu hxv huv' with ha | ha
    · exact (ha.2 hvu).elim
    · exact (ha.2 huv).elim) h (clockwise_tail_pairs hc) hp.cons_inv
  exact he.symm ▸ hc

private theorem chord_retains_outer_order {V E : Type} {N : Neighborhood V E} {D : Presentation N}
    {Q : Graph V E} {x y z : V} (B : CuffChordCut D Q x y) {L : List V}
    (h : N.Ω.IsClockwiseSeq (z :: L)) (hm : ∀ v ∈ z :: L, v ∈ B.retained.Ω.bar) :
    B.retained.Ω.IsClockwiseSeq (z :: L) := by
  refine clockwise_cons_of_tail_pairs h.1 hm ?_
  refine List.pairwise_iff_getElem.mpr ?_
  intro i j hi hj hij
  exact B.clockwise_common (hm z (by simp)) (hm _ (List.mem_cons_of_mem _ (List.getElem_mem hi)))
    (hm _ (List.mem_cons_of_mem _ (List.getElem_mem hj)))
    ((List.pairwise_iff_getElem.mp (clockwise_tail_pairs h)) i j hi hj hij)

private theorem chord_fork_outer_order {V E : Type} {N : Neighborhood V E} {D : Presentation N}
    {Q Q₁ Q₂ : Graph V E} {x y b w c z : V} (B : CuffChordCut D Q x y) {L : List V}
    (hQ : IsGraphPathWithEnds N.G Q x y)
    (hQ₁ : IsGraphPathWithEnds N.G Q₁ x w) (hQ₂ : IsGraphPathWithEnds N.G Q₂ w y)
    (h₁ : Q₁ ≤ Q) (h₂ : Q₂ ≤ Q) (hy₁ : y ∉ V(Q₁)) (hx₂ : x ∉ V(Q₂))
    (hb : b ∈ V(Q₁)) (hc : c ∈ V(Q₂)) (hbw : b ≠ w) (hwc : w ≠ c)
    (hzQ : z ∉ V(Q)) (h : N.Ω.IsClockwiseSeq (x :: y :: z :: L))
    (hm : ∀ v ∈ z :: L, v ∈ B.retained.Ω.bar) :
    B.retained.Ω.IsClockwiseSeq (b :: w :: c :: z :: L) := by
  let Ω := B.retained.Ω
  have hbarQ : V(Q) ⊆ Ω.bar := B.boundary_vertices ▸ subset_union_left
  have hxw : x ≠ w := fun he => hx₂ (he.symm ▸ hQ₂.left_mem)
  have hwy : w ≠ y := fun he => hy₁ (he ▸ hQ₁.right_mem)
  have hs : Ω.IsClockwiseSeq (x :: y :: z :: L) := chord_retains_outer_order B h (by
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hbarQ hQ.left_mem
    rcases List.mem_cons.mp hv with rfl | hv
    · exact hbarQ hQ.right_mem
    · exact hm _ hv)
  have hxyz : Ω.IsClockwise3 x y z := (Ω.mem_interval_of_lt hs (i₁ := 0) (i₂ := 1)
    (i₃ := 2) (by decide) (by decide) (by simp)).2
  have hxwy : Ω.IsClockwise3 x w y := B.clockwise_of_subchord le_rfl hQ
    (h₁.vertexSet_mono hQ₁.right_mem) hxw hwy hzQ hxyz
  have hw : w ∈ Ω.interval x y := ⟨⟨hbarQ (h₁.vertexSet_mono hQ₁.right_mem),
    by simp [hxw.symm, hwy]⟩, hxwy⟩
  have hs' : Ω.IsClockwiseSeq (x :: w :: y :: z :: L) :=
    insert_in_clockwise_gap (L := []) (R := z :: L) hs hw
  have hs'' : Ω.IsClockwiseSeq (b :: w :: y :: z :: L) := by
    by_cases hxb : x = b
    · exact hxb ▸ hs'
    have hxbw := B.clockwise_of_subchord h₁ hQ₁ hb hxb hbw hy₁ hxwy
    have hm : b ∈ Ω.interval x w := ⟨⟨hbarQ (h₁.vertexSet_mono hb),
      by simp [Ne.symm hxb, hbw]⟩, hxbw⟩
    have hs''' : Ω.IsClockwiseSeq (x :: b :: w :: y :: z :: L) :=
      insert_in_clockwise_gap (L := []) (R := y :: z :: L) hs' hm
    exact hs'''.sublist ((List.Sublist.refl _).cons x)
  by_cases hcy : c = y
  · exact hcy.symm ▸ hs''
  have hwcy := B.clockwise_of_subchord h₂ hQ₂ hc hwc hcy hx₂ (Ω.isClockwise3_rotate hxwy)
  have hcm : c ∈ Ω.interval w y := ⟨⟨hbarQ (h₂.vertexSet_mono hc),
    by simp [hwc.symm, hcy]⟩, hwcy⟩
  have hs''' : Ω.IsClockwiseSeq (b :: w :: c :: y :: z :: L) :=
    insert_in_clockwise_gap (L := [b]) (R := z :: L) hs'' hcm
  exact hs'''.sublist ((((List.Sublist.refl _).cons y).cons_cons c).cons_cons w |>.cons_cons b)

/-- Common outer toes off a chord lie in only one of its two original
boundary intervals, provided that the chord has an interior vertex. -/
theorem CuffChordCut.common_toes_do_not_straddle {V E : Type} {N : Neighborhood V E}
    {D : Presentation N} {Q : Graph V E} {x y w u v : V} (B : CuffChordCut D Q x y)
    (hQ : IsGraphPathWithEnds N.G Q x y) (hw : w ∈ V(Q)) (hxw : x ≠ w) (hwy : w ≠ y)
    (hu : u ∈ B.retained.Ω.bar) (hv : v ∈ B.retained.Ω.bar) (huQ : u ∉ V(Q)) (hvQ : v ∉ V(Q))
    (h₁ : N.Ω.IsClockwise3 x y u) (h₂ : N.Ω.IsClockwise3 y x v) : False := by
  let Ω := B.retained.Ω
  have hbar : V(Q) ⊆ Ω.bar := B.boundary_vertices ▸ subset_union_left
  have hx := hbar hQ.left_mem
  have hy := hbar hQ.right_mem
  have hxy := (N.Ω.isClockwise3_iff.mp h₁).1
  have ha := B.clockwise_of_subchord le_rfl hQ hw hxw hwy huQ (B.clockwise_common hx hy hu h₁)
  have hb := B.clockwise_of_subchord le_rfl hQ.symm hw hwy.symm hxw.symm hvQ
    (B.clockwise_common hy hx hv h₂)
  have hr := Ω.isClockwise3_rotate (Ω.isClockwise3_rotate hb)
  rcases Ω.isClockwise3_trichotomy hx (hbar hw) hy hxw hxy hwy with hh | hh
  · exact hh.2 hr
  · exact hh.2 ha

/-- The chord cut is independent of which end is named first. -/
def CuffChordCut.reverse {V E : Type} {N : Neighborhood V E} {D : Presentation N}
    {Q : Graph V E} {x y : V} (B : CuffChordCut D Q x y) : CuffChordCut D Q y x :=
  { B with arc_component := by rw [union_comm]; exact B.arc_component }

/-- For a chord joining opposite turtle legs, the other leg toes and
the body start determine one of the three gaps between successive leg
toes. The middle gap is oriented from the second leg to the first. -/
theorem CuffChordCut.turtle_fork_compatible_gap {V E : Type} {N : Neighborhood V E}
    {D : Presentation N} {Q : Graph V E} {x y w p q r s n a m z₀ z₁ : V}
    (B : CuffChordCut D Q x y) (hQ : IsGraphPathWithEnds N.G Q x y) (hw : w ∈ V(Q))
    (hxw : x ≠ w) (hwy : w ≠ y) (hQbar : V(Q) ∩ N.Ω.bar ⊆ {x, y})
    (ha : a ∈ B.retained.Ω.bar) (hz₀ : z₀ ∈ B.retained.Ω.bar)
    (h : N.Ω.IsClockwiseSeq [p, q, r, s, n, a, m])
    (h₀ : (x = p ∧ z₀ = r) ∨ (x = r ∧ z₀ = p))
    (h₁ : (y = q ∧ z₁ = s) ∨ (y = s ∧ z₁ = q)) :
    N.Ω.IsClockwiseSeq [x, y, z₀, z₁, n, a, m] ∨
    N.Ω.IsClockwiseSeq [y, x, z₁, a, z₀] ∨
    N.Ω.IsClockwiseSeq [x, y, n, a, m, z₀, z₁] := by
  rcases h₀ with ⟨hx, hzle⟩ | ⟨hx, hzle⟩ <;> rcases h₁ with ⟨hy, hzre⟩ | ⟨hy, hzre⟩ <;>
    subst x <;> subst y <;> subst z₀ <;> subst z₁
  · exact Or.inl h
  · have h₁ : N.Ω.IsClockwise3 p s a := (N.Ω.mem_interval_of_lt h (i₁ := 0) (i₂ := 3)
      (i₃ := 5) (by decide) (by decide) (by simp)).2
    have hr : N.Ω.IsClockwiseSeq [s, n, a, m, p, q, r] :=
      (show N.Ω.IsClockwiseSeq ([p, q, r] ++ [s, n, a, m]) from h).append_comm
    have h₂ : N.Ω.IsClockwise3 s p r := (N.Ω.mem_interval_of_lt hr (i₁ := 0) (i₂ := 4)
      (i₃ := 6) (by decide) (by decide) (by simp)).2
    have off {v : V} (hv : v ∈ N.Ω.bar) (hvp : v ≠ p) (hvs : v ≠ s) : v ∉ V(Q) := by
      intro hvQ
      rcases hQbar ⟨hvQ, hv⟩ with hv | hv
      · exact hvp hv
      · exact hvs hv
    have hna := N.Ω.isClockwise3_iff.mp h₁
    have hnr := N.Ω.isClockwise3_iff.mp h₂
    exact (B.common_toes_do_not_straddle hQ hw hxw hwy ha hz₀
      (off (h.2.1 _ (by simp)) hna.2.1.symm hna.2.2.1.symm)
      (off (h.2.1 _ (by simp)) hnr.2.2.1.symm hnr.2.1.symm) h₁ h₂).elim
  · have hr : N.Ω.IsClockwiseSeq [q, r, s, n, a, m, p] :=
      (show N.Ω.IsClockwiseSeq ([p] ++ [q, r, s, n, a, m]) from h).append_comm
    exact Or.inr (Or.inl (hr.sublist (by
      repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons | exact List.Sublist.slnil)))
  · exact Or.inr (Or.inr
      ((show N.Ω.IsClockwiseSeq ([p, q] ++ [r, s, n, a, m]) from h).append_comm))

/-- The portion of a target path left after removing a chord through a
turtle fork. Both an old boundary vertex and a vertex of the chord can
serve as its new ends. -/
structure TurtleForkTail {V E : Type} (S : Society V E) (N : Neighborhood V E)
    (Q : Graph V E) (a b : V) where
  path : Graph V E
  ends : IsGraphPathWithEnds S.G path a b
  leaves_rural : ¬ path ≤ N.G
  chord_inter : V(path) ∩ V(Q) ⊆ {a}
  boundary_inter : V(path) ∩ S.Ω.bar ⊆ {a, b}

/-- A vertex retained from the old boundary is marked on the new cuff. -/
theorem chord_old_toe_retained {V E : Type} {S S₀ T : Society V E}
    {N : Neighborhood V E} {D : Presentation N} {Q : Graph V E} {x y : V}
    (B : CuffChordCut D Q x y) (hO : S.IsComposition S₀ N) (hI : T.IsComposition S₀ B.retained)
    {z : V} (hz : z ∈ N.Ω.bar) (hT : z ∈ V(T.G)) : z ∈ B.retained.Ω.bar := by
  rw [B.boundary_vertices]
  refine Or.inr ⟨?_, hz⟩
  have hm : z ∈ V(S₀.G) ∪ V(B.retained.G) := hI.1.1.2.2.1 ▸ hT
  rcases hm with hm | hm
  · have h₀ : z ∈ S₀.Ω.bar := hO.2.2.2.symm ▸ ⟨hm, N.bar_subset hz⟩
    exact B.retained.bar₀_subset (hI.2.2.1.symm ▸ h₀)
  · exact hm

/-- A surviving tail lies entirely in the retained society. -/
theorem TurtleForkTail.retained_le {V E : Type} {S T : Society V E}
    {N : Neighborhood V E} {D : Presentation N} {Q : Graph V E} {x y a b : V}
    (P : TurtleForkTail S N Q a b) (B : CuffChordCut D Q x y)
    (hsep : IsGraphSeparation S.G T.G B.discarded) (hcut : V(T.G) ∩ V(B.discarded) = V(Q)) :
    P.path ≤ T.G :=
  path_le_left_of_chord_separation hsep P.ends.symm (hcut.symm ▸ P.chord_inter)
    (fun h => P.leaves_rural (h.trans B.separation.2.1))

private theorem TurtleForkTail.isBump {V E : Type} {S S₀ T : Society V E}
    {N : Neighborhood V E} {D : Presentation N} {Q : Graph V E} {x y a b : V}
    (P : TurtleForkTail S N Q a b) (B : CuffChordCut D Q x y)
    (hcomp : S.IsComposition S₀ N) (hTΩ : T.Ω = B.retained.Ω) (hP : P.path ≤ T.G)
    (ha : a ∈ B.retained.Ω.bar) (hb : b ∈ B.retained.Ω.bar) : IsBump T P.path a b := by
  have hne : a ≠ b := by
    rintro rfl
    obtain ⟨hv, he⟩ := P.ends.eq_of_same_ends
    apply P.leaves_rural
    refine (Compatible.of_le_le P.ends.le hcomp.1.1.2.1).le_iff.mpr ⟨?_, ?_⟩
    · rw [hv]
      exact singleton_subset_iff.mpr (B.separation.1.vertexSet_mono (B.retained.bar_subset ha))
    · rw [he]
      exact empty_subset _
  refine ⟨⟨⟨hP, P.ends.2⟩, hne, hTΩ.symm ▸ ha, hTΩ.symm ▸ hb⟩, ?_⟩
  rw [hTΩ, B.boundary_vertices]
  rintro z ⟨hz, hzQ | ⟨_, hzbar⟩⟩
  · exact Or.inl (P.chord_inter ⟨hz, hzQ⟩)
  · exact P.boundary_inter ⟨hz, hcomp.2.1 ▸ hzbar⟩

private theorem bump_reverse {V E : Type} {S : Society V E} {P : Graph V E} {u v : V}
    (h : IsBump S P u v) : IsBump S P v u := by
  refine ⟨⟨h.1.1.symm, h.1.2.1.symm, h.1.2.2.2, h.1.2.2.1⟩, ?_⟩
  rw [pair_comm]
  exact h.2

private theorem chord_retained_minor_toSimpleGraph {V E : Type} {T S : Society V E}
    (hle : T.G ≤ S.G) (hm : IsMinor (clique 6) T.G.toSimpleGraph) :
    IsMinor (clique 6) S.G.toSimpleGraph := by
  let h : T.G.toSimpleGraph →g S.G.toSimpleGraph :=
    ⟨fun v => ⟨v.val, hle.vertexSet_mono v.property⟩, fun ha => ⟨
      fun he => ha.1 (Subtype.ext (congrArg (fun v : V(S.G) => v.val) he)), ha.2.mono hle⟩⟩
  exact hm.trans ⟨MinorModel.ofHom h (fun _ _ he =>
    Subtype.ext (congrArg (fun v : V(S.G) => v.val) he))⟩

/-- After the fork's two far arms have been placed on a chord, the
three possible gaps between the old leg ends give a clique minor. -/
theorem turtle_fork_chord_minor_of_nested_society {L : ℕ}
    (hminor : ∀ {V E : Type} (S : Society V E), IsNestedSociety S L →
      (HasThreeCrossedPaths S ∨ HasGridlet S) → IsMinor (clique 6) S.G.toSimpleGraph) :
    ∀ {V E : Type} {S S₀ : Society V E} {N : Neighborhood V E}
      {D : Presentation N} {Q Q₁ Q₂ : Graph V E} {x y b w c a z₀ z₁ n₀ n₁ : V}
      (B : CuffChordCut D Q x y) (C : Fin L → Graph V E)
      (P₀ : TurtleForkTail S N Q b z₀) (P₁ : TurtleForkTail S N Q c z₁)
      (P₂ : TurtleForkTail S N Q w a) (P₃ : TurtleForkTail S N Q n₀ n₁),
      S.IsComposition S₀ N → IsClosedDisc B.retainedPresentation.Δ₀ →
      B.retained.IsNest B.retainedPresentation C → IsGraphPathWithEnds N.G Q x y →
      IsGraphPathWithEnds N.G Q₁ x w → IsGraphPathWithEnds N.G Q₂ w y → Q₁ ≤ Q → Q₂ ≤ Q →
      y ∉ V(Q₁) → x ∉ V(Q₂) → b ∈ V(Q₁) → c ∈ V(Q₂) → b ≠ w → w ≠ c →
      V(Q) ∩ N.Ω.bar ⊆ {x, y} →
      (Pairwise fun i j : Fin 4 => Disjoint V((![P₀.path, P₁.path, P₂.path, P₃.path] : Fin 4 → Graph V E) i)
        V((![P₀.path, P₁.path, P₂.path, P₃.path] : Fin 4 → Graph V E) j)) →
      (N.Ω.IsClockwiseSeq [x, y, z₀, a, z₁] ∨ N.Ω.IsClockwiseSeq [x, y, z₀, z₁, n₀, a, n₁] ∨
        N.Ω.IsClockwiseSeq [x, y, n₀, a, n₁, z₀, z₁]) → IsMinor (clique 6) S.G.toSimpleGraph := by
  intro V E S S₀ N D Q Q₁ Q₂ x y b w c a z₀ z₁ n₀ n₁ B C P₀ P₁ P₂ P₃
    hcomp hD hC hQ hQ₁ hQ₂ h₁ h₂ hy₁ hx₂ hb hc hbw hwc hQbar hd horder
  obtain ⟨T, hT, hΩ, hsep, hcut⟩ := B.compose hcomp
  have hP₀ := P₀.retained_le B hsep hcut
  have hP₁ := P₁.retained_le B hsep hcut
  have hP₂ := P₂.retained_le B hsep hcut
  have hP₃ := P₃.retained_le B hsep hcut
  have hmark (z : V) (hz : z ∈ N.Ω.bar) (hzT : z ∈ V(T.G)) : z ∈ B.retained.Ω.bar :=
    chord_old_toe_retained B hcomp hT hz hzT
  have hlift {z : V} {R : List V} (ho : N.Ω.IsClockwiseSeq (x :: y :: z :: R))
      (hV : ∀ v ∈ z :: R, v ∈ V(T.G)) : T.Ω.IsClockwiseSeq (b :: w :: c :: z :: R) := by
    have hzQ : z ∉ V(Q) := by
      intro hz
      rcases hQbar ⟨hz, ho.2.1 z (by simp)⟩ with he | he
      · change z = x at he
        exact (List.nodup_cons.mp ho.1).1 (by simp [he])
      · change z = y at he
        exact (List.nodup_cons.mp (List.nodup_cons.mp ho.1).2).1 (by simp [he])
    exact hΩ.symm ▸ chord_fork_outer_order B hQ hQ₁ hQ₂ h₁ h₂ hy₁ hx₂ hb hc hbw hwc hzQ ho
      (fun v hv => hmark v (ho.2.1 _ (by simp [hv])) (hV v hv))
  have hv (z : V) (hz : z ∈ ([z₀, z₁, a, n₀, n₁] : List V)) : z ∈ V(T.G) := by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
    rcases hz with rfl | rfl | rfl | rfl | rfl
    · exact hP₀.vertexSet_mono P₀.ends.right_mem
    · exact hP₁.vertexSet_mono P₁.ends.right_mem
    · exact hP₂.vertexSet_mono P₂.ends.right_mem
    · exact hP₃.vertexSet_mono P₃.ends.left_mem
    · exact hP₃.vertexSet_mono P₃.ends.right_mem
  have ht {u v : V} {R : List V} (P : TurtleForkTail S N Q u v) (hP : P.path ≤ T.G)
      (h : T.Ω.IsClockwiseSeq R) (hu : u ∈ R) (hv : v ∈ R) : IsBump T P.path u v :=
    P.isBump B hcomp hΩ hP (hΩ ▸ h.2.1 u hu) (hΩ ▸ h.2.1 v hv)
  have hn : IsNestedSociety T L := by
    have hr : B.retained.IsRural := ⟨B.retainedPresentation.Γ, _, _,
      B.retainedPresentation.isClosedDisc_Δ, B.retainedPresentation.Δ₀_subset_Δ,
      B.retainedPresentation.U_subset, B.retainedPresentation.mem_bd_Δ_iff,
      B.retainedPresentation.mem_bd_Δ₀_iff, B.retainedPresentation.agrees_Δ,
      B.retainedPresentation.agrees_Δ₀⟩
    exact ⟨S₀, B.retained, ⟨hT.1.1.1, hT.1.1.2.1, IsGraphSeparation.subgraphUnion_eq hT.1.1,
      hT.2.1, hT.2.2.1, hT.2.2.2.symm, hr⟩, B.retainedPresentation, C, hD, hC⟩
  apply chord_retained_minor_toSimpleGraph hsep.1
  apply hminor T hn
  rcases horder with hm | hm | hm
  · have ho : T.Ω.IsClockwiseSeq [b, w, c, z₀, a, z₁] := hlift hm (by
      intro z hz
      apply hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto)
    left
    refine ⟨![b, w, c], ![z₀, a, z₁], ![P₀.path, P₂.path, P₁.path], ho, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ht P₀ hP₀ ho (by simp) (by simp)
      · exact ht P₂ hP₂ ho (by simp) (by simp)
      · exact ht P₁ hP₁ ho (by simp) (by simp)
    · intro i j hij
      fin_cases i <;> fin_cases j <;> first | exact (hij rfl).elim |
        exact hd (show (0 : Fin 4) ≠ 1 by decide) | exact hd (show (1 : Fin 4) ≠ 0 by decide) |
        exact hd (show (0 : Fin 4) ≠ 2 by decide) | exact hd (show (2 : Fin 4) ≠ 0 by decide) |
        exact hd (show (1 : Fin 4) ≠ 2 by decide) | exact hd (show (2 : Fin 4) ≠ 1 by decide)
  · have ho : T.Ω.IsClockwiseSeq [b, w, c, z₀, z₁, n₀, a, n₁] := hlift hm (by
      intro z hz
      apply hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto)
    have hg : T.Ω.IsClockwiseSeq [w, c, z₀, z₁, n₀, a, n₁, b] :=
      (show T.Ω.IsClockwiseSeq ([b] ++ [w, c, z₀, z₁, n₀, a, n₁]) from ho).append_comm
    right
    refine ⟨![w, c, z₀, n₀], ![a, z₁, b, n₁], ![P₂.path, P₁.path, P₀.path, P₃.path],
      Or.inl hg, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ht P₂ hP₂ ho (by simp) (by simp)
      · exact ht P₁ hP₁ ho (by simp) (by simp)
      · exact bump_reverse (ht P₀ hP₀ ho (by simp) (by simp))
      · exact ht P₃ hP₃ ho (by simp) (by simp)
    · let p : Fin 4 → Fin 4 := ![2, 1, 0, 3]
      have hi : Function.Injective p := by decide
      intro i j hij z hz
      have hdij := hd (hi.ne hij)
      have hpaths : (![P₂.path, P₁.path, P₀.path, P₃.path] : Fin 4 → Graph V E) =
          (fun k => (![P₀.path, P₁.path, P₂.path, P₃.path] : Fin 4 → Graph V E) (p k)) := by
        funext k
        fin_cases k <;> rfl
      rw [hpaths] at hz
      exact (Set.disjoint_left.mp hdij hz.1 hz.2).elim
  · have ho : T.Ω.IsClockwiseSeq [b, w, c, n₀, a, n₁, z₀, z₁] := hlift hm (by
      intro z hz
      apply hv
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hz ⊢
      tauto)
    have hg : T.Ω.IsClockwiseSeq [c, n₀, a, n₁, z₀, z₁, b, w] :=
      (show T.Ω.IsClockwiseSeq ([b, w] ++ [c, n₀, a, n₁, z₀, z₁]) from ho).append_comm
    right
    refine ⟨![c, n₀, a, z₀], ![z₁, n₁, w, b], ![P₁.path, P₃.path, P₂.path, P₀.path],
      Or.inl hg, ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ht P₁ hP₁ ho (by simp) (by simp)
      · exact ht P₃ hP₃ ho (by simp) (by simp)
      · exact bump_reverse (ht P₂ hP₂ ho (by simp) (by simp))
      · exact bump_reverse (ht P₀ hP₀ ho (by simp) (by simp))
    · let p : Fin 4 → Fin 4 := ![1, 3, 2, 0]
      have hi : Function.Injective p := by decide
      intro i j hij z hz
      have hdij := hd (hi.ne hij)
      have hpaths : (![P₁.path, P₃.path, P₂.path, P₀.path] : Fin 4 → Graph V E) =
          (fun k => (![P₀.path, P₁.path, P₂.path, P₃.path] : Fin 4 → Graph V E) (p k)) := by
        funext k
        fin_cases k <;> rfl
      rw [hpaths] at hz
      exact (Set.disjoint_left.mp hdij hz.1 hz.2).elim

end Paper2.ExtLinkages
