module

public import Paper2.ExtKNTW18.FanPlacement
import Paper2.ExtKNTW18.FanJumps
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section6
import GraphMinor.GM09.Section6b
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section7
import GraphMinor.GM09.Section10e
import GraphMinor.GM16.PathEndSubpath

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09

variable {V E : Type} {S : Society V E}

local macro "exterior_sublist" : tactic =>
  `(tactic| repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
    exact List.Sublist.slnil)

/-- A bump and a hub arm in the interval complementary to the retained
fan. Only the hub itself can meet the retained fan. -/
structure ExteriorFanJump (S : Society V E) (x y a b : V) (F : Set V) where
  left : V
  foot : V
  right : V
  chord : Graph V E
  arm : Graph V E
  clockwise : S.Ω.IsClockwiseSeq [b, left, foot, right, a]
  bump : IsBump S chord left right
  arm_path : IsGraphPathWithEnds S.G arm x foot
  foot_ne_hub : foot ≠ x
  arm_boundary : V(arm) ∩ S.Ω.bar ⊆ {x, foot}
  disjoint_chord : Disjoint V(chord) V(arm)
  avoids_other_hub : y ∉ V(chord) ∪ V(arm)
  avoids_fan : Disjoint (V(chord) ∪ (V(arm) \ {x})) F

private theorem swap_fan {m : ℕ} {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (h : IsFan S x y u v P Q) : IsFan S y x v u Q P := by
  refine ⟨h.1.symm, fun f hf => h.2.1 f (fun j => (hf j).symm), ?_, ?_⟩
  · intro j
    obtain ⟨hp, hq, hpG, hqG, hpΩ, hqΩ, hu, hv⟩ := h.2.2.1 j
    simpa only [pair_comm y x] using And.intro hq (And.intro hp
      (And.intro hqG (And.intro hpG (And.intro hqΩ (And.intro hpΩ (And.intro hv hu))))))
  · simpa only [union_comm (V(Q _)) (V(P _)), pair_comm y x] using h.2.2.2

private theorem exterior_jump_of_hub_cross {x y a b p q r s : V} {F : Set V} {A B : Graph V E}
    (hab : a ≠ b) (ha : a ∈ S.Ω.bar) (hb : b ∈ S.Ω.bar)
    (hA : ExtLinkages.IsCleanBoundaryPath S A p r) (hB : ExtLinkages.IsCleanBoundaryPath S B q s)
    (hAB : Disjoint V(A) V(B)) (hcross : S.Ω.Crosses p r q s)
    (hx : x ∈ V(A) ∪ V(B)) (hxΩ : x ∉ S.Ω.bar) (hy : y ∉ V(A) ∪ V(B))
    (hout : ∀ z ∈ ([p, q, r, s] : List V), z ∈ S.Ω.interval b a)
    (hd : Disjoint ((V(A) ∪ V(B)) \ {x}) F) : Nonempty (ExteriorFanJump S x y a b F) := by
  classical
  obtain ⟨n, enum, hcw, hen, hzero⟩ := clockwise_enum_from hb
  let rank (z : V) : Fin (n + 1) := if hz : z ∈ S.Ω.bar then
    (show z ∈ range enum from hen.symm ▸ hz).choose else 0
  have hrank {z : V} (hz : z ∈ S.Ω.bar) : enum (rank z) = z := by
    unfold rank
    rw [dite_eq_left hz]
    exact (show z ∈ range enum from hen.symm ▸ hz).choose_spec
  have hia : 0 < rank a := by
    by_contra! h
    exact hab ((hrank ha).symm.trans ((congrArg enum (le_antisymm h (Fin.zero_le _))).trans hzero))
  have exterior {z : V} (hz : z ∈ S.Ω.interval b a) : 0 < rank z ∧ rank z < rank a := by
    apply (mem_interval_iff_indices hcw hia).mp
    rwa [hzero, hrank ha, hrank hz.1.1]
  have finish {C D : Graph V E} {v w l r : V}
      (hC : ExtLinkages.IsCleanBoundaryPath S C v w) (hD : ExtLinkages.IsCleanBoundaryPath S D l r)
      (hCD : Disjoint V(C) V(D)) (hX : x ∈ V(C)) (hY : y ∉ V(C) ∪ V(D))
      (hcr : S.Ω.Crosses l r v w) (hl : l ∈ S.Ω.interval b a) (hr : r ∈ S.Ω.interval b a)
      (hlt : rank l < rank r) (havoid : Disjoint ((V(C) ∪ V(D)) \ {x}) F) :
      Nonempty (ExteriorFanJump S x y a b F) := by
    have hfoot : ∃ z, z ∈ V(C) ∧ z ∈ S.Ω.interval l r := by
      rcases S.Ω.crosses_iff_interval.mp hcr with hc | hc
      · exact ⟨v, hC.1.1.left_mem, hc.1⟩
      · exact ⟨w, hC.1.1.right_mem, hc.1⟩
    obtain ⟨z, hzC, hz⟩ := hfoot
    have hrange : rank l < rank z ∧ rank z < rank r := by
      apply (mem_interval_iff_indices hcw hlt).mp
      rwa [hrank hl.1.1, hrank hr.1.1, hrank hz.1.1]
    let f : Fin 5 → Fin (n + 1) := ![0, rank l, rank z, rank r, rank a]
    have hlt₀ := (exterior hl).1
    have hlt₄ := (exterior hr).2
    have h01 : f 0 < f 1 := hlt₀
    have h12 : f 1 < f 2 := hrange.1
    have h23 : f 2 < f 3 := hrange.2
    have h34 : f 3 < f 4 := hlt₄
    have h02 := h01.trans h12
    have h03 := h02.trans h23
    have h04 := h03.trans h34
    have h13 := h12.trans h23
    have h14 := h13.trans h34
    have h24 := h23.trans h34
    have hf : StrictMono f := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all [f]
    have horder : S.Ω.IsClockwiseSeq [b, l, z, r, a] := by
      have H : S.Ω.IsClockwiseSeq [enum 0, enum (rank l), enum (rank z), enum (rank r), enum (rank a)] :=
        clockwise_sublist_of_strictMono hcw hf
      rwa [hzero, hrank hl.1.1, hrank hz.1.1, hrank hr.1.1, hrank ha] at H
    obtain ⟨R, hRC, _, hR⟩ := hC.1.1.exists_subpath hX hzC
    refine ⟨⟨l, z, r, D, R, horder, ⟨hD.1, hD.2.subset⟩, hR, fun he => hxΩ (he ▸ hz.1.1), ?_,
      hCD.symm.mono_right hRC.vertexSet_mono, ?_, ?_⟩⟩
    · rintro w ⟨hw, hwΩ⟩
      exact GM16.subpath_inter_ends_subset hC.1.1 hR hRC
        ⟨hw, hC.2 ▸ (show w ∈ V(C) ∩ S.Ω.bar from ⟨hRC.vertexSet_mono hw, hwΩ⟩)⟩
    · rintro (hh | hh)
      · exact hY (Or.inr hh)
      · exact hY (Or.inl (hRC.vertexSet_mono hh))
    · apply havoid.mono_left
      rintro w (hw | ⟨hw, hne⟩)
      · exact ⟨Or.inr hw, fun he => Set.disjoint_left.mp hCD (he ▸ hX) hw⟩
      · exact ⟨Or.inl (hRC.vertexSet_mono hw), hne⟩
  have place {C D : Graph V E} {v w l r : V}
      (hC : ExtLinkages.IsCleanBoundaryPath S C v w) (hD : ExtLinkages.IsCleanBoundaryPath S D l r)
      (hCD : Disjoint V(C) V(D)) (hX : x ∈ V(C)) (hY : y ∉ V(C) ∪ V(D))
      (hcr : S.Ω.Crosses l r v w) (hl : l ∈ S.Ω.interval b a) (hr : r ∈ S.Ω.interval b a)
      (havoid : Disjoint ((V(C) ∪ V(D)) \ {x}) F) : Nonempty (ExteriorFanJump S x y a b F) := by
    have hne : rank l ≠ rank r := fun he => hD.1.2.1
      ((hrank hl.1.1).symm.trans ((congrArg enum he).trans (hrank hr.1.1)))
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact finish hC hD hCD hX hY hcr hl hr hlt havoid
    · have hD' : ExtLinkages.IsCleanBoundaryPath S D r l :=
        ⟨Society.IsOmegaPathWithEnds.symm S hD.1, hD.2.trans (pair_comm _ _)⟩
      have hcr' : S.Ω.Crosses r l v w := by
        rcases S.Ω.crosses_iff_interval.mp hcr with h | h
        · exact S.Ω.crosses_iff_interval.mpr (Or.inr ⟨h.2, h.1⟩)
        · exact S.Ω.crosses_iff_interval.mpr (Or.inl ⟨h.2, h.1⟩)
      exact finish hC hD' hCD hX hY hcr' hr hl hlt havoid
  rcases hx with hx | hx
  · exact place hA hB hAB hx hy (hcross.symm S.Ω) (hout _ (by simp)) (hout _ (by simp)) hd
  · exact place hB hA hAB.symm hx (union_comm V(B) V(A) ▸ hy) hcross
      (hout _ (by simp)) (hout _ (by simp)) (union_comm V(B) V(A) ▸ hd)

/-- Keep the same blades for both jumps in the two-hub rural case. The
bound pays for eight discarded blades, eight marked feet and a common
interval for the remaining blades. -/
theorem nearlyRural_or_two_exterior_fan_jumps {m p : ℕ} {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (h : IsFan S x y u v P Q) (hc : S.IsKConnected 6)
    (hm : (p + 2) * 17 ≤ m) (hxΩ : x ∉ S.Ω.bar) (hyΩ : y ∉ S.Ω.bar)
    (hr : ((S.deleteBarVertex x).deleteBarVertex y).IsRuralSociety) :
    IsNearlyRural S ∨ ∃ (e : Fin p ↪o Fin m) (a b : V),
      IsFan S x y (u ∘ e) (v ∘ e) (P ∘ e) (Q ∘ e) ∧
      (∀ f : Fin p → V, (∀ j, f j = u (e j) ∨ f j = v (e j)) →
        S.Ω.IsClockwiseSeq ([a] ++ List.ofFn f ++ [b])) ∧
      Nonempty (ExteriorFanJump S x y a b (⋃ j, V(P (e j)) ∪ V(Q (e j)))) ∧
      Nonempty (ExteriorFanJump S y x a b (⋃ j, V(P (e j)) ∪ V(Q (e j)))) := by
  classical
  by_cases hnr : IsNearlyRural S
  · exact Or.inl hnr
  let i : Fin m := ⟨0, by omega⟩
  have hx := (h.2.2.1 i).1.le.vertexSet_mono (h.2.2.1 i).1.left_mem
  have hy := (h.2.2.1 i).2.1.le.vertexSet_mono (h.2.2.1 i).2.1.left_mem
  have hcover := (rural_delete_two_iff_hits_crosses hc hx hy h.1).mp hr
  have hcover' (A B : Graph V E) (hAB : S.IsCross A B) :
      ((V(A) ∪ V(B)) ∩ ({y, x} : Set V)).Nonempty := pair_comm x y ▸ hcover A B hAB
  have cross {z : V} (hz : z ∈ V(S.G)) : ∃ A B, (S.deleteBarVertex z).IsCross A B := by
    by_contra hnc
    have hconn := connected_after_deleting_vertex hz hc
    exact hnr (nearlyRural_iff_deleteBarVertex.mpr
      ⟨z, hz, rural_of_no_cross (fun j hj => hconn j (by omega)) hnc⟩)
  obtain ⟨A₀, B₀, p₀, q₀, r₀, s₀, I₀, hA₀, hB₀, hd₀, hcr₀, hy₀, hx₀, hI₀, hav₀⟩ :=
    fan_cross_through_second_hub (swap_fan h) hcover' (cross hy)
  obtain ⟨A₁, B₁, p₁, q₁, r₁, s₁, I₁, hA₁, hB₁, hd₁, hcr₁, hx₁, hy₁, hI₁, hav₁⟩ :=
    fan_cross_through_second_hub h hcover (cross hx)
  let M := ([p₀, q₀, r₀, s₀, p₁, q₁, r₁, s₁] : List V).toFinset
  have hM : M.card ≤ 8 := List.toFinset_card_le _
  have hI : (I₀ ∪ I₁).card ≤ 8 := (Finset.card_union_le _ _).trans (by omega)
  have hsize : (p + 2) * ((I₀ ∪ I₁).card + M.card + 1) ≤ m :=
    (Nat.mul_le_mul_left (p + 2) (by omega : (I₀ ∪ I₁).card + M.card + 1 ≤ 17)).trans hm
  obtain ⟨e, a, b, ha, hb, hab, hMa, hi, hsub, horder⟩ := subfan_interval_avoiding_marks h _ _ hsize
  let F := ⋃ j, V(P (e j)) ∪ V(Q (e j))
  have exterior {z : V} (hz : z ∈ S.Ω.bar) (hm : z ∈ M) : z ∈ S.Ω.interval b a := by
    have hn := Set.disjoint_right.mp hMa hm
    exact (S.Ω.mem_interval_or_interval_swap ha hb hz hab
      (fun he => hn (Or.inl (Or.inl he))) (fun he => hn (Or.inl (Or.inr he)))).resolve_left
        (fun he => hn (Or.inr he))
  have ext₀ : ∀ z ∈ ([p₀, q₀, r₀, s₀] : List V), z ∈ S.Ω.interval b a := by
    intro z hz
    apply exterior
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [hA₀.1.2.2.1, hB₀.1.2.2.1, hA₀.1.2.2.2, hB₀.1.2.2.2]
    · exact List.mem_toFinset.mpr (List.mem_append_left [p₁, q₁, r₁, s₁] hz)
  have ext₁ : ∀ z ∈ ([p₁, q₁, r₁, s₁] : List V), z ∈ S.Ω.interval b a := by
    intro z hz
    apply exterior
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hz
      rcases hz with rfl | rfl | rfl | rfl
      exacts [hA₁.1.2.2.1, hB₁.1.2.2.1, hA₁.1.2.2.2, hB₁.1.2.2.2]
    · exact List.mem_toFinset.mpr (List.mem_append_right [p₀, q₀, r₀, s₀] hz)
  have dis₀ : Disjoint ((V(A₀) ∪ V(B₀)) \ {x}) F := by
    apply Set.disjoint_left.mpr
    rintro z hz hf
    obtain ⟨j, hj⟩ := mem_iUnion.mp hf
    exact Set.disjoint_left.mp (hav₀ (e j) (fun h => (hi j).1 (Finset.mem_union_left I₁ h))) hz
      (union_comm V(Q (e j)) V(P (e j)) ▸ hj)
  have dis₁ : Disjoint ((V(A₁) ∪ V(B₁)) \ {y}) F := by
    apply Set.disjoint_left.mpr
    rintro z hz hf
    obtain ⟨j, hj⟩ := mem_iUnion.mp hf
    exact Set.disjoint_left.mp (hav₁ (e j) (fun h => (hi j).1 (Finset.mem_union_right I₀ h))) hz hj
  exact Or.inr ⟨e, a, b, hsub, horder,
    exterior_jump_of_hub_cross hab ha hb hA₀ hB₀ hd₀ hcr₀ hx₀ hxΩ hy₀ ext₀ dis₀,
    exterior_jump_of_hub_cross hab ha hb hA₁ hB₁ hd₁ hcr₁ hy₁ hyΩ hx₁ ext₁ dis₁⟩

private theorem ExteriorFanJump.foot_in_interval {x y a b : V} {F : Set V}
    (J : ExteriorFanJump S x y a b F) : J.foot ∈ S.Ω.interval J.left J.right := by
  have h : S.Ω.IsClockwise3 J.left J.foot J.right := J.clockwise.sublist (by exterior_sublist)
  obtain ⟨h₁, _, h₂, _, hb, _⟩ := S.Ω.isClockwise3_iff.mp h
  exact ⟨⟨hb, fun he => he.elim h₁.symm h₂⟩, h⟩

private theorem ExteriorFanJump.chord_avoids_hubs {x y a b : V} {F : Set V}
    (J : ExteriorFanJump S x y a b F) : Disjoint V(J.chord) ({x, y} : Set V) := by
  apply Set.disjoint_left.mpr
  rintro z hz (rfl | rfl)
  · exact Set.disjoint_left.mp J.disjoint_chord hz J.arm_path.left_mem
  · exact J.avoids_other_hub (Or.inl hz)

/-- In the absence of a cross avoiding both hubs, an arm inside its own
chord cannot reach a disjoint chord with an endpoint on the other side.
Such a meeting would give a path from the arm foot to that endpoint. -/
theorem ExteriorFanJump.arm_disjoint_chord_of_outside_endpoint {x y a b : V} {F : Set V}
    (J : ExteriorFanJump S x y a b F)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    {D : Graph V E} {d e : V} (hD : IsBump S D d e) (hd : d ∈ S.Ω.interval J.right J.left)
    (hDxy : Disjoint V(D) ({x, y} : Set V)) (hJD : Disjoint V(J.chord) V(D)) :
    Disjoint V(J.arm) V(D) := by
  apply Set.disjoint_left.mpr
  intro w hwA hwD
  have hwx : w ≠ x := fun he => Set.disjoint_left.mp hDxy hwD (Or.inl he)
  obtain ⟨R, hRA, _, hR⟩ := J.arm_path.exists_subpath J.arm_path.right_mem hwA
  have hRx : x ∉ V(R) := by
    intro hxR
    have he := GM16.subpath_inter_ends_subset J.arm_path hR hRA
      (show x ∈ V(R) ∩ ({x, J.foot} : Set V) from ⟨hxR, Or.inl rfl⟩)
    exact he.elim (fun he => J.foot_ne_hub he.symm) (fun he => hwx he.symm)
  let K := subgraphUnion S.G R D
  have hKle : K ≤ S.G := subgraphUnion_le hR.le hD.1.1.le
  have hconn : IsGraphConnected K := isGraphConnected_subgraphUnion hR.le hD.1.1.le
    hR.isGraphConnected hD.1.1.isGraphConnected ⟨w, hR.right_mem, hwD⟩
  obtain ⟨W⟩ := hconn.2 J.foot (Or.inl hR.left_mem) d (Or.inr hD.1.1.left_mem)
  obtain ⟨T, hT, _, _⟩ := exists_isGraphPathWithEnds_of_walk W
  have hTK : V(T) ⊆ V(R) ∪ V(D) := hT.le.vertexSet_mono
  have hLT : Disjoint V(J.chord) V(T) := (disjoint_union_right.mpr
    ⟨J.disjoint_chord.mono_right hRA.vertexSet_mono, hJD⟩).mono_right hTK
  have htxy : Disjoint V(T) ({x, y} : Set V) := by
    apply (disjoint_union_left.mpr ⟨?_, hDxy⟩).mono_left hTK
    apply Set.disjoint_left.mpr
    rintro z hz (rfl | rfl)
    · exact hRx hz
    · exact J.avoids_other_hub (Or.inr (hRA.vertexSet_mono hz))
  have hne : J.foot ≠ d := fun he => Set.disjoint_left.mp (S.Ω.disjoint_interval_swap _ _)
    J.foot_in_interval (he.symm ▸ hd)
  have hcr : S.IsCross J.chord T := ⟨hLT, J.left, J.right, J.foot, d, J.bump.1,
    ⟨hT.mono hKle, hne, J.foot_in_interval.1.1, hd.1.1⟩,
    S.Ω.crosses_iff_interval.mpr (Or.inl ⟨J.foot_in_interval, hd⟩)⟩
  obtain ⟨z, hz, hxy⟩ := hcover _ _ hcr
  exact Set.disjoint_left.mp (disjoint_union_left.mpr ⟨J.chord_avoids_hubs, htxy⟩) hz hxy

private theorem ExteriorFanJump.arm_interior_disjoint {x y a b : V} {F K : Set V}
    (J : ExteriorFanJump S x y a b F) (hK : Disjoint V(J.arm) K) :
    Disjoint (V(J.arm) \ {J.foot, x}) (F ∪ K ∪ S.Ω.bar) := by
  apply Set.disjoint_left.mpr
  rintro w ⟨hw, hne⟩ ((hwF | hwK) | hwΩ)
  · exact Set.disjoint_left.mp J.avoids_fan (Or.inr ⟨hw, fun he => hne (Or.inr he)⟩) hwF
  · exact Set.disjoint_left.mp hK hw hwK
  · exact hne ((pair_comm x J.foot) ▸ J.arm_boundary ⟨hw, hwΩ⟩)

private def ExteriorFanJump.restrict {x y a b : V} {F F' : Set V}
    (J : ExteriorFanJump S x y a b F) (h : F' ⊆ F) : ExteriorFanJump S x y a b F' :=
  { J with avoids_fan := J.avoids_fan.mono_right h }

/-- Two disjoint exterior chords in separated intervals give a turtle.
No additional hypothesis on intersections of the arms with the opposite
chords is needed when every cross meets the two hubs. -/
theorem hasTurtle_of_separated_exterior_fan_jumps {x y a b : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    (J : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
    (K : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j)))
    (hJK : Disjoint V(J.chord) V(K.chord))
    (horder : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3,
      J.left, J.foot, J.right, K.left, K.foot, K.right]) : HasTurtle S := by
  have gap {a b c : V} (h : S.Ω.IsClockwise3 a b c) : b ∈ S.Ω.interval a c := by
    obtain ⟨h₁, _, h₂, _, hb, _⟩ := S.Ω.isClockwise3_iff.mp h
    exact ⟨⟨hb, fun he => he.elim h₁.symm h₂⟩, h⟩
  have hb₁ : K.left ∈ S.Ω.interval J.right J.left := gap (S.Ω.isClockwise3_rotate
    (horder.sublist (by exterior_sublist) : S.Ω.IsClockwise3 J.left J.right K.left))
  have hb₂ : J.left ∈ S.Ω.interval K.right K.left := gap (S.Ω.isClockwise3_rotate
    (S.Ω.isClockwise3_rotate
      (horder.sublist (by exterior_sublist) : S.Ω.IsClockwise3 J.left K.left K.right)))
  have hRJ := J.arm_disjoint_chord_of_outside_endpoint hcover K.bump hb₁
    ((pair_comm y x) ▸ K.chord_avoids_hubs) hJK
  have hRK := K.arm_disjoint_chord_of_outside_endpoint
    (fun A B h => (pair_comm x y) ▸ hcover A B h) J.bump hb₂
    ((pair_comm x y) ▸ J.chord_avoids_hubs) hJK.symm
  have hL : Disjoint (V(J.chord) ∪ V(K.chord)) (⋃ j, V(P j) ∪ V(Q j)) :=
    disjoint_union_left.mpr ⟨J.avoids_fan.mono_left subset_union_left,
      K.avoids_fan.mono_left subset_union_left⟩
  exact hasTurtle_of_fan_with_two_ordered_jumps h hx hy horder J.bump K.bump hJK hL
    J.arm_path.symm K.arm_path.symm
    (J.arm_interior_disjoint (disjoint_union_right.mpr ⟨J.disjoint_chord.symm, hRJ⟩))
    (K.arm_interior_disjoint (disjoint_union_right.mpr ⟨hRK, K.disjoint_chord.symm⟩))

/-- Both attachments on the same side of one common chord give the
single-neck turtle. -/
theorem hasTurtle_of_common_exterior_chord {x y a b : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    (J : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
    (K : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j)))
    (hL : J.chord = K.chord) (hl : J.left = K.left) (hr : J.right = K.right)
    (horder : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3, J.left, J.right]) : HasTurtle S :=
  hasTurtle_of_fan_with_exterior_bump_and_two_arms h hx hy horder J.bump
    (J.avoids_fan.mono_left subset_union_left) J.foot_in_interval
    (by rw [hl, hr]; exact K.foot_in_interval) J.arm_path.symm K.arm_path.symm
    (J.arm_interior_disjoint J.disjoint_chord.symm)
    (K.arm_interior_disjoint (hL.symm ▸ K.disjoint_chord.symm))

/-- For nested intervals of disjoint exterior chords, the outer chord
supplies the neck. The inner arm cannot meet it because an outer endpoint
would then be reachable from inside the inner interval. -/
theorem hasTurtle_of_nested_exterior_jumps {x y a b : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    (J : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
    (K : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j)))
    (hJK : Disjoint V(J.chord) V(K.chord))
    (houter : J.left ∈ S.Ω.interval K.right K.left) (hinside : K.foot ∈ S.Ω.interval J.left J.right)
    (horder : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3, J.left, J.right]) : HasTurtle S := by
  have hRK := K.arm_disjoint_chord_of_outside_endpoint
    (fun A B h => (pair_comm x y) ▸ hcover A B h) J.bump houter
    ((pair_comm x y) ▸ J.chord_avoids_hubs) hJK.symm
  exact hasTurtle_of_fan_with_exterior_bump_and_two_arms h hx hy horder J.bump
    (J.avoids_fan.mono_left subset_union_left) J.foot_in_interval hinside J.arm_path.symm K.arm_path.symm
    (J.arm_interior_disjoint J.disjoint_chord.symm) (K.arm_interior_disjoint hRK)

/-- Disjoint exterior chords are either separated or nested. Interlaced
endpoints would give a cross in the deletion of the two hubs. -/
theorem hasTurtle_of_disjoint_exterior_fan_jumps {x y a b : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    (J : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
    (K : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j)))
    (hJK : Disjoint V(J.chord) V(K.chord))
    (hfan : S.Ω.IsClockwiseSeq [a, u 0, v 1, u 2, v 3, b])
    (hfan' : S.Ω.IsClockwiseSeq [a, v 0, u 1, v 2, u 3, b]) : HasTurtle S := by
  classical
  have ha := hfan.2.1 a (by simp)
  obtain ⟨n, t, ht, hbar, hzero⟩ := clockwise_enum_from ha
  let rank (w : V) : Fin (n + 1) := if hw : w ∈ S.Ω.bar then
    (show w ∈ range t from hbar.symm ▸ hw).choose else 0
  have at_rank {w : V} (hw : w ∈ S.Ω.bar) : t (rank w) = w := by
    unfold rank
    rw [dite_eq_left hw]
    exact (show w ∈ range t from hbar.symm ▸ hw).choose_spec
  have inj {p q : V} (hp : p ∈ S.Ω.bar) (hq : q ∈ S.Ω.bar) (he : rank p = rank q) : p = q := by
    rw [← at_rank hp, ← at_rank hq, he]
  have step {p q : V} (h : S.Ω.IsClockwise3 a p q) : rank p < rank q := by
    apply zero_index_clockwise_lt ht
    rw [hzero, at_rank (h.2.1 _ (by simp)), at_rank (h.2.1 _ (by simp))]
    exact h
  have clock (L : List V) (hL : ∀ w ∈ L, w ∈ S.Ω.bar)
      (hO : L.Pairwise (fun p q => rank p < rank q)) : S.Ω.IsClockwiseSeq L := by
    let F (i : Fin L.length) := rank (L.get i)
    have hF : StrictMono F := fun i j hij =>
      List.pairwise_iff_getElem.mp hO _ _ i.isLt j.isLt hij
    have hw : ∀ i : Fin L.length, t (F i) = L.get i :=
      fun i => at_rank (hL _ (List.get_mem L i))
    simpa only [Function.comp_def, hw, List.ofFn_get] using clockwise_sublist_of_strictMono ht hF
  have finish {x y : V} {u v : Fin 4 → V} {P Q : Fin 4 → Graph V E}
      (h : IsFan S x y u v P Q) (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
      (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
      (J : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
      (K : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j)))
      (hJK : Disjoint V(J.chord) V(K.chord))
      (hfan : S.Ω.IsClockwiseSeq [a, u 0, v 1, u 2, v 3, b])
      (hl : rank J.left < rank K.left) : HasTurtle S := by
    have hJ : S.Ω.IsClockwiseSeq [a, b, J.left, J.foot, J.right] :=
      J.clockwise.append_comm (L₁ := [b, J.left, J.foot, J.right]) (L₂ := [a])
    have hK : S.Ω.IsClockwiseSeq [a, b, K.left, K.foot, K.right] :=
      K.clockwise.append_comm (L₁ := [b, K.left, K.foot, K.right]) (L₂ := [a])
    have hbJ := step (hJ.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a b J.left)
    have hJlf := step (hJ.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a J.left J.foot)
    have hJfr := step (hJ.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a J.foot J.right)
    have hKlf := step (hK.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a K.left K.foot)
    have hKfr := step (hK.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a K.foot K.right)
    have h₀₁ := step (hfan.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (u 0) (v 1))
    have h₁₂ := step (hfan.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (v 1) (u 2))
    have h₂₃ := step (hfan.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (u 2) (v 3))
    have h₃b := step (hfan.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (v 3) b)
    have fan_bar {w : V} (hw : w ∈ [u 0, v 1, u 2, v 3]) : w ∈ S.Ω.bar :=
      hfan.2.1 w (List.mem_cons_of_mem _ (List.mem_append_left [b] hw))
    have jump_bar {w : V} (hw : w ∈ [J.left, J.foot, J.right, K.left, K.foot, K.right]) :
        w ∈ S.Ω.bar := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
      rcases hw with rfl | rfl | rfl | rfl | rfl | rfl
      · exact hJ.2.1 _ (by simp)
      · exact hJ.2.1 _ (by simp)
      · exact hJ.2.1 _ (by simp)
      · exact hK.2.1 _ (by simp)
      · exact hK.2.1 _ (by simp)
      · exact hK.2.1 _ (by simp)
    have make_clock (L : List V) (hL : L.Sublist
        [J.left, J.foot, J.right, K.left, K.foot, K.right])
        (horder : ([u 0, v 1, u 2, v 3] ++ L).Pairwise (fun p q => rank p < rank q)) :
        S.Ω.IsClockwiseSeq ([u 0, v 1, u 2, v 3] ++ L) :=
      clock _ (fun _ hw => (List.mem_append.mp hw).elim fan_bar (fun hz => jump_bar (hL.subset hz)))
        horder
    have ne_of_ends {p q : V} (hp : p ∈ V(J.chord)) (hq : q ∈ V(K.chord))
        (hp' : p ∈ S.Ω.bar) (hq' : q ∈ S.Ω.bar) : rank p ≠ rank q :=
      fun he => Set.disjoint_left.mp hJK hp (inj hp' hq' he ▸ hq)
    have outside {p q r : V} (hp : p ∈ S.Ω.bar) (hq : q ∈ S.Ω.bar) (hr : r ∈ S.Ω.bar)
        (h₁ : rank p < rank q) (h₂ : rank q < rank r) : q ∈ S.Ω.interval p r := by
      have hm := (mem_interval_iff_indices ht (h₁.trans h₂)).mpr ⟨h₁, h₂⟩
      rwa [at_rank hp, at_rank hq, at_rank hr] at hm
    have jl := J.bump.1.2.2.1
    have jr := J.bump.1.2.2.2
    have kl := K.bump.1.2.2.1
    have kr := K.bump.1.2.2.2
    rcases lt_or_gt_of_ne (ne_of_ends J.bump.1.1.right_mem K.bump.1.1.left_mem jr kl) with sep | ov
    · have ho : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3,
          J.left, J.foot, J.right, K.left, K.foot, K.right] := by
        apply make_clock _ (List.Sublist.refl _)
        apply List.IsChain.pairwise
        simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
          and_true]
        repeat' constructor
        all_goals first | assumption | omega
      exact hasTurtle_of_separated_exterior_fan_jumps h hx hy hcover J K hJK ho
    · rcases lt_or_gt_of_ne (ne_of_ends J.bump.1.1.right_mem K.bump.1.1.right_mem jr kr) with alt | nest
      · have hb₁ := outside jl kl jr hl ov
        have hc₁ := outside jl jr kr (hJlf.trans hJfr) alt
        have hc₂ : K.right ∈ S.Ω.interval J.right J.left := by
          obtain ⟨hp, _, hq, _, hb, _⟩ :=
            S.Ω.isClockwise3_iff.mp (S.Ω.isClockwise3_rotate hc₁.2)
          exact ⟨⟨hb, fun he => he.elim hp.symm hq⟩, S.Ω.isClockwise3_rotate hc₁.2⟩
        have hcross : S.IsCross J.chord K.chord := ⟨hJK, _, _, _, _, J.bump.1, K.bump.1,
          S.Ω.crosses_iff_interval.mpr (Or.inl ⟨hb₁, hc₂⟩)⟩
        obtain ⟨w, hw, hxy⟩ := hcover _ _ hcross
        exact (Set.disjoint_left.mp (disjoint_union_left.mpr
          ⟨J.chord_avoids_hubs, (pair_comm y x) ▸ K.chord_avoids_hubs⟩) hw hxy).elim
      · have hf := hK.2.1 K.foot (by simp)
        have hc := outside jl kl kr hl (hKlf.trans hKfr)
        have hout : J.left ∈ S.Ω.interval K.right K.left := by
          have hh := S.Ω.isClockwise3_rotate (S.Ω.isClockwise3_rotate hc.2)
          obtain ⟨hp, _, hq, _, hb, _⟩ := S.Ω.isClockwise3_iff.mp hh
          exact ⟨⟨hb, fun he => he.elim hp.symm hq⟩, hh⟩
        have hin := outside jl hf jr (hl.trans hKlf) (hKfr.trans nest)
        have ho : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3, J.left, J.right] := by
          apply make_clock _ (by exterior_sublist)
          apply List.IsChain.pairwise
          simp only [List.cons_append, List.nil_append, List.isChain_cons_cons, List.isChain_singleton,
            and_true]
          repeat' constructor
          all_goals first | assumption | omega
        exact hasTurtle_of_nested_exterior_jumps h hx hy hcover J K hJK hout hin ho
  have hne : rank J.left ≠ rank K.left := fun he => Set.disjoint_left.mp hJK J.bump.1.1.left_mem
    (inj J.bump.1.2.2.1 K.bump.1.2.2.1 he ▸ K.bump.1.1.left_mem)
  rcases lt_or_gt_of_ne hne with hl | hl
  · exact finish h hx hy hcover J K hJK hfan hl
  · have hF : (⋃ j, V(Q j) ∪ V(P j)) = (⋃ j, V(P j) ∪ V(Q j)) := by simp only [union_comm]
    exact finish (swap_fan h) hy hx (fun A B h => (pair_comm x y) ▸ hcover A B h)
      (K.restrict hF.subset) (J.restrict hF.subset) hJK.symm hfan' hl

/-- In the rural two-hub deletion case, a large interior fan yields a
classification outcome or two intersecting exterior chords, with a
clean attachment to a different hub for each chord. -/
theorem nearlyRural_or_turtle_or_intersecting_exterior_fan_jumps
    {m : ℕ} {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (h : IsFan S x y u v P Q) (hc : S.IsKConnected 6)
    (hm : 102 ≤ m) (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    (hr : ((S.deleteBarVertex x).deleteBarVertex y).IsRuralSociety) :
    IsNearlyRural S ∨ HasTurtle S ∨ ∃ (e : Fin 4 ↪o Fin m) (a b : V),
      IsFan S x y (u ∘ e) (v ∘ e) (P ∘ e) (Q ∘ e) ∧
      (∀ f : Fin 4 → V, (∀ j, f j = u (e j) ∨ f j = v (e j)) →
        S.Ω.IsClockwiseSeq ([a] ++ List.ofFn f ++ [b])) ∧
      ∃ (J : ExteriorFanJump S x y a b (⋃ j, V(P (e j)) ∪ V(Q (e j))))
        (K : ExteriorFanJump S y x a b (⋃ j, V(P (e j)) ∪ V(Q (e j)))),
        (V(J.chord) ∩ V(K.chord)).Nonempty := by
  rcases nearlyRural_or_two_exterior_fan_jumps (p := 4) h hc hm hx hy hr with
    hnr | ⟨e, a, b, hf, ho, ⟨J⟩, ⟨K⟩⟩
  · exact Or.inl hnr
  by_cases hdis : Disjoint V(J.chord) V(K.chord)
  · let i : Fin m := ⟨0, by omega⟩
    have hx' := (h.2.2.1 i).1.le.vertexSet_mono (h.2.2.1 i).1.left_mem
    have hy' := (h.2.2.1 i).2.1.le.vertexSet_mono (h.2.2.1 i).2.1.left_mem
    have hcover := (rural_delete_two_iff_hits_crosses hc hx' hy' h.1).mp hr
    have hfan := ho ![u (e 0), v (e 1), u (e 2), v (e 3)] (by
      intro j
      fin_cases j <;> simp)
    have hfan' := ho ![v (e 0), u (e 1), v (e 2), u (e 3)] (by
      intro j
      fin_cases j <;> simp)
    exact Or.inr (Or.inl (hasTurtle_of_disjoint_exterior_fan_jumps hf hx hy hcover J K hdis
      (by simpa [List.ofFn_succ] using hfan) (by simpa [List.ofFn_succ] using hfan')))
  · exact Or.inr (Or.inr ⟨e, a, b, hf, ho, J, K, Set.not_disjoint_iff_nonempty_inter.mp hdis⟩)

end Paper2.ExtKNTW18
