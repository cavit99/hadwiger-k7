module

public import Paper2.ExtKNTW18.FanPlacement
import Paper2.ExtKNTW18.FanJumps
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.WindmillPlacement
import GraphMinor.GM09.Basic
import GraphMinor.GM09.Section6
import GraphMinor.GM09.Section6b
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section2c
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

private theorem ExteriorFanJump.arm_disjoint_path_of_outside_endpoint {x y a b : V} {F : Set V}
    (J : ExteriorFanJump S x y a b F)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    {D : Graph V E} {d e : V} (hD : IsGraphPathWithEnds S.G D d e)
    (hd : d ∈ S.Ω.interval J.right J.left)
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
  have hKle : K ≤ S.G := subgraphUnion_le hR.le hD.le
  have hconn : IsGraphConnected K := isGraphConnected_subgraphUnion hR.le hD.le
    hR.isGraphConnected hD.isGraphConnected ⟨w, hR.right_mem, hwD⟩
  obtain ⟨W⟩ := hconn.2 J.foot (Or.inl hR.left_mem) d (Or.inr hD.left_mem)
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

/-- An arm inside its own chord cannot reach a disjoint chord with an
endpoint on the other side when every cross meets one of the hubs. -/
theorem ExteriorFanJump.arm_disjoint_chord_of_outside_endpoint {x y a b : V} {F : Set V}
    (J : ExteriorFanJump S x y a b F)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    {D : Graph V E} {d e : V} (hD : IsBump S D d e) (hd : d ∈ S.Ω.interval J.right J.left)
    (hDxy : Disjoint V(D) ({x, y} : Set V)) (hJD : Disjoint V(J.chord) V(D)) :
    Disjoint V(J.arm) V(D) :=
  J.arm_disjoint_path_of_outside_endpoint hcover hD.1.1 hd hDxy hJD

private theorem ExteriorFanJump.arm_disjoint_path_to_chord {x y a b : V} {F : Set V}
    (J : ExteriorFanJump S x y a b F)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    {D : Graph V E} {d e : V} (hD : IsGraphPathWithEnds S.G D d e)
    (hd : d ∈ S.Ω.interval J.right J.left) (he : e ∈ V(J.chord))
    (hDxy : Disjoint V(D) ({x, y} : Set V)) (hJD : V(J.chord) ∩ V(D) ⊆ {e}) :
    Disjoint V(J.arm) V(D) := by
  apply Set.disjoint_left.mpr
  intro w hwA hwD
  have hwe : w ≠ e := fun h => Set.disjoint_left.mp J.disjoint_chord he (h ▸ hwA)
  have hde : d ≠ e := by
    rintro rfl
    exact hd.1.2 ((pair_comm J.left J.right) ▸ J.bump.2 ⟨he, hd.1.1⟩)
  obtain ⟨T, hTD, _, hT⟩ := hD.exists_subpath hD.left_mem hwD
  have hJT : Disjoint V(J.chord) V(T) := by
    apply Set.disjoint_left.mpr
    intro v hvJ hvT
    have hv : v = e := hJD ⟨hvJ, hTD.vertexSet_mono hvT⟩
    subst v
    exact (GM16.subpath_inter_ends_subset hD hT hTD ⟨hvT, Or.inr rfl⟩).elim
      (fun h => hde h.symm) (fun h => hwe h.symm)
  exact Set.disjoint_left.mp
    (J.arm_disjoint_path_of_outside_endpoint hcover hT hd (hDxy.mono_left hTD.vertexSet_mono) hJT)
    hwA hT.right_mem

private theorem ExteriorFanJump.extend_chord_or_touch {x y a b : V} {F : Set V}
    (J : ExteriorFanJump S x y a b F) (K : ExteriorFanJump S y x a b F)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    {d e q r : V} (hD : IsGraphPathWithEnds S.G K.chord d e)
    (hDb : V(K.chord) ∩ S.Ω.bar ⊆ {d, e})
    (hJ : IsGraphPathWithEnds S.G J.chord q r) (hq : q ∈ S.Ω.bar) (hr : r ∈ S.Ω.bar)
    (hJb : V(J.chord) ∩ S.Ω.bar ⊆ {q, r})
    (hd : d ∈ S.Ω.interval J.right J.left) (hMeet : (V(K.chord) ∩ V(J.chord)).Nonempty) :
    (∃ C, IsBump S C d r ∧ Disjoint V(C) V(J.arm) ∧ V(C) ⊆ V(J.chord) ∪ V(K.chord)) ∨
      (e = q ∧ V(K.chord) ∩ V(J.chord) = {q}) := by
  have hdJ : d ∉ V(J.chord) := by
    intro hm
    exact hd.1.2 ((pair_comm J.left J.right) ▸ J.bump.2 ⟨hm, hd.1.1⟩)
  obtain ⟨z, hz, R, hRK, hR, hRv, _⟩ := hD.exists_first_hit hMeet
  have hRS := hR.mono hD.le
  have hRd : Disjoint V(J.arm) V(R) :=
    J.arm_disjoint_path_to_chord hcover hRS hd hz.2
      (((pair_comm y x) ▸ K.chord_avoids_hubs : Disjoint V(K.chord) ({x, y} : Set V)).mono_left
        hRK.vertexSet_mono) (by rw [inter_comm, hRv])
  by_cases hzq : z = q
  · subst q
    have hez : e = z := (hDb ⟨hz.1, hq⟩).elim
      (fun he => (hdJ (he ▸ hz.2)).elim) Eq.symm
    have hEq : R = K.chord :=
      ((hez.symm ▸ hD : IsGraphPathWithEnds S.G K.chord d z).eq_of_le_of_same_ends hRS hRK)
    exact Or.inr ⟨hez, hEq ▸ hRv⟩
  obtain ⟨T, hTJ, _, hT⟩ := hJ.exists_subpath hz.2 hJ.right_mem
  have hRT : V(R) ∩ V(T) = {z} := by
    refine ((inter_subset_inter_right _ hTJ.vertexSet_mono).trans_eq hRv).antisymm ?_
    rintro w rfl
    exact ⟨hRS.right_mem, hT.left_mem⟩
  let C := subgraphUnion S.G R T
  have hV : V(C) = V(R) ∪ V(T) := vertexSet_subgraphUnion _ _ _
  have hCv : V(C) ⊆ V(J.chord) ∪ V(K.chord) :=
    hV.symm ▸ union_subset (hRK.vertexSet_mono.trans subset_union_right)
      (hTJ.vertexSet_mono.trans subset_union_left)
  have hCr : Disjoint V(C) V(J.arm) := hV.symm ▸ disjoint_union_left.mpr
    ⟨hRd.symm, J.disjoint_chord.mono_left hTJ.vertexSet_mono⟩
  refine Or.inl ⟨C, ⟨⟨hRS.subgraphUnion hT hRT, fun he => hdJ (he.symm ▸ hJ.right_mem), hd.1.1, hr⟩,
    ?_⟩, hCr, hCv⟩
  rw [hV]
  rintro w ⟨(hw | hw), hwb⟩
  · rcases GM16.subpath_inter_ends_subset hD hRS hRK ⟨hw, hDb ⟨hRK.vertexSet_mono hw, hwb⟩⟩
      with he | he
    · exact Or.inl he
    · have hze := hJb ⟨hz.2, he ▸ hwb⟩
      exact Or.inr (he.trans (hze.resolve_left hzq))
  · rcases hJb ⟨hTJ.vertexSet_mono hw, hwb⟩ with he | he
    · rcases GM16.subpath_inter_ends_subset hJ hT hTJ ⟨hw, Or.inl he⟩ with he' | he'
      · exact (hzq (he'.symm.trans he)).elim
      · exact Or.inr he'
    · exact Or.inr he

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

/-- When the two exterior chords meet in a connected subgraph off the
boundary, their exterior prefixes and the common subgraph supply one neck.
In particular this applies to a single internal point of intersection. -/
theorem hasTurtle_of_connected_exterior_chord_intersection {x y a b : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    (J : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
    (K : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j)))
    (hconn : IsGraphConnected (subgraphInter S.G J.chord K.chord))
    (hinterior : Disjoint (V(J.chord) ∩ V(K.chord)) S.Ω.bar)
    (hfan : S.Ω.IsClockwiseSeq [a, u 0, v 1, u 2, v 3, b]) : HasTurtle S := by
  classical
  let F := ⋃ j, V(P j) ∪ V(Q j)
  let I := subgraphInter S.G J.chord K.chord
  have hIV : V(I) = V(J.chord) ∩ V(K.chord) := vertexSet_subgraphInter _ _ _
  have hIne : (V(J.chord) ∩ V(K.chord)).Nonempty := hIV ▸ hconn.1
  obtain ⟨n, t, ht, hbar, hzero⟩ := clockwise_enum_from (hfan.2.1 a (by simp))
  let rank (w : V) : Fin (n + 1) := if hw : w ∈ S.Ω.bar then
    (show w ∈ range t from hbar.symm ▸ hw).choose else 0
  have at_rank {w : V} (hw : w ∈ S.Ω.bar) : t (rank w) = w := by
    unfold rank
    rw [dite_eq_left hw]
    exact (show w ∈ range t from hbar.symm ▸ hw).choose_spec
  have step {p q : V} (ho : S.Ω.IsClockwise3 a p q) : rank p < rank q := by
    apply zero_index_clockwise_lt ht
    rwa [hzero, at_rank (ho.2.1 _ (by simp)), at_rank (ho.2.1 _ (by simp))]
  have between {p q r : V} (hp : p ∈ S.Ω.bar) (hq : q ∈ S.Ω.bar) (hr : r ∈ S.Ω.bar)
      (hpq : rank p < rank q) (hqr : rank q < rank r) : q ∈ S.Ω.interval p r := by
    have hm := (mem_interval_iff_indices ht (hpq.trans hqr)).mpr ⟨hpq, hqr⟩
    rwa [at_rank hp, at_rank hq, at_rank hr] at hm
  have jump_ranks {x y : V} (D : ExteriorFanJump S x y a b F) :
      rank b < rank D.left ∧ rank D.left < rank D.foot ∧ rank D.foot < rank D.right := by
    have ho : S.Ω.IsClockwiseSeq [a, b, D.left, D.foot, D.right] :=
      D.clockwise.append_comm (L₁ := [b, D.left, D.foot, D.right]) (L₂ := [a])
    exact ⟨step (ho.sublist (by exterior_sublist)), step (ho.sublist (by exterior_sublist)),
      step (ho.sublist (by exterior_sublist))⟩
  have hj := jump_ranks J
  have hk := jump_ranks K
  have hbarJ (v : V) (hv : v ∈ [J.left, J.foot, J.right]) : v ∈ S.Ω.bar :=
    J.clockwise.2.1 _ (List.mem_cons_of_mem _ (List.mem_append_left [a] hv))
  have hbarK (v : V) (hv : v ∈ [K.left, K.foot, K.right]) : v ∈ S.Ω.bar :=
    K.clockwise.2.1 _ (List.mem_cons_of_mem _ (List.mem_append_left [a] hv))
  have ne {p q : V} (hpJ : p ∈ V(J.chord)) (hqK : q ∈ V(K.chord))
      (hp : p ∈ S.Ω.bar) (hq : q ∈ S.Ω.bar) : rank p ≠ rank q := by
    intro he
    have hpq : p = q := by rw [← at_rank hp, ← at_rank hq, he]
    exact Set.disjoint_left.mp hinterior ⟨hpJ, hpq ▸ hqK⟩ hp
  have hleft := ne J.bump.1.1.left_mem K.bump.1.1.left_mem J.bump.1.2.2.1 K.bump.1.2.2.1
  have hright := ne J.bump.1.1.right_mem K.bump.1.1.right_mem J.bump.1.2.2.2 K.bump.1.2.2.2
  have hxy (A B : Graph V E) (hAB : S.IsCross A B) :
      ((V(A) ∪ V(B)) ∩ ({y, x} : Set V)).Nonempty := pair_comm x y ▸ hcover _ _ hAB
  let W := V(J.chord) ∪ V(K.chord)
  let Arms := V(J.arm) ∪ V(K.arm)
  have exteriorPrefix {x y d e : V} (A : ExteriorFanJump S x y a b F) (B : ExteriorFanJump S y x a b F)
      (hc : ∀ X Y, S.IsCross X Y → ((V(X) ∪ V(Y)) ∩ ({y, x} : Set V)).Nonempty)
      (hD : IsGraphPathWithEnds S.G A.chord d e) (hDb : V(A.chord) ∩ S.Ω.bar ⊆ {d, e})
      (hd : d ∈ S.Ω.interval B.right B.left)
      (hn : (V(A.chord) ∩ V(B.chord)).Nonempty) :
      ∃ z ∈ V(A.chord) ∩ V(B.chord), ∃ R : Graph V E,
        IsGraphPathWithEnds S.G R d z ∧ R ≤ A.chord ∧
        Disjoint V(R) (V(A.arm) ∪ V(B.arm)) ∧ V(R) ∩ S.Ω.bar ⊆ {d, z} := by
    obtain ⟨z, hz, R, hRA, hR, hRb, _⟩ := hD.exists_first_hit hn
    refine ⟨z, hz, R, hR.mono hD.le, hRA,
      disjoint_union_right.mpr ⟨A.disjoint_chord.mono_left hRA.vertexSet_mono, ?_⟩, ?_⟩
    · apply Disjoint.symm
      apply B.arm_disjoint_path_to_chord hc (hR.mono hD.le) hd hz.2
        (((pair_comm x y) ▸ A.chord_avoids_hubs : Disjoint V(A.chord) ({y, x} : Set V)).mono_left
          hRA.vertexSet_mono)
      rw [inter_comm, hRb]
    · rintro w ⟨hwR, hw⟩
      exact GM16.subpath_inter_ends_subset hD (hR.mono hD.le) hRA
        ⟨hwR, hDb ⟨hRA.vertexSet_mono hwR, hw⟩⟩
  have select_left : ∃ l ∈ S.Ω.bar, rank b < rank l ∧ rank l < rank J.foot ∧ rank l < rank K.foot ∧
      ∃ z ∈ V(I), ∃ R : Graph V E, IsGraphPathWithEnds S.G R l z ∧
        V(R) ⊆ W ∧ Disjoint V(R) Arms ∧ V(R) ∩ S.Ω.bar ⊆ {l, z} := by
    rcases lt_or_gt_of_ne hleft with hl | hl
    · have hgap := between J.bump.1.2.2.1 K.bump.1.2.2.1 K.bump.1.2.2.2 hl (hk.2.1.trans hk.2.2)
      obtain ⟨z, hz, R, hR, hRJ, hdis, hbd⟩ := exteriorPrefix J K hxy J.bump.1.1 J.bump.2
        (S.Ω.mem_interval_rotate_right hgap) hIne
      exact ⟨J.left, J.bump.1.2.2.1, hj.1, hj.2.1, hl.trans hk.2.1, z, hIV.symm ▸ hz, R, hR,
        hRJ.vertexSet_mono.trans subset_union_left, hdis, hbd⟩
    · have hgap := between K.bump.1.2.2.1 J.bump.1.2.2.1 J.bump.1.2.2.2 hl (hj.2.1.trans hj.2.2)
      obtain ⟨z, hz, R, hR, hRK, hdis, hbd⟩ := exteriorPrefix K J hcover K.bump.1.1 K.bump.2
        (S.Ω.mem_interval_rotate_right hgap) (inter_comm _ _ ▸ hIne)
      exact ⟨K.left, K.bump.1.2.2.1, hk.1, hl.trans hj.2.1, hk.2.1, z,
        hIV.symm ▸ ⟨hz.2, hz.1⟩, R, hR, hRK.vertexSet_mono.trans subset_union_right,
        by simpa only [Arms, union_comm (V(K.arm)) (V(J.arm))] using hdis, hbd⟩
  have select_right : ∃ r ∈ S.Ω.bar, rank J.foot < rank r ∧ rank K.foot < rank r ∧
      ∃ z ∈ V(I), ∃ R : Graph V E, IsGraphPathWithEnds S.G R r z ∧
        V(R) ⊆ W ∧ Disjoint V(R) Arms ∧ V(R) ∩ S.Ω.bar ⊆ {r, z} := by
    rcases lt_or_gt_of_ne hright with hr | hr
    · have hgap := between J.bump.1.2.2.1 J.bump.1.2.2.2 K.bump.1.2.2.2 (hj.2.1.trans hj.2.2) hr
      obtain ⟨z, hz, R, hR, hRK, hdis, hbd⟩ := exteriorPrefix K J hcover K.bump.1.1.symm
        (K.bump.2.trans (pair_comm _ _).subset) (S.Ω.mem_interval_rotate_left hgap)
        (inter_comm _ _ ▸ hIne)
      exact ⟨K.right, K.bump.1.2.2.2, hj.2.2.trans hr, hk.2.2, z, hIV.symm ▸ ⟨hz.2, hz.1⟩, R, hR,
        hRK.vertexSet_mono.trans subset_union_right, by simpa only [Arms, union_comm (V(K.arm)) (V(J.arm))] using hdis, hbd⟩
    · have hgap := between K.bump.1.2.2.1 K.bump.1.2.2.2 J.bump.1.2.2.2 (hk.2.1.trans hk.2.2) hr
      obtain ⟨z, hz, R, hR, hRJ, hdis, hbd⟩ := exteriorPrefix J K hxy J.bump.1.1.symm
        (J.bump.2.trans (pair_comm _ _).subset) (S.Ω.mem_interval_rotate_left hgap) hIne
      exact ⟨J.right, J.bump.1.2.2.2, hj.2.2, hk.2.2.trans hr, z, hIV.symm ▸ hz, R, hR,
        hRJ.vertexSet_mono.trans subset_union_left, hdis, hbd⟩
  obtain ⟨l, hl, hbl, hlj, hlk, z, hz, L, hL, hLW, hLA, hLbar⟩ := select_left
  obtain ⟨r, hr, hjr, hkr, w, hw, R, hR, hRW, hRA, hRbar⟩ := select_right
  have hi : I ≤ S.G := (subgraphInter_le_left J.bump.1.1.le K.bump.1.1.le).trans J.bump.1.1.le
  let A := subgraphUnion S.G L I
  let B := subgraphUnion S.G A R
  have hAle : A ≤ S.G := subgraphUnion_le hL.le hi
  have hBle : B ≤ S.G := subgraphUnion_le hAle hR.le
  have hA : IsGraphConnected A := isGraphConnected_subgraphUnion hL.le hi
    hL.isGraphConnected hconn ⟨z, hL.right_mem, hz⟩
  have hB : IsGraphConnected B := isGraphConnected_subgraphUnion hAle hR.le hA
    hR.isGraphConnected ⟨w, Or.inr hw, hR.right_mem⟩
  obtain ⟨Wlr⟩ := hB.2 l (Or.inl (Or.inl hL.left_mem)) r (Or.inr hR.left_mem)
  obtain ⟨N, hN, _, _⟩ := exists_isGraphPathWithEnds_of_walk Wlr
  have hNV : V(N) ⊆ (V(L) ∪ V(I)) ∪ V(R) := hN.le.vertexSet_mono
  have hNbar : V(N) ∩ S.Ω.bar ⊆ {l, r} := by
    rintro p ⟨hp, hb⟩
    rcases hNV hp with (hp | hp) | hp
    · rcases hLbar ⟨hp, hb⟩ with he | he
      · exact Or.inl he
      · exact (Set.disjoint_left.mp hinterior (hIV ▸ hz) (he ▸ hb)).elim
    · exact (Set.disjoint_left.mp hinterior (hIV ▸ hp) hb).elim
    · rcases hRbar ⟨hp, hb⟩ with he | he
      · exact Or.inr he
      · exact (Set.disjoint_left.mp hinterior (hIV ▸ hw) (he ▸ hb)).elim
  have hNW : V(N) ⊆ W := hNV.trans
    (union_subset (union_subset hLW (hIV.symm ▸ inter_subset_left.trans subset_union_left)) hRW)
  have hNA : Disjoint V(N) Arms := by
    have hIA : Disjoint V(I) Arms := disjoint_union_right.mpr
      ⟨J.disjoint_chord.mono_left (hIV.symm ▸ inter_subset_left),
        K.disjoint_chord.mono_left (hIV.symm ▸ inter_subset_right)⟩
    exact (disjoint_union_left.mpr ⟨disjoint_union_left.mpr ⟨hLA, hIA⟩, hRA⟩).mono_left hNV
  have hNF : Disjoint V(N) F := (disjoint_union_left.mpr
    ⟨J.avoids_fan.mono_left subset_union_left, K.avoids_fan.mono_left subset_union_left⟩).mono_left hNW
  have h₀₁ := step (hfan.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (u 0) (v 1))
  have h₁₂ := step (hfan.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (v 1) (u 2))
  have h₂₃ := step (hfan.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (u 2) (v 3))
  have h₃b := step (hfan.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (v 3) b)
  let T : List V := [u 0, v 1, u 2, v 3, l, r]
  have horder : T.Pairwise (fun p q => rank p < rank q) := by
    apply List.IsChain.pairwise
    simp only [T, List.isChain_cons_cons, List.isChain_singleton, and_true]
    exact ⟨h₀₁, h₁₂, h₂₃, h₃b.trans hbl, hlj.trans hjr⟩
  have hT (p : V) (hp : p ∈ T) : p ∈ S.Ω.bar := by
    simp only [T, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hfan.2.1 _ (by simp), hfan.2.1 _ (by simp), hfan.2.1 _ (by simp),
      hfan.2.1 _ (by simp), hl, hr]
  let f (i : Fin T.length) := rank (T.get i)
  have hf : StrictMono f := fun i j hij => List.pairwise_iff_getElem.mp horder _ _ i.isLt j.isLt hij
  have hf' (i : Fin T.length) : t (f i) = T.get i := at_rank (hT _ (List.get_mem T i))
  have ho : S.Ω.IsClockwiseSeq T := by
    simpa only [Function.comp_def, hf', List.ofFn_get] using clockwise_sublist_of_strictMono ht hf
  have hlr : l ≠ r := fun he => (hlj.trans hjr).ne (congrArg rank he)
  exact hasTurtle_of_fan_with_exterior_bump_and_two_arms h hx hy ho
    ⟨⟨hN.mono hBle, hlr, hl, hr⟩, hNbar⟩ hNF
    (between hl (hbarJ _ (by simp)) hr hlj hjr) (between hl (hbarK _ (by simp)) hr hlk hkr)
    J.arm_path.symm K.arm_path.symm
    (J.arm_interior_disjoint (disjoint_union_right.mp hNA).1.symm)
    (K.arm_interior_disjoint (disjoint_union_right.mp hNA).2.symm)

/-- An intersection permits extending the two chords to common boundary
ends while keeping the two hub arms. A single meeting at the boundary
between the two intervals gives a split neck instead. -/
theorem hasTurtle_or_common_exterior_jump_ends {x y a b : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
    (hcover : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
    (J : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
    (K : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j)))
    (hMeet : (V(J.chord) ∩ V(K.chord)).Nonempty)
    (hfan : S.Ω.IsClockwiseSeq [a, u 0, v 1, u 2, v 3, b])
    (hfan' : S.Ω.IsClockwiseSeq [a, v 0, u 1, v 2, u 3, b]) :
    HasTurtle S ∨ ∃ (J' : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
      (K' : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j))),
      J'.left = K'.left ∧ J'.right = K'.right ∧ J'.chord ≠ K'.chord := by
  classical
  obtain ⟨n, t, ht, hbar, hzero⟩ := clockwise_enum_from (hfan.2.1 a (by simp))
  let rank (w : V) : Fin (n + 1) := if hw : w ∈ S.Ω.bar then
    (show w ∈ range t from hbar.symm ▸ hw).choose else 0
  have at_rank {w : V} (hw : w ∈ S.Ω.bar) : t (rank w) = w := by
    unfold rank
    rw [dite_eq_left hw]
    exact (show w ∈ range t from hbar.symm ▸ hw).choose_spec
  have inj {p q : V} (hp : p ∈ S.Ω.bar) (hq : q ∈ S.Ω.bar) (he : rank p = rank q) : p = q := by
    rw [← at_rank hp, ← at_rank hq, he]
  have step {p q : V} (ho : S.Ω.IsClockwise3 a p q) : rank p < rank q := by
    apply zero_index_clockwise_lt ht
    rwa [hzero, at_rank (ho.2.1 _ (by simp)), at_rank (ho.2.1 _ (by simp))]
  have between {p q r : V} (hp : p ∈ S.Ω.bar) (hq : q ∈ S.Ω.bar) (hr : r ∈ S.Ω.bar)
      (hpq : rank p < rank q) (hqr : rank q < rank r) : q ∈ S.Ω.interval p r := by
    have hm := (mem_interval_iff_indices ht (hpq.trans hqr)).mpr ⟨hpq, hqr⟩
    rwa [at_rank hp, at_rank hq, at_rank hr] at hm
  have clock {L : List V} (hL : ∀ w ∈ L, w ∈ S.Ω.bar)
      (ho : L.Pairwise (fun p q => rank p < rank q)) : S.Ω.IsClockwiseSeq L := by
    let f (i : Fin L.length) := rank (L.get i)
    have hf : StrictMono f := fun i j hij => List.pairwise_iff_getElem.mp ho _ _ i.isLt j.isLt hij
    have hv (i : Fin L.length) : t (f i) = L.get i := at_rank (hL _ (List.get_mem L i))
    simpa only [Function.comp_def, hv, List.ofFn_get] using clockwise_sublist_of_strictMono ht hf
  have ranks {x y : V} {F : Set V} (D : ExteriorFanJump S x y a b F) :
      rank b < rank D.left ∧ rank D.left < rank D.foot ∧ rank D.foot < rank D.right := by
    have ho : S.Ω.IsClockwiseSeq [a, b, D.left, D.foot, D.right] :=
      D.clockwise.append_comm (L₁ := [b, D.left, D.foot, D.right]) (L₂ := [a])
    exact ⟨step (ho.sublist (by exterior_sublist)), step (ho.sublist (by exterior_sublist)),
      step (ho.sublist (by exterior_sublist))⟩
  have foot_bar {x y : V} {F : Set V} (D : ExteriorFanJump S x y a b F) : D.foot ∈ S.Ω.bar :=
    D.clockwise.2.1 _ (by simp)
  have ha := hfan.2.1 a (by simp)
  have hb := hfan.2.1 b (by simp)
  have hzero' : rank a = 0 := (List.nodup_ofFn.mp ht.1) ((at_rank ha).trans hzero.symm)
  have hab : rank a < rank b := by
    rw [hzero']
    exact lt_of_le_of_ne (Fin.zero_le _) (fun he => by
      have he' := inj ha hb (hzero'.trans he)
      exact (List.nodup_cons.mp hfan.1).1 (he' ▸ List.mem_cons_of_mem _ (by simp) :
        a ∈ [u 0, v 1, u 2, v 3, b]))
  have update {x y : V} {F : Set V} (A : ExteriorFanJump S x y a b F) (B : ExteriorFanJump S y x a b F)
      {C : Graph V E} {l r : V} (hC : IsBump S C l r) (hCA : Disjoint V(C) V(A.arm))
      (hCv : V(C) ⊆ V(A.chord) ∪ V(B.chord))
      (hbl : rank b < rank l) (hlf : rank l < rank A.foot) (hfr : rank A.foot < rank r) :
      ∃ A' : ExteriorFanJump S x y a b F, A'.left = l ∧ A'.right = r ∧ A'.chord = C := by
    have ho : S.Ω.IsClockwiseSeq [a, b, l, A.foot, r] := by
      apply clock
      · intro w hw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
        rcases hw with rfl | rfl | rfl | rfl | rfl
        exacts [ha, hb, hC.1.2.2.1, foot_bar A, hC.1.2.2.2]
      · apply List.IsChain.pairwise
        simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using
          And.intro hab (And.intro hbl (And.intro hlf hfr))
    let A' : ExteriorFanJump S x y a b F :=
      { A with
        left := l
        right := r
        chord := C
        bump := hC
        clockwise := ho.append_comm (L₁ := [a]) (L₂ := [b, l, A.foot, r])
        disjoint_chord := hCA
        avoids_other_hub := ?_
        avoids_fan := ?_ }
    refine ⟨A', rfl, rfl, rfl⟩
    · rintro (hyC | hyA)
      · have hy' : Disjoint (V(A.chord) ∪ V(B.chord)) ({x, y} : Set V) := disjoint_union_left.mpr
          ⟨A.chord_avoids_hubs, pair_comm y x ▸ B.chord_avoids_hubs⟩
        exact Set.disjoint_left.mp hy' (hCv hyC) (Or.inr rfl)
      · exact A.avoids_other_hub (Or.inr hyA)
    · apply disjoint_union_left.mpr
      exact ⟨(disjoint_union_left.mpr ⟨A.avoids_fan.mono_left subset_union_left,
        B.avoids_fan.mono_left subset_union_left⟩).mono_left hCv,
        A.avoids_fan.mono_left subset_union_right⟩
  have place {u v : Fin 4 → V} {L : List V}
      (hf : S.Ω.IsClockwiseSeq [a, u 0, v 1, u 2, v 3, b])
      (hL : ∀ w ∈ L, w ∈ S.Ω.bar) (ho : L.IsChain (fun p q => rank p < rank q))
      (hbL : ∀ w ∈ L, rank b < rank w) :
      S.Ω.IsClockwiseSeq ([u 0, v 1, u 2, v 3] ++ L) := by
    apply clock
    · intro w hw
      rcases List.mem_append.mp hw with hw | hw
      · exact hf.2.1 _ (List.mem_cons_of_mem _ (List.mem_append_left [b] hw))
      · exact hL _ hw
    · apply List.IsChain.pairwise
      have h₀₁ := step (hf.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (u 0) (v 1))
      have h₁₂ := step (hf.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (v 1) (u 2))
      have h₂₃ := step (hf.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (u 2) (v 3))
      have h₃b := step (hf.sublist (by exterior_sublist) : S.Ω.IsClockwise3 a (v 3) b)
      cases L with
      | nil =>
        simpa only [List.append_nil, List.isChain_cons_cons, List.isChain_singleton, and_true] using
          And.intro h₀₁ (And.intro h₁₂ h₂₃)
      | cons w L =>
        exact List.isChain_cons_cons.mpr ⟨h₀₁, List.isChain_cons_cons.mpr ⟨h₁₂,
          List.isChain_cons_cons.mpr ⟨h₂₃, List.isChain_cons_cons.mpr ⟨h₃b.trans (hbL _ (by simp)), ho⟩⟩⟩⟩
  have leftward {x y : V} {u v : Fin 4 → V} {P Q : Fin 4 → Graph V E}
      (h : IsFan S x y u v P Q) (hx : x ∉ S.Ω.bar) (hy : y ∉ S.Ω.bar)
      (hc : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
      (A : ExteriorFanJump S x y a b (⋃ j, V(P j) ∪ V(Q j)))
      (B : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j)))
      (hm : (V(A.chord) ∩ V(B.chord)).Nonempty) (hl : rank A.left < rank B.left)
      (hf : S.Ω.IsClockwiseSeq [a, u 0, v 1, u 2, v 3, b]) :
      HasTurtle S ∨ ∃ B' : ExteriorFanJump S y x a b (⋃ j, V(P j) ∪ V(Q j)),
        B'.left = A.left ∧ B'.right = B.right := by
    have hA := ranks A
    have hB := ranks B
    have al := A.bump.1.2.2.1
    have ar := A.bump.1.2.2.2
    have bl := B.bump.1.2.2.1
    have br := B.bump.1.2.2.2
    have hd := S.Ω.mem_interval_rotate_right (between al bl br hl (hB.2.1.trans hB.2.2))
    have hc' (U W : Graph V E) (hUV : S.IsCross U W) :
      ((V(U) ∪ V(W)) ∩ ({y, x} : Set V)).Nonempty := pair_comm x y ▸ hc _ _ hUV
    rcases B.extend_chord_or_touch A hc' A.bump.1.1 A.bump.2 B.bump.1.1 bl br B.bump.2 hd hm with
      ⟨C, hC, hCA, hCv⟩ | ⟨he, hi⟩
    · obtain ⟨B', hl', hr', _⟩ := update B A hC hCA hCv hA.1 (hl.trans hB.2.1) hB.2.2
      exact Or.inr ⟨B', hl', hr'⟩
    · have hgap := between al ar br (hA.2.1.trans hA.2.2) (he ▸ hB.2.1.trans hB.2.2)
      have hd' : B.right ∈ S.Ω.interval A.right A.left := S.Ω.mem_interval_rotate_left hgap
      have hAd : Disjoint V(A.arm) V(B.chord) :=
        A.arm_disjoint_path_to_chord hc B.bump.1.1.symm hd'
          (he ▸ A.bump.1.1.right_mem)
          (pair_comm y x ▸ B.chord_avoids_hubs) (hi ▸ subset_rfl)
      have hBd : Disjoint V(B.arm) V(A.chord) :=
        B.arm_disjoint_path_to_chord hc' A.bump.1.1 hd (he.symm ▸ B.bump.1.1.left_mem)
          (pair_comm x y ▸ A.chord_avoids_hubs) (by rw [inter_comm, hi, he])
      have ho : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3, A.left, A.foot, A.right, B.foot, B.right] := by
        apply place (L := [A.left, A.foot, A.right, B.foot, B.right]) hf
        · intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl
          exacts [al, foot_bar A, ar, foot_bar B, br]
        · simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using
            And.intro hA.2.1 (And.intro hA.2.2
              (And.intro (show rank A.right < rank B.foot from he ▸ hB.2.1) hB.2.2))
        · intro w hw
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hw
          rcases hw with rfl | rfl | rfl | rfl | rfl
          exacts [hA.1, hA.1.trans hA.2.1, hA.1.trans (hA.2.1.trans hA.2.2),
            hB.1.trans hB.2.1, hB.1.trans (hB.2.1.trans hB.2.2)]
      left
      apply hasTurtle_of_fan_with_jumps_at_common_end h hx hy ho A.bump (he.symm ▸ B.bump)
        (by rw [hi, he])
        (disjoint_union_left.mpr ⟨A.avoids_fan.mono_left subset_union_left,
          B.avoids_fan.mono_left subset_union_left⟩) A.arm_path.symm B.arm_path.symm
      · exact A.arm_interior_disjoint (disjoint_union_right.mpr ⟨A.disjoint_chord.symm, hAd⟩)
      · exact B.arm_interior_disjoint (disjoint_union_right.mpr ⟨hBd, B.disjoint_chord.symm⟩)
  have rightward {x y : V} {F : Set V}
      (hc : ∀ A B, S.IsCross A B → ((V(A) ∪ V(B)) ∩ ({x, y} : Set V)).Nonempty)
      (A : ExteriorFanJump S x y a b F) (B : ExteriorFanJump S y x a b F)
      (hl : A.left = B.left) (hr : rank B.right < rank A.right) :
      ∃ B' : ExteriorFanJump S y x a b F, B'.left = A.left ∧ B'.right = A.right := by
    have hA := ranks A
    have hB := ranks B
    have hd := S.Ω.mem_interval_rotate_left (between B.bump.1.2.2.1 B.bump.1.2.2.2 A.bump.1.2.2.2
      (hB.2.1.trans hB.2.2) hr)
    have hm : (V(A.chord) ∩ V(B.chord)).Nonempty :=
      ⟨A.left, A.bump.1.1.left_mem, hl.symm ▸ B.bump.1.1.left_mem⟩
    rcases B.extend_chord_or_touch A (fun U V hUV => pair_comm x y ▸ hc U V hUV)
      A.bump.1.1.symm (A.bump.2.trans (pair_comm _ _).subset)
      B.bump.1.1.symm B.bump.1.2.2.2 B.bump.1.2.2.1 (B.bump.2.trans (pair_comm _ _).subset)
      hd hm with ⟨C, hC, hCA, hCv⟩ | ⟨he, _⟩
    · have hC' : IsBump S C B.left A.right :=
        ⟨Society.IsOmegaPathWithEnds.symm S hC.1, hC.2.trans (pair_comm _ _).subset⟩
      obtain ⟨B', hl', hr', _⟩ := update B A hC' hCA hCv hB.1 hB.2.1 (hB.2.2.trans hr)
      exact ⟨B', hl'.trans hl.symm, hr'⟩
    · exact (B.bump.1.2.1 (hl.symm.trans he)).elim
  have hc' (U W : Graph V E) (hUV : S.IsCross U W) :
      ((V(U) ∪ V(W)) ∩ ({y, x} : Set V)).Nonempty := pair_comm x y ▸ hcover _ _ hUV
  let F := ⋃ j, V(P j) ∪ V(Q j)
  obtain hturtle | ⟨A, B, hAB⟩ : HasTurtle S ∨ ∃ (A : ExteriorFanJump S x y a b F)
      (B : ExteriorFanJump S y x a b F), A.left = B.left := by
    rcases lt_trichotomy (rank J.left) (rank K.left) with hl | hl | hl
    · rcases leftward h hx hy hcover J K hMeet hl hfan with ht | ⟨K', hK', _⟩
      · exact Or.inl ht
      · exact Or.inr ⟨J, K', hK'.symm⟩
    · exact Or.inr ⟨J, K, inj J.bump.1.2.2.1 K.bump.1.2.2.1 hl⟩
    · have he : (⋃ j, V(Q j) ∪ V(P j)) = F := by simp only [F, union_comm]
      rcases leftward (swap_fan h) hy hx hc' (K.restrict he.subset) (J.restrict he.subset)
        (inter_comm _ _ ▸ hMeet) hl hfan' with ht | ⟨J', hJ', _⟩
      · exact Or.inl ht
      · exact Or.inr ⟨J'.restrict he.symm.subset, K, hJ'⟩
  · exact Or.inl hturtle
  obtain ⟨A, B, hl, hr⟩ : ∃ (A : ExteriorFanJump S x y a b F)
      (B : ExteriorFanJump S y x a b F), A.left = B.left ∧ A.right = B.right := by
    rcases lt_trichotomy (rank A.right) (rank B.right) with hr | hr | hr
    · obtain ⟨A', hl', hr'⟩ := rightward hc' B A hAB.symm hr
      exact ⟨A', B, hl', hr'⟩
    · exact ⟨A, B, hAB, inj A.bump.1.2.2.2 B.bump.1.2.2.2 hr⟩
    · obtain ⟨B', hl', hr'⟩ := rightward hcover A B hAB hr
      exact ⟨A, B', hl'.symm, hr'.symm⟩
  by_cases hsame : A.chord = B.chord
  · have hA := ranks A
    have ho : S.Ω.IsClockwiseSeq [u 0, v 1, u 2, v 3, A.left, A.right] := by
      apply place (L := [A.left, A.right]) hfan
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact A.bump.1.2.2.1
        · simpa only [List.mem_singleton.mp hw] using A.bump.1.2.2.2
      · simpa only [List.isChain_cons_cons, List.isChain_singleton, and_true] using hA.2.1.trans hA.2.2
      · intro w hw
        rcases List.mem_cons.mp hw with rfl | hw
        · exact hA.1
        · simpa only [List.mem_singleton.mp hw] using hA.1.trans (hA.2.1.trans hA.2.2)
    exact Or.inl (hasTurtle_of_common_exterior_chord h hx hy A B hsame hl hr ho)
  · exact Or.inr ⟨A, B, hl, hr, hsame⟩

/-- In the rural two-hub deletion case, a large interior fan yields a
classification outcome or two distinct exterior chords with the same ends.
Each chord avoids the attachment path to its own hub. -/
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
        J.left = K.left ∧ J.right = K.right ∧ J.chord ≠ K.chord := by
  rcases nearlyRural_or_two_exterior_fan_jumps (p := 4) h hc hm hx hy hr with
    hnr | ⟨e, a, b, hf, ho, ⟨J⟩, ⟨K⟩⟩
  · exact Or.inl hnr
  let i : Fin m := ⟨0, by omega⟩
  have hx' := (h.2.2.1 i).1.le.vertexSet_mono (h.2.2.1 i).1.left_mem
  have hy' := (h.2.2.1 i).2.1.le.vertexSet_mono (h.2.2.1 i).2.1.left_mem
  have hcover := (rural_delete_two_iff_hits_crosses hc hx' hy' h.1).mp hr
  have hfan : S.Ω.IsClockwiseSeq [a, u (e 0), v (e 1), u (e 2), v (e 3), b] := by
    simpa [List.ofFn_succ] using ho ![u (e 0), v (e 1), u (e 2), v (e 3)] (by
      intro j
      fin_cases j <;> simp)
  have hfan' : S.Ω.IsClockwiseSeq [a, v (e 0), u (e 1), v (e 2), u (e 3), b] := by
    simpa [List.ofFn_succ] using ho ![v (e 0), u (e 1), v (e 2), u (e 3)] (by
      intro j
      fin_cases j <;> simp)
  by_cases hdis : Disjoint V(J.chord) V(K.chord)
  · exact Or.inr (Or.inl (hasTurtle_of_disjoint_exterior_fan_jumps hf hx hy hcover J K hdis hfan hfan'))
  by_cases hconn : IsGraphConnected (subgraphInter S.G J.chord K.chord) ∧
      Disjoint (V(J.chord) ∩ V(K.chord)) S.Ω.bar
  · exact Or.inr (Or.inl (hasTurtle_of_connected_exterior_chord_intersection
      hf hx hy hcover J K hconn.1 hconn.2 hfan))
  rcases hasTurtle_or_common_exterior_jump_ends hf hx hy hcover J K
      (Set.not_disjoint_iff_nonempty_inter.mp hdis) hfan hfan' with ht | hJ
  · exact Or.inr (Or.inl ht)
  · exact Or.inr (Or.inr ⟨e, a, b, hf, ho, hJ⟩)

end Paper2.ExtKNTW18
