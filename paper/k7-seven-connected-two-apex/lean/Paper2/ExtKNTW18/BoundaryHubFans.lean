module

public import Paper2.ExtKNTW18.NestedFans
import Paper2.ExtKNTW18.FanPlacement
import Paper2.ExtKNTW18.FanReroute
import Paper2.ExtKNTW18.RuralLift
import Paper2.ExtKNTW18.WindmillPlacement
import Paper2.ExtLinkages.NestRestriction
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section10g
import GraphMinor.GM14.AnnulusRural
import Mathlib.Combinatorics.Pigeonhole

/-! The nest moves a cross avoiding the second hub onto feet of the first
hub. Rerouting in the union of the cross and the fan preserves the interval
of its feet. Four clean blades in one gap then give an obstruction. -/

@[expose] public section

namespace Paper2.ExtKNTW18

open Set Graph GraphMinor GraphMinor.GM06 GraphMinor.GM09 GraphMinor.Surface

variable {V E : Type} {S : Society V E}

private theorem linked_feet_of_boundary_hub {U : Society V E} {N : Neighborhood V E}
    (hc : S.IsComposition U N) (hbar : Disjoint V(U.G) S.Ω.bar)
    {m : ℕ} {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (hf : IsFan S x y u v P Q) (hx : x ∈ S.Ω.bar)
    {J : Finset (Fin m)} (hJ : ∀ i ∈ J, (V(P i) ∩ V(U.G)).Nonempty) :
    ∃ X : Set V, X.ncard = J.card ∧ X ⊆ Set.range u ∧ X ⊆ N.Ω.bar ∧
      ∃ (L : Fin X.ncard → Graph V E), (∀ i, ∃ a ∈ X, ∃ b ∈ N.Ω₀.bar,
        IsFromToPathWithEnds N.G (L i) N.Ω.bar N.Ω₀.bar a b) ∧
        (Pairwise fun i j => Disjoint V(L i) V(L j)) ∧
        ∀ i, Disjoint V(L i) ({x, y} : Set V) := by
  classical
  let e := J.orderEmbOfCardLe (le_rfl : J.card ≤ J.card)
  let X := Set.range (u ∘ e)
  have hu := hf.2.1 u (fun _ => Or.inl rfl)
  have hX : X.ncard = J.card := by
    rw [ncard_range_of_injective ((List.nodup_ofFn.mp hu.1).comp e.injective), Nat.card_fin]
  have hfeet (i : Fin J.card) : u (e i) ∈ N.Ω.bar :=
    hc.2.1.symm ▸ hu.2.1 _ (List.mem_ofFn.mpr ⟨e i, rfl⟩)
  have tail (i : Fin J.card) : ∃ L : Graph V E, ∃ z ∈ N.Ω₀.bar,
      V(L) ⊆ V(P (e i)) \ {x, y} ∧
      IsFromToPathWithEnds N.G L N.Ω.bar N.Ω₀.bar (u (e i)) z := by
    obtain ⟨z, hz, hzU⟩ := hJ (e i) (J.orderEmbOfCardLe_mem le_rfl i)
    have hzx : z ≠ x := fun he => Set.disjoint_left.mp hbar (he ▸ hzU) hx
    have hp := (hf.2.2.1 (e i)).1
    obtain ⟨L, R, hLP, _, hl, hR, _, hinter, _⟩ := hp.symm.exists_split_at hz
    have hxl : x ∉ V(L) := by
      intro hh
      exact hzx (mem_singleton_iff.mp (hinter ▸ (show x ∈ V(L) ∩ V(R) from ⟨hh, hR.right_mem⟩))).symm
    obtain ⟨a, ha, b, hb, T, hTL, ht⟩ := (hl.mono hp.le).exists_isFromToPathWithEnds (hfeet i) hzU
    have ha' : a = u (e i) := by
      have h := (hf.2.2.1 (e i)).2.2.2.2.1
        ⟨hLP.vertexSet_mono (hTL.vertexSet_mono ht.1.left_mem), hc.2.1 ▸ ha⟩
      exact h.resolve_left (fun he => hxl (he ▸ hTL.vertexSet_mono ht.1.left_mem))
    subst a
    have hb' : b ∈ V(N.G) := by
      obtain ⟨w, hwT, hwN, hwU⟩ := exists_mem_inter_of_isGraphPathWithEnds
        (IsGraphSeparation.symm hc.1.1) ht.1 (N.bar_subset (hfeet i)) hb
      have he : w = b := mem_singleton_iff.mp
        (ht.2.2 ▸ (show w ∈ V(T) ∩ V(U.G) from ⟨hwT, hwU⟩))
      exact he ▸ hwN
    have htN : T ≤ N.G := ht.1.le_right_of_inter_subset hc.1.1
      (fun w hw => ht.2.2 ▸ (show w ∈ V(T) ∩ V(U.G) from ⟨hw.1, hw.2.1⟩))
      (N.bar_subset (hfeet i)) hb'
    have hb₀ : b ∈ N.Ω₀.bar := hc.2.2.1.symm ▸ (hc.2.2.2.symm ▸ ⟨hb, hb'⟩)
    have hinner : V(T) ∩ N.Ω₀.bar = {b} := by
      refine Subset.antisymm (fun w hw => ht.2.2 ▸ ?_) (singleton_subset_iff.mpr ⟨ht.1.right_mem, hb₀⟩)
      exact ⟨hw.1, U.bar_subset (hc.2.2.1 ▸ hw.2)⟩
    have hTp : V(T) ⊆ V(P (e i)) := hTL.vertexSet_mono.trans hLP.vertexSet_mono
    refine ⟨T, b, hb₀, fun w hw => ?_, ht.1.of_le htN, ht.2.1, hinner⟩
    exact ⟨hTp hw, ((hf.2.2.1 (e i)).2.2.1 ⟨hTp hw, fun he => hxl (he ▸ hTL.vertexSet_mono hw)⟩).2⟩
  choose L z hz hsub hL using tail
  let l (i : Fin X.ncard) := Fin.cast hX i
  have hpaths (i : Fin X.ncard) : ∃ a ∈ X, ∃ b ∈ N.Ω₀.bar,
      IsFromToPathWithEnds N.G (L (l i)) N.Ω.bar N.Ω₀.bar a b :=
    ⟨_, mem_range_self (l i), _, hz _, hL _⟩
  have hdis : Pairwise fun i j : Fin X.ncard => Disjoint V(L (l i)) V(L (l j)) := by
    intro i j hij
    exact (hf.2.2.2 (e.injective.ne ((Fin.cast_injective hX).ne hij))).mono
      ((hsub _).trans (sdiff_subset_sdiff_left subset_union_left))
      ((hsub _).trans (sdiff_subset_sdiff_left subset_union_left))
  exact ⟨X, hX, range_comp_subset_range _ _, range_subset_iff.mpr hfeet,
    L ∘ l, hpaths, hdis, fun i => Set.disjoint_left.mpr fun _ hw => (hsub (l i) hw).2⟩

private theorem nearlyRural_or_cross_avoiding_hubs_left {s m : ℕ} (hs : 8 ≤ s) (hm : 15 ≤ m)
    (hc : S.IsKConnected 5) (hn : IsNestedSociety S s) {x y : V} {u v : Fin m → V}
    {P Q : Fin m → Graph V E} (hf : IsFan S x y u v P Q) (hx : x ∈ S.Ω.bar) :
    IsNearlyRural S ∨ ∃ A B, S.IsCross A B ∧ Disjoint (V(A) ∪ V(B)) ({x, y} : Set V) ∧
      (V(A) ∪ V(B)) ∩ S.Ω.bar ⊆ Set.range u := by
  classical
  by_cases hr : IsNearlyRural S
  · exact Or.inl hr
  have hyG : y ∈ V(S.G) := (hf.2.2.1 ⟨0, by omega⟩).2.1.le.vertexSet_mono
    (hf.2.2.1 ⟨0, by omega⟩).2.1.left_mem
  have hycross : ∃ A B, (S.deleteBarVertex y).IsCross A B := by
    by_contra h
    exact hr (nearlyRural_iff_deleteBarVertex.mpr
      ⟨y, hyG, rural_of_no_cross (connected_after_deleting_vertex hyG hc) h⟩)
  obtain ⟨A, B, hAB⟩ := hycross
  obtain ⟨U, N, hcomp, hN, ⟨D, C, hC⟩, hbar⟩ :=
    (hn.mono hs).exists_composition_disjoint_bar (by decide)
  let good := Finset.univ.filter fun i : Fin 8 => y ∉ V(C i)
  have hgood : 7 ≤ good.card := by
    let bad := Finset.univ.filter fun i : Fin 8 => y ∈ V(C i)
    have hb : bad.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj => by
      by_contra hij
      exact Set.disjoint_left.mp (hC.2.1 hij) (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
    have he : good = Finset.univ \ bad := by ext i; simp [good, bad]
    rw [he, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  let e := good.orderEmbOfCardLe hgood
  have hC' : N.IsNest D (C ∘ e) :=
    ⟨fun i => hC.1 (e i), fun i j hij => hC.2.1 (e.injective.ne hij), hC.2.2.choose ∘ e,
      fun i => hC.2.2.choose_spec.1 (e i), fun i => hC.2.2.choose_spec.2.1 (e i),
      fun i j hij => hC.2.2.choose_spec.2.2 _ _ (e.monotone hij)⟩
  let F : Set E := {f | ¬ S.G.Inc f y}
  let S' := ExtLinkages.restrictSocietyEdges S F
  -- Isolating the second hub preserves both boundary orders and every
  -- retained ring, so moving the cross cannot reintroduce that hub.
  have retain {H : Graph V E} (h : H ≤ S.G) (hy : y ∉ V(H)) : E(H) ⊆ F := by
    intro f hf hi
    obtain ⟨a, b, hab⟩ := H.exists_isLink_of_mem_edgeSet hf
    rcases (hi.eq_or_eq_of_isLink (hab.mono h)) with he | he
    · exact hy (he.symm ▸ hab.left_mem)
    · exact hy (he.symm ▸ hab.right_mem)
  obtain ⟨N', D', hcomp', hNG, hΩ, hΩ₀, hnest, _⟩ :=
    ExtLinkages.restrict_edges_retains_nest hcomp hC' F fun i =>
      retain ((hC.1 (e i)).1.trans hcomp.1.1.2.1)
        (Finset.mem_filter.mp (good.orderEmbOfCardLe_mem hgood i)).2
  let J := Finset.univ.filter fun i : Fin m => (V(P i) ∩ V(U.G)).Nonempty
  have hJ : 12 ≤ J.card := by
    let K := Finset.univ \ J
    by_contra! hsmall
    have hK : 4 ≤ K.card := by
      simp only [K, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
      omega
    let f := K.orderEmbOfCardLe hK
    let p (i : Fin m) := if i = f 1 ∨ i = f 3 then v i else u i
    have hclock : S.Ω.IsClockwiseSeq [u (f 0), v (f 1), u (f 2), v (f 3)] := by
      have h := clockwise_sublist_of_strictMono (hf.2.1 p (fun i => by dsimp [p]; split_ifs <;> simp))
        f.strictMono
      simpa [p, f.injective.eq_iff] using h
    let L := subgraphUnion S.G (P (f 0)) (P (f 2))
    let R := subgraphUnion S.G (Q (f 1)) (Q (f 3))
    have hn02 : f 0 ≠ f 2 := f.injective.ne (by decide)
    have hn13 : f 1 ≠ f 3 := f.injective.ne (by decide)
    have hL := (hf.2.2.1 (f 0)).1.symm.subgraphUnion (hf.2.2.1 (f 2)).1
      (fan_arms_intersect_at_hub hf hn02).1
    have hR := (hf.2.2.1 (f 1)).2.1.symm.subgraphUnion (hf.2.2.1 (f 3)).2.1
      (fan_arms_intersect_at_hub hf hn13).2
    have hdis : Disjoint V(L) V(R) := by
      rw [vertexSet_subgraphUnion, vertexSet_subgraphUnion, disjoint_union_left]
      exact ⟨disjoint_union_right.mpr ⟨fan_arms_disjoint hf (f.injective.ne (by decide)),
          fan_arms_disjoint hf (f.injective.ne (by decide))⟩,
        disjoint_union_right.mpr ⟨fan_arms_disjoint hf (f.injective.ne (by decide)),
          fan_arms_disjoint hf (f.injective.ne (by decide))⟩⟩
    have hcross : S.IsCross L R := ⟨hdis, _, _, _, _,
      ⟨hL, (List.nodup_ofFn.mp (hf.2.1 u (fun _ => Or.inl rfl)).1).ne hn02,
        hclock.2.1 _ (by simp), hclock.2.1 _ (by simp)⟩,
      ⟨hR, (List.nodup_ofFn.mp (hf.2.1 v (fun _ => Or.inr rfl)).1).ne hn13,
        hclock.2.1 _ (by simp), hclock.2.1 _ (by simp)⟩, Or.inl hclock⟩
    obtain ⟨z, hz, hzU⟩ := (cross_meets_core hcross hcomp hN).1
    change z ∈ V(subgraphUnion S.G (P (f 0)) (P (f 2))) at hz
    rw [vertexSet_subgraphUnion] at hz
    have miss (i : Fin 4) : ¬ (V(P (f i)) ∩ V(U.G)).Nonempty :=
      fun h => (Finset.mem_sdiff.mp (K.orderEmbOfCardLe_mem hK i)).2
        (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
    exact hz.elim (fun h => miss 0 ⟨z, h, hzU⟩) (fun h => miss 2 ⟨z, h, hzU⟩)
  obtain ⟨X, hX, hXu, hXbar, L, hL, hLdis, hLy⟩ :=
    linked_feet_of_boundary_hub hcomp hbar hf hx (fun i hi => (Finset.mem_filter.mp hi).2 :
      ∀ i ∈ J, (V(P i) ∩ V(U.G)).Nonempty)
  have hlink : N'.IsLinked X := by
    refine ⟨hΩ.symm ▸ hXbar, L, ?_, hLdis⟩
    intro i
    obtain ⟨a, ha, b, hb, hp⟩ := hL i
    have hle : L i ≤ N'.G := hNG.symm ▸ ⟨hp.1.le.vertexSet_mono, fun _ _ _ h =>
      ⟨retain (hp.1.le.trans hcomp.1.1.2.1) (fun hy => Set.disjoint_left.mp (hLy i) hy (Or.inr rfl))
        h.edge_mem, h.mono hp.1.le⟩⟩
    exact ⟨a, ha, b, hΩ₀.symm ▸ hb, hp.1.of_le hle, hΩ.symm ▸ hp.2.1, hΩ₀.symm ▸ hp.2.2⟩
  obtain ⟨⟨hd, a, b, c, d, hA, hB, hcross⟩, hyAB⟩ := isCross_deleteBarVertex_iff.mp hAB
  have narrow {H : Graph V E} {a b : V} (h : S.IsOmegaPathWithEnds H a b) (hy : y ∉ V(H)) :
      S'.IsOmegaPathWithEnds H a b := by
    refine ⟨h.1.of_le ⟨h.1.le.vertexSet_mono, fun _ _ _ hl =>
      ⟨retain h.1.le hy hl.edge_mem, hl.mono h.1.le⟩⟩, h.2⟩
  have hAB' : S'.IsCross A B :=
    ⟨hd, a, b, c, d, narrow hA (fun h => hyAB (Or.inl h)), narrow hB (fun h => hyAB (Or.inr h)), hcross⟩
  obtain ⟨M, K, hMK, hend⟩ := cross_with_boundary_in_linked_set hAB' hcomp' ⟨D', _, hnest⟩ hlink
    (hX.symm ▸ hJ)
  obtain ⟨hmk, a, b, c, d, hM, hK, hab⟩ := hMK
  have hle : S'.G ≤ S.G := restrict_le
  have hyoff {H : Graph V E} {a b : V} (h : S'.IsOmegaPathWithEnds H a b) : y ∉ V(H) := by
    intro hyH
    obtain ⟨f, _, hf⟩ := h.1.exists_inc_of_mem_of_ne h.2.1 hyH
    obtain ⟨w, hw⟩ := hf
    have hh := hw.mono h.1.le
    exact hh.1 ⟨w, hh.2⟩
  have hxoff : x ∉ V(M) ∪ V(K) := by
    intro h
    obtain ⟨i, hi⟩ := hXu (hend ⟨h, hx⟩)
    exact (hf.2.2.1 i).2.2.2.2.2.2.1 (Or.inl hi)
  exact Or.inr ⟨M, K, ⟨hmk, a, b, c, d, ⟨hM.1.mono hle, hM.2⟩,
    ⟨hK.1.mono hle, hK.2⟩, hab⟩, Set.disjoint_left.mpr (fun _ h he => by
      rcases he with rfl | rfl
      · exact hxoff h
      · exact h.elim (hyoff hM) (hyoff hK)), hend.trans hXu⟩

private theorem clean_cross_on_fan_feet {m : ℕ} {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (hf : IsFan S x y u v P Q) {A B : Graph V E} (hAB : S.IsCross A B)
    (hhubs : Disjoint (V(A) ∪ V(B)) ({x, y} : Set V))
    (hfeet : (V(A) ∪ V(B)) ∩ S.Ω.bar ⊆ range u ∪ range v) :
    ∃ (A B : Graph V E) (a b c d : V) (I : Finset (Fin m)),
      IsBump S A a c ∧ IsBump S B b d ∧ Disjoint V(A) V(B) ∧ S.Ω.Crosses a c b d ∧
      ({a, b, c, d} : Set V) ⊆ range u ∪ range v ∧ I.card ≤ 4 ∧
      ∀ i ∉ I, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)) := by
  let F := (E(A) ∪ E(B)) ∪ ⋃ i, E(P i) ∪ E(Q i)
  let S' := ExtLinkages.restrictSocietyEdges S F
  have hle {H : Graph V E} (h : H ≤ S.G) (he : E(H) ⊆ F) : H ≤ S'.G :=
    ⟨h.vertexSet_mono, fun _ _ _ h => ⟨he h.edge_mem, h.mono ‹H ≤ S.G›⟩⟩
  have hp (i : Fin m) : E(P i) ⊆ F := fun _ he => Or.inr (mem_iUnion.mpr ⟨i, Or.inl he⟩)
  have hq (i : Fin m) : E(Q i) ⊆ F := fun _ he => Or.inr (mem_iUnion.mpr ⟨i, Or.inr he⟩)
  have hf' : IsFan S' x y u v P Q := by
    refine ⟨hf.1, hf.2.1, fun i => ?_, hf.2.2.2⟩
    obtain ⟨hP, hQ, hrest⟩ := hf.2.2.1 i
    exact ⟨hP.of_le (hle hP.le (hp i)), hQ.of_le (hle hQ.le (hq i)), hrest⟩
  have hAB' : S'.IsCross A B := by
    obtain ⟨hd, a, b, c, d, ha, hb, ho⟩ := hAB
    exact ⟨hd, a, b, c, d, ⟨ha.1.of_le (hle ha.1.le (subset_union_left.trans subset_union_left)), ha.2⟩,
      ⟨hb.1.of_le (hle hb.1.le (subset_union_right.trans subset_union_left)), hb.2⟩, ho⟩
  obtain ⟨L, R, a, b, c, d, I, hL, hR, hd, ho, hh, hI, hdis⟩ := fan_cross_avoiding_most_blades hf'
    ⟨A, B, isCross_deleteBarVertex_iff.mpr ⟨isCross_deleteBarVertex_iff.mpr
      ⟨hAB', fun h => Set.disjoint_left.mp hhubs h (Or.inl rfl)⟩,
      fun h => Set.disjoint_left.mp hhubs h (Or.inr rfl)⟩⟩
  have foot {H : Graph V E} {a b w : V} (h : S'.IsOmegaPathWithEnds H a b)
      (hw : w ∈ V(H)) (hwb : w ∈ S.Ω.bar) (hwh : w ∉ ({x, y} : Set V)) :
      w ∈ range u ∪ range v := by
    obtain ⟨e, _, z, hz⟩ := h.1.exists_inc_of_mem_of_ne h.2.1 hw
    obtain ⟨he, hg⟩ := hz.mono h.1.le
    obtain ⟨_, a, b, c, d, hA, hB, _⟩ := hAB
    rcases he with (he | he) | he
    · exact hfeet ⟨Or.inl ((hA.1.le.isLink_iff he).mpr hg).left_mem, hwb⟩
    · exact hfeet ⟨Or.inr ((hB.1.le.isLink_iff he).mpr hg).left_mem, hwb⟩
    · obtain ⟨i, hi | hi⟩ := mem_iUnion.mp he
      · have hmem := (((hf.2.2.1 i).1.le.isLink_iff hi).mpr hg).left_mem
        exact Or.inl ⟨i, ((hf.2.2.1 i).2.2.2.2.1 ⟨hmem, hwb⟩).resolve_left
          (fun he => hwh (Or.inl he)) |>.symm⟩
      · have hmem := (((hf.2.2.1 i).2.1.le.isLink_iff hi).mpr hg).left_mem
        exact Or.inr ⟨i, ((hf.2.2.1 i).2.2.2.2.2.1 ⟨hmem, hwb⟩).resolve_left
          (fun he => hwh (Or.inr he)) |>.symm⟩
  have left {w : V} (hw : w ∈ V(L)) (hb : w ∈ S.Ω.bar) :=
    foot hL.1 hw hb (Set.disjoint_left.mp hh (Or.inl hw))
  have right {w : V} (hw : w ∈ V(R)) (hb : w ∈ S.Ω.bar) :=
    foot hR.1 hw hb (Set.disjoint_left.mp hh (Or.inr hw))
  exact ⟨L, R, a, b, c, d, I, ⟨⟨hL.1.1.mono restrict_le, hL.1.2⟩, hL.2.subset⟩,
    ⟨⟨hR.1.1.mono restrict_le, hR.1.2⟩, hR.2.subset⟩, hd, ho, by
      rintro _ (rfl | rfl | rfl | rfl)
      · exact left hL.1.1.left_mem hL.1.2.2.1
      · exact right hR.1.1.left_mem hR.1.2.2.1
      · exact left hL.1.1.right_mem hL.1.2.2.2
      · exact right hR.1.1.right_mem hR.1.2.2.2, hI, hdis⟩

private theorem swap_fan {m : ℕ} {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (h : IsFan S x y u v P Q) : IsFan S y x v u Q P := by
  refine ⟨h.1.symm, fun f hf => h.2.1 f (fun i => (hf i).symm), ?_, ?_⟩
  · intro i
    obtain ⟨hp, hq, hpv, hqv, hpb, hqb, hu, hv⟩ := h.2.2.1 i
    simpa only [pair_comm y x] using And.intro hq ⟨hp, hqv, hpv, hqb, hpb, hv, hu⟩
  · intro i j hij
    simpa only [union_comm (V(Q i)) (V(P i)), union_comm (V(Q j)) (V(P j)), pair_comm y x]
      using h.2.2.2 hij

private theorem bump_symm {P : Graph V E} {a b : V} (h : IsBump S P a b) :
    IsBump S P b a :=
  ⟨Society.IsOmegaPathWithEnds.symm S h.1, h.2.trans (pair_comm _ _).subset⟩

local macro "boundary_sublist" : tactic =>
  `(tactic| repeat first | apply List.Sublist.cons_cons | apply List.Sublist.cons |
    exact List.Sublist.slnil)

private theorem clockwise_reverse {Ω : CyclicPerm V} {L : List V}
    (h : Ω.IsClockwiseSeq L) : Ω.reverse.IsClockwiseSeq L.reverse := by
  change Ω⁻¹.IsClockwiseSeq L.reverse
  refine ⟨List.nodup_reverse.mpr h.1, fun w hw => h.2.1 w (List.mem_reverse.mp hw), ?_⟩
  intro i hi
  have hin : i < L.length := by simpa using hi
  let j := L.length - 1 - i
  let k := L.length - 1 - (i + 1) % L.length
  have hj : j < L.length := by dsimp [j]; omega
  have hk : k < L.length := by
    have := Nat.mod_lt (i + 1) (by omega : 0 < L.length)
    dsimp [k]
    omega
  have he : (k + 1) % L.length = j := by
    by_cases hnext : i + 1 < L.length
    · simp only [k, j, Nat.mod_eq_of_lt hnext]
      rw [Nat.mod_eq_of_lt (by omega)]
      omega
    · have hi' : i + 1 = L.length := by omega
      rw [show j = 0 by dsimp [j]; omega, show k + 1 = L.length by simp [k, hi']; omega, Nat.mod_self]
  have hhit := h.2.2 k hk
  have hnext : Ω.FirstHitIn {v | v ∈ L} L[k] L[j] := by simpa only [he] using hhit
  have hrev := GM14.firstHitIn_reverse_of_firstHitIn
    (h.2.1 _ (List.getElem_mem hk)) (List.getElem_mem hk) hnext
  simpa only [List.length_reverse, List.getElem_reverse, List.mem_reverse, j, k] using hrev

private theorem three_of_bumps {A B C : Graph V E} {a b c d e f : V}
    (h : S.Ω.IsClockwiseSeq [a, b, c, d, e, f]) (hA : IsBump S A a d)
    (hB : IsBump S B b e) (hC : IsBump S C c f)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hBC : Disjoint V(B) V(C)) :
    HasSocietyObstruction S := by
  refine Or.inr (Or.inl ⟨![a, b, c], ![d, e, f], ![A, B, C], h, ?_, ?_⟩)
  · intro i
    fin_cases i <;> assumption
  · intro i j hne
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | assumption | symm; assumption

private theorem gridlet_of_bumps {A B C D : Graph V E} {a b c d e f g h : V}
    (ho : S.Ω.IsClockwiseSeq [a, b, c, d, e, f, g, h])
    (hA : IsBump S A a f) (hB : IsBump S B b d) (hC : IsBump S C c h) (hD : IsBump S D e g)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hAD : Disjoint V(A) V(D))
    (hBC : Disjoint V(B) V(C)) (hBD : Disjoint V(B) V(D)) (hCD : Disjoint V(C) V(D)) :
    HasSocietyObstruction S := by
  refine Or.inr (Or.inr (Or.inl ⟨![a, b, c, e], ![f, d, h, g], ![A, B, C, D], Or.inl ho, ?_, ?_⟩))
  · intro i
    fin_cases i <;> assumption
  · have hd : Pairwise fun i j : Fin 4 =>
        Disjoint V((![A, B, C, D] : Fin 4 → Graph V E) i) V((![A, B, C, D] : Fin 4 → Graph V E) j) := by
      intro i j hne
      fin_cases i <;> fin_cases j <;>
        first | exact (hne rfl).elim | assumption | symm; assumption
    intro i j hij w hw
    exact (Set.disjoint_left.mp (hd hij) hw.1 hw.2).elim

/-- The connector starts on the first leg and ends in the gap before the
second crossing pair. -/
private theorem doublecross_of_bumps {Ω : CyclicPerm V} (hΩ : Ω = S.Ω ∨ Ω = S.Ω.reverse)
    {A B C D R : Graph V E} {a b c d e f g h p : V}
    (ho : Ω.IsClockwiseSeq [a, b, c, d, p, e, f, g, h])
    (hA : IsBump S A a c) (hB : IsBump S B b d) (hC : IsBump S C e g) (hD : IsBump S D f h)
    (hR : IsGraphPathWithEnds S.G R a p)
    (hAB : Disjoint V(A) V(B)) (hAC : Disjoint V(A) V(C)) (hAD : Disjoint V(A) V(D))
    (hBC : Disjoint V(B) V(C)) (hBD : Disjoint V(B) V(D)) (hCD : Disjoint V(C) V(D))
    (hdR : Disjoint (V(R) \ {a, p}) (V(A) ∪ V(B) ∪ (V(C) ∪ V(D)))) :
    HasSocietyObstruction S := by
  have gap {a b c : V} (h : Ω.IsClockwise3 a b c) : b ∈ Ω.interval a c := by
    obtain ⟨hab, _, hbc, _, hb, _⟩ := Ω.isClockwise3_iff.mp h
    exact ⟨⟨hb, fun he => he.elim hab.symm hbc⟩, h⟩
  have hp := gap (show Ω.IsClockwise3 d p f from ho.sublist (by boundary_sublist))
  have hinj : Function.Injective (![a, b, c, d, p, e, f, g, h] : Fin 9 → V) := by
    apply List.nodup_ofFn.mp
    convert ho.1 using 1
    simp only [List.ofFn_succ, List.ofFn_zero]
    rfl
  have distinct {i j : Fin 9} (hij : i ≠ j) :
      (![a, b, c, d, p, e, f, g, h] : Fin 9 → V) i ≠
        (![a, b, c, d, p, e, f, g, h] : Fin 9 → V) j := hinj.ne hij
  refine Or.inr (Or.inr (Or.inr ⟨Ω, ![a, b, e, f], ![c, d, g, h], ![A, B, C, D],
    R, a, p, hΩ, ho.sublist (by boundary_sublist), ?_, ?_, hR,
    ⟨Or.inl hA.1.1.left_mem, ?_⟩, ⟨Or.inr (Or.inr hp), ?_⟩, ?_⟩))
  · intro i
    fin_cases i <;> assumption
  · intro i j hne
    fin_cases i <;> fin_cases j <;>
      first | exact (hne rfl).elim | assumption | symm; assumption
  · rintro (he | he | he)
    · exact distinct (i := 0) (j := 1) (by decide) he
    · exact distinct (i := 0) (j := 2) (by decide) he
    · exact distinct (i := 0) (j := 8) (by decide) he
  · rintro (he | he | he)
    · exact distinct (i := 4) (j := 3) (by decide) he
    · exact distinct (i := 4) (j := 7) (by decide) he
    · exact distinct (i := 4) (j := 6) (by decide) he
  · refine hdR.mono_right ?_
    refine iUnion_subset fun i => ?_
    fin_cases i
    · exact subset_union_left.trans subset_union_left
    · exact subset_union_right.trans subset_union_left
    · exact subset_union_left.trans subset_union_right
    · exact subset_union_right.trans subset_union_right

private def InGap (rank : V → ℕ) (a b c d : V) (g : Fin 5) (w : V) : Prop :=
  match g.val with
  | 0 => rank w < rank a
  | 1 => rank a < rank w ∧ rank w < rank b
  | 2 => rank b < rank w ∧ rank w < rank c
  | 3 => rank c < rank w ∧ rank w < rank d
  | _ => rank d < rank w

private theorem left_arm_bump {m : ℕ} {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (h : IsFan S x y u v P Q) (hx : x ∈ S.Ω.bar) (i : Fin m) : IsBump S (P i) x (u i) :=
  ⟨⟨(h.2.2.1 i).1, fun he => (h.2.2.1 i).2.2.2.2.2.2.1 (Or.inl he.symm), hx,
    (h.2.1 u (fun _ => Or.inl rfl)).2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)⟩,
    (h.2.2.1 i).2.2.2.2.1⟩

private theorem right_arms_bump {m : ℕ} {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (h : IsFan S x y u v P Q) (hy : y ∉ S.Ω.bar) {i j : Fin m} (hij : i ≠ j) :
    IsBump S (subgraphUnion S.G (Q i) (Q j)) (v i) (v j) := by
  have hv := h.2.1 v (fun _ => Or.inr rfl)
  refine ⟨⟨(h.2.2.1 i).2.1.symm.subgraphUnion (h.2.2.1 j).2.1
    (fan_arms_intersect_at_hub h hij).2, (List.nodup_ofFn.mp hv.1).ne hij,
    hv.2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩), hv.2.1 _ (List.mem_ofFn.mpr ⟨j, rfl⟩)⟩, ?_⟩
  rw [vertexSet_subgraphUnion]
  rintro w ⟨hw | hw, hwb⟩
  · exact Or.inl (((h.2.2.1 i).2.2.2.2.2.1 ⟨hw, hwb⟩).resolve_left (fun he => hy (he ▸ hwb)))
  · exact Or.inr (((h.2.2.1 j).2.2.2.2.2.1 ⟨hw, hwb⟩).resolve_left (fun he => hy (he ▸ hwb)))

private theorem left_arm_internal_disjoint {m : ℕ} {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (h : IsFan S x y u v P Q) {i j : Fin m} (hij : i ≠ j) :
    Disjoint (V(P i) \ {x, u i}) V(P j) := Set.disjoint_left.mpr fun _ hw hw' =>
  hw.2 (Or.inl (mem_singleton_iff.mp ((fan_arms_intersect_at_hub h hij).1 ▸ ⟨hw.1, hw'⟩)))

local macro "ranked_boundary " clk:ident hu:ident hv:ident step:ident : tactic =>
  `(tactic| refine $clk _ ?_ ?_ <;>
    first
    | (simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
       repeat' apply And.intro
       all_goals first
         | assumption
         | exact $hu _
         | exact $hv _)
    | (apply List.IsChain.pairwise
       simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
       repeat' constructor
       all_goals first
         | exact $step (by decide) (Or.inl rfl) (Or.inl rfl)
         | exact $step (by decide) (Or.inl rfl) (Or.inr rfl)
         | exact $step (by decide) (Or.inr rfl) (Or.inl rfl)
         | exact $step (by decide) (Or.inr rfl) (Or.inr rfl)
         | omega))

set_option maxHeartbeats 1500000 in
private theorem obstruction_of_ordered_boundary_arms {x y : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∈ S.Ω.bar) (hy : y ∈ S.Ω.bar) (rank : V → ℕ)
    (clk : ∀ L : List V, (∀ w ∈ L, w ∈ S.Ω.bar) →
      L.Pairwise (fun a b => rank a < rank b) → S.Ω.IsClockwiseSeq L)
    (step : ∀ {i j : Fin 4} {w z : V}, i < j → (w = u i ∨ w = v i) →
      (z = u j ∨ z = v j) → rank w < rank z)
    {A B : Graph V E} {a b c d : V} (hA : IsBump S A a c) (hB : IsBump S B b d)
    (hd : Disjoint V(A) V(B)) (hav : ∀ i, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)))
    (rab : rank a < rank b) (rbc : rank b < rank c) (rcd : rank c < rank d)
    (rdx : rank d < rank x) (rxy : rank x < rank y)
    (endU : ∀ i, rank (u i) < rank x) (endV : ∀ i, rank (v i) < rank x)
    (g : Fin 5) (gU : ∀ i, InGap rank a b c d g (u i)) (gV : ∀ i, InGap rank a b c d g (v i)) :
    HasSocietyObstruction S := by
  have p (i) := left_arm_bump h hx i
  have q (i) := left_arm_bump (swap_fan h) hy i
  have hu (i) := (p i).1.2.2.2
  have hv (i) := (q i).1.2.2.2
  have ha := hA.1.2.2.1
  have hb := hB.1.2.2.1
  have hc := hA.1.2.2.2
  have he := hB.1.2.2.2
  have ap (i) := (hav i).mono subset_union_left subset_union_left
  have aq (i) := (hav i).mono subset_union_left subset_union_right
  have bp (i) := (hav i).mono subset_union_right subset_union_left
  have bq (i) := (hav i).mono subset_union_right subset_union_right
  have pq {i j : Fin 4} (hne : i ≠ j) := fan_arms_disjoint h hne
  have ru := endU 1
  have rv := endV 2
  have g1u := gU 0
  have g2u := gU 2
  have g1v := gV 1
  have g0v := gV 0
  fin_cases g
  · simp [InGap] at g2u
    have ho : S.Ω.IsClockwiseSeq ([u 0, v 1, u 2, a, b, c, d] ++ [x, y]) := by
      change S.Ω.IsClockwiseSeq [u 0, v 1, u 2, a, b, c, d, x, y]
      ranked_boundary clk hu hv step
    exact doublecross_of_bumps (Or.inl rfl) ho.append_comm (p 0) (q 1) hA hB (p 2).1.1
      (pq (by decide)) (ap 0).symm (bp 0).symm (aq 1).symm (bq 1).symm hd
      (disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨left_arm_internal_disjoint h (by decide), (pq (by decide)).mono_left sdiff_subset⟩,
        (hav 2).symm.mono_left (sdiff_subset.trans subset_union_left)⟩)
  · simp [InGap] at g1u g1v
    have ho : S.Ω.IsClockwiseSeq ([a] ++ [u 0, v 1, c, x, y]) := by
      change S.Ω.IsClockwiseSeq [a, u 0, v 1, c, x, y]
      ranked_boundary clk hu hv step
    exact three_of_bumps ho.append_comm (bump_symm (p 0)) (bump_symm (q 1)) (bump_symm hA)
      (pq (by decide)) (ap 0).symm (aq 1).symm
  · simp [InGap] at g1u g1v
    have ho : S.Ω.IsClockwiseSeq ([a] ++ [u 0, v 1, c, x, y]) := by
      change S.Ω.IsClockwiseSeq [a, u 0, v 1, c, x, y]
      ranked_boundary clk hu hv step
    exact three_of_bumps ho.append_comm (bump_symm (p 0)) (bump_symm (q 1)) (bump_symm hA)
      (pq (by decide)) (ap 0).symm (aq 1).symm
  · simp [InGap] at g1u g1v
    have ho : S.Ω.IsClockwiseSeq ([b] ++ [u 0, v 1, d, x, y]) := by
      change S.Ω.IsClockwiseSeq [b, u 0, v 1, d, x, y]
      ranked_boundary clk hu hv step
    exact three_of_bumps ho.append_comm (bump_symm (p 0)) (bump_symm (q 1)) (bump_symm hB)
      (pq (by decide)) (bp 0).symm (bq 1).symm
  · simp [InGap] at g0v
    have ho : S.Ω.IsClockwiseSeq [a, b, c, d, v 0, u 1, v 2, x, y] := by
      ranked_boundary clk hu hv step
    have ho' : S.Ω.reverse.IsClockwiseSeq [y, x, v 2, u 1, v 0, d, c, b, a] := by
      simpa using clockwise_reverse ho
    exact doublecross_of_bumps (Or.inr rfl) ho' (q 2) (p 1) (bump_symm hB) (bump_symm hA) (q 0).1.1
      (pq (by decide)).symm (bq 2).symm (aq 2).symm (bp 1).symm (ap 1).symm hd.symm
      (disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨left_arm_internal_disjoint (swap_fan h) (by decide), (pq (by decide)).symm.mono_left sdiff_subset⟩,
        by rw [union_comm V(B) V(A)]; exact (hav 0).symm.mono_left (sdiff_subset.trans subset_union_right)⟩)

set_option maxHeartbeats 1500000 in
private theorem obstruction_of_ordered_interior_arms {x y : V} {u v : Fin 4 → V}
    {P Q : Fin 4 → Graph V E} (h : IsFan S x y u v P Q)
    (hx : x ∈ S.Ω.bar) (hy : y ∉ S.Ω.bar) (rank : V → ℕ)
    (clk : ∀ L : List V, (∀ w ∈ L, w ∈ S.Ω.bar) →
      L.Pairwise (fun a b => rank a < rank b) → S.Ω.IsClockwiseSeq L)
    (step : ∀ {i j : Fin 4} {w z : V}, i < j → (w = u i ∨ w = v i) →
      (z = u j ∨ z = v j) → rank w < rank z)
    {A B : Graph V E} {a b c d : V} (hA : IsBump S A a c) (hB : IsBump S B b d)
    (hd : Disjoint V(A) V(B)) (hav : ∀ i, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)))
    (rab : rank a < rank b) (rbc : rank b < rank c) (rcd : rank c < rank d) (rdx : rank d < rank x)
    (endU : ∀ i, rank (u i) < rank x) (endV : ∀ i, rank (v i) < rank x)
    (g : Fin 5) (gU : ∀ i, InGap rank a b c d g (u i)) (gV : ∀ i, InGap rank a b c d g (v i)) :
    HasSocietyObstruction S := by
  have p (i) := left_arm_bump h hx i
  let R (i j : Fin 4) := subgraphUnion S.G (Q i) (Q j)
  have q {i j : Fin 4} (hne : i ≠ j) : IsBump S (R i j) (v i) (v j) := right_arms_bump h hy hne
  have hu (i) := (p i).1.2.2.2
  have hv (i) := (h.2.1 v (fun _ => Or.inr rfl)).2.1 _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
  have ha := hA.1.2.2.1
  have hb := hB.1.2.2.1
  have hc := hA.1.2.2.2
  have he := hB.1.2.2.2
  have ap (i) := (hav i).mono subset_union_left subset_union_left
  have bp (i) := (hav i).mono subset_union_right subset_union_left
  have abr (i j) : Disjoint (V(A) ∪ V(B)) V(R i j) := by
    dsimp only [R]
    rw [vertexSet_subgraphUnion]
    exact disjoint_union_right.mpr ⟨(hav i).mono_right subset_union_right, (hav j).mono_right subset_union_right⟩
  have pr {i j k : Fin 4} (hij : i ≠ j) (hik : i ≠ k) : Disjoint V(P i) V(R j k) := by
    dsimp only [R]
    rw [vertexSet_subgraphUnion]
    exact disjoint_union_right.mpr ⟨fan_arms_disjoint h hij, fan_arms_disjoint h hik⟩
  have ru := endU 1
  have rv := endV 3
  have gl0 := gU 0
  have gl1 := gU 1
  have gl3 := gU 3
  have gr0 := gV 0
  have gr2 := gV 2
  fin_cases g
  · simp [InGap] at gl3
    have ho : S.Ω.IsClockwiseSeq ([v 0, u 1, v 2, u 3, a, b, c, d] ++ [x]) := by
      change S.Ω.IsClockwiseSeq [v 0, u 1, v 2, u 3, a, b, c, d, x]
      ranked_boundary clk hu hv step
    exact doublecross_of_bumps (Or.inl rfl) ho.append_comm (p 1) (q (by decide)) hA hB (p 3).1.1
      (pr (by decide) (by decide)) (ap 1).symm (bp 1).symm ((abr 0 2).mono_left subset_union_left).symm
      ((abr 0 2).mono_left subset_union_right).symm hd
      (disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨left_arm_internal_disjoint h (by decide), (pr (by decide) (by decide)).mono_left sdiff_subset⟩,
        (hav 3).symm.mono_left (sdiff_subset.trans subset_union_left)⟩)
  · simp [InGap] at gr0 gr2
    have ho : S.Ω.IsClockwiseSeq [a, v 0, u 1, v 2, b, c, d, x] := by
      ranked_boundary clk hu hv step
    exact gridlet_of_bumps ho hA (q (by decide)) (bump_symm (p 1)) hB
      ((abr 0 2).mono_left subset_union_left) (ap 1) hd (pr (by decide) (by decide)).symm
      ((abr 0 2).mono_left subset_union_right).symm (bp 1).symm
  · simp [InGap] at gl1
    have ho : S.Ω.IsClockwiseSeq ([a, b] ++ [u 1, c, d, x]) := by
      change S.Ω.IsClockwiseSeq [a, b, u 1, c, d, x]
      ranked_boundary clk hu hv step
    exact three_of_bumps ho.append_comm (bump_symm (p 1)) (bump_symm hA) (bump_symm hB)
      (ap 1).symm (bp 1).symm hd
  · simp [InGap] at gr0 gr2
    have ho : S.Ω.IsClockwiseSeq ([a, b, c, v 0, u 1, v 2, d] ++ [x]) := by
      change S.Ω.IsClockwiseSeq [a, b, c, v 0, u 1, v 2, d, x]
      ranked_boundary clk hu hv step
    exact gridlet_of_bumps ho.append_comm (p 1) hA hB (q (by decide)) (ap 1).symm (bp 1).symm
      (pr (by decide) (by decide)) hd ((abr 0 2).mono_left subset_union_left)
      ((abr 0 2).mono_left subset_union_right)
  · simp [InGap] at gl0
    have ho : S.Ω.IsClockwiseSeq [a, b, c, d, u 0, v 1, u 2, v 3, x] := by
      ranked_boundary clk hu hv step
    have ho' : S.Ω.reverse.IsClockwiseSeq [x, v 3, u 2, v 1, u 0, d, c, b, a] := by
      simpa using clockwise_reverse ho
    exact doublecross_of_bumps (Or.inr rfl) ho' (p 2) (q (by decide)) (bump_symm hB) (bump_symm hA) (p 0).1.1
      (pr (by decide) (by decide)) (bp 2).symm (ap 2).symm ((abr 3 1).mono_left subset_union_right).symm
      ((abr 3 1).mono_left subset_union_left).symm hd.symm
      (disjoint_union_right.mpr ⟨disjoint_union_right.mpr
        ⟨left_arm_internal_disjoint h (by decide), (pr (by decide) (by decide)).mono_left sdiff_subset⟩,
        by rw [union_comm V(B) V(A)]; exact (hav 0).symm.mono_left (sdiff_subset.trans subset_union_left)⟩)

set_option maxHeartbeats 2000000 in
private theorem obstruction_of_clean_cross_within_fan_interval {m : ℕ} {x y l r : V}
    {u v : Fin m → V} {P Q : Fin m → Graph V E} (hf : IsFan S x y u v P Q)
    (hm : 20 ≤ m) (hx : x ∈ S.Ω.bar) (hl : l ∈ S.Ω.bar) (hr : r ∈ S.Ω.bar) (hlr : l ≠ r)
    (hout : Disjoint (closedSocietyInterval S.Ω l r) ({x, y} : Set V))
    (hfeet : ∀ i, u i ∈ S.Ω.interval l r ∧ v i ∈ S.Ω.interval l r)
    (horder : ∀ f : Fin m → V, (∀ j, f j = u j ∨ f j = v j) →
      S.Ω.IsClockwiseSeq ([l] ++ List.ofFn f ++ [r]))
    {A B : Graph V E} {a b c d : V} {I : Finset (Fin m)}
    (hA : IsBump S A a c) (hB : IsBump S B b d) (hd : Disjoint V(A) V(B))
    (hcw : S.Ω.Crosses a c b d) (hbfeet : ({a, b, c, d} : Set V) ⊆ range u ∪ range v)
    (hI : I.card ≤ 4) (hav : ∀ i ∉ I, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i))) :
    HasSocietyObstruction S := by
  classical
  obtain ⟨n, t, ht, htr, htl⟩ := clockwise_enum_from hl
  let idx (w : V) : Fin (n + 1) := if hw : w ∈ S.Ω.bar then
    (show w ∈ range t from htr.symm ▸ hw).choose else 0
  let rank (w : V) : ℕ := (idx w).val
  have at_idx {w : V} (hw : w ∈ S.Ω.bar) : t (idx w) = w := by
    simp only [idx, dite_eq_left hw]
    exact (show w ∈ range t from htr.symm ▸ hw).choose_spec
  have inj {w z : V} (hw : w ∈ S.Ω.bar) (hz : z ∈ S.Ω.bar) (he : rank w = rank z) : w = z :=
    (at_idx hw).symm.trans ((congrArg t (Fin.ext he)).trans (at_idx hz))
  have hzero : idx l = 0 := (List.nodup_ofFn.mp ht.1) ((at_idx hl).trans htl.symm)
  have hpos : idx l < idx r := by
    rw [hzero]
    exact lt_of_le_of_ne (Fin.zero_le _) (fun he => hlr (inj hl hr (congrArg Fin.val (hzero.trans he))))
  have clk (L : List V) (hL : ∀ w ∈ L, w ∈ S.Ω.bar)
      (hO : L.Pairwise (fun y w => rank y < rank w)) : S.Ω.IsClockwiseSeq L := by
    let f (i : Fin L.length) := idx (L.get i)
    have hmono : StrictMono f := fun i j hij => List.pairwise_iff_getElem.mp hO _ _ i.isLt j.isLt hij
    have hw (i : Fin L.length) : t (f i) = L.get i := at_idx (hL _ (List.get_mem L i))
    simpa only [Function.comp_def, hw, List.ofFn_get] using clockwise_sublist_of_strictMono ht hmono
  have lt_of_clock {a b c : V} (hr : rank a < rank c) (h : S.Ω.IsClockwise3 a b c) :
      rank a < rank b ∧ rank b < rank c := by
    obtain ⟨hab, _, hbc, _, hb, _⟩ := S.Ω.isClockwise3_iff.mp h
    have hmem : b ∈ S.Ω.interval a c := ⟨⟨hb, fun he => he.elim hab.symm hbc⟩, h⟩
    have ha := at_idx (h.2.1 _ (by simp : a ∈ [a, b, c]))
    have hc := at_idx (h.2.1 _ (by simp : c ∈ [a, b, c]))
    exact (mem_interval_iff_indices ht (show idx a < idx c from hr)).mp
      (ha.symm ▸ hc.symm ▸ (at_idx hb).symm ▸ hmem)
  have step {i j : Fin m} {w z : V} (hij : i < j)
      (hw : w = u i ∨ w = v i) (hz : z = u j ∨ z = v j) : rank w < rank z := by
    let f (k : Fin m) := if k = i then w else if k = j then z else u k
    have hval (k : Fin m) : f k = u k ∨ f k = v k := by
      dsimp only [f]
      split_ifs with hi hj
      · exact hi.symm ▸ hw
      · exact hj.symm ▸ hz
      · exact Or.inl rfl
    have h := S.Ω.mem_interval_of_lt (horder f hval) (i₁ := 0) (i₂ := i.val + 1) (i₃ := j.val + 1)
      (by omega) (by omega) (by simp)
    have hc : S.Ω.IsClockwise3 l w z := by
      simpa [List.getElem_append, f, hij.ne, hij.ne.symm, i.isLt, j.isLt] using h.2
    apply zero_index_clockwise_lt ht
    rw [htl, at_idx (hc.2.1 _ (by simp : w ∈ [l, w, z])),
      at_idx (hc.2.1 _ (by simp : z ∈ [l, w, z]))]
    exact hc
  have foot_interval {w : V} (hw : w ∈ range u ∪ range v) : w ∈ S.Ω.interval l r := by
    rcases hw with ⟨i, rfl⟩ | ⟨i, rfl⟩
    · exact (hfeet i).1
    · exact (hfeet i).2
  have before_hub {w z : V} (hw : w ∈ range u ∪ range v)
      (hz : z ∈ S.Ω.bar) (hhub : z ∈ ({x, y} : Set V)) : rank w < rank z := by
    have hw' := foot_interval hw
    have hi := (mem_interval_iff_indices ht hpos).mp
      ((at_idx hl).symm ▸ (at_idx hr).symm ▸ (at_idx hw'.1.1).symm ▸ hw')
    have hz' : rank r < rank z := by
      by_contra! hzr
      have hout' : z ∉ closedSocietyInterval S.Ω l r := fun h => Set.disjoint_left.mp hout h hhub
      have hlz : idx l < idx z := by
        rw [hzero]
        exact lt_of_le_of_ne (Fin.zero_le _) fun he =>
          hout' (Or.inl (Or.inl (inj hl hz (congrArg Fin.val (hzero.trans he))).symm))
      rcases hzr.lt_or_eq with hzr | hzr
      · exact hout' (Or.inr (at_idx hl ▸ at_idx hr ▸ at_idx hz ▸
          (mem_interval_iff_indices ht hpos).mpr ⟨hlz, hzr⟩))
      · exact hout' (Or.inl (Or.inr (inj hz hr hzr)))
    exact lt_trans hi.2 hz'
  let good := Finset.univ \ I
  have hgood : 5 * 3 < good.card := by
    simp only [good, Finset.card_sdiff, Finset.inter_univ, Finset.card_univ, Fintype.card_fin]
    omega
  have avoid (i : Fin m) (hi : i ∈ good) := hav i (Finset.mem_sdiff.mp hi).2
  have place {A B : Graph V E} {a b c d : V} (hA : IsBump S A a c) (hB : IsBump S B b d)
      (hd : Disjoint V(A) V(B)) (hfAB : ({a, b, c, d} : Set V) ⊆ range u ∪ range v)
      (hav : ∀ i ∈ good, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)))
      (rab : rank a < rank b) (rbc : rank b < rank c) (rcd : rank c < rank d) :
      HasSocietyObstruction S := by
    let g (i : Fin m) : Fin 5 := if rank (u i) < rank a then 0
      else if rank (u i) < rank b then 1 else if rank (u i) < rank c then 2
      else if rank (u i) < rank d then 3 else 4
    obtain ⟨k, _, hk⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
      (s := good) (t := Finset.univ) (f := g) (n := 3) (fun _ _ => Finset.mem_univ _) (by simpa using hgood)
    let J := good.filter fun i => g i = k
    have hJ : 4 ≤ J.card := Nat.succ_le_of_lt hk
    let e := J.orderEmbOfCardLe hJ
    have he (i) := Finset.mem_filter.mp (J.orderEmbOfCardLe_mem hJ i)
    have rel {w : V} (hw : w ∈ range u ∪ range v) (hAB : w ∈ V(A) ∪ V(B))
        (i : Fin 4) : (rank (u (e i)) < rank w ∧ rank (v (e i)) < rank w) ∨
          (rank w < rank (u (e i)) ∧ rank w < rank (v (e i))) := by
      obtain ⟨j, hj⟩ := show ∃ j, w = u j ∨ w = v j by
        rcases hw with ⟨j, rfl⟩ | ⟨j, rfl⟩
        · exact ⟨j, Or.inl rfl⟩
        · exact ⟨j, Or.inr rfl⟩
      have hn : e i ≠ j := by
        rintro rfl
        exact Set.disjoint_left.mp (hav (e i) (he i).1) hAB
          (hj.elim (fun h => h.symm ▸ Or.inl (hf.2.2.1 (e i)).1.right_mem)
            (fun h => h.symm ▸ Or.inr (hf.2.2.1 (e i)).2.1.right_mem))
      rcases lt_or_gt_of_ne hn with hn | hn
      · exact Or.inl ⟨step hn (Or.inl rfl) hj, step hn (Or.inr rfl) hj⟩
      · exact Or.inr ⟨step hn hj (Or.inl rfl), step hn hj (Or.inr rfl)⟩
    have fa := hfAB (Or.inl rfl : a ∈ ({a, b, c, d} : Set V))
    have fb := hfAB (Or.inr (Or.inl rfl) : b ∈ ({a, b, c, d} : Set V))
    have fc := hfAB (Or.inr (Or.inr (Or.inl rfl)) : c ∈ ({a, b, c, d} : Set V))
    have fd := hfAB (Or.inr (Or.inr (Or.inr rfl)) : d ∈ ({a, b, c, d} : Set V))
    have selected (i : Fin 4) : InGap rank a b c d k (u (e i)) ∧ InGap rank a b c d k (v (e i)) := by
      have hi : g (e i) = k := (he i).2
      have ha := rel fa (Or.inl hA.1.1.left_mem) i
      have hb := rel fb (Or.inr hB.1.1.left_mem) i
      have hc := rel fc (Or.inl hA.1.1.right_mem) i
      have hd := rel fd (Or.inr hB.1.1.right_mem) i
      dsimp only [g] at hi
      split_ifs at hi <;> rw [← hi] <;> simp [InGap] <;> omega
    have newFan : IsFan S x y (u ∘ e) (v ∘ e) (P ∘ e) (Q ∘ e) := by
      refine ⟨hf.1, fun t ht => ?_, fun i => hf.2.2.1 (e i), fun _ _ hne => hf.2.2.2 (e.injective.ne hne)⟩
      let f := Function.extend e t u
      have hfe (i) : f (e i) = t i := e.injective.extend_apply t u i
      have hf' (j) : f j = u j ∨ f j = v j := by
        by_cases hj : ∃ i, e i = j
        · obtain ⟨i, rfl⟩ := hj
          rw [hfe]
          exact ht i
        · exact Or.inl (Function.extend_apply' t u j hj)
      simpa only [Function.comp_def, hfe] using clockwise_sublist_of_strictMono (hf.2.1 f hf') e.strictMono
    have step' {i j : Fin 4} {w z : V} (hij : i < j) (hw : w = u (e i) ∨ w = v (e i))
        (hz : z = u (e j) ∨ z = v (e j)) := step (e.strictMono hij) hw hz
    have outside (z : V) (hz : z ∈ S.Ω.bar) (h : z ∈ ({x, y} : Set V)) :
        rank d < rank z ∧ (∀ i : Fin 4, rank (u (e i)) < rank z) ∧
          ∀ i : Fin 4, rank (v (e i)) < rank z :=
      ⟨before_hub fd hz h, fun i => before_hub (Or.inl (mem_range_self (e i))) hz h,
        fun i => before_hub (Or.inr (mem_range_self (e i))) hz h⟩
    have hx' := outside x hx (Or.inl rfl)
    by_cases hy : y ∈ S.Ω.bar
    · have hy' := outside y hy (Or.inr rfl)
      rcases lt_or_gt_of_ne (fun he => hf.1 (inj hx hy he)) with hxy | hyx
      · exact obstruction_of_ordered_boundary_arms newFan hx hy rank clk step' hA hB hd
          (fun i => hav _ (he i).1) rab rbc rcd hx'.1 hxy hx'.2.1 hx'.2.2 k
          (fun i => (selected i).1) (fun i => (selected i).2)
      · exact obstruction_of_ordered_boundary_arms (swap_fan newFan) hy hx rank clk
          (fun h hw hz => step' h hw.symm hz.symm) hA hB hd
          (fun i => by
            change Disjoint (V(A) ∪ V(B)) (V(Q (e i)) ∪ V(P (e i)))
            rw [union_comm V(Q (e i)) V(P (e i))]
            exact hav _ (he i).1) rab rbc rcd hy'.1 hyx hy'.2.2 hy'.2.1 k
          (fun i => (selected i).2) (fun i => (selected i).1)
    · exact obstruction_of_ordered_interior_arms newFan hx hy rank clk step' hA hB hd
        (fun i => hav _ (he i).1) rab rbc rcd hx'.1 hx'.2.1 hx'.2.2 k
        (fun i => (selected i).1) (fun i => (selected i).2)
  have rotate {a b c d : V} {A B : Graph V E} (hA : IsBump S A a c) (hB : IsBump S B b d)
      (hd : Disjoint V(A) V(B)) (hfAB : ({a, b, c, d} : Set V) ⊆ range u ∪ range v)
      (hav : ∀ i ∈ good, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)))
      (ho : S.Ω.IsClockwiseSeq [a, b, c, d]) : HasSocietyObstruction S := by
    have finish {a b c d : V} {A B : Graph V E} (hA : IsBump S A a c) (hB : IsBump S B b d)
        (hd : Disjoint V(A) V(B)) (hfAB : ({a, b, c, d} : Set V) ⊆ range u ∪ range v)
        (hav : ∀ i ∈ good, Disjoint (V(A) ∪ V(B)) (V(P i) ∪ V(Q i)))
        (ho : S.Ω.IsClockwiseSeq [a, b, c, d]) (hac : rank a < rank c) (had : rank a < rank d) :
        HasSocietyObstruction S :=
      have habc := lt_of_clock hac (ho.sublist (by boundary_sublist) : S.Ω.IsClockwise3 a b c)
      have hacd := lt_of_clock had (ho.sublist (by boundary_sublist) : S.Ω.IsClockwise3 a c d)
      place hA hB hd hfAB hav habc.1 habc.2 hacd.2
    have distinct : Function.Injective (![a, b, c, d] : Fin 4 → V) := by
      apply List.nodup_ofFn.mp
      convert ho.1 using 1
      simp only [List.ofFn_succ, List.ofFn_zero]
      rfl
    have ne {i j : Fin 4} (hne : i ≠ j) :
        rank ((![a, b, c, d] : Fin 4 → V) i) ≠ rank ((![a, b, c, d] : Fin 4 → V) j) := by
      have hm (i : Fin 4) : (![a, b, c, d] : Fin 4 → V) i ∈ S.Ω.bar := by
        fin_cases i <;> exact ho.2.1 _ (by simp)
      exact fun h => distinct.ne hne (inj (hm _) (hm _) h)
    have nab : rank a ≠ rank b := ne (i := 0) (j := 1) (by decide)
    have nac : rank a ≠ rank c := ne (i := 0) (j := 2) (by decide)
    have nad : rank a ≠ rank d := ne (i := 0) (j := 3) (by decide)
    have nbc : rank b ≠ rank c := ne (i := 1) (j := 2) (by decide)
    have nbd : rank b ≠ rank d := ne (i := 1) (j := 3) (by decide)
    have ncd : rank c ≠ rank d := ne (i := 2) (j := 3) (by decide)
    by_cases ha : rank a < rank b ∧ rank a < rank c ∧ rank a < rank d
    · exact finish hA hB hd hfAB hav ho ha.2.1 ha.2.2
    by_cases hb : rank b < rank a ∧ rank b < rank c ∧ rank b < rank d
    · have h : S.Ω.IsClockwiseSeq ([a] ++ [b, c, d]) := ho
      exact finish hB (bump_symm hA) hd.symm (by
        rintro _ (rfl | rfl | rfl | rfl) <;> apply hfAB <;> simp)
        (fun i hi => by rw [union_comm]; exact hav i hi) h.append_comm hb.2.2 hb.1
    by_cases hc : rank c < rank a ∧ rank c < rank b ∧ rank c < rank d
    · have h : S.Ω.IsClockwiseSeq ([a, b] ++ [c, d]) := ho
      exact finish (bump_symm hA) (bump_symm hB) hd (by
        rintro _ (rfl | rfl | rfl | rfl) <;> apply hfAB <;> simp) hav h.append_comm hc.1 hc.2.1
    · have h : S.Ω.IsClockwiseSeq ([a, b, c] ++ [d]) := ho
      exact finish (bump_symm hB) hA hd.symm (by
        rintro _ (rfl | rfl | rfl | rfl) <;> apply hfAB <;> simp)
        (fun i hi => by rw [union_comm]; exact hav i hi) h.append_comm (by omega) (by omega)
  rcases hcw with h | h
  · exact rotate hA hB hd hbfeet avoid h
  · have h' : S.Ω.IsClockwiseSeq ([d, c, b] ++ [a]) := h
    exact rotate hA (bump_symm hB) hd (by
      rintro _ (rfl | rfl | rfl | rfl) <;> apply hbfeet <;> simp) avoid h'.append_comm

/-- In an eight-ring nest, a fan with a boundary hub gives near-rurality
or a society obstruction. A subfan in a hub-free interval supplies the
feet of a cross and four blades disjoint from that cross. -/
theorem nearlyRural_or_obstruction_of_large_boundary_hub_fan {s m : ℕ}
    (hs : 8 ≤ s) (hm : 66 ≤ m) (hc : S.IsKConnected 5) (hn : IsNestedSociety S s)
    {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
    (hf : IsFan S x y u v P Q) (hxy : x ∈ S.Ω.bar ∨ y ∈ S.Ω.bar) :
    IsNearlyRural S ∨ HasSocietyObstruction S := by
  classical
  have left {x y : V} {u v : Fin m → V} {P Q : Fin m → Graph V E}
      (hf : IsFan S x y u v P Q) (hx : x ∈ S.Ω.bar) :
      IsNearlyRural S ∨ HasSocietyObstruction S := by
    have hm' : (20 + 2) * ((∅ : Finset (Fin m)).card + ({x, y} : Finset V).card + 1) ≤ m := by
      rw [Finset.card_empty, zero_add]
      have h := Finset.card_insert_le x ({y} : Finset V)
      rw [Finset.card_singleton] at h
      omega
    obtain ⟨e, l, r, hl, hr, hlr, hout, hfeet, hfan, horder⟩ :=
      subfan_interval_avoiding_marks hf ∅ {x, y} hm'
    rcases nearlyRural_or_cross_avoiding_hubs_left hs (by decide) hc hn hfan hx with hrural | hcross
    · exact Or.inl hrural
    obtain ⟨A, B, hAB, hd, hfeetAB⟩ := hcross
    obtain ⟨C, D, a, b, c, d, I, hC, hD, hCD, hcw, hcfeet, hI, hdis⟩ :=
      clean_cross_on_fan_feet hfan hAB hd (hfeetAB.trans subset_union_left)
    exact Or.inr (obstruction_of_clean_cross_within_fan_interval hfan le_rfl hx hl hr hlr
      (by simpa using hout) (fun i => (hfeet i).2) horder hC hD hCD hcw hcfeet hI hdis)
  exact hxy.elim (left hf) (left (swap_fan hf))

end Paper2.ExtKNTW18
