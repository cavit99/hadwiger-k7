module

public import Paper2.ExtKNTW18.Society
import GraphMinor.GM09.Section9
import GraphMinor.GM09.Section3a
import GraphMinor.GM09.Section2d
import GraphMinor.GM09.Section4b

@[expose] public section

namespace Paper2.ExtKNTW18Nest

open Set Function Graph GraphMinor.GM09

variable {V E : Type} {S U : Society V E} {N : Neighborhood V E}

/-- A disjoint linkage from the ends of a crooked transaction to the
outer boundary extends the transaction without changing its order. -/
theorem crooked_transaction_of_linked_ends
    (hcomp : S.IsComposition U N) (hrural : N.IsRural)
    {F : Set (Graph V E)} (hF : U.IsCrookedTransaction F)
    {X : Set V} (hX : X ⊆ U.Ω.bar) (hfoot : ∀ P ∈ F, V(P) ∩ U.Ω.bar ⊆ X)
    (a : X → V) (L : X → Graph V E)
    (ha : ∀ x, a x ∈ N.Ω.bar)
    (hL : ∀ x, IsFromToPathWithEnds N.G (L x) N.Ω.bar X (a x) x.val)
    (hdisj : Pairwise fun x y => Disjoint V(L x) V(L y)) :
    ∃ F' : Set (Graph V E), S.IsCrookedTransaction F' ∧ F'.ncard = F.ncard := by
  classical
  have hFX : U.transactionEnds F ⊆ X := by
    rintro v ⟨P, hp, w, h⟩
    exact hfoot P hp ⟨h.1.left_mem, h.2.2.1⟩
  have hinj : Injective a := by
    intro x y he
    by_contra hne
    exact Set.disjoint_left.mp (hdisj hne) (hL x).1.left_mem (he.symm ▸ (hL y).1.left_mem)
  have hcross (x y z w : X) (hxy : x ≠ y) (hxz : x ≠ z) (hxw : x ≠ w)
      (hyz : y ≠ z) (hyw : y ≠ w) (hzw : z ≠ w) :
      S.Ω.Crosses (a x) (a y) (a z) (a w) ↔ U.Ω.Crosses x.val y.val z.val w.val := by
    simpa only [hcomp.2.1, hcomp.2.2.1] using crosses_outer_iff_crosses_inner_of_disjoint_paths hrural
      (hL x).1 (ha x) (hcomp.2.2.1.symm ▸ hX x.2) (hL z).1 (ha z) (hcomp.2.2.1.symm ▸ hX z.2)
      (hL y).1 (ha y) (hcomp.2.2.1.symm ▸ hX y.2) (hL w).1 (ha w) (hcomp.2.2.1.symm ▸ hX w.2)
      (hdisj hxz) (hdisj hxy) (hdisj hxw) (hdisj hyz.symm) (hdisj hzw) (hdisj hyw)
  obtain ⟨A, B, hf⟩ := hF.1
  let Y := range a
  let A' := a '' {x : X | x.val ∈ A}
  let B' := a '' {x : X | x.val ∈ B}
  have hY : Y ⊆ S.Ω.bar := range_subset_iff.mpr fun x => hcomp.2.1 ▸ ha x
  have hAB : Disjoint A' B' := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ ⟨y, hy, he⟩
    exact Set.disjoint_left.mp hf.2.1.2.2.1 (show x.val ∈ A from hx)
      ((hinj he) ▸ (show y.val ∈ B from hy))
  have hf' : (S.Ω.restrict Y hY).IsFence A' B' := by
    rw [CyclicPerm.IsFence, S.Ω.restrict_bar hY]
    refine ⟨image_subset_range _ _, image_subset_range _ _, hAB, ?_, ?_⟩
    · refine (union_subset (image_subset_range _ _) (image_subset_range _ _)).antisymm ?_
      rintro _ ⟨x, rfl⟩
      have h : x.val ∈ A ∪ B := hf.2.1.2.2.2.1.symm ▸ hX x.2
      rcases h with hx | hx
      · exact Or.inl ⟨x, hx, rfl⟩
      · exact Or.inr ⟨x, hx, rfl⟩
    · rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hxy _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hzw hc
      have hd (p q : X) (hp : p.val ∈ A) (hq : q.val ∈ B) : p ≠ q :=
        fun h => Set.disjoint_left.mp hf.2.1.2.2.1 hp (h.symm ▸ hq)
      have hc' := (S.Ω.crosses_restrict_iff hY).mp hc |>.2.2.2.2
      exact hf.2.1.2.2.2.2 _ hx _ hy (fun h => hxy (congrArg a (Subtype.ext h)))
        _ hz _ hw (fun h => hzw (congrArg a (Subtype.ext h)))
        ((hcross x y z w (fun h => hxy (congrArg a h)) (hd x z hx hz) (hd x w hx hw)
          (hd y z hy hz) (hd y w hy hw) (fun h => hzw (congrArg a h))).mp hc')
  obtain ⟨Aₒ, Bₒ, hfₒ, hAₒ, hBₒ⟩ := S.Ω.exists_isFence_of_restrict hY hf'
  have hends (P : F) : ∃ x y : X, x.val ∈ A ∧ y.val ∈ B ∧
      U.IsOmegaPathWithEnds P.val x.val y.val := by
    obtain ⟨x, hx, y, hy, hp⟩ := hf.2.2 P.val P.2
    exact ⟨⟨x, hFX (hp.mem_transactionEnds_left U P.2)⟩,
      ⟨y, hFX (hp.mem_transactionEnds_right U P.2)⟩, hx, hy, hp⟩
  choose x y hx hy hP using hends
  let append (P : F) := subgraphUnion S.G (L (x P)) P.val
  let lift (P : F) := subgraphUnion S.G (append P) (L (y P))
  have hPL (P : F) (z : X) : V(P.val) ∩ V(L z) ⊆ {z.val} := by
    intro v hv
    apply (hL z).2.2 ▸ (show v ∈ V(L z) ∩ X from ⟨hv.2, ?_⟩)
    exact hfoot P.val P.2 ⟨hv.1, hcomp.2.2.2.symm ▸
      ⟨(hP P).1.le.vertexSet_mono hv.1, (hL z).1.le.vertexSet_mono hv.2⟩⟩
  have hxy (P : F) : x P ≠ y P := fun h => (hP P).2.1 (congrArg Subtype.val h)
  have hp (P : F) : S.IsOmegaPathWithEnds (lift P) (a (x P)) (a (y P)) := by
    have hl := (hL (x P)).1.mono hcomp.1.1.2.1
    have hr := (hL (y P)).1.symm.mono hcomp.1.1.2.1
    have hm := (hP P).1.mono hcomp.1.1.1
    have hlm : V(L (x P)) ∩ V(P.val) = {↑(x P)} := by
      refine (inter_comm _ _ ▸ hPL P (x P)).antisymm ?_
      exact singleton_subset_iff.mpr ⟨hl.right_mem, hm.left_mem⟩
    have hleft := hl.subgraphUnion hm hlm
    have hmr : V(append P) ∩ V(L (y P)) = {↑(y P)} := by
      refine Subset.antisymm ?_ (singleton_subset_iff.mpr ⟨hleft.right_mem, hr.left_mem⟩)
      rw [show V(append P) = V(L (x P)) ∪ V(P.val) from rfl, union_inter_distrib_right]
      exact union_subset (fun _ hv => (Set.disjoint_left.mp (hdisj (hxy P)) hv.1 hv.2).elim)
        (hPL P (y P))
    exact ⟨hleft.subgraphUnion hr hmr, hinj.ne (hxy P), hcomp.2.1 ▸ ha _, hcomp.2.1 ▸ ha _⟩
  have hd (P Q : F) (hne : P ≠ Q) : Disjoint V(lift P) V(lift Q) := by
    have hPQ := hf.1.2 P.2 Q.2 (fun h => hne (Subtype.ext h))
    have hgap {z : X} (hz : z.val ∈ V(Q.val)) : Disjoint V(P.val) V(L z) := by
      rw [Set.disjoint_left]
      intro v hv hvL
      have h := mem_singleton_iff.mp (hPL P z ⟨hv, hvL⟩)
      exact Set.disjoint_left.mp hPQ (h ▸ hv) hz
    have hgap' {z : X} (hz : z.val ∈ V(P.val)) : Disjoint V(L z) V(Q.val) := by
      rw [Set.disjoint_left]
      intro v hvL hv
      have h := mem_singleton_iff.mp (hPL Q z ⟨hv, hvL⟩)
      exact Set.disjoint_left.mp hPQ hz (h ▸ hv)
    have hxP := (hP P).1.left_mem
    have hyP := (hP P).1.right_mem
    have hxQ := (hP Q).1.left_mem
    have hyQ := (hP Q).1.right_mem
    have hne' {i j : X} (hi : i.val ∈ V(P.val)) (hj : j.val ∈ V(Q.val)) : i ≠ j :=
      fun h => Set.disjoint_left.mp hPQ hi (h.symm ▸ hj)
    have parts (J : Set V) (h₁ : Disjoint J V(L (x Q))) (h₂ : Disjoint J V(Q.val))
        (h₃ : Disjoint J V(L (y Q))) : Disjoint J V(lift Q) :=
      disjoint_union_right.mpr ⟨disjoint_union_right.mpr ⟨h₁, h₂⟩, h₃⟩
    exact disjoint_union_left.mpr ⟨disjoint_union_left.mpr
      ⟨parts _ (hdisj (hne' hxP hxQ)) (hgap' hxP) (hdisj (hne' hxP hyQ)),
        parts _ (hgap hxQ) hPQ (hgap hyQ)⟩,
      parts _ (hdisj (hne' hyP hxQ)) (hgap' hyP) (hdisj (hne' hyP hyQ))⟩
  have hli : Injective lift := by
    intro P Q he
    by_contra hne
    exact Set.disjoint_left.mp (hd P Q hne) (hp P).1.left_mem (he ▸ (hp P).1.left_mem)
  have htrans : S.IsTransaction (range lift) := by
    refine ⟨Aₒ, Bₒ, ⟨?_, ?_⟩, hfₒ, ?_⟩
    · rintro _ ⟨P, rfl⟩
      exact ⟨_, _, hp P⟩
    · rintro _ ⟨P, rfl⟩ _ ⟨Q, rfl⟩ hne
      exact hd P Q (fun h => hne (congrArg lift h))
    · rintro _ ⟨P, rfl⟩
      exact ⟨_, hAₒ ⟨x P, hx P, rfl⟩, _, hBₒ ⟨y P, hy P, rfl⟩, hp P⟩
  have houter_end (z : X) (hz : z.val ∈ U.transactionEnds F) :
      a z ∈ S.transactionEnds (range lift) := by
    obtain ⟨P, hF', b, hb⟩ := hz
    let Q : F := ⟨P, hF'⟩
    rcases hb.ends_eq U (hP Q) with h | h
    · have hz' : z = x Q := Subtype.ext h.1.symm
      rw [hz']
      exact (hp Q).mem_transactionEnds_left S (mem_range_self Q)
    · have hz' : z = y Q := Subtype.ext h.2.symm
      rw [hz']
      exact (hp Q).mem_transactionEnds_right S (mem_range_self Q)
  refine ⟨range lift, ⟨htrans, ?_⟩, ncard_range_of_injective hli⟩
  rintro _ ⟨P, rfl⟩ hper
  have hnon : ¬ (Disjoint (U.Ω.interval (x P).val (y P).val) (U.transactionEnds F) ∨
      Disjoint (U.Ω.interval (y P).val (x P).val) (U.transactionEnds F)) :=
    fun h => hF.2 P.val P.2 (((hP P).isPeripheralIn_iff U P.2).mpr h)
  push Not at hnon
  obtain ⟨u, hu, huF⟩ := Set.not_disjoint_iff.mp hnon.1
  obtain ⟨v, hv, hvF⟩ := Set.not_disjoint_iff.mp hnon.2
  let z : X := ⟨u, hFX huF⟩
  let w : X := ⟨v, hFX hvF⟩
  have hinner := U.Ω.crosses_iff_interval.mpr (Or.inl ⟨hu, hv⟩)
  have houter := (hcross (x P) (y P) z w (hxy P)
    (fun h => U.Ω.not_mem_interval_left _ _ (congrArg Subtype.val h ▸ hu))
    (fun h => U.Ω.not_mem_interval_right _ _ (congrArg Subtype.val h.symm ▸ hv))
    (fun h => U.Ω.not_mem_interval_right _ _ (congrArg Subtype.val h.symm ▸ hu))
    (fun h => U.Ω.not_mem_interval_left _ _ (congrArg Subtype.val h.symm ▸ hv))
    (fun h => Set.disjoint_left.mp (U.Ω.disjoint_interval_swap _ _) hu (by
      rw [show u = v from congrArg Subtype.val h]
      exact hv))).mpr hinner
  rcases S.Ω.crosses_iff_interval.mp houter with h | h <;>
    rcases ((hp P).isPeripheralIn_iff S (mem_range_self P)).mp hper with he | he
  · exact Set.disjoint_left.mp he h.1 (houter_end z huF)
  · exact Set.disjoint_left.mp he h.2 (houter_end w hvF)
  · exact Set.disjoint_left.mp he h.1 (houter_end w hvF)
  · exact Set.disjoint_left.mp he h.2 (houter_end z huF)

/-- Menger's theorem either links every specified inner foot to the
outer boundary or supplies a smaller separating set in the neighbourhood. -/
theorem outer_linkage_or_small_separator {X : Set V} (hX : X ⊆ V(N.G)) :
    (∃ (a : X → V) (L : X → Graph V E), (∀ x, a x ∈ N.Ω.bar) ∧
      (∀ x, IsFromToPathWithEnds N.G (L x) N.Ω.bar X (a x) x.val) ∧
      Pairwise (fun x y => Disjoint V(L x) V(L y))) ∨
    (∃ A B, GraphMinor.GM06.IsGraphSeparation N.G A B ∧
      N.Ω.bar ⊆ V(A) ∧ X ⊆ V(B) ∧ (V(A) ∩ V(B)).ncard < X.ncard) := by
  let _ : Finite V(N.G) := N.finite_V.to_subtype
  rcases exists_fromToPaths_or_graphSeparation N.bar_subset hX X.ncard with
    ⟨Q, hd, hp⟩ | ⟨A, B, hsep, _, ha, hb, hn⟩
  · left
    choose a x h using hp
    let f (i : Fin X.ncard) : X := ⟨x i, (h i).right_mem_Y⟩
    have hfi : Injective f := by
      intro i j he
      by_contra hne
      have hij : x i = x j := congrArg Subtype.val he
      exact Set.disjoint_left.mp (hd hne) (h i).1.right_mem (hij.symm ▸ (h j).1.right_mem)
    let _ : Finite X := (N.finite_V.subset hX).to_subtype
    have e : X ≃ Fin X.ncard := Finite.equivFinOfCardEq (Nat.card_coe_set_eq X)
    let g := (Equiv.ofBijective f ⟨hfi, hfi.surjective_of_finite e.symm⟩).symm
    refine ⟨a ∘ g, Q ∘ g, fun z => (h (g z)).left_mem_X, ?_, ?_⟩
    · intro z
      have he : x (g z) = z.val := congrArg Subtype.val (g.symm_apply_apply z)
      simpa only [Function.comp_apply, he] using h (g z)
    · exact fun _ _ hne => hd (g.injective.ne hne)
  · exact Or.inr ⟨A, B, hsep, ha, hb, hn⟩

/-- When a crooked transaction meets the inner cuff only at its ends,
failure to lift its order to the host forces a small exterior separator
of those ends. In order 24 the separator has at most 47 vertices. -/
theorem small_exterior_separator_of_unliftable_crooked
    (hcomp : S.IsComposition U N) (hrural : N.IsRural)
    {F : Set (Graph V E)} (hF : U.IsCrookedTransaction F)
    (hfoot : ∀ P ∈ F, V(P) ∩ U.Ω.bar ⊆ U.transactionEnds F)
    (hno : ¬ ∃ F' : Set (Graph V E), S.IsCrookedTransaction F' ∧ F'.ncard = F.ncard) :
    ∃ A B, GraphMinor.GM06.IsGraphSeparation N.G A B ∧ N.Ω.bar ⊆ V(A) ∧
      U.transactionEnds F ⊆ V(B) ∧ (V(A) ∩ V(B)).ncard < 2 * F.ncard := by
  have hX := U.transactionEnds_subset_bar F
  have hXN : U.transactionEnds F ⊆ V(N.G) := hX.trans (hcomp.2.2.1 ▸ N.bar₀_subset)
  rcases outer_linkage_or_small_separator hXN with ⟨a, L, ha, hL, hd⟩ | ⟨A, B, hsep, ha, hb, hk⟩
  · exact (hno (crooked_transaction_of_linked_ends hcomp hrural hF hX hfoot a L ha hL hd)).elim
  · obtain ⟨_, _, hf⟩ := hF.1
    exact ⟨A, B, hsep, ha, hb, hf.ncard_transactionEnds.2.2 ▸ hk⟩

end Paper2.ExtKNTW18Nest
