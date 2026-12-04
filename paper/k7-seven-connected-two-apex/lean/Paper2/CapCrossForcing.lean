module

public import Paper2.CylinderTail
public import Paper2.CylinderCrosses
public import Paper2.CapDiscCleanup

/-! The degree-deficiency alternatives for the large cap in Theorem 5.3. -/

@[expose] public section

namespace Paper2

open SimpleGraph Set
open scoped BigOperators

variable {V : Type} {G : SimpleGraph V} {t : ℕ}

namespace DiscSociety

private theorem cap_degree_lower [Finite V] {B D : Set V} (x : B)
    (closed : ∀ y, y ∉ D → G.Adj x.val y → y ∈ B) :
    degree G x.val ≤ degree (G.induce B) x + (G.neighborSet x.val ∩ D).ncard := by
  let f : B → V := Subtype.val
  have hsub : G.neighborSet x.val ⊆ f '' (G.induce B).neighborSet x ∪ (G.neighborSet x.val ∩ D) := by
    intro y hy
    by_cases hd : y ∈ D
    · exact Or.inr ⟨hy, hd⟩
    · exact Or.inl ⟨⟨y, closed y hd hy⟩, hy, rfl⟩
  refine (Set.ncard_le_ncard hsub).trans ((Set.ncard_union_le _ _).trans_eq ?_)
  rw [Set.ncard_image_of_injective _ (show Function.Injective f from Subtype.val_injective)]
  rfl

private theorem deficiency_le [Fintype V] (G : SimpleGraph V) (X D : Set V)
    [DecidablePred (· ∈ D)] (q : ℕ)
    (h : ∀ x ∉ X, 6 - degree G x ≤ if x ∈ D then q else 0) :
    (∑ x ∈ (Set.toFinite Xᶜ).toFinset, (6 - degree G x)) ≤ q * D.ncard := by
  classical
  have bound : ∀ x ∈ (Set.toFinite Xᶜ).toFinset,
      6 - degree G x ≤ if x ∈ D then q else 0 :=
    fun x hx => h x ((Set.toFinite Xᶜ).mem_toFinset.mp hx)
  have sub : (Set.toFinite Xᶜ).toFinset.filter (· ∈ D) ⊆ (Set.toFinite D).toFinset :=
    fun x hx => (Set.toFinite D).mem_toFinset.mpr (Finset.mem_filter.mp hx).2
  calc
    _ ≤ ∑ x ∈ (Set.toFinite Xᶜ).toFinset, (if x ∈ D then q else 0) := Finset.sum_le_sum bound
    _ = ∑ _x ∈ (Set.toFinite Xᶜ).toFinset.filter (· ∈ D), q := by rw [Finset.sum_filter]
    _ ≤ ∑ _x ∈ (Set.toFinite D).toFinset, q := Finset.sum_le_sum_of_subset sub
    _ = _ := by rw [Finset.sum_const, ← Set.ncard_eq_toFinset_card]; simp [Nat.mul_comm]

/-- A cap is four-connected relative to its rim if every exceptional
vertex surviving inside it has at least four neighbours there. -/
theorem fourConnected_of_closed_cap [Finite V] {B S Z : Set V}
    (D : DiscSociety (G.induce B) t) (ht : 4 ≤ t) (hG : IsSevenConnected G)
    (hS : S.ncard ≤ 1) (hZ : Z.ncard ≤ 1) (hB : Disjoint B S)
    (rim_avoids : ∀ i, (D.boundary i).val ∉ Z)
    (degree_exception : ∀ z : B, z.val ∈ Z → 4 ≤ degree (G.induce B) z)
    (closed : ∀ ⦃x : B⦄ ⦃y : V⦄, x ∉ range D.boundary → x.val ∉ Z →
      y ∉ S ∪ Z → G.Adj x.val y → y ∈ B) : D.FourConnected := by
  intro W hW K
  by_contra! hn
  let cut := S ∪ (Z ∪ Subtype.val '' W)
  let A : Set V := Subtype.val '' (Subtype.val '' K.supp) \ Z
  have hcut : cut.ncard ≤ 5 := by
    change (S ∪ (Z ∪ Subtype.val '' W)).ncard ≤ 5
    have h₁ := Set.ncard_union_le S (Z ∪ Subtype.val '' W)
    have h₂ := Set.ncard_union_le Z (Subtype.val '' W)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at h₂
    omega
  have all_exception : ∀ x ∈ K.supp, x.val.val ∈ Z := by
    intro x hx
    by_contra hz
    have hA : A.Nonempty := ⟨x.val.val, ⟨x.val, ⟨x, hx, rfl⟩, rfl⟩, hz⟩
    let F := (A ∪ cut)ᶜ
    have hF : F.Nonempty := by
      have hs : ¬ range D.boundary ⊆ W := by
        intro hs
        have h := Set.ncard_le_ncard hs
        rw [Set.ncard_range_of_injective D.boundary.injective, Nat.card_fin] at h
        omega
      obtain ⟨v, ⟨i, rfl⟩, hv⟩ := Set.not_subset.mp hs
      refine ⟨(D.boundary i).val, ?_⟩
      rintro (hA | hs | hz | hw)
      · obtain ⟨⟨w, ⟨u, hu, rfl⟩, he⟩, _⟩ := hA
        exact hn u hu ⟨i, Subtype.ext he.symm⟩
      · exact Set.disjoint_left.mp hB (D.boundary i).property hs
      · exact rim_avoids i hz
      · obtain ⟨w, hw, he⟩ := hw
        exact hv (Subtype.ext he ▸ hw)
    have hclosed : ∀ x ∈ A, ∀ y ∈ F, ¬ G.Adj x y := by
      rintro x ⟨⟨v, ⟨u, hu, rfl⟩, rfl⟩, hvZ⟩ y hy he
      have hySZ : y ∉ S ∪ Z := by rintro (hs | hz); exact hy (Or.inr (Or.inl hs)); exact hy (Or.inr (Or.inr (Or.inl hz)))
      have hyB := closed (hn u hu) hvZ hySZ he
      let v' : B := ⟨y, hyB⟩
      have hyW : v' ∉ W := fun hyW => hy (Or.inr (Or.inr (Or.inr ⟨v', hyW, rfl⟩)))
      let y' : ↥(Wᶜ) := ⟨v', hyW⟩
      have hyK := K.mem_supp_of_adj_mem_supp hu (show ((G.induce B).induce Wᶜ).Adj u y' from he)
      exact hy (Or.inl ⟨⟨v', ⟨y', hyK, rfl⟩, rfl⟩, fun h => hySZ (Or.inr h)⟩)
    have hgap := hG.2 A F hA hF (Set.disjoint_left.mpr (fun _ hx hy => hy (Or.inl hx))) hclosed
    have hsub : (A ∪ F)ᶜ ⊆ cut := by
      intro x hx
      by_contra h
      exact hx (Or.inr (fun hu => hu.elim (fun hA => hx (Or.inl hA)) h))
    have hh := hgap.trans ((Set.ncard_le_ncard hsub).trans hcut)
    omega
  obtain ⟨x, hx⟩ := K.nonempty_supp
  have hxZ := all_exception x hx
  have hd := degree_exception x.val hxZ
  have hneigh : ¬ (G.induce B).neighborSet x.val ⊆ W := by
    intro h
    have hn := Set.ncard_le_ncard h
    change degree (G.induce B) x.val ≤ W.ncard at hn
    omega
  obtain ⟨v, hv, hvW⟩ := Set.not_subset.mp hneigh
  let y : ↥(Wᶜ) := ⟨v, hvW⟩
  have hy := K.mem_supp_of_adj_mem_supp hx (show ((G.induce B).induce Wᶜ).Adj x y from hv)
  have hyZ := all_exception y hy
  have neq : x.val.val ≠ y.val.val := fun h => (show (G.induce B).Adj x.val y.val from hv).ne (Subtype.ext h)
  have hin : ({x.val.val, y.val.val} : Set V) ⊆ Z := Set.insert_subset hxZ (Set.singleton_subset_iff.mpr hyZ)
  have htwo := (Set.ncard_pair neq).symm.trans_le (Set.ncard_le_ncard hin)
  omega

/-- A cap retaining sufficiently many tail vertices has a cross. A
separator vertex of degree at most three is deleted; a separator vertex
of degree at least four stays and contributes at most two to deficiency. -/
theorem cross_of_large_cap [Finite V] (inputCross : KNTWbdtw_2_5) (inputDisc : KNTWbdtw_7_3)
    (hG : IsSevenConnected G) {A S Z : Set V} (rim : Fin t ↪ V) (ht : 4 ≤ t)
    (hS : S.ncard ≤ 1) (hZ : Z.ncard ≤ 1) (hAZ : Z ⊆ A) (hAS : Disjoint A S)
    (hrim : range rim ⊆ A \ Z) (hsize : t ^ 2 + 3 * t + 2 < 2 * A.ncard)
    (closed : ∀ ⦃x y : V⦄, x ∈ A → x ∉ range rim → x ∉ Z → y ∉ S →
      G.Adj x y → y ∈ A) : Nonempty (RimCrossIn G rim A) := by
  classical
  have finish (B : Set V) [Fintype B] (hBA : B ⊆ A) (hRim : range rim ⊆ B)
      (hsizeB : A.ncard - 1 ≤ B.ncard)
      (hdeg : ∀ z : B, z.val ∈ Z → 4 ≤ degree (G.induce B) z)
      (hcl : ∀ ⦃x y : V⦄, x ∈ B → x ∉ range rim → x ∉ Z → y ∉ S ∪ Z →
        G.Adj x y → y ∈ B)
      (hdef : (∑ x ∈ (Set.toFinite (Subtype.val ⁻¹' range rim : Set B)ᶜ).toFinset,
        (6 - degree (G.induce B) x)) ≤ 5) : Nonempty (RimCrossIn G rim A) := by
    let D : DiscSociety (G.induce B) t :=
      ⟨⟨fun i => ⟨rim i, hRim ⟨i, rfl⟩⟩, fun _ _ he => rim.injective (congrArg Subtype.val he)⟩⟩
    have hR : range D.boundary = Subtype.val ⁻¹' range rim := by
      ext x
      constructor
      · rintro ⟨i, rfl⟩
        exact ⟨i, rfl⟩
      · rintro ⟨i, he⟩
        exact ⟨i, Subtype.ext he⟩
    have hconn := D.fourConnected_of_closed_cap ht hG hS hZ (hAS.mono_left hBA)
      (fun i => (hrim ⟨i, rfl⟩).2) hdeg (by
        intro x y hx hZ hy edge
        apply hcl x.property (fun h => hx (hR.symm ▸ h)) hZ hy edge)
    have not_rural : ¬ D.Rural := by
      intro h
      have hdef' : (∑ x ∈ (Set.toFinite (range D.boundary)ᶜ).toFinset,
          (6 - degree (G.induce B) x)) ≤ 5 := by
        have hF : (Set.toFinite (range D.boundary)ᶜ).toFinset =
            (Set.toFinite (Subtype.val ⁻¹' range rim : Set B)ᶜ).toFinset := by
          ext x
          simp only [Set.Finite.mem_toFinset, hR]
        rwa [hF]
      have hb := D.order_of_rural inputDisc h (by omega) hdef'
      change 2 * B.ncard + 2 ≤ t ^ 2 + 3 * t at hb
      omega
    let incl : G.induce B →g G := ⟨Subtype.val, fun he => he⟩
    exact D.lift_cross (D.cross_of_nonrural inputCross hconn not_rural) incl Subtype.val_injective
      rim (fun _ => rfl) A (fun x => hBA x.property)
  by_cases hsep : ∀ z : A, z.val ∈ Z → 4 ≤ degree (G.induce A) z
  · let := Fintype.ofFinite A
    let E : Set A := Subtype.val ⁻¹' Z
    have hE : E.ncard ≤ 1 := by
      rw [← Set.ncard_image_of_injective _ Subtype.val_injective]
      exact (Set.ncard_le_ncard (show Subtype.val '' E ⊆ Z by rintro _ ⟨x, hx, rfl⟩; exact hx)).trans hZ
    have hdef := deficiency_le (G.induce A) (Subtype.val ⁻¹' range rim) E 2 (by
      intro x hx
      by_cases hz : x ∈ E
      · rw [ite_eq_left hz]
        have hd := hsep x hz
        omega
      · rw [ite_eq_right hz]
        have hdeg := cap_degree_lower (D := S) x (fun y hy e => closed x.property hx hz hy e)
        have hcount := (Set.ncard_le_ncard
          (show G.neighborSet x.val ∩ S ⊆ S from Set.inter_subset_right)).trans hS
        have hmin := hG.minDegree x.val
        omega)
    exact finish A Set.Subset.rfl (fun _ hx => (hrim hx).1) (by omega) hsep
      (by intro x y hx hr hz hy he; exact closed hx hr hz (fun h => hy (Or.inl h)) he)
      (hdef.trans (by omega))
  · push Not at hsep
    obtain ⟨z, hz, hdegz⟩ := hsep
    have hzEq : Z = {z.val} := by
      ext x
      constructor
      · intro hx
        change x = z.val
        by_contra h
        have hc := Set.ncard_le_ncard
          (show ({x, z.val} : Set V) ⊆ Z from Set.insert_subset hx (Set.singleton_subset_iff.mpr hz))
        rw [Set.ncard_pair h] at hc
        omega
      · rintro rfl
        exact hz
    let B := A \ Z
    let := Fintype.ofFinite B
    let E : Set B := {x | G.Adj x.val z.val}
    have hE : E.ncard ≤ 3 := by
      let incl : B → A := fun x => ⟨x.val, x.property.1⟩
      have hinj : Function.Injective incl := fun _ _ h => Subtype.ext (congrArg (fun (x : A) => x.val) h)
      rw [← Set.ncard_image_of_injective E hinj]
      exact (Set.ncard_le_ncard
        (show incl '' E ⊆ (G.induce A).neighborSet z by
          rintro _ ⟨x, hx, rfl⟩
          exact (show G.Adj x.val z.val from hx).symm)).trans (by exact Nat.le_of_lt_succ hdegz)
    have hbound : (S ∪ Z).ncard ≤ 2 := (Set.ncard_union_le _ _).trans (by omega)
    have hdef := deficiency_le (G.induce B) (Subtype.val ⁻¹' range rim) E 1 (by
      intro x hx
      have hdeg := cap_degree_lower (D := S ∪ Z) x (by
        intro y hy hxy
        exact ⟨closed x.property.1 hx x.property.2 (fun h => hy (Or.inl h)) hxy,
          fun h => hy (Or.inr h)⟩)
      have hmin := hG.minDegree x.val
      by_cases hz : x ∈ E
      · rw [ite_eq_left hz]
        have hc := (Set.ncard_le_ncard
          (show G.neighborSet x.val ∩ (S ∪ Z) ⊆ S ∪ Z from Set.inter_subset_right)).trans hbound
        omega
      · rw [ite_eq_right hz]
        have hsub : G.neighborSet x.val ∩ (S ∪ Z) ⊆ S := by
          rintro y ⟨hxy, hy | hy⟩
          · exact hy
          · rw [hzEq, Set.mem_singleton_iff] at hy
            exact (hz (show G.Adj x.val z.val from hy ▸ hxy)).elim
        have hc := (Set.ncard_le_ncard hsub).trans hS
        omega)
    have hsizeB : A.ncard - 1 ≤ B.ncard := by
      unfold B
      rw [Set.ncard_sdiff hAZ]
      omega
    exact finish B Set.sdiff_subset hrim hsizeB (fun z hz => (z.property.2 hz).elim)
      (by
        intro x y hx hn hz hy he
        exact ⟨closed hx.1 hn hz (fun h => hy (Or.inl h)) he, fun h => hy (Or.inr h)⟩)
      (hdef.trans (by omega))

end DiscSociety

namespace CylindricalPortion.ExteriorShores

variable {S : Set V} {P : CylindricalPortion G S 41 t} {Z : Set P.exterior.verts}
variable (C : ExteriorShores P Z)

/-- A non-rural cap gives a first cross avoiding the separator. The
opposite cap's order and deficiency give the second, which may use it. -/
theorem both_caps_rural (ext : BoundedTwExternalInputs) (input : KNTWbdtw_8_1) [Finite V]
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (hS : S.ncard ≤ 1) (hZ : Z.ncard ≤ 1)
    (a : V) (ha : a ∈ S) (clean : ∀ x ∈ (P.steppedMiddle (by decide)).core.verts, G.Adj x a)
    (hleft : t ^ 2 + 3 * t + 2 < 2 * C.steppedLeft.verts.ncard)
    (hright : t ^ 2 + 3 * t + 2 < 2 * C.steppedRight.verts.ncard) :
    (C.leftSociety (by decide)).Rural ∧ (C.rightSociety (by decide)).Rural := by
  let T := P.steppedMiddle (by decide)
  let z : Set V := Subtype.val '' Z
  have hZ' : z.ncard ≤ 1 := by rw [Set.ncard_image_of_injective _ Subtype.val_injective]; exact hZ
  have ht := C.circumference_ge_five (by decide) hG hS hZ
  have ht' : 4 ≤ t := by omega
  obtain ⟨hL, hR⟩ := C.cap_societies_fourConnected (by decide) hG hS hZ
  have hlDel : C.steppedLeft ≤ (⊤ : G.Subgraph).induce Sᶜ :=
    C.stepped_cover (by decide) ▸ le_sup_left.trans le_sup_right
  have hrDel : C.steppedRight ≤ (⊤ : G.Subgraph).induce Sᶜ :=
    C.stepped_cover (by decide) ▸ le_sup_right.trans le_sup_right
  have hdel : Disjoint T.core.verts z := by
    exact (stepped_middle_avoids_exterior (P := P) (by decide)).mono_right (by
      rintro _ ⟨x, -, rfl⟩
      exact x.property)
  have hzLR : z ⊆ C.steppedLeft.verts ∩ C.steppedRight.verts := by
    rw [C.stepped_overlap (by decide)]
  have hzL : z ⊆ C.steppedLeft.verts := hzLR.trans Set.inter_subset_left
  have hzR : z ⊆ C.steppedRight.verts := hzLR.trans Set.inter_subset_right
  have hrimL : range (T.portal 0) ⊆ C.steppedLeft.verts \ z := by
    intro x h
    have hcore := T.portal_subset_core 0 h
    have hCap : x ∈ C.steppedLeft.verts ∩ T.core.verts :=
      (C.stepped_left_rim (by decide)).symm ▸ h
    exact ⟨hCap.1, fun hz => Set.disjoint_left.mp hdel hcore hz⟩
  have hrimR : range (T.portal (Fin.last 39)) ⊆ C.steppedRight.verts \ z := by
    intro x h
    have hcore := T.portal_subset_core (Fin.last 39) h
    have hCap : x ∈ C.steppedRight.verts ∩ T.core.verts :=
      (C.stepped_right_rim (by decide)).symm ▸ h
    exact ⟨hCap.1, fun hz => Set.disjoint_left.mp hdel hcore hz⟩
  have left_no_apex : Disjoint C.steppedLeft.verts S :=
    Set.disjoint_left.mpr (fun x hx => hlDel.1 hx)
  have right_no_apex : Disjoint C.steppedRight.verts S :=
    Set.disjoint_left.mpr (fun x hx => hrDel.1 hx)
  constructor
  · by_contra h
    obtain ⟨L⟩ := C.lift_left_cross ((C.leftSociety (by decide)).cross_of_nonrural ext.KNTWbdtw_2_5 hL h)
    obtain ⟨R⟩ := DiscSociety.cross_of_large_cap ext.KNTWbdtw_2_5 ext.KNTWbdtw_7_3 hG
      (T.portal (Fin.last 39)) ht' hS hZ' hzR right_no_apex hrimR hright
      (by intro x y hx hr hz hy he; exact (C.stepped_right_closed (by decide) hx hr hz hy he).snd_mem)
    exact C.reject_cap_cross_pair input ht a ha clean hfree L R
      (fun _ hx => ⟨hx.1, fun hs => hx.2 (Or.inl hs)⟩)
      (fun _ hx => ⟨hx, Set.disjoint_left.mp right_no_apex hx⟩)
      (Or.inl (Set.disjoint_left.mpr (fun _ hx hz => hx.2 (Or.inr hz))))
  · by_contra h
    obtain ⟨R⟩ := C.lift_right_cross ((C.rightSociety (by decide)).cross_of_nonrural ext.KNTWbdtw_2_5 hR h)
    obtain ⟨L⟩ := DiscSociety.cross_of_large_cap ext.KNTWbdtw_2_5 ext.KNTWbdtw_7_3 hG
      (T.portal 0) ht' hS hZ' hzL left_no_apex hrimL hleft
      (by intro x y hx hr hz hy he; exact (C.stepped_left_closed (by decide) hx hr hz hy he).snd_mem)
    exact C.reject_cap_cross_pair input ht a ha clean hfree L R
      (fun _ hx => ⟨hx, Set.disjoint_left.mp left_no_apex hx⟩)
      (fun _ hx => ⟨hx.1, fun hs => hx.2 (Or.inl hs)⟩)
      (Or.inr (Set.disjoint_left.mpr (fun _ hx hz => hx.2 (Or.inr hz))))

end CylindricalPortion.ExteriorShores

namespace CylindricalPortion

/-- In the singleton case both cap societies of the actual clean block
are rural after deleting their shared separator. -/
theorem single_apex_rural_caps [Finite V] {S : Set V} {m : ℕ}
    (P : CylindricalPortion G S m t) (ext : BoundedTwExternalInputs)
    (inputReturns : KNTWbdtw_4_1) (inputCrosses : KNTWbdtw_8_1)
    (hG : IsSevenConnected G) (hfree : ¬ HasK7Minor G) (E : DrawnCylindricalPortion P)
    (a : V) (hS : S = {a}) (hlen : cylinderBlockCount t ≤ m) :
    ∃ (b : ℕ) (hb : b + 41 ≤ m),
      let Q := P.slice hb (by decide : 0 < 41) (Set.Subset.rfl : S ⊆ S) (fun _ _ _ hv _ => hv)
      let T := Q.steppedMiddle (by decide : 3 ≤ 41)
      Nonempty (DrawnCylindricalPortion T) ∧
        ∃ (Z : Set Q.exterior.verts) (C : ExteriorShores Q Z), Z.ncard ≤ 1 ∧
          (C.leftSociety (by decide)).Rural ∧ (C.rightSociety (by decide)).Rural := by
  obtain ⟨b, hb, hleft, hright, ⟨EQ⟩, hclean, Z, hZ, hsep⟩ :=
    P.single_apex_separator ext inputReturns hG hfree E a hS hlen
  let Q := P.slice hb (by decide : 0 < 41) (Set.Subset.rfl : S ⊆ S) (fun _ _ _ hv _ => hv)
  obtain ⟨C⟩ := Q.exterior_shores Z hsep
  obtain ⟨hl, hr⟩ := P.slice_shore_orders hb (by decide : 0 < 41) Z C hZ
  have hleft' := hl.trans (Set.ncard_le_ncard (show C.left.verts ⊆ C.steppedLeft.verts from Set.subset_union_left))
  have hright' := hr.trans (Set.ncard_le_ncard (show C.right.verts ⊆ C.steppedRight.verts from Set.subset_union_left))
  let T := Q.steppedMiddle (by decide)
  have hmid : T.core ≤ Q.core := Q.sliceCore_le (a := 1) (n := 39) (by decide)
  have clean : ∀ x ∈ T.core.verts, G.Adj x a := fun x hx => hclean x (hmid.1 hx)
  have ha : a ∈ S := by simp [hS]
  have hS' : S.ncard ≤ 1 := by simp [hS]
  exact ⟨b, hb, ⟨EQ.slice (a := 1) (n := 39) (by decide) (by decide)
    Set.Subset.rfl (fun _ _ _ hv _ => hv)⟩, Z, C, hZ,
    C.both_caps_rural ext inputCrosses hG hfree hS' hZ a ha clean (by omega) (by omega)⟩

end CylindricalPortion
end Paper2
