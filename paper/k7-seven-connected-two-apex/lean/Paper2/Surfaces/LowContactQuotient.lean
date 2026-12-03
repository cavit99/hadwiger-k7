module

public import Paper2.Basic
public import Paper2.TreeContraction
import Paper2.Surfaces.SurgeryOwnership
import Mathlib.Data.Set.Card.Arithmetic

/-! A separator between surviving contracted marks lifts with no increase
in order if each marked component has at most three neighbours. -/

public section

namespace Paper2.Surfaces

open SimpleGraph Set

/-- Contracting mutually nonadjacent vertex sets with at most three external
neighbours preserves three-connectivity between the marked fibres. A marked
fibre deleted in the quotient is placed on the shore with more surviving
neighbours and at most one neighbour on the opposite shore is deleted.
A cycle with at least four vertices can also certify that the second
shore survives this procedure. -/
theorem relative_three_connected_of_small_fibres {V W : Type} [Finite V] [Finite W]
    {J : SimpleGraph V} (hConn : IsKConnected 3 J)
    (q : V → W) (hq : Function.Surjective q) (marks : Set W)
    (hSingleton : ∀ z ∉ marks, (q ⁻¹' {z}).Subsingleton)
    (hIndependent : ∀ x y, q x ∈ marks → q y ∈ marks → J.Adj x y → q x = q y)
    (hContact : ∀ z ∈ marks, {x | q x ≠ z ∧ ∃ y, q y = z ∧ J.Adj x y}.ncard ≤ 3)
    {A B : Set W} (hDisj : Disjoint A B)
    (hA : (A ∩ marks).Nonempty)
    (hB : (B ∩ marks).Nonempty ∨ ∃ C : Set W, 4 ≤ C.ncard ∧ C ⊆ B ∪ (A ∪ B)ᶜ ∧
      ∀ z ∈ C ∩ marks, ∃ x y : V, q x ∈ C ∧ q y ∈ C ∧ q x ≠ q y ∧ q x ≠ z ∧ q y ≠ z ∧
        (∃ a, q a = z ∧ J.Adj x a) ∧ ∃ b, q b = z ∧ J.Adj y b)
    (hEdge : ∀ x y, q x ∈ A → q y ∈ B → ¬ J.Adj x y) :
    3 ≤ (A ∪ B)ᶜ.ncard := by
  classical
  by_contra! hSmall
  let Z := (A ∪ B)ᶜ
  let N (z : W) := {x | q x ≠ z ∧ ∃ y, q y = z ∧ J.Adj x y}
  let L := {z | 1 < (N z ∩ q ⁻¹' A).ncard}
  let erase (z : W) : Set V :=
    if z ∈ marks then
      if z ∈ L then N z ∩ q ⁻¹' B else N z ∩ q ⁻¹' A
    else q ⁻¹' {z}
  let cut := ⋃ z : Z, erase z.val
  have hContactSum (z : W) (hz : z ∈ marks) :
      (N z ∩ q ⁻¹' A).ncard + (N z ∩ q ⁻¹' B).ncard ≤ 3 := by
    have hD : Disjoint (N z ∩ q ⁻¹' A) (N z ∩ q ⁻¹' B) :=
      (hDisj.preimage q).mono inter_subset_right inter_subset_right
    have hU : (N z ∩ q ⁻¹' A) ∪ (N z ∩ q ⁻¹' B) ⊆ N z :=
      union_subset inter_subset_left inter_subset_left
    have hCount := (ncard_le_ncard hU).trans (hContact z hz)
    rwa [ncard_union_eq hD] at hCount
  have hErase (z : W) : (erase z).ncard ≤ 1 := by
    by_cases hz : z ∈ marks
    · by_cases hzL : z ∈ L
      · have hCount := hContactSum z hz
        rw [show erase z = N z ∩ q ⁻¹' B by simp [erase, hz, hzL]]
        change 1 < (N z ∩ q ⁻¹' A).ncard at hzL
        omega
      · rw [show erase z = N z ∩ q ⁻¹' A by simp [erase, hz, hzL]]
        exact Nat.le_of_not_gt hzL
    · simpa [erase, hz] using (Set.ncard_le_one_iff_subsingleton.mpr (hSingleton z hz))
  let : Fintype Z := Fintype.ofFinite Z
  have hCut : cut.ncard ≤ Z.ncard := calc
    cut.ncard ≤ ∑ z : Z, (erase z.val).ncard := Set.ncard_iUnion_le_of_fintype _
    _ ≤ ∑ _ : Z, 1 := Finset.sum_le_sum fun _ _ => hErase _
    _ = Z.ncard := by simp [Set.fintypeCard_eq_ncard]
  let X := q ⁻¹' (A ∪ (Z ∩ marks ∩ L)) \ cut
  let Y := q ⁻¹' (B ∪ (Z ∩ marks ∩ Lᶜ)) \ cut
  have hOutside {x : V} (hm : q x ∈ marks) (hz : q x ∉ Z) : x ∉ cut := by
    intro hx
    obtain ⟨z, hzC⟩ := mem_iUnion.mp hx
    have hne : q x ≠ z.val := fun he => hz (he.symm ▸ z.property)
    by_cases hzm : z.val ∈ marks
    · have hn : x ∈ N z.val := by
        by_cases hl : z.val ∈ L
        · exact (show x ∈ N z.val ∩ q ⁻¹' B by simpa [erase, hzm, hl] using hzC).1
        · exact (show x ∈ N z.val ∩ q ⁻¹' A by simpa [erase, hzm, hl] using hzC).1
      obtain ⟨_, y, hy, hxy⟩ := hn
      exact hne ((hIndependent x y hm (hy.symm ▸ hzm) hxy).trans hy)
    · exact hne (by simpa [erase, hzm] using hzC)
  have hX : X.Nonempty := by
    obtain ⟨a, ha, ham⟩ := hA
    obtain ⟨x, hx⟩ := hq a
    exact ⟨x, Or.inl (hx.symm ▸ ha), hOutside (hx.symm ▸ ham)
      (fun h => h (Or.inl (hx.symm ▸ ha)))⟩
  have hY : Y.Nonempty := by
    rcases hB with ⟨b, hb, hbm⟩ | ⟨C, hCcard, hCcover, hCnext⟩
    · obtain ⟨y, hy⟩ := hq b
      exact ⟨y, Or.inl (hy.symm ▸ hb), hOutside (hy.symm ▸ hbm)
        (fun h => h (Or.inr (hy.symm ▸ hb)))⟩
    by_contra hY
    let ZA := Z ∩ marks ∩ L
    let : Fintype ZA := Fintype.ofFinite ZA
    have hEraseB : (q '' cut ∩ B).ncard ≤ ZA.ncard := by
      have hSub : q '' cut ∩ B ⊆ ⋃ z : ZA, q '' erase z.val := by
        rintro p ⟨⟨x, hx, rfl⟩, hp⟩
        obtain ⟨z, hzx⟩ := mem_iUnion.mp hx
        have hne : q x ≠ z.val := fun h => z.property (Or.inr (h ▸ hp))
        have hzm : z.val ∈ marks := by
          by_contra hz
          exact hne (by simpa [erase, hz] using hzx)
        have hzl : z.val ∈ L := by
          by_contra hz
          have ha : x ∈ N z.val ∩ q ⁻¹' A := by simpa [erase, hzm, hz] using hzx
          exact Set.disjoint_left.mp hDisj ha.2 hp
        exact mem_iUnion.mpr ⟨⟨z.val, ⟨z.property, hzm⟩, hzl⟩, ⟨x, hzx, rfl⟩⟩
      calc
        (q '' cut ∩ B).ncard ≤ (⋃ z : ZA, q '' erase z.val).ncard := ncard_le_ncard hSub
        _ ≤ ∑ z : ZA, (q '' erase z.val).ncard := Set.ncard_iUnion_le_of_fintype _
        _ ≤ ∑ _ : ZA, 1 := Finset.sum_le_sum fun _ _ => (ncard_image_le).trans (hErase _)
        _ = ZA.ncard := by simp [Set.fintypeCard_eq_ncard]
    have hCB : (C ∩ B).ncard ≤ ZA.ncard := by
      refine (ncard_le_ncard ?_).trans hEraseB
      rintro p ⟨_, hp⟩
      obtain ⟨x, hx⟩ := hq p
      have hqB : q x ∈ B := hx.symm ▸ hp
      have hxc : x ∈ cut := by
        by_contra hn
        exact hY ⟨x, Or.inl hqB, hn⟩
      exact ⟨⟨x, hxc, hx⟩, hp⟩
    have hCsplit : C = (C ∩ B) ∪ (C ∩ Z) := by
      ext p
      exact ⟨fun hp => (hCcover hp).elim (fun hb => Or.inl ⟨hp,hb⟩)
        (fun hz => Or.inr ⟨hp,hz⟩), fun h => h.elim And.left And.left⟩
    have hSum : 4 ≤ (C ∩ B).ncard + (C ∩ Z).ncard := by
      rw [hCsplit] at hCcard
      exact hCcard.trans (ncard_union_le _ _)
    have hZA : ZA = Z := by
      apply eq_of_subset_of_ncard_le (inter_subset_left.trans inter_subset_left)
      have hCZ := ncard_le_ncard (inter_subset_right : C ∩ Z ⊆ Z)
      change Z.ncard < 3 at hSmall
      change Z.ncard ≤ ZA.ncard
      omega
    have hCZ : C ∩ Z = Z := by
      apply eq_of_subset_of_ncard_le inter_subset_right
      rw [hZA] at hCB
      change Z.ncard < 3 at hSmall
      omega
    have hZne : Z.Nonempty := by
      apply (ncard_pos).mp
      rw [hCZ] at hSum
      rw [hZA] at hCB
      omega
    obtain ⟨z, hz⟩ := hZne
    have hzA : z ∈ ZA := hZA.symm ▸ hz
    have hzC : z ∈ C := (show z ∈ C ∩ Z from hCZ.symm ▸ hz).1
    obtain ⟨x, y, hxC, hyC, hxy, hxz, hyz, hxN, hyN⟩ := hCnext z ⟨hzC, hzA.1.2⟩
    have hInB (v : V) (hC : q v ∈ C) (hNe : q v ≠ z) (hN : ∃ w, q w = z ∧ J.Adj v w) :
        v ∈ N z ∩ q ⁻¹' B := by
      refine ⟨⟨hNe, hN⟩, (hCcover hC).resolve_right ?_⟩
      intro hvZ
      obtain ⟨w, hw, hvw⟩ := hN
      have hvA : q v ∈ ZA := hZA.symm ▸ hvZ
      exact hNe ((hIndependent v w hvA.1.2 (hw.symm ▸ hzA.1.2) hvw).trans hw)
    have hPair : ({x,y} : Set V) ⊆ N z ∩ q ⁻¹' B := by
      intro v hv
      rcases mem_insert_iff.mp hv with hvx | hvy
      · exact hvx.symm ▸ hInB x hxC hxz hxN
      · exact (mem_singleton_iff.mp hvy).symm ▸ hInB y hyC hyz hyN
    have hTwo := ncard_le_ncard hPair
    rw [ncard_pair (fun h => hxy (congrArg q h))] at hTwo
    have hLeft : 1 < (N z ∩ q ⁻¹' A).ncard := hzA.2
    have hTotal := hContactSum z hzA.1.2
    omega
  have hXY : Disjoint X Y := by
    refine Set.disjoint_left.mpr fun x hx hy => ?_
    rcases hx.1 with ha | ⟨⟨hz, hm⟩, hl⟩ <;>
      rcases hy.1 with hb | ⟨⟨hz', hm'⟩, hn⟩
    · exact Set.disjoint_left.mp hDisj ha hb
    · exact hz' (Or.inl ha)
    · exact hz (Or.inr hb)
    · exact hn hl
  have hSeparate : ∀ x ∈ X, ∀ y ∈ Y, ¬ J.Adj x y := by
    intro x hx y hy hxy
    rcases hx.1 with ha | ⟨⟨hz, hm⟩, hl⟩ <;>
      rcases hy.1 with hb | ⟨⟨hz', hm'⟩, hn⟩
    · exact hEdge x y ha hb hxy
    · apply hx.2
      refine mem_iUnion.mpr ⟨⟨q y, hz'⟩, ?_⟩
      have hn' : q y ∉ L := hn
      simp [erase, hm', hn']
      exact ⟨⟨fun he => hz' (Or.inl (he ▸ ha)), y, rfl, hxy⟩, ha⟩
    · apply hy.2
      refine mem_iUnion.mpr ⟨⟨q x, hz⟩, ?_⟩
      simp [erase, hm, hl]
      exact ⟨⟨fun he => hz (Or.inr (he ▸ hb)), x, rfl, hxy.symm⟩, hb⟩
    · exact hn ((hIndependent x y hm hm' hxy) ▸ hl)
  have hCover : (X ∪ Y)ᶜ ⊆ cut := by
    intro x hx
    by_contra hnc
    by_cases ha : q x ∈ A
    · exact hx (Or.inl ⟨Or.inl ha, hnc⟩)
    by_cases hb : q x ∈ B
    · exact hx (Or.inr ⟨Or.inl hb, hnc⟩)
    have hz : q x ∈ Z := fun h => h.elim ha hb
    by_cases hm : q x ∈ marks
    · by_cases hl : q x ∈ L
      · exact hx (Or.inl ⟨Or.inr ⟨⟨hz, hm⟩, hl⟩, hnc⟩)
      · exact hx (Or.inr ⟨Or.inr ⟨⟨hz, hm⟩, hl⟩, hnc⟩)
    · exact hnc (mem_iUnion.mpr ⟨⟨q x, hz⟩, by simp [erase, hm]⟩)
  exact hSmall.not_ge ((hConn.2 X Y hX hY hXY hSeparate).trans
    ((ncard_le_ncard hCover).trans hCut))

/-- The separator bound in the simple quotient graph on the fibre labels. -/
theorem quotient_separator_order_of_small_fibres {V W : Type} [Finite V] [Finite W]
    {J : SimpleGraph V} (hConn : IsKConnected 3 J)
    (q : V → W) (hq : Function.Surjective q) (marks : Set W)
    (hSingleton : ∀ z ∉ marks, (q ⁻¹' {z}).Subsingleton)
    (hIndependent : ∀ x y, q x ∈ marks → q y ∈ marks → J.Adj x y → q x = q y)
    (hContact : ∀ z ∈ marks, {x | q x ≠ z ∧ ∃ y, q y = z ∧ J.Adj x y}.ncard ≤ 3)
    {A B : Set W} (hDisj : Disjoint A B) (hA : (A ∩ marks).Nonempty)
    (hB : (B ∩ marks).Nonempty ∨ ∃ C : Set W, 4 ≤ C.ncard ∧ C ⊆ B ∪ (A ∪ B)ᶜ ∧
      ∀ z ∈ C ∩ marks, ∃ x ∈ C, ∃ y ∈ C, x ≠ y ∧
        (TreeContraction.quotientGraph J q).Adj x z ∧ (TreeContraction.quotientGraph J q).Adj y z)
    (hEdge : ∀ x ∈ A, ∀ y ∈ B, ¬ (TreeContraction.quotientGraph J q).Adj x y) :
    3 ≤ (A ∪ B)ᶜ.ncard := by
  apply relative_three_connected_of_small_fibres hConn q hq marks hSingleton hIndependent hContact
    hDisj hA
  · rcases hB with hb | ⟨C, hCard, hC, hAdj⟩
    · exact Or.inl hb
    refine Or.inr ⟨C, hCard, hC, ?_⟩
    intro z hz
    obtain ⟨x, hx, y, hy, hxy, h1, h2⟩ := hAdj z hz
    obtain ⟨hxz, u, u', rfl, hu', hu⟩ := h1
    obtain ⟨hyz, v, v', rfl, hv', hv⟩ := h2
    exact ⟨u, v, hx, hy, hxy, hxz, hyz, ⟨u',hu',hu⟩, ⟨v',hv',hv⟩⟩
  · intro x y hx hy hxy
    have hne : q x ≠ q y := fun he => Set.disjoint_left.mp hDisj hx (he.symm ▸ hy)
    exact hEdge _ hx _ hy (TreeContraction.quotientGraph_adj hxy hne)

/-- Connected fibres give a model of the simple quotient in the original graph. -/
def quotient_minor_model {V W : Type} {J : SimpleGraph V} (q : V → W)
    (hConn : ∀ z, (J.induce (q ⁻¹' {z})).Connected) :
    MinorModel (TreeContraction.quotientGraph J q) J where
  bag z := q ⁻¹' {z}
  connected := hConn
  disjoint := fun _ _ hne => Set.disjoint_left.mpr (fun _ hx hy =>
    hne ((mem_singleton_iff.mp hx).symm.trans (mem_singleton_iff.mp hy)))
  contact := by
    rintro _ _ ⟨_, x, y, hx, hy, hxy⟩
    exact ⟨x,hx,y,hy,hxy⟩

/-- Contract a specified family of disjoint, connected components.
Their labels are distinct and the other quotient vertices have singleton
fibres. The minor model keeps every contracted component in full. -/
theorem exists_marked_fibre_quotient {V I : Type} [Finite V] {J : SimpleGraph V}
    (D : I → Set V) (hConn : ∀ i, (J.induce (D i)).Connected)
    (hDisj : Pairwise fun i j => Disjoint (D i) (D j)) :
    ∃ (W : Type) (_ : Finite W) (q : V → W) (m : I ↪ W),
      Function.Surjective q ∧ (∀ i, q ⁻¹' {m i} = D i) ∧
      (∀ z ∉ range m, (q ⁻¹' {z}).Subsingleton) ∧
      ∃ M : MinorModel (TreeContraction.quotientGraph J q) J,
        ∀ z, M.bag z = q ⁻¹' {z} := by
  classical
  let r (x y : V) := x = y ∨ ∃ i, x ∈ D i ∧ y ∈ D i
  let s : Setoid V :=
    { r := r
      iseqv :=
        ⟨fun _ => Or.inl rfl,
          fun h => h.elim (fun he => Or.inl he.symm) (fun ⟨i,hx,hy⟩ => Or.inr ⟨i,hy,hx⟩),
          by
            intro x y z hxy hyz
            rcases hxy with rfl | ⟨i, hx, hy⟩
            · exact hyz
            rcases hyz with rfl | ⟨j, hy', hz⟩
            · exact Or.inr ⟨i,hx,hy⟩
            · have hij : i = j := by
                by_contra hn
                exact Set.disjoint_left.mp (hDisj hn) hy hy'
              exact Or.inr ⟨i,hx,hij.symm ▸ hz⟩⟩ }
  let W := Quotient s
  let q : V → W := Quotient.mk s
  have hq : Function.Surjective q := Quotient.exists_rep
  let p (i : I) : D i := (hConn i).nonempty.some
  have hf (i : I) (x : V) : q x = q (p i).val ↔ x ∈ D i := by
    constructor
    · intro h
      have hr : r x (p i).val := Quotient.exact h
      rcases hr with he | ⟨j,hx,hp⟩
      · exact he.symm ▸ (p i).property
      · have hji : j = i := by
          by_contra hn
          exact Set.disjoint_left.mp (hDisj hn) hp (p i).property
        exact hji ▸ hx
    · intro hx
      exact Quotient.sound (show r x (p i).val from Or.inr ⟨i,hx,(p i).property⟩)
  let m : I ↪ W := ⟨fun i => q (p i).val, by
    intro i j h
    by_contra hn
    exact Set.disjoint_left.mp (hDisj hn) (p i).property ((hf j _).mp h)⟩
  have hFibre (i : I) : q ⁻¹' {m i} = D i := Set.ext fun x => hf i x
  have hSingle (z : W) (hz : z ∉ range m) : (q ⁻¹' {z}).Subsingleton := by
    intro x hx y hy
    have hx' : q x = z := hx
    have hy' : q y = z := hy
    have hr : r x y := Quotient.exact (hx'.trans hy'.symm)
    rcases hr with he | ⟨i,hxi,_⟩
    · exact he
    · exact (hz ⟨i, ((hf i x).mpr hxi).symm.trans hx'⟩).elim
  have hEach (z : W) : (J.induce (q ⁻¹' {z})).Connected := by
    by_cases hz : z ∈ range m
    · obtain ⟨i,rfl⟩ := hz
      exact (hFibre i).symm ▸ hConn i
    · obtain ⟨x,hx⟩ := hq z
      have e : q ⁻¹' {z} = {x} := Set.ext fun y =>
        ⟨fun hy => (hSingle z hz hy hx : y = x), fun hy => (mem_singleton_iff.mp hy).symm ▸ hx⟩
      rw [e]
      let : Nonempty ({x} : Set V) := ⟨⟨x,rfl⟩⟩
      refine ⟨fun u v => ?_⟩
      have he : u = v := Subtype.ext ((mem_singleton_iff.mp u.property).trans
        (mem_singleton_iff.mp v.property).symm)
      cases he
      exact Reachable.rfl
  exact ⟨W, inferInstanceAs (Finite (Quotient s)), q, m, hq, hFibre, hSingle,
    quotient_minor_model q hEach, fun _ => rfl⟩

end Paper2.Surfaces
