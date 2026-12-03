module

public import Paper2.CylinderShores
public import Paper2.Join

/-! Moving each cap interface one layer inward in the singleton case. -/

@[expose] public section

namespace Paper2

open GraphMinor SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S : Set V} {m t : ℕ}

namespace CylindricalPortion

variable {P : CylindricalPortion G S m t}

def firstLayer (P : CylindricalPortion G S m t) : Fin m := ⟨0, P.length_pos⟩

def lastLayer (P : CylindricalPortion G S m t) : Fin m :=
  ⟨m - 1, by have := P.length_pos; omega⟩

private theorem lastLayer_succ (P : CylindricalPortion G S m t) :
    (lastLayer P).succ = Fin.last m :=
  Fin.ext (by have := P.length_pos; change m - 1 + 1 = m; omega)

private theorem left_rim_ownership {i : Fin m} {x : V}
    (hx : x ∈ range (P.portal 0)) (hi : x ∈ (P.layer i).verts) : i = firstLayer P := by
  by_contra h
  have ho : (firstLayer P).val < i.val := by
    change 0 < i.val
    by_contra! he
    have eq : i = firstLayer P := Fin.ext (by change i.val = 0; omega)
    exact h eq
  have hf := P.left_portal (firstLayer P) hx
  obtain ⟨_, hy⟩ := P.layer_overlap_of_lt ho hf hi
  have hne : (0 : Fin (m + 1)) ≠ (firstLayer P).succ := by
    intro he
    have e := congrArg Fin.val he
    change 0 = 1 at e
    contradiction
  exact Set.disjoint_left.mp (P.disjoint_portals hne) hx hy

private theorem right_rim_ownership {i : Fin m} {x : V}
    (hx : x ∈ range (P.portal (Fin.last m))) (hi : x ∈ (P.layer i).verts) : i = lastLayer P := by
  by_contra h
  have hil := i.isLt
  have ho : i.val < (lastLayer P).val := by
    change i.val < m - 1
    by_contra! he
    have eq : i = lastLayer P := Fin.ext (by change i.val = m - 1; omega)
    exact h eq
  have hl := P.right_portal (lastLayer P) ((lastLayer_succ P).symm ▸ hx)
  obtain ⟨_, hy⟩ := P.layer_overlap_of_lt ho hi hl
  have hne : i.succ ≠ Fin.last m := by
    intro he
    have hv := congrArg Fin.val he
    change i.val + 1 = m at hv
    change i.val < m - 1 at ho
    omega
  exact Set.disjoint_left.mp (P.disjoint_portals hne) hy hx

/-- The middle subportion after assigning one layer to each cap. -/
def steppedMiddle (P : CylindricalPortion G S m t) (hm : 3 ≤ m) :
    CylindricalPortion G S (m - 2) t :=
  P.slice (a := 1) (n := m - 2) (by omega) (by omega) Set.Subset.rfl (fun _ _ _ hv _ => hv)

namespace ExteriorShores

variable {Z : Set P.exterior.verts} (C : ExteriorShores P Z)

def steppedLeft : G.Subgraph := C.left ⊔ P.layer (firstLayer P)
def steppedRight : G.Subgraph := C.right ⊔ P.layer (lastLayer P)

theorem stepped_cover (hm : 3 ≤ m) :
    (P.steppedMiddle hm).core ⊔ (C.steppedLeft ⊔ C.steppedRight) =
      (⊤ : G.Subgraph).induce Sᶜ := by
  let Q := P.steppedMiddle hm
  have hf : P.layer (firstLayer P) ≤ P.core := le_iSup _ _
  have hl : P.layer (lastLayer P) ≤ P.core := le_iSup _ _
  have hmiddle : Q.core ≤ P.core := P.sliceCore_le _
  have hs : P.core = Q.core ⊔ (P.layer (firstLayer P) ⊔ P.layer (lastLayer P)) := by
    apply le_antisymm
    · apply iSup_le
      intro i
      by_cases hleft : i = firstLayer P
      · rw [hleft]
        exact le_sup_left.trans le_sup_right
      by_cases hright : i = lastLayer P
      · rw [hright]
        exact le_sup_right.trans le_sup_right
      have hpos : 0 < i.val := by
        by_contra! h
        exact hleft (Fin.ext (by change i.val = 0; omega))
      have hlast : i.val < m - 1 := by
        have := i.isLt
        by_contra! h
        exact hright (Fin.ext (by change i.val = m - 1; omega))
      let j : Fin (m - 2) := ⟨i.val - 1, by omega⟩
      have eq : Q.layer j = P.layer i := by
        change P.layer (sliceLayer (m := m) (a := 1) (n := m - 2) (by omega) j) = _
        congr 1
        exact Fin.ext (by change 1 + (i.val - 1) = i.val; omega)
      rw [← eq]
      exact (le_iSup Q.layer j).trans le_sup_left
    · exact sup_le hmiddle (sup_le hf hl)
  rw [← P.union_deleted]
  change _ = P.core ⊔ P.exterior
  rw [hs, ← C.covering]
  unfold steppedLeft steppedRight
  change Q.core ⊔ ((C.left ⊔ P.layer (firstLayer P)) ⊔ (C.right ⊔ P.layer (lastLayer P))) =
    Q.core ⊔ (P.layer (firstLayer P) ⊔ P.layer (lastLayer P)) ⊔ (C.left ⊔ C.right)
  ac_rfl

theorem stepped_middle_avoids_exterior (hm : 3 ≤ m) :
    Disjoint (P.steppedMiddle hm).core.verts P.exterior.verts := by
  rw [Set.disjoint_left]
  intro x hq he
  let Q := P.steppedMiddle hm
  have hc : x ∈ P.core.verts := (P.sliceCore_le (m := m) (a := 1) (n := m - 2) (by omega)).1 hq
  have hb : x ∈ P.boundary := by
    unfold boundary
    rw [← P.exterior_portals]
    exact ⟨hc, he⟩
  obtain ⟨i, hi⟩ := Q.vertex_in_layer.mp hq
  let j := sliceLayer (m := m) (a := 1) (n := m - 2) (by omega) i
  change x ∈ (P.layer j).verts at hi
  have hi' := i.isLt
  rcases hb with hleft | hright
  · have hv := congrArg Fin.val (left_rim_ownership hleft hi)
    change 1 + i.val = 0 at hv
    omega
  · have hv := congrArg Fin.val (right_rim_ownership hright hi)
    change 1 + i.val = m - 1 at hv
    omega

theorem stepped_left_rim (hm : 3 ≤ m) :
    C.steppedLeft.verts ∩ (P.steppedMiddle hm).core.verts =
      range ((P.steppedMiddle hm).portal 0) := by
  let Q := P.steppedMiddle hm
  have hleft : C.left ≤ P.exterior := C.covering ▸ le_sup_left
  have hrim : Q.portal 0 = P.portal (firstLayer P).succ := rfl
  change C.steppedLeft.verts ∩ Q.core.verts = _
  rw [hrim]
  ext x
  constructor
  · rintro ⟨hC, hq⟩
    rcases hC with hL | h0
    · exact (Set.disjoint_left.mp (stepped_middle_avoids_exterior hm) hq (hleft.1 hL)).elim
    · obtain ⟨i, hi⟩ := Q.vertex_in_layer.mp hq
      let j := sliceLayer (m := m) (a := 1) (n := m - 2) (by omega) i
      change x ∈ (P.layer j).verts at hi
      exact (P.layer_overlap_of_lt (show (firstLayer P).val < j.val from by
        change 0 < 1 + i.val
        omega) h0 hi).2
  · intro hx
    exact ⟨Or.inr (P.right_portal (firstLayer P) hx), Q.portal_subset_core 0 (hrim.symm ▸ hx)⟩

theorem stepped_right_rim (hm : 3 ≤ m) :
    C.steppedRight.verts ∩ (P.steppedMiddle hm).core.verts =
      range ((P.steppedMiddle hm).portal (Fin.last (m - 2))) := by
  let Q := P.steppedMiddle hm
  have hright : C.right ≤ P.exterior := C.covering ▸ le_sup_right
  have hidx : slicePortal (m := m) (a := 1) (n := m - 2) (by omega) (Fin.last (m - 2)) =
      (lastLayer P).castSucc := Fin.ext (by change 1 + (m - 2) = m - 1; omega)
  have hrim : Q.portal (Fin.last (m - 2)) = P.portal (lastLayer P).castSucc :=
    congrArg P.portal hidx
  change C.steppedRight.verts ∩ Q.core.verts = _
  rw [hrim]
  ext x
  constructor
  · rintro ⟨hC, hq⟩
    rcases hC with hR | hlast
    · exact (Set.disjoint_left.mp (stepped_middle_avoids_exterior hm) hq (hright.1 hR)).elim
    · obtain ⟨i, hi⟩ := Q.vertex_in_layer.mp hq
      let j := sliceLayer (m := m) (a := 1) (n := m - 2) (by omega) i
      change x ∈ (P.layer j).verts at hi
      have hi' := i.isLt
      obtain ⟨he, hx⟩ := P.layer_overlap_of_lt (show j.val < (lastLayer P).val from by
        change 1 + i.val < m - 1
        omega) hi hlast
      exact he ▸ hx
  · intro hx
    exact ⟨Or.inr (P.left_portal (lastLayer P) hx), Q.portal_subset_core _ (hrim.symm ▸ hx)⟩

theorem stepped_overlap (hm : 3 ≤ m) :
    C.steppedLeft.verts ∩ C.steppedRight.verts = Subtype.val '' Z := by
  have hleft : C.left ≤ P.exterior := C.covering ▸ le_sup_left
  have hright : C.right ≤ P.exterior := C.covering ▸ le_sup_right
  have loc {x : V} (hx : x ∈ P.exterior.verts) (hxc : x ∈ P.core.verts) : x ∈ P.boundary := by
    unfold boundary
    rw [← P.exterior_portals]
    exact ⟨hxc, hx⟩
  ext x
  constructor
  · rintro ⟨hL, hR⟩
    rcases hL with hL | h0 <;> rcases hR with hR | hl
    · exact C.overlap ▸ ⟨hL, hR⟩
    · rcases loc (hleft.1 hL) (P.vertex_of_layer _ hl) with h0 | h1
      · have he := congrArg Fin.val (left_rim_ownership h0 hl)
        change m - 1 = 0 at he
        omega
      · exact C.overlap ▸ ⟨hL, C.right_rim h1⟩
    · rcases loc (hright.1 hR) (P.vertex_of_layer _ h0) with h1 | h1
      · exact C.overlap ▸ ⟨C.left_rim h1, hR⟩
      · have he := congrArg Fin.val (right_rim_ownership h1 h0)
        change 0 = m - 1 at he
        omega
    · have hne : (firstLayer P).succ < (lastLayer P).castSucc := by change 1 < m - 1; omega
      exact (Set.disjoint_left.mp (P.separated _ _ hne) h0 hl).elim
  · intro hx
    rw [← C.overlap] at hx
    exact ⟨Or.inl hx.1, Or.inl hx.2⟩

/-- A vertex strictly inside the left cap has no exit after the apex
set is deleted, except through its new rim or the exterior separator. -/
theorem stepped_left_closed (hm : 3 ≤ m) {x y : V}
    (hx : x ∈ C.steppedLeft.verts)
    (hrim : x ∉ range ((P.steppedMiddle hm).portal 0)) (hz : x ∉ Subtype.val '' Z)
    (hy : y ∉ S) (hxy : G.Adj x y) : C.steppedLeft.Adj x y := by
  have hleft : C.steppedLeft ≤ (⊤ : G.Subgraph).induce Sᶜ :=
    C.stepped_cover hm ▸ le_sup_left.trans le_sup_right
  have hd : ((⊤ : G.Subgraph).induce Sᶜ).Adj x y := ⟨hleft.1 hx, hy, hxy⟩
  rw [← C.stepped_cover hm] at hd
  rcases hd with hmid | hleft | hright
  · exact (hrim (C.stepped_left_rim hm ▸ And.intro hx hmid.fst_mem)).elim
  · exact hleft
  · exact (hz (C.stepped_overlap hm ▸ And.intro hx hright.fst_mem)).elim

theorem stepped_right_closed (hm : 3 ≤ m) {x y : V}
    (hx : x ∈ C.steppedRight.verts)
    (hrim : x ∉ range ((P.steppedMiddle hm).portal (Fin.last (m - 2)))) (hz : x ∉ Subtype.val '' Z)
    (hy : y ∉ S) (hxy : G.Adj x y) : C.steppedRight.Adj x y := by
  have hright : C.steppedRight ≤ (⊤ : G.Subgraph).induce Sᶜ :=
    C.stepped_cover hm ▸ le_sup_right.trans le_sup_right
  have hd : ((⊤ : G.Subgraph).induce Sᶜ).Adj x y := ⟨hright.1 hx, hy, hxy⟩
  rw [← C.stepped_cover hm] at hd
  rcases hd with hmid | hleft | hright
  · exact (hrim (C.stepped_right_rim hm ▸ And.intro hx hmid.fst_mem)).elim
  · exact (hz (C.stepped_overlap hm ▸ And.intro hleft.fst_mem hx)).elim
  · exact hright

/-- In the singleton case the new rim has at least five vertices.
The original left portal and new right portal give nonempty strict shores
even when the exterior separator hits the original left portal. -/
theorem circumference_ge_five [Finite V] (C : ExteriorShores P Z) (hm : 3 ≤ m) (hG : IsSevenConnected G)
    (hS : S.ncard ≤ 1) (hZ : Z.ncard ≤ 1) : 5 ≤ t := by
  let Q := P.steppedMiddle hm
  let rim := range (Q.portal 0)
  let z : Set V := Subtype.val '' Z
  let cut := rim ∪ (z ∪ S)
  let A := C.steppedLeft.verts \ cut
  let B := (C.steppedLeft.verts ∪ cut)ᶜ
  have hzn : z.ncard ≤ 1 := by
    rw [Set.ncard_image_of_injective _ Subtype.val_injective]
    exact hZ
  have hcut : cut.ncard ≤ t + 2 := by
    change (rim ∪ (z ∪ S)).ncard ≤ _
    have hR := Set.ncard_union_le rim (z ∪ S)
    rw [Set.ncard_range_of_injective (Q.portal 0).injective, Nat.card_fin] at hR
    have he := Set.ncard_union_le z S
    omega
  have hl : C.steppedLeft ≤ (⊤ : G.Subgraph).induce Sᶜ :=
    C.stepped_cover hm ▸ le_sup_left.trans le_sup_right
  have hA : A.Nonempty := by
    have hnot : ¬ range (P.portal 0) ⊆ z := by
      intro h
      have hn := Set.ncard_le_ncard h
      rw [Set.ncard_range_of_injective (P.portal 0).injective, Nat.card_fin] at hn
      have := P.circumference
      omega
    obtain ⟨x, hx, hxz⟩ := Set.not_subset.mp hnot
    have hxleft : x ∈ C.steppedLeft.verts := Or.inl (C.left_rim hx)
    refine ⟨x, hxleft, ?_⟩
    rintro (h | h | h)
    · have hrim : rim = range (P.portal (firstLayer P).succ) := rfl
      rw [hrim] at h
      have hne : (0 : Fin (m + 1)) ≠ (firstLayer P).succ := by
        intro he
        have e := congrArg Fin.val he
        change 0 = 1 at e
        contradiction
      exact Set.disjoint_left.mp (P.disjoint_portals hne) hx h
    · exact hxz h
    · exact (hl.1 hxleft : x ∉ S) h
  have ht := P.circumference
  have hB : B.Nonempty := by
    let j : Fin t := ⟨0, by omega⟩
    let r := Fin.last (m - 2)
    let x := Q.portal r j
    have hx : x ∈ Q.core.verts := Q.portal_subset_core r ⟨j, rfl⟩
    have hxR : x ∉ rim := by
      have hne : (0 : Fin (m - 2 + 1)) ≠ r := by
        intro he
        have hv := congrArg Fin.val he
        change 0 = m - 2 at hv
        omega
      intro he
      exact Set.disjoint_left.mp (Q.disjoint_portals hne) he ⟨j, rfl⟩
    refine ⟨x, ?_⟩
    rintro (h | h | h | h)
    · have he : x ∈ C.steppedLeft.verts ∩ Q.core.verts := ⟨h, hx⟩
      change x ∈ C.steppedLeft.verts ∩ (P.steppedMiddle hm).core.verts at he
      rw [C.stepped_left_rim hm] at he
      exact hxR he
    · exact hxR h
    · obtain ⟨v, -, he⟩ := h
      exact Set.disjoint_left.mp (stepped_middle_avoids_exterior hm) hx (he ▸ v.property)
    · exact Set.disjoint_left.mp Q.core_disjoint_deleted hx h
  have disj : Disjoint A B := Set.disjoint_left.mpr (fun _ hx hy => hy (Or.inl hx.1))
  have no_adj (x : V) (hx : x ∈ A) (y : V) (hy : y ∈ B) (edge : G.Adj x y) : False := by
    have hyS : y ∉ S := fun h => hy (Or.inr (Or.inr (Or.inr h)))
    have h := C.stepped_left_closed hm hx.1 (fun h => hx.2 (Or.inl h))
      (fun h => hx.2 (Or.inr (Or.inl h))) hyS edge
    exact hy (Or.inl h.snd_mem)
  have bound := hG.2 A B hA hB disj no_adj
  have hsub : (A ∪ B)ᶜ ⊆ cut := by
    intro x hx
    by_contra hn
    by_cases hL : x ∈ C.steppedLeft.verts
    · exact hx (Or.inl ⟨hL, hn⟩)
    · exact hx (Or.inr (fun h => h.elim hL hn))
  have hc := bound.trans ((Set.ncard_le_ncard hsub).trans hcut)
  omega

def capDeletion : Set V := S ∪ Subtype.val '' Z

theorem middle_avoids_capDeletion (hm : 3 ≤ m) :
    Disjoint (P.steppedMiddle hm).core.verts (capDeletion (P := P) (Z := Z)) := by
  rw [Set.disjoint_left]
  intro x hx
  rintro (hs | ⟨v, -, rfl⟩)
  · exact Set.disjoint_left.mp (P.steppedMiddle hm).core_disjoint_deleted hx hs
  · exact Set.disjoint_left.mp (stepped_middle_avoids_exterior hm) hx v.property

def leftSurvivors : Set ↥((capDeletion (P := P) (Z := Z))ᶜ) := {x | x.val ∈ C.steppedLeft.verts}

def rightSurvivors : Set ↥((capDeletion (P := P) (Z := Z))ᶜ) := {x | x.val ∈ C.steppedRight.verts}

/-- The left cap after deleting the apex and the shared separator.
The rim is still present because it belongs to the middle portion. -/
def leftSociety (hm : 3 ≤ m) :
    DiscSociety ((delete G (capDeletion (P := P) (Z := Z))).induce C.leftSurvivors) t where
  boundary := ⟨fun i => ⟨⟨(P.steppedMiddle hm).portal 0 i,
    fun h => Set.disjoint_left.mp (middle_avoids_capDeletion (Z := Z) hm)
      ((P.steppedMiddle hm).portal_subset_core 0 ⟨i, rfl⟩) h⟩, by
        have h : (P.steppedMiddle hm).portal 0 i ∈ range ((P.steppedMiddle hm).portal 0) := ⟨i, rfl⟩
        rw [← C.stepped_left_rim hm] at h
        exact h.1⟩, fun _ _ he => (P.steppedMiddle hm).portal 0 |>.injective (congrArg (fun x => x.val.val) he)⟩

/-- The right cap after deleting the apex and the shared separator. -/
def rightSociety (hm : 3 ≤ m) :
    DiscSociety ((delete G (capDeletion (P := P) (Z := Z))).induce C.rightSurvivors) t where
  boundary := ⟨fun i => ⟨⟨(P.steppedMiddle hm).portal (Fin.last (m - 2)) i,
    fun h => Set.disjoint_left.mp (middle_avoids_capDeletion (Z := Z) hm)
      ((P.steppedMiddle hm).portal_subset_core _ ⟨i, rfl⟩) h⟩, by
        have h : (P.steppedMiddle hm).portal (Fin.last (m - 2)) i ∈
            range ((P.steppedMiddle hm).portal (Fin.last (m - 2))) := ⟨i, rfl⟩
        rw [← C.stepped_right_rim hm] at h
        exact h.1⟩, fun _ _ he =>
      (P.steppedMiddle hm).portal (Fin.last (m - 2)) |>.injective (congrArg (fun x => x.val.val) he)⟩

/-- Both stepped societies retain four-connectivity relative to their
ordered rims after deleting the shared separator. -/
theorem cap_societies_fourConnected [Finite V] (hm : 3 ≤ m) (hG : IsSevenConnected G)
    (hS : S.ncard ≤ 1) (hZ : Z.ncard ≤ 1) :
    (C.leftSociety hm).FourConnected ∧ (C.rightSociety hm).FourConnected := by
  let D := capDeletion (P := P) (Z := Z)
  have hd : D.ncard ≤ 2 := by
    have h := Set.ncard_union_le S (Subtype.val '' Z)
    rw [Set.ncard_image_of_injective _ Subtype.val_injective] at h
    change (S ∪ Subtype.val '' Z).ncard ≤ _
    omega
  have hc := hG.delete (S := D) (by omega)
  have hH : IsKConnected 4 (delete G D) :=
    ⟨by have := hc.1; omega, fun _ _ ha hb disj sep => (show 4 ≤ 7 - D.ncard by omega).trans
      (hc.2 _ _ ha hb disj sep)⟩
  have ht : 4 ≤ t := (by decide : 4 ≤ 5).trans (C.circumference_ge_five hm hG hS hZ)
  constructor
  · apply DiscSociety.fourConnected_of_exterior hH (C.leftSociety hm) ht
    intro u v hu he
    have hbound : u.val.val ∉ range ((P.steppedMiddle hm).portal 0) := by
      rintro ⟨i, hi⟩
      exact hu ⟨i, Subtype.ext (Subtype.ext hi)⟩
    exact (C.stepped_left_closed hm u.property hbound (fun h => u.val.property (Or.inr h))
      (fun h => v.property (Or.inl h)) he).snd_mem
  · apply DiscSociety.fourConnected_of_exterior hH (C.rightSociety hm) ht
    intro u v hu he
    have hbound : u.val.val ∉ range ((P.steppedMiddle hm).portal (Fin.last (m - 2))) := by
      rintro ⟨i, hi⟩
      exact hu ⟨i, Subtype.ext (Subtype.ext hi)⟩
    exact (C.stepped_right_closed hm u.property hbound (fun h => u.val.property (Or.inr h))
      (fun h => v.property (Or.inl h)) he).snd_mem

end ExteriorShores

/-- The singleton case reaches the two actual cap societies around the
thirty-nine-layer clean drawn middle. The society theorem applies directly
to both new rims. -/
theorem single_apex_cap_societies [Finite V] (P : CylindricalPortion G S m t)
    (ext : BoundedTwExternalInputs) (input : KNTWbdtw_4_1) (hG : IsSevenConnected G)
    (hfree : ¬ HasK7Minor G) (E : DrawnCylindricalPortion P) (a : V) (hS : S = {a})
    (hlen : cylinderBlockCount t ≤ m) :
    let d := t ^ 2 + 3 * t + 4
    ∃ (b : ℕ) (hb : b + 41 ≤ m),
      let Q := P.slice hb (by decide : 0 < 41) (Set.Subset.rfl : S ⊆ S) (fun _ _ _ hv _ => hv)
      let T := Q.steppedMiddle (by decide : 3 ≤ 41)
      d ≤ b ∧ b + 41 + d ≤ m ∧ 5 ≤ t ∧ Nonempty (DrawnCylindricalPortion T) ∧
        (∀ x ∈ T.core.verts, G.Adj x a) ∧
        ∃ (Z : Set Q.exterior.verts) (C : ExteriorShores Q Z), Z.ncard ≤ 1 ∧
          let L := C.leftSociety (by decide : 3 ≤ 41)
          let R := C.rightSociety (by decide : 3 ≤ 41)
          (L.Rural ∨ L.HasCross) ∧ (R.Rural ∨ R.HasCross) := by
  obtain ⟨b, hb, h₁, h₂, ⟨EQ⟩, hclean, Z, hZ, hsep⟩ :=
    P.single_apex_separator ext input hG hfree E a hS hlen
  obtain ⟨C⟩ := exterior_shores _ Z hsep
  have hs : S.ncard ≤ 1 := by simp [hS]
  have ht := C.circumference_ge_five (by decide) hG hs hZ
  obtain ⟨hL, hR⟩ := C.cap_societies_fourConnected (by decide) hG hs hZ
  refine ⟨b, hb, h₁, h₂, ht, ⟨EQ.slice (a := 1) (n := 39) (by decide)
    (by decide) Set.Subset.rfl (fun _ _ _ hv _ => hv)⟩, ?_, Z, C, hZ, ?_⟩
  · intro x hx
    exact hclean x ((CylindricalPortion.sliceCore_le _ (a := 1) (n := 39) (by decide)).1 hx)
  · exact ⟨ext.KNTWbdtw_2_5 _ hL, ext.KNTWbdtw_2_5 _ hR⟩

end CylindricalPortion
end Paper2
