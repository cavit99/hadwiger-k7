module

public import Paper2.Surfaces.GeneralVortexCut
import Paper2.Surfaces.LowContactClasses
import Paper2.HandoffLifting
import Paper2.Returns
import Mathlib.Data.Set.Card.Arithmetic

/-! Counting omitted components by their exact apex neighbourhoods. -/

@[expose] public section

namespace Paper2.Surfaces

open SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {A W : Set V}

/-- A retained or exceptional vertex is a contact of a component if it
has a neighbour in that component. -/
def componentContacts (C : (delete G (A ∪ W)).ConnectedComponent) (Z : Set V) : Set V :=
  {x ∈ Z | ∃ u ∈ C.supp, G.Adj u.val x}

/-- A component with at most three retained contacts has at least four
apex contacts, provided there are at least four retained vertices. -/
theorem four_apex_contacts_of_omitted_component [Finite V] (hConn : IsSevenConnected G)
    (hW : 4 ≤ W.ncard) (C : (delete G (A ∪ W)).ConnectedComponent)
    (hContacts : (componentContacts C W).ncard ≤ 3) :
    4 ≤ (componentContacts C A).ncard := by
  let D : Set V := Subtype.val '' C.supp
  let N : Set V := {v | v ∉ D ∧ ∃ u ∈ D, G.Adj u v}
  let B := (D ∪ N)ᶜ
  have hD : D.Nonempty := C.nonempty_supp.image _
  have hN : N ⊆ componentContacts C A ∪ componentContacts C W := by
    rintro v ⟨hv,u,⟨u',hu,rfl⟩,he⟩
    by_cases hA : v ∈ A
    · exact Or.inl ⟨hA,u',hu,he⟩
    by_cases hW' : v ∈ W
    · exact Or.inr ⟨hW',u',hu,he⟩
    let v' : ↥((A ∪ W)ᶜ) := ⟨v,fun h => h.elim hA hW'⟩
    exact (hv ⟨v',C.mem_supp_of_adj_mem_supp hu he,rfl⟩).elim
  obtain ⟨w,hw,hwN⟩ := exists_mem_notMem_of_ncard_lt_ncard
    (show (componentContacts C W).ncard < W.ncard by omega)
  have hB : B.Nonempty := by
    refine ⟨w,fun h => ?_⟩
    rcases h with ⟨u,_,he⟩ | ⟨_,u,⟨u',hu,rfl⟩,he⟩
    · exact u.property (Or.inr (he.symm ▸ hw))
    · exact hwN ⟨hw,u',hu,he⟩
  have hDsep : Disjoint D B := disjoint_compl_right.mono_left subset_union_left
  have hCut := hConn.2 D B hD hB hDsep (by
    intro u hu v hv he
    exact hv (Or.inr ⟨fun h => hv (Or.inl h),u,hu,he⟩))
  have hSub : (D ∪ B)ᶜ ⊆ N := by
    intro x hx
    by_contra hn
    exact hx (Or.inr (fun h => h.elim (fun h' => hx (Or.inl h')) hn))
  have hSize := hCut.trans ((ncard_le_ncard hSub).trans (ncard_le_ncard hN))
  have hSum := ncard_union_le (componentContacts C A) (componentContacts C W)
  omega

/-- If each exact attachment set occurs at most 97 times, the number of
omitted components is at most 97 times the number of subsets of the apex set. -/
theorem omitted_count_of_profile_bound [Finite V]
    (hProfile : ∀ U ⊆ A,
      ({C : (delete G (A ∪ W)).ConnectedComponent |
        componentContacts C A = U} : Set _).ncard ≤ 97) :
    Nat.card (delete G (A ∪ W)).ConnectedComponent ≤ 97 * 2 ^ A.ncard := by
  classical
  let J := (delete G (A ∪ W)).ConnectedComponent
  let I := ↥(𝒫 A)
  let : Fintype I := Fintype.ofFinite I
  let S (U : I) : Set J := {C | componentContacts C A = U.val}
  have hCover : (univ : Set J) ⊆ ⋃ U, S U := by
    intro C _
    exact mem_iUnion.mpr ⟨⟨componentContacts C A,fun _ h => h.1⟩,rfl⟩
  calc
    Nat.card J = (univ : Set J).ncard := (ncard_univ _).symm
    _ ≤ (⋃ U, S U).ncard := ncard_le_ncard hCover
    _ ≤ ∑ U, (S U).ncard := ncard_iUnion_le_of_fintype S
    _ ≤ ∑ _U : I, 97 := Finset.sum_le_sum (fun U _ => hProfile U.val U.property)
    _ = 97 * 2 ^ A.ncard := by
      have hI : Fintype.card I = 2 ^ A.ncard := by
        change Fintype.card ↥(𝒫 A) = _
        rw [Set.fintypeCard_eq_ncard]
        exact ncard_powerset A (Set.toFinite A)
      simp [hI,Nat.mul_comm]

/-- View a component outside the apex and retained sets as a vertex set
of the graph in which only the selected apex profile has been deleted. -/
def componentAfterProfileDeletion (U : Set V) (C : (delete G (A ∪ W)).ConnectedComponent) :
    Set ↥(Uᶜ) := Subtype.val ⁻¹' (Subtype.val '' C.supp)

theorem componentAfterProfileDeletion_connected {U : Set V} (hU : U ⊆ A)
    (C : (delete G (A ∪ W)).ConnectedComponent) :
    ((delete G U).induce (componentAfterProfileDeletion U C)).Connected := by
  let f : C.supp → componentAfterProfileDeletion U C := fun x =>
    ⟨⟨x.val.val,fun h => x.val.property (Or.inl (hU h))⟩,x.val,x.property,rfl⟩
  have hf : Function.Bijective f := by
    constructor
    · intro x y he
      exact Subtype.ext (Subtype.ext
        (congrArg (fun z : componentAfterProfileDeletion U C => z.val.val) he))
    · intro y
      obtain ⟨x,hx,he⟩ := y.property
      exact ⟨⟨x,hx⟩,Subtype.ext (Subtype.ext he)⟩
  let e : C.toSimpleGraph ≃g (delete G U).induce (componentAfterProfileDeletion U C) :=
    ⟨Equiv.ofBijective f hf,Iff.rfl⟩
  exact e.connected_iff.mp C.connected_toSimpleGraph

theorem componentAfterProfileDeletion_disjoint (U : Set V)
    {C D : (delete G (A ∪ W)).ConnectedComponent} (hne : C ≠ D) :
    Disjoint (componentAfterProfileDeletion U C) (componentAfterProfileDeletion U D) := by
  refine Set.disjoint_left.mpr ?_
  rintro x ⟨y,hy,hyx⟩ ⟨z,hz,hzx⟩
  have he : y = z := Subtype.val_injective (hyx.trans hzx.symm)
  exact hne (ConnectedComponent.eq_of_common_vertex hy (he.symm ▸ hz))

theorem componentAfterProfileDeletion_no_edge {U : Set V}
    {C D : (delete G (A ∪ W)).ConnectedComponent} (hne : C ≠ D)
    {x y : ↥(Uᶜ)} (hx : x ∈ componentAfterProfileDeletion U C)
    (hy : y ∈ componentAfterProfileDeletion U D) : ¬ (delete G U).Adj x y := by
  intro h
  obtain ⟨v,hv,hvx⟩ := hx
  obtain ⟨w,hw,hwy⟩ := hy
  have he : (delete G (A ∪ W)).Adj v w := by
    change G.Adj v.val w.val
    rw [hvx,hwy]
    exact h
  exact hne (ConnectedComponent.eq_of_common_vertex (C.mem_supp_of_adj_mem_supp hv he) hw)

theorem componentAfterProfileDeletion_contacts [Finite V] {U : Set V}
    (C : (delete G (A ∪ W)).ConnectedComponent)
    (hProfile : componentContacts C A = U) :
    ({x | x ∉ componentAfterProfileDeletion U C ∧
      ∃ y ∈ componentAfterProfileDeletion U C, (delete G U).Adj x y} : Set ↥(Uᶜ)).ncard ≤
      (componentContacts C W).ncard := by
  let S : Set ↥(Uᶜ) := {x | x ∉ componentAfterProfileDeletion U C ∧
    ∃ y ∈ componentAfterProfileDeletion U C, (delete G U).Adj x y}
  rw [show S.ncard = (Subtype.val '' S).ncard from (ncard_image_of_injective _ Subtype.val_injective).symm]
  refine ncard_le_ncard ?_
  rintro _ ⟨x,⟨hx,y,⟨v,hv,hvy⟩,hxy⟩,rfl⟩
  have hxv : G.Adj v.val x.val := by
    rw [hvy]
    exact hxy.symm
  have hxA : x.val ∉ A := fun hc => x.property (hProfile ▸
    (show x.val ∈ componentContacts C A from ⟨hc,v,hv,hxv⟩))
  have hxW : x.val ∈ W := by
    by_contra hn
    let w : ↥((A ∪ W)ᶜ) := ⟨x.val,fun he => he.elim hxA hn⟩
    have hw := C.mem_supp_of_adj_mem_supp hv (show (delete G (A ∪ W)).Adj v w from hxv)
    exact hx ⟨w,hw,rfl⟩
  exact ⟨hxW,v,hv,hxv⟩

theorem componentAfterProfileDeletion_seen_by_apex {U : Set V} (C : (delete G (A ∪ W)).ConnectedComponent)
    (hProfile : componentContacts C A = U) (a : U) :
    ∃ x ∈ componentAfterProfileDeletion U C, G.Adj x.val a.val := by
  obtain ⟨_,x,hx,hAdj⟩ := (show a.val ∈ componentContacts C A from hProfile.symm ▸ a.property)
  have hU : U ⊆ A := hProfile ▸ (fun _ ha => ha.1 : componentContacts C A ⊆ A)
  exact ⟨⟨x.val,fun h => x.property (Or.inl (hU h))⟩,⟨x,hx,rfl⟩,hAdj⟩

/-- Every exact apex-neighbourhood class has at most 97 omitted components. -/
theorem omitted_profile_bound [Finite V] (hG : IsSevenConnected G)
    (hFree : ¬ HasK7Minor G) (hW : 4 ≤ W.ncard)
    (hContacts : ∀ C : (delete G (A ∪ W)).ConnectedComponent, (componentContacts C W).ncard ≤ 3)
    {U : Set V} (hU : U ⊆ A) :
    ({C : (delete G (A ∪ W)).ConnectedComponent | componentContacts C A = U} : Set _).ncard ≤ 97 := by
  classical
  let I := {C : (delete G (A ∪ W)).ConnectedComponent // componentContacts C A = U}
  by_contra! hMany
  have hI : 97 < Nat.card I := by
    change 97 < Nat.card ↥({C : (delete G (A ∪ W)).ConnectedComponent | componentContacts C A = U} : Set _)
    rwa [Nat.card_coe_set_eq]
  let : Fintype I := Fintype.ofFinite I
  let I0 : Nonempty I := Fintype.card_pos_iff.mp (by
    rw [← Nat.card_eq_fintype_card]
    omega)
  have hFour : 4 ≤ U.ncard := by
    have hMark := four_apex_contacts_of_omitted_component hG hW I0.some.val (hContacts _)
    rwa [I0.some.property] at hMark
  let : Fintype U := Fintype.ofFinite U
  let H := delete G U
  let D (i : I) := componentAfterProfileDeletion U i.val
  by_cases hSmall : U.ncard = 4
  · let e := Fintype.equivFinOfCardEq (show Fintype.card U = 4 by
      rw [Set.fintypeCard_eq_ncard,hSmall])
    let apex : Fin 4 ↪ V := e.symm.toEmbedding.trans ⟨Subtype.val,Subtype.val_injective⟩
    have hRange : range apex = U := by
      ext x
      constructor
      · rintro ⟨j,rfl⟩
        exact (e.symm j).property
      · intro hx
        exact ⟨e ⟨x,hx⟩, congrArg Subtype.val (e.symm_apply_apply ⟨x,hx⟩)⟩
    let D' (i : I) := componentAfterProfileDeletion (range apex) i.val
    have hR : range apex ⊆ A := hRange.symm ▸ hU
    have hPr (i : I) : componentContacts i.val A = range apex := i.property.trans hRange.symm
    have hSmallI := four_apex_contracted_class_bound hG hFree apex D'
      (fun i => componentAfterProfileDeletion_connected hR i.val)
      (fun _ _ h => componentAfterProfileDeletion_disjoint _ (Subtype.val_injective.ne h))
      (fun _ _ h _ hx _ hy => componentAfterProfileDeletion_no_edge (Subtype.val_injective.ne h) hx hy)
      (fun i => (componentAfterProfileDeletion_contacts i.val (hPr i)).trans (hContacts i.val))
      (fun i j => componentAfterProfileDeletion_seen_by_apex i.val (hPr i) ⟨apex j,mem_range_self j⟩)
    omega
  obtain ⟨Q,hQ,q,m,hq,hFibre,_,M,hM⟩ :=
    exists_marked_fibre_quotient D (fun i => componentAfterProfileDeletion_connected hU i.val)
      (fun _ _ h => componentAfterProfileDeletion_disjoint _ (Subtype.val_injective.ne h))
  let : Finite Q := hQ
  let J := TreeContraction.quotientGraph H q
  let X := range m
  have hX : 6 ≤ X.ncard := by
    rw [ncard_range_of_injective m.injective]
    omega
  let f : H →g G := ⟨Subtype.val,fun h => h⟩
  let L := M.comp (MinorModel.ofHom f Subtype.val_injective)
  have finish {k l : ℕ} (hkl : k+(l+1) = 7) (hSize : l+1 ≤ U.ncard)
      (N : MinorModel (clique k) J) (hRoots : ∀ i, (X ∩ N.bag i).Nonempty)
      (hSpare : l ≤ (X \ ⋃ i, N.bag i).ncard) : False := by
    let e := Fintype.equivFin U
    have hSize' : l+1 ≤ Fintype.card U := by rwa [Set.fintypeCard_eq_ncard]
    let apexU (j : Fin (l+1)) : U := e.symm (Fin.castLE hSize' j)
    let apex : Fin (l+1) ↪ V :=
      ⟨fun j => (apexU j).val, Subtype.val_injective.comp
        (e.symm.injective.comp (Fin.castLE_injective hSize'))⟩
    apply hFree
    change IsMinor (clique 7) G
    rw [← hkl]
    refine complete_minor_of_marked_quotient apex L N ?_ ?_ hRoots hSpare
    · intro z j hj
      obtain ⟨x,_,he⟩ := hj
      change (apexU j).val = x.val at he
      exact x.property (he ▸ (apexU j).property)
    · rintro _ ⟨i,rfl⟩ j
      obtain ⟨x,hx,hAdj⟩ := componentAfterProfileDeletion_seen_by_apex i.val i.property (apexU j)
      have hxM : x ∈ M.bag (m i) := by rwa [hM,hFibre]
      exact ⟨x.val,⟨x,hxM,rfl⟩,hAdj⟩
  by_cases hFive : U.ncard = 5
  · have hH : U.ncard < 7 := by omega
    have hJ : J.Connected := by
      let : Nonempty Q := ⟨m I0.some⟩
      refine ⟨fun x y => ?_⟩
      obtain ⟨u,rfl⟩ := hq x
      obtain ⟨v,rfl⟩ := hq y
      exact TreeContraction.reachable_image H q (hG.reachable_after_deletion hH u v)
    obtain ⟨N,r,hRoot,hSpare⟩ := marked_edge_with_spare_roots hJ X hX
    exact finish (k := 2) (l := 4) rfl (by omega) N (fun i => ⟨r i,hRoot i⟩) hSpare
  · obtain ⟨N,r,hRoot,hSpare⟩ := marked_single_with_spare_roots (G := J) X hX
    exact finish (k := 1) (l := 5) rfl (by omega) N (fun i => ⟨r i,hRoot i⟩) hSpare

/-- The exact low-contact bound used for the omitted graph in the vortex
cut, with the same hypotheses and constant as the manuscript. -/
theorem low_contact_component_bound [Finite V] (hG : IsSevenConnected G)
    (hFree : ¬ HasK7Minor G) (hW : 4 ≤ W.ncard)
    (hContacts : ∀ C : (delete G (A ∪ W)).ConnectedComponent,
      (componentContacts C W).ncard ≤ 3) :
    Nat.card (delete G (A ∪ W)).ConnectedComponent ≤ 97 * 2 ^ A.ncard :=
  omitted_count_of_profile_bound fun _ hU => omitted_profile_bound hG hFree hW hContacts hU

namespace VortexEdgePartition

variable {I : Type} {A₀ : Set V} (P : VortexEdgePartition (delete G A₀) I)

/-- The components omitted by the glued vortex-free patches satisfy the
quantitative low-contact bound in the original host. -/
theorem host_omitted_count_of_sevenConnected [Finite V]
    (hG : IsSevenConnected G) (hFree : ¬ HasK7Minor G) (hW : 4 ≤ P.hostRetained.ncard)
    (cells : ∀ i, SmallCellCover (P.cuts i)) :
    Nat.card (delete G (P.hostCut ∪ P.hostRetained)).ConnectedComponent ≤
      97 * 2 ^ P.hostCut.ncard :=
  low_contact_component_bound hG hFree hW (P.host_omitted_component_contact_bound cells)

theorem hostContacts_bound_of_sevenConnected [Finite V]
    (hG : IsSevenConnected G) (hFree : ¬ HasK7Minor G) (hW : 4 ≤ P.hostRetained.ncard)
    (cells : ∀ i, SmallCellCover (P.cuts i)) :
    P.hostContacts.ncard ≤ 291 * 2 ^ P.hostCut.ncard := by
  refine (P.hostContacts_card cells).trans ?_
  simpa only [← Nat.mul_assoc, Nat.reduceMul] using
    Nat.mul_le_mul_left 3 (P.host_omitted_count_of_sevenConnected hG hFree hW cells)

end VortexEdgePartition

end Paper2.Surfaces
