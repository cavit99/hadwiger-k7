module

public import Paper2.ExtHT2018.CutContacts
public import Paper2.ExtHT2018.ExpandedDoubleCover
public import Paper2.ExtHT2018.TreePairedCuts

/-! A jump within one vertex tree descends to a nonconforming split. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.ExpansionProjection

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {H : SimpleGraph V}

/-- Adding an edge within one fibre leaves the contacts between
distinct fibres unchanged. -/
def addWithin (P : ExpansionProjection F H) {x y : V} (he : P.project x = P.project y) :
    ExpansionProjection F (addEdge H x y) := by
  have old {u v : V} (h : (addEdge H x y).Adj u v) (hn : P.project u ≠ P.project v) : H.Adj u v := by
    rcases h with h | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
    · exact h
    · exact (hn he).elim
    · exact (hn he.symm).elim
  exact {
    project := P.project
    connected := fun a => (P.connected a).mono (fun _ _ h => Or.inl h)
    adj_of_ne := fun {_ _} h hn => P.adj_of_ne (old h hn) hn
    contact := fun {_ _} h => by
      obtain ⟨u,v,hu,hv,he'⟩ := P.contact h
      exact ⟨u,v,hu,hv,Or.inl he'⟩
    unique_contact := fun {_ _ _ _} h h' e e' hn =>
      P.unique_contact (old h hn) (old h' (fun h => hn (e.trans (h.trans e'.symm)))) e e' hn }

private theorem exists_disk_port {P : ExpansionProjection F H} {C : H.Subgraph} (hc : IsCircuit C)
    {a : U} {A : Set V} {u v : V} (hu : u ∈ A) (hv : v ∉ A) (hed : C.Adj u v)
    (hcut : ∀ ⦃w z⦄, w ∈ A → z ∉ A → P.project z = a → C.Adj w z → s(w,z) = s(u,v)) :
    ∃ w ∈ A, ∃ z, P.project z ≠ a ∧ C.Adj w z := by
  obtain ⟨w,hw,z,hz,h,hn⟩ := hc.exists_second_cut_edge hu hv hed
  exact ⟨w,hw,z,fun he => hn (hcut hw hz he h),h⟩

/-- A circuit using a cut edge but no other edge of the same fibre cut
has a contact to a different fibre from each side of the cut. -/
theorem exists_disk_ports_across_fibreCut {P : ExpansionProjection F H} {C : H.Subgraph} (hc : IsCircuit C)
    {a : U} {L : Set V}
    {u v : V} (hu : u ∈ L) (hv : v ∈ {z | P.project z = a} \ L) (hed : C.Adj u v)
    (hcut : ∀ ⦃w z⦄, w ∈ L → z ∈ {z | P.project z = a} \ L → C.Adj w z → s(w,z) = s(u,v)) :
    (∃ w ∈ L, ∃ z, P.project z ≠ a ∧ C.Adj w z) ∧
    ∃ w ∈ {z | P.project z = a} \ L, ∃ z, P.project z ≠ a ∧ C.Adj w z := by
  refine ⟨exists_disk_port hc hu hv.2 hed (fun {_ _} hw hz he h => hcut hw ⟨he,hz⟩ h),?_⟩
  apply exists_disk_port hc hv (fun h => h.2 hu) hed.symm
  intro w z hw hz he h
  have hz' : z ∈ L := by
    by_contra hn
    exact hz ⟨he,hn⟩
  exact Sym2.eq_swap.trans ((hcut hz' hw h.symm).trans Sym2.eq_swap)

end Paper2.Surfaces.HegdeThomas.ExpansionProjection

namespace Paper2.Surfaces.KleinSquareMesh

open SimpleGraph Set HegdeThomas

variable {V : Type} {H : SimpleGraph V}

/-- Contract the outside regions of a two-edge fibre cut together using
the jump edge. Three of the incident disks cross the resulting split. -/
theorem fixed_mesh_K7_of_same_fibre_cut [Finite V]
    (P : ExpansionProjection (kleinMesh 4) H) {D : Disks H}
    (hc : ∀ C ∈ D, IsCircuit C)
    (hcover : ∀ e ∈ H.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    (face : TriangularDisks (kleinMesh 4) → D) (hsurj : Function.Surjective face)
    (hface : ∀ C, P.Tracks C.val (face C).val)
    {a : Vertex 4} (L : Set V) (hs : L ⊆ {z | P.project z = a})
    {x y r t : V} (hx : x ∈ L) (hy : y ∈ L)
    (hr : r ∈ {z | P.project z = a} \ L) (ht : t ∈ {z | P.project z = a} \ L)
    (hxr : H.Adj x r) (hyt : H.Adj y t)
    (hcut : ∀ ⦃u v⦄, u ∈ L → v ∈ {z | P.project z = a} \ L → H.Adj u v →
      (u = x ∧ v = r) ∨ (u = y ∧ v = t))
    (hcL : ((addEdge H x y).induce L).Connected)
    (hcR : (H.induce ({z | P.project z = a} \ L)).Connected)
    (hL : 2 ≤ (P.contactSet a L).ncard)
    (hjump : ¬ Confluent D x y) :
    HasK7Minor (addEdge H x y) := by
  classical
  let R : Set V := {z | P.project z = a} \ L
  have hsetR := P.contactSet_otherSide a L hs
  have hspec (C : H.Subgraph) (hD : C ∈ D) (hCE : C.Adj x r ∨ C.Adj y t) :
      ∃ E : TriangularDisks (kleinMesh 4), (face E).val = C ∧
        ∃ b ∈ P.contactSet a L, ∃ b' ∈ P.contactSet a R,
          E.val.Adj a b ∧ E.val.Adj a b' ∧
          ∃ w ∈ R, ∃ z, P.project z = b' ∧ C.Adj w z := by
    obtain ⟨E,hE'⟩ := hsurj ⟨C,hD⟩
    have hE : (face E).val = C := congrArg Subtype.val hE'
    have hp := hface E
    rw [hE] at hp
    have hcutE {u v : V} (hu : u ∈ L) (hv : v ∈ R) (he : C.Adj u v) :
        (u = x ∧ v = r) ∨ (u = y ∧ v = t) := hcut hu hv (C.adj_sub he)
    have hport : (∃ w ∈ L, ∃ z, P.project z ≠ a ∧ C.Adj w z) ∧
        ∃ w ∈ R, ∃ z, P.project z ≠ a ∧ C.Adj w z := by
      rcases hCE with hCE | hCE
      · refine ExpansionProjection.exists_disk_ports_across_fibreCut (hc C hD) hx hr hCE ?_
        intro w z hw hz h
        rcases hcutE hw hz h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · rfl
        · exact (hjump ⟨C,hD,hCE.fst_mem,h.fst_mem⟩).elim
      · refine ExpansionProjection.exists_disk_ports_across_fibreCut (hc C hD) hy ht hCE ?_
        intro w z hw hz h
        rcases hcutE hw hz h with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
        · exact (hjump ⟨C,hD,h.fst_mem,hCE.fst_mem⟩).elim
        · rfl
    obtain ⟨⟨u,hu,v,hv,he⟩,w,hw,z,hz,he'⟩ := hport
    have hadj {u v : V} (hu : P.project u = a) (hv : P.project v ≠ a) (he : C.Adj u v) :
        E.val.Adj a (P.project v) := by
      have hne : P.project u ≠ P.project v := hu.symm ▸ hv.symm
      exact hu ▸ (hp.adj_project_iff (C.adj_sub he) hne).mp he
    have h₁ := hadj (hs hu) hv he
    have h₂ := hadj hw.1 hz he'
    exact ⟨E,hE,P.project v,⟨E.val.adj_sub h₁,u,hu,v,rfl,C.adj_sub he⟩,
      P.project z,⟨E.val.adj_sub h₂,w,hw,z,rfl,C.adj_sub he'⟩,h₁,h₂,w,hw,z,rfl,he'⟩
  obtain ⟨C,E,hCE,hCEset⟩ := Set.ncard_eq_two.mp (hcover s(x,r) hxr)
  obtain ⟨F,F',_,hFFset⟩ := Set.ncard_eq_two.mp (hcover s(y,t) hyt)
  have hC : C ∈ {C ∈ D | s(x,r) ∈ C.edgeSet} := by rw [hCEset]; exact Or.inl rfl
  have hE : E ∈ {C ∈ D | s(x,r) ∈ C.edgeSet} := by rw [hCEset]; exact Or.inr rfl
  have hF : F ∈ {C ∈ D | s(y,t) ∈ C.edgeSet} := by rw [hFFset]; exact Or.inl rfl
  have hCF : C ≠ F := fun h => hjump ⟨C,hC.1,(show C.Adj x r from hC.2).fst_mem,
    (h.symm ▸ (show F.Adj y t from hF.2)).fst_mem⟩
  have hEF : E ≠ F := fun h => hjump ⟨E,hE.1,(show E.Adj x r from hE.2).fst_mem,
    (h.symm ▸ (show F.Adj y t from hF.2)).fst_mem⟩
  obtain ⟨C₀,hC₀,bC,hbC,cC,hcC,hbcC,hdcC,wC,hwC,zC,hzC,heC⟩ := hspec C hC.1 (Or.inl hC.2)
  obtain ⟨E₀,hE₀,bE,hbE,cE,hcE,hbcE,hdcE,wE,hwE,zE,hzE,heE⟩ := hspec E hE.1 (Or.inl hE.2)
  obtain ⟨F₀,hF₀,bF,hbF,cF,hcF,hbcF,hdcF,wF,hwF,zF,hzF,heF⟩ := hspec F hF.1 (Or.inr hF.2)
  have hRn : 2 ≤ (P.contactSet a R).ncard := by
    by_contra! h
    have hsub : (P.contactSet a R).Subsingleton := Set.ncard_le_one_iff_subsingleton.mp (by omega)
    have hC' := P.unique_contact (C.adj_sub heC) (E.adj_sub heE) (hwC.1.trans hwE.1.symm)
      (hzC.trans ((hsub hcC hcE).trans hzE.symm)) (by
        intro h
        exact (C₀.val.adj_sub hdcC).ne (hwC.1.symm.trans (h.trans hzC)))
    have hE' := P.unique_contact (C.adj_sub heC) (F.adj_sub heF) (hwC.1.trans hwF.1.symm)
      (hzC.trans ((hsub hcC hcF).trans hzF.symm)) (by
        intro h
        exact (C₀.val.adj_sub hdcC).ne (hwC.1.symm.trans (h.trans hzC)))
    have heE' : E.Adj wC zC := hC'.1.symm ▸ hC'.2.symm ▸ heE
    have heF' : F.Adj wC zC := hE'.1.symm ▸ hE'.2.symm ▸ heF
    have hle : ({C,E,F} : Set H.Subgraph) ⊆ {C ∈ D | s(wC,zC) ∈ C.edgeSet} := by
      rintro Q (rfl | rfl | rfl)
      · exact ⟨hC.1,heC⟩
      · exact ⟨hE.1,heE'⟩
      · exact ⟨hF.1,heF'⟩
    have hnum := Set.ncard_le_ncard hle
    rw [Set.ncard_insert_of_notMem (by simp [hCE,hCF]),Set.ncard_pair hEF,
      hcover s(wC,zC) (C.adj_sub heC)] at hnum
    omega
  let P' := P.addWithin (hs hx |>.trans (hs hy).symm)
  have hcset (X : Set V) : P'.contactSet a X = P.contactSet a X := by
    ext v
    constructor
    · rintro ⟨h,u,hu,w,hw,he⟩
      rcases he with he | ⟨_,⟨rfl,rfl⟩ | ⟨rfl,rfl⟩⟩
      · exact ⟨h,u,hu,w,hw,he⟩
      · exact (h.ne ((hs hy).symm.trans hw)).elim
      · exact (h.ne ((hs hx).symm.trans hw)).elim
    · rintro ⟨h,u,hu,w,hw,he⟩
      exact ⟨h,u,hu,w,hw,Or.inl he⟩
  let hL' : 2 ≤ (P'.contactSet a L).ncard := (hcset L).symm ▸ hL
  let hR' : 2 ≤ ((kleinMesh 4).neighborSet a \ P'.contactSet a L).ncard :=
    (hcset L).symm ▸ (hsetR ▸ hRn)
  let S := P'.splitOfCut a L hL' hR'
  have cross {A : (kleinMesh 4).Subgraph} {b c : Vertex 4}
      (hb : b ∈ P.contactSet a L) (hc : c ∈ P.contactSet a R) (hb' : A.Adj a b) (hc' : A.Adj a c) :
      S.Crosses A := by
    have hb₁ : b ∈ P'.contactSet a L := (hcset L).symm ▸ hb
    have hc₁ : c ∈ (kleinMesh 4).neighborSet a \ P.contactSet a L := hsetR ▸ hc
    have hc₂ : c ∉ P'.contactSet a L := fun h => hc₁.2 (hcset L ▸ h)
    exact ⟨b,hb₁,c,hc₂,hb',hc'⟩
  have hnon : ¬ S.Conforming (TriangularDisks (kleinMesh 4)) := by
    rintro ⟨Q,_,Q',_,_,_,_,honly,_⟩
    have hC' := honly C₀.val C₀.property (cross hbC hcC hbcC hdcC)
    have hE' := honly E₀.val E₀.property (cross hbE hcE hbcE hdcE)
    have hF' := honly F₀.val F₀.property (cross hbF hcF hbcF hdcF)
    have hce : C₀.val ≠ E₀.val := fun h => hCE (hC₀.symm.trans ((congrArg (fun x => (face x).val) (Subtype.ext h)).trans hE₀))
    have hcf : C₀.val ≠ F₀.val := fun h => hCF (hC₀.symm.trans ((congrArg (fun x => (face x).val) (Subtype.ext h)).trans hF₀))
    have hef : E₀.val ≠ F₀.val := fun h => hEF (hE₀.symm.trans ((congrArg (fun x => (face x).val) (Subtype.ext h)).trans hF₀))
    grind
  have hcr : ((addEdge H x y).induce R).Connected := hcR.mono (fun _ _ h => Or.inl h)
  obtain ⟨N,_,_,_⟩ := P'.exists_minorModel_splitOfCut a L hs hcL hcr
    ⟨x,hx,r,hr,Or.inl hxr⟩ hL' hR'
  exact (fixed_mesh_enlargement_hasK7Minor (.split a S hnon)).trans ⟨N⟩

/-- A nonconfluent added edge within one original vertex tree yields a
complete minor of order seven. -/
theorem fixed_mesh_K7_of_jump_inside_fibre [Finite V]
    (P : ExpansionProjection (kleinMesh 4) H) (hmin : MinDegree H 3) {D : Disks H}
    (hc : ∀ C ∈ D, IsCircuit C)
    (hcover : ∀ e ∈ H.edgeSet, {C ∈ D | e ∈ C.edgeSet}.ncard = 2)
    (face : TriangularDisks (kleinMesh 4) → D) (hsurj : Function.Surjective face)
    (hface : ∀ C, P.Tracks C.val (face C).val)
    {a : Vertex 4} (hT : (H.induce {z | P.project z = a}).IsTree)
    {x y : V} (hx : P.project x = a) (hy : P.project y = a) (hne : x ≠ y)
    (hjump : ¬ Confluent D x y) :
    HasK7Minor (addEdge H x y) := by
  classical
  let Z := {z : V | P.project z = a}
  let T := H.induce Z
  let x' : Z := ⟨x,hx⟩
  let y' : Z := ⟨y,hy⟩
  have hn : ¬ T.Adj x' y' := by
    intro he
    obtain ⟨C,Q,_,hCQ⟩ := Set.ncard_eq_two.mp (hcover s(x,y) he)
    have hC : C ∈ {C ∈ D | s(x,y) ∈ C.edgeSet} := by rw [hCQ]; exact Or.inl rfl
    have hxy : C.Adj x y := hC.2
    exact hjump ⟨C,hC.1,hxy.fst_mem,hxy.snd_mem⟩
  obtain ⟨A,B,r,t,hxA,hyB,hrA,htA,_,hAc,hBc,hMc,hxr,hyt,hcutA,hcutB⟩ :=
    tree_cuts_at_nonadjacent_vertices hT (fun h => hne (congrArg Subtype.val h)) hn
  let f : Z → V := Subtype.val
  let L : Set V := f '' (A ∪ B)
  let R : Set V := Z \ L
  have hR : f '' (A ∪ B)ᶜ = R := by
    ext z
    constructor
    · rintro ⟨w,hw,rfl⟩
      refine ⟨w.property,?_⟩
      rintro ⟨w',hw',he⟩
      exact hw ((Subtype.ext he : w' = w) ▸ hw')
    · rintro ⟨hz,hn⟩
      exact ⟨⟨z,hz⟩,fun h => hn ⟨_,h,rfl⟩,rfl⟩
  have himage (C : Set Z) (hC : (T.induce C).Connected) : (H.induce (f '' C)).IsTree := by
    let e : T.induce C ≃g H.induce (f '' C) :=
      ⟨Equiv.Set.image f C Subtype.val_injective,fun {_ _} => Iff.rfl⟩
    exact e.isTree_iff.mp ⟨hC,hT.2.induce C⟩
  have hcR : (H.induce R).Connected := hR ▸ (himage (A ∪ B)ᶜ hMc).1
  have hxA' : x ∈ f '' A := ⟨x',hxA,rfl⟩
  have hyB' : y ∈ f '' B := ⟨y',hyB,rfl⟩
  have hu : f r ∈ R := hR ▸ (show f r ∈ f '' (A ∪ B)ᶜ from ⟨r,hrA,rfl⟩)
  have hv : f t ∈ R := hR ▸ (show f t ∈ f '' (A ∪ B)ᶜ from ⟨t,htA,rfl⟩)
  have hcL : ((addEdge H x y).induce L).Connected := by
    rw [show L = f '' A ∪ f '' B from Set.image_union _ _ _]
    exact connected_induce_union
      ((himage A hAc).1.mono (fun _ _ h => Or.inl h)).preconnected
      ((himage B hBc).1.mono (fun _ _ h => Or.inl h)).preconnected
      hxA' hyB' (Or.inr ⟨hne,Or.inl ⟨rfl,rfl⟩⟩)
  have hsub (C : Set Z) : f '' C ⊆ Z := by rintro _ ⟨w,_,rfl⟩; exact w.property
  have hcut {u v : V} (hu : u ∈ L) (hv : v ∈ R) (he : H.Adj u v) :
      (u = x ∧ v = f r) ∨ (u = y ∧ v = f t) := by
    obtain ⟨u',hu',rfl⟩ := hu
    have hv' : v ∈ f '' (A ∪ B)ᶜ := hR.symm ▸ hv
    obtain ⟨v',hv',rfl⟩ := hv'
    exact hu'.elim
      (fun h => (hcutA h (fun hn => hv' (Or.inl hn)) he).imp (congrArg f) (congrArg f) |> Or.inl)
      (fun h => (hcutB h (fun hn => hv' (Or.inr hn)) he).imp (congrArg f) (congrArg f) |> Or.inr)
  have hsmall : 2 ≤ (P.contactSet a (f '' A)).ncard := by
    apply P.two_contacts_of_cutSide hmin hxA' (hsub A) (himage A hAc) (v := f r)
    intro u v hu hv he
    obtain ⟨u',hu',rfl⟩ := hu
    let v' : Z := ⟨v,hv.1⟩
    have hn' : v' ∉ A := fun h => hv.2 ⟨v',h,rfl⟩
    obtain ⟨h₁,h₂⟩ := hcutA hu' hn' he
    exact ⟨congrArg f h₁,congrArg f h₂⟩
  have hlarge : 2 ≤ (P.contactSet a L).ncard := by
    apply hsmall.trans (Set.ncard_le_ncard ?_)
    rintro b ⟨h,w,⟨w',hw',rfl⟩,z,hz,he⟩
    exact ⟨h,w'.val,⟨w',Or.inl hw',rfl⟩,z,hz,he⟩
  exact fixed_mesh_K7_of_same_fibre_cut P hc hcover face hsurj hface L (hsub _)
    ⟨x',Or.inl hxA,rfl⟩ ⟨y',Or.inr hyB,rfl⟩ hu hv hxr hyt
    (fun {_ _} hu hv he => hcut hu hv he) hcL hcR hlarge hjump

end Paper2.Surfaces.KleinSquareMesh
