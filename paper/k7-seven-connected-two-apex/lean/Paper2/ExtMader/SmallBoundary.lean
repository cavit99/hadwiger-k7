module

public import Paper2.ExtMader.BoundaryPalette
public import Paper2.ExtMader.ThreeBoundaryVertices

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph

variable {V : Type} [Finite V] {G : SimpleGraph V}

private theorem joined_boundary_bags (critical : MinorMinimalNonSixColourable G)
    {X Y : Set V} (hXY : X ∪ Y = univ) (hsep : ∀ x ∉ Y, ∀ y ∉ X, ¬ G.Adj x y)
    (c : (G.induce X).Coloring (Fin 6)) (S : Set X) (hS : ∀ x : X, x ∈ S ↔ x.1 ∈ Y)
    (hpair : ∀ T ⊆ S, (G.induce X).IsIndepSet T → T.ncard ≤ 2)
    (hr : ∃ i, i ∈ pairedColours c S)
    (B : ↥(c '' S) → Set X)
    (hB : ∀ i, (G.induce X |>.induce (B i)).Connected)
    (hdis : Pairwise (fun i j => Disjoint (B i) (B j)))
    (hroot : ∀ x : X, ∀ hx : x ∈ S, x ∈ B ⟨c x,⟨x,hx,rfl⟩⟩)
    (hcontact : ∀ (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S),
      c x ∈ singleColours c S → c y ∈ singleColours c S →
      c x ≠ c y → (twoColourGraph c (c x) (c y)).Reachable x y →
        HasContact (G.induce X) (B ⟨c x,⟨x,hx,rfl⟩⟩) (B ⟨c y,⟨y,hy,rfl⟩⟩)) :
    False := by
  classical
  let A (i : ↥(c '' S)) : Set V := Subtype.val '' B i
  have hAX (i : ↥(c '' S)) : A i ⊆ X := by rintro _ ⟨x,_,rfl⟩; exact x.2
  have hconn (i : ↥(c '' S)) : (G.induce (A i)).Connected := by
    let inc : (G.induce X).induce (B i) →g G.induce (A i) :=
      ⟨fun x => ⟨x.1.1,⟨x.1,x.2,rfl⟩⟩, fun h => h⟩
    exact (hB i).map inc (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
  have hdisA : Pairwise (fun i j => Disjoint (A i) (A j)) := by
    intro i j hn
    apply Set.disjoint_left.mpr
    rintro _ ⟨x,hx,rfl⟩ ⟨y,hy,he⟩
    have hxy : y = x := Subtype.ext he
    exact Set.disjoint_left.mp (hdis hn) hx (hxy ▸ hy)
  let label (v : V) : Option ↥(c '' S) :=
    if h : ∃ i, v ∈ A i then some h.choose else none
  have hlabel (i : ↥(c '' S)) (x : V) (hx : x ∈ A i) : label x = some i := by
    have h : ∃ i, x ∈ A i := ⟨i,hx⟩
    have he : h.choose = i := by
      by_contra hn
      exact Set.disjoint_left.mp (hdisA hn) h.choose_spec hx
    simp only [label,dite_eq_left h,he]
  let ix (x : X) (hx : x ∈ S) : ↥(c '' S) := ⟨c x,⟨x,hx,rfl⟩⟩
  have hlabelS (x : X) (hx : x ∈ S) : label x.1 = some (ix x hx) :=
    hlabel (ix x hx) x.1 ⟨x,hroot x hx,rfl⟩
  obtain ⟨i,hi⟩ := hr
  obtain ⟨a,b,hab,hf⟩ := Set.ncard_eq_two.mp hi
  have ha : a ∈ colourFibre c S i := hf.symm ▸ Or.inl rfl
  have hb : b ∈ colourFibre c S i := hf.symm ▸ Or.inr rfl
  let ia := ix a ha.1
  have haA : a.1 ∈ A ia := ⟨a,hroot a ha.1,rfl⟩
  have hbA : b.1 ∈ A ia := by
    have he : ix b hb.1 = ia := Subtype.ext (hb.2.trans ha.2.symm)
    exact ⟨b,he ▸ hroot b hb.1,rfl⟩
  obtain ⟨f,hfA,_,hfcontacts,hfY⟩ := sixColourable_after_label_contractions critical label
    (hAX ia) (hconn ia) haA hbA (fun h => hab (Subtype.ext h))
    (fun v hv => (hlabel ia v hv).trans (hlabel ia a.1 haA).symm) (by
      intro u hu v hv h he
      have hs₁ := hlabelS ⟨u,hu.1⟩ ((hS ⟨u,hu.1⟩).mpr hu.2)
      have hs₂ := hlabelS ⟨v,hv.1⟩ ((hS ⟨v,hv.1⟩).mpr hv.2)
      exact c.valid (show (G.induce X).Adj ⟨u,hu.1⟩ ⟨v,hv.1⟩ from h)
        (congrArg Subtype.val (Option.some.inj (hs₁.symm.trans (he.trans hs₂)))))
  let g (x : X) := f x.1
  have hrefine (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (he : c x = c y) : g x = g y := by
    let j := ix x hx
    have hj : ix y hy = j := Subtype.ext he.symm
    exact hfA (A j) (hAX j) (hconn j)
      (fun u hu v hv => (hlabel j u hu).trans (hlabel j v hv).symm)
      x.1 ⟨x,hroot x hx,rfl⟩ y.1 ⟨y,hj ▸ hroot y hy,rfl⟩
  have hgpair (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (z : X) (hz : z ∈ S)
      (hne : x ≠ y) (hxy : g x = g y) (hxz : g x = g z) : z = x ∨ z = y := by
    by_contra! hn
    have ht : ({x,y,z} : Set X) ⊆ S := by rintro _ (rfl | rfl | rfl) <;> assumption
    have htri : ({x,y,z} : Set X).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨x,y,z,hne,hn.1.symm,hn.2.symm,rfl⟩
    have hI (u : X) (hu : u ∈ ({x,y,z} : Set X)) : u ∈ S ∧ g u = g x := by
      refine ⟨ht hu,?_⟩
      rcases hu with rfl | rfl | rfl
      · rfl
      · exact hxy.symm
      · exact hxz.symm
    have hind : (G.induce X).IsIndepSet ({x,y,z} : Set X) := by
      intro u hu v hv _ hd
      have hu' := hI u hu
      have hv' := hI v hv
      exact hfY u.1 ((hS u).mp hu'.1) v.1 ((hS v).mp hv'.1) hd (hu'.2.trans hv'.2.symm)
    have := hpair _ ht hind
    omega
  have single (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (he : g x = g y) (hne : c x ≠ c y) :
      c x ∈ singleColours c S := by
    change (colourFibre c S (c x)).ncard = 1
    apply Set.ncard_eq_one.mpr
    refine ⟨x,?_⟩
    ext z
    refine ⟨?_, fun h => (Set.mem_singleton_iff.mp h).symm ▸ (show x ∈ colourFibre c S (c x) from ⟨hx,rfl⟩)⟩
    intro hz
    rcases hgpair x hx y hy z hz.1 (fun h => hne (congrArg c h)) he (hrefine x hx z hz.1 hz.2.symm) with h | h
    · exact h
    · exact (hne (h ▸ hz.2.symm)).elim
  have hnoreach (x : X) (hx : x ∈ S) (y : X) (hy : y ∈ S) (he : g x = g y) (hne : c x ≠ c y) :
      ¬ (twoColourGraph c (c x) (c y)).Reachable x y := by
    intro hreach
    obtain ⟨u,hu,v,hv,hadj⟩ := hcontact x hx y hy (single x hx y hy he hne)
      (single y hy x hx he.symm hne.symm) hne hreach
    have huA : u.1 ∈ A (ix x hx) := ⟨u,hu,rfl⟩
    have hvA : v.1 ∈ A (ix y hy) := ⟨v,hv,rfl⟩
    have hdiff : label u.1 ≠ label v.1 := by
      rw [hlabel _ _ huA, hlabel _ _ hvA]
      exact fun h => hne (congrArg Subtype.val (Option.some.inj h))
    have hfu := hfA (A (ix x hx)) (hAX _) (hconn _)
      (fun p hp q hq => (hlabel _ _ hp).trans (hlabel _ _ hq).symm)
      u.1 huA x.1 ⟨x,hroot x hx,rfl⟩
    have hfv := hfA (A (ix y hy)) (hAX _) (hconn _)
      (fun p hp q hq => (hlabel _ _ hp).trans (hlabel _ _ hq).symm)
      v.1 hvA y.1 ⟨y,hroot y hy,rfl⟩
    exact hfcontacts u.1 v.1 hadj hdiff (hfu.trans (he.trans hfv.symm))
  obtain ⟨cX,hpart⟩ := recolour_to_matching_partition c S g hgpair hrefine hnoreach
  let cY : (G.induce Y).Coloring (Fin 6) := ⟨fun y => f y.1,fun {x y} h => hfY x.1 x.2 y.1 y.2 h⟩
  exact critical.1 (colour_of_matching_partitions hXY hsep cX cY
    (fun x y => hpart ⟨x.1,x.2.1⟩ ((hS _).mpr x.2.2) ⟨y.1,y.2.1⟩ ((hS _).mpr y.2.2)))

set_option maxHeartbeats 580000 in
private theorem small_palette_shore (critical : MinorMinimalNonSixColourable G)
    {X Y : Set V} (hXY : X ∪ Y = univ) (hsep : ∀ x ∉ Y, ∀ y ∉ X, ¬ G.Adj x y)
    (c : (G.induce X).Coloring (Fin 6)) (S : Set X) (hS : ∀ x : X, x ∈ S ↔ x.1 ∈ Y)
    (hs : S.ncard ≤ 6) (hpair : ∀ T ⊆ S, (G.induce X).IsIndepSet T → T.ncard ≤ 2)
    (hmax : ∀ d : (G.induce X).Coloring (Fin 6), (d '' S).ncard ≤ (c '' S).ncard)
    (hno : ¬ Set.InjOn c S)
    (hsmall : (singleColours c S).ncard ≤ 1 ∨ (singleColours c S).ncard = 3) : False := by
  classical
  obtain ⟨heq,hncol,hcount⟩ := palette_cardinalities c S hpair
  obtain ⟨spare,P,hP,hproot,hPpal,hPdis⟩ := paired_colour_bags c S hmax hs hpair
  obtain ⟨T,hT,htroot,hTpal,hTdis,htcont⟩ := single_colour_bags c S hsmall
  let I := c '' S
  let I₁ := singleColours c S
  let I₂ := pairedColours c S
  have hnot : ¬ I₂.ncard = 0 := by
    intro h
    apply hno
    apply Set.injOn_of_ncard_image_eq (hs := Set.toFinite _)
    change (pairedColours c S).ncard = 0 at h
    omega
  have hex : ∃ i, i ∈ I₂ := (Set.ncard_pos (Set.toFinite _)).mp (Nat.pos_of_ne_zero hnot)
  have hkind (i : I) : i.1 ∈ I₂ ∨ i.1 ∈ I₁ := by
    have h : i.1 ∈ c '' S := i.2
    rw [heq] at h
    exact h
  have hnps (i : Fin 6) (hp : i ∈ I₂) (hs : i ∈ I₁) : False := by
    change (colourFibre c S i).ncard = 2 at hp
    change (colourFibre c S i).ncard = 1 at hs
    omega
  let B (i : I) : Set X := if hp : i.1 ∈ I₂ then P ⟨i.1,hp⟩ else
    T ⟨i.1,(hkind i).resolve_left hp⟩
  have hBP (i : I) (hp : i.1 ∈ I₂) : B i = P ⟨i.1,hp⟩ := by simp [B,hp]
  have hBT (i : I) (ht : i.1 ∈ I₁) : B i = T ⟨i.1,ht⟩ := by
    have hp : i.1 ∉ I₂ := fun h => hnps _ h ht
    simp [B,hp]
  have hPT (i : I₂) (j : I₁) : Disjoint (P i) (T j) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    have hxT := hTpal j x hy
    rcases hPpal i x hx with he | he
    · exact hnps _ i.2 (he ▸ hxT)
    · apply (spare i).2
      rw [← he,heq]
      exact Or.inr hxT
  apply joined_boundary_bags critical hXY hsep c S hS hpair hex B
  · intro i
    rcases hkind i with hi | hi
    · rw [hBP i hi]
      exact hP ⟨i.1,hi⟩
    · rw [hBT i hi]
      exact hT ⟨i.1,hi⟩
  · intro i j hn
    have hn' : i.1 ≠ j.1 := fun h => hn (Subtype.ext h)
    rcases hkind i with hi | hi <;> rcases hkind j with hj | hj
    · rw [hBP i hi,hBP j hj]
      exact hPdis (fun h => hn' (congrArg (Subtype.val : I₂ → Fin 6) h))
    · rw [hBP i hi,hBT j hj]
      exact hPT ⟨i.1,hi⟩ ⟨j.1,hj⟩
    · rw [hBT i hi,hBP j hj]
      exact (hPT ⟨j.1,hj⟩ ⟨i.1,hi⟩).symm
    · rw [hBT i hi,hBT j hj]
      exact hTdis (fun h => hn' (congrArg (Subtype.val : I₁ → Fin 6) h))
  · intro x hx
    let i : I := ⟨c x,⟨x,hx,rfl⟩⟩
    change x ∈ B i
    rcases hkind i with hi | hi
    · rw [hBP i hi]
      exact hproot ⟨i.1,hi⟩ ⟨hx,rfl⟩
    · rw [hBT i hi]
      exact htroot ⟨i.1,hi⟩ ⟨hx,rfl⟩
  · intro x hx y hy hi hj hn hr
    rw [hBT _ hi,hBT _ hj]
    exact htcont ⟨c x,hi⟩ ⟨c y,hj⟩ (fun h => hn (congrArg Subtype.val h))
      x ⟨hx,rfl⟩ y ⟨hy,rfl⟩ hr

private theorem choose_maximal_colouring {X : Set V} (S : Set X) (h : (G.induce X).Colorable 6) :
    ∃ c : (G.induce X).Coloring (Fin 6),
      ∀ d : (G.induce X).Coloring (Fin 6), (d '' S).ncard ≤ (c '' S).ncard := by
  classical
  let C := (G.induce X).Coloring (Fin 6)
  have : Finite C := Finite.of_injective (fun c : C => (c : X → Fin 6)) (by
    intro a b he
    ext x
    exact congrArg Fin.val (congrFun he x))
  let := Fintype.ofFinite C
  obtain ⟨c⟩ := h
  obtain ⟨d,_,hd⟩ := Finset.exists_max_image (Finset.univ : Finset C)
    (fun c => (c '' S).ncard) ⟨c,Finset.mem_univ _⟩
  exact ⟨d,fun e => hd e (Finset.mem_univ _)⟩

private theorem five_boundary_one_shore (critical : MinorMinimalNonSixColourable G)
    {X Y : Set V} (hXY : X ∪ Y = univ) (hsep : ∀ x ∉ Y, ∀ y ∉ X, ¬ G.Adj x y)
    (hS : (X ∩ Y).ncard = 5) (hpair : ∀ T ⊆ X ∩ Y, G.IsIndepSet T → T.ncard ≤ 2)
    (hcol : (G.induce X).Colorable 6)
    (hno : ∀ c : (G.induce X).Coloring (Fin 6), ¬ Set.InjOn c (Subtype.val ⁻¹' Y)) : False := by
  classical
  let S : Set X := Subtype.val ⁻¹' Y
  have hSX : Subtype.val '' S = X ∩ Y := by
    ext v
    constructor
    · rintro ⟨x,hx,rfl⟩
      exact ⟨x.2,hx⟩
    · intro h
      exact ⟨⟨v,h.1⟩,h.2,rfl⟩
  have hs : S.ncard = 5 := by rw [← Set.ncard_image_of_injective S Subtype.val_injective, hSX, hS]
  have halpha (T : Set X) (hT : T ⊆ S) (hi : (G.induce X).IsIndepSet T) : T.ncard ≤ 2 := by
    rw [← Set.ncard_image_of_injective T Subtype.val_injective]
    apply hpair _ (hSX ▸ Set.image_mono hT)
    rintro _ ⟨u,hu,rfl⟩ _ ⟨v,hv,rfl⟩ hne hadj
    exact hi hu hv (fun he => hne (congrArg Subtype.val he)) hadj
  obtain ⟨c,hmax⟩ := choose_maximal_colouring S hcol
  obtain ⟨_,hncol,hcount⟩ := palette_cardinalities c S halpha
  have hn : (c '' S).ncard < S.ncard :=
    lt_of_le_of_ne Set.ncard_image_le (fun he => hno c (Set.injOn_of_ncard_image_eq he))
  apply small_palette_shore critical hXY hsep c S (fun _ => Iff.rfl)
    (by omega) halpha hmax (hno c)
  omega

/-- No separator of size five can have independence number at most two
in a minor-minimal graph that is not six-colourable. -/
theorem critical_no_five_boundary_of_independence_at_most_two (critical : MinorMinimalNonSixColourable G)
    {A B : Set V} (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hS : (A ∪ B)ᶜ.ncard = 5)
    (hpair : ∀ T ⊆ (A ∪ B)ᶜ, G.IsIndepSet T → T.ncard ≤ 2) : False := by
  classical
  let X := Aᶜ
  let Y := Bᶜ
  have hXY : X ∪ Y = univ := by
    dsimp [X,Y]
    rw [← compl_inter, disjoint_iff_inter_eq_empty.1 hd, compl_empty]
  have hsepXY : ∀ x ∉ Y, ∀ y ∉ X, ¬ G.Adj x y :=
    fun x hx y hy h => hsep y (not_not.mp hy) x (not_not.mp hx) h.symm
  have he : X ∩ Y = (A ∪ B)ᶜ := (compl_union A B).symm
  have hcX : (G.induce X).Colorable 6 :=
    sixColourable_induce critical (by
      rintro hn
      obtain ⟨x,hx⟩ := ha
      have hm : x ∈ X := hn.symm ▸ mem_univ x
      exact hm hx)
  have hcY : (G.induce Y).Colorable 6 :=
    sixColourable_induce critical (by
      rintro hn
      obtain ⟨x,hx⟩ := hb
      have hm : x ∈ Y := hn.symm ▸ mem_univ x
      exact hm hx)
  by_cases hx : ∃ c : (G.induce X).Coloring (Fin 6), Set.InjOn c (Subtype.val ⁻¹' Y)
  · by_cases hy : ∃ c : (G.induce Y).Coloring (Fin 6), Set.InjOn c (Subtype.val ⁻¹' X)
    · obtain ⟨c,hc⟩ := hx
      obtain ⟨d,hd⟩ := hy
      apply critical.1 (colour_of_matching_partitions hXY hsepXY c d ?_)
      intro x y
      exact ⟨fun h => congrArg d (Subtype.ext (congrArg (Subtype.val : X → V) (hc x.2.2 y.2.2 h))),
        fun h => congrArg c (Subtype.ext (congrArg (Subtype.val : Y → V) (hd x.2.1 y.2.1 h)))⟩
    · exact five_boundary_one_shore critical (by rwa [union_comm])
        (fun x hx y hy h => hsepXY y hy x hx h.symm) (by rwa [inter_comm,he])
        (by rwa [inter_comm,he]) hcY (fun c h => hy ⟨c,h⟩)
  · exact five_boundary_one_shore critical hXY hsepXY (he.symm ▸ hS)
      (he.symm ▸ hpair) hcX (fun c h => hx ⟨c,h⟩)

theorem critical_sixConnected (critical : MinorMinimalNonSixColourable G) (horder : 6 < order V) :
    IsKConnected 6 G := by
  have ht := critical_fiveConnected critical (by omega)
  refine ⟨horder,?_⟩
  intro A B ha hb hd hsep
  by_contra! h
  have he : (A ∪ B)ᶜ.ncard = 5 := by have := ht.2 A B ha hb hd hsep; omega
  refine critical_no_five_boundary_of_independence_at_most_two critical ha hb hd hsep he ?_
  intro T hT hi
  by_contra! hn
  apply critical_no_minimum_boundary_with_three_outside critical ha hb hd hsep (he.symm ▸ ht)
    (by omega) hT ?_ hi ?_
  · exact (Set.ncard_pos (Set.toFinite _)).mp (by omega)
  · have := Set.ncard_sdiff_add_ncard_of_subset hT
    omega

end Paper2.ExtMader
