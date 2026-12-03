module

public import Paper2.ExtMader.ComponentColouring
public import Paper2.ExtMader.Kempe
public import Paper2.ExtMader.Separator

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private def Monochromatic {X : Set V} (c : (G.induce X).Coloring (Fin 6)) (U : Set V) : Prop :=
  ∀ u v : X, u.1 ∈ U → v.1 ∈ U → c u = c v

private theorem third_colour (i j : Fin 6) : ∃ k : Fin 6, k ≠ i ∧ k ≠ j :=
  (show ∀ i j : Fin 6, ∃ k : Fin 6, k ≠ i ∧ k ≠ j by decide) i j

private theorem permute_two {a b i j : Fin 6} (hab : a ≠ b) (hij : i ≠ j) :
    ∃ σ : Equiv.Perm (Fin 6), σ a = i ∧ σ b = j := by
  let π := Equiv.swap a i
  have hπ : π a = i := Equiv.swap_apply_left _ _
  have hne : i ≠ π b := fun he => hab (π.injective (hπ.trans he))
  let σ := π.trans (Equiv.swap (π b) j)
  exact ⟨σ, by change Equiv.swap (π b) j (π a) = i; rw [hπ, Equiv.swap_apply_of_ne_of_ne hne hij],
    Equiv.swap_apply_left _ _⟩

/-- An independent part of a separator together with its two remaining vertices. -/
structure BoundaryPair (G : SimpleGraph V) (S U : Set V) (a b : V) : Prop where
  split : S = insert a (insert b U)
  a_notMem : a ∉ U
  b_notMem : b ∉ U
  ne : a ≠ b
  a_dom : ∃ u ∈ U, G.Adj a u
  b_dom : ∃ u ∈ U, G.Adj b u

namespace BoundaryPair

variable {S U X : Set V} {a b : V}

private theorem a_mem (P : BoundaryPair G S U a b) : a ∈ S := by
  rw [P.split]
  exact Or.inl rfl

private theorem b_mem (P : BoundaryPair G S U a b) : b ∈ S := by
  rw [P.split]
  exact Or.inr (Or.inl rfl)

private theorem u_subset (P : BoundaryPair G S U a b) : U ⊆ S := by
  rw [P.split]
  exact fun _ hu => Or.inr (Or.inr hu)

private def leftVertex (P : BoundaryPair G S U a b) (hX : S ⊆ X) : X := ⟨a,hX P.a_mem⟩
private def rightVertex (P : BoundaryPair G S U a b) (hX : S ⊆ X) : X := ⟨b,hX P.b_mem⟩

variable (P : BoundaryPair G S U a b) (hX : S ⊆ X)

private theorem left_ne_mono (c : (G.induce X).Coloring (Fin 6))
    (h : Monochromatic c U) {u : X} (hu : u.1 ∈ U) : c (P.leftVertex hX) ≠ c u := by
  obtain ⟨x,hx,hadj⟩ := P.a_dom
  let x' : X := ⟨x,hX (P.u_subset hx)⟩
  exact fun he => c.valid (show (G.induce X).Adj (P.leftVertex hX) x' from hadj)
    (he.trans (h x' u hx hu).symm)

private theorem right_ne_mono (c : (G.induce X).Coloring (Fin 6))
    (h : Monochromatic c U) {u : X} (hu : u.1 ∈ U) : c (P.rightVertex hX) ≠ c u := by
  obtain ⟨x,hx,hadj⟩ := P.b_dom
  let x' : X := ⟨x,hX (P.u_subset hx)⟩
  exact fun he => c.valid (show (G.induce X).Adj (P.rightVertex hX) x' from hadj)
    (he.trans (h x' u hx hu).symm)

private theorem colour_partition (c : (G.induce X).Coloring (Fin 6)) (h : Monochromatic c U)
    (x y : X) (hx : x.1 ∈ S) (hy : y.1 ∈ S) :
    c x = c y ↔ x.1 = y.1 ∨ x.1 ∈ U ∧ y.1 ∈ U ∨
      (x.1 = a ∧ y.1 = b ∨ x.1 = b ∧ y.1 = a) ∧ c (P.leftVertex hX) = c (P.rightVertex hX) := by
  have hx' := P.split ▸ hx
  have hy' := P.split ▸ hy
  rcases hx' with hx' | hx' | hx' <;> rcases hy' with hy' | hy' | hy'
  · have he : x = y := Subtype.ext (hx'.trans hy'.symm)
    simp [he]
  · have he₁ : x = P.leftVertex hX := Subtype.ext hx'
    have he₂ : y = P.rightVertex hX := Subtype.ext hy'
    simp [he₁, he₂, leftVertex, rightVertex, P.ne, P.a_notMem]
  · have he₁ : x = P.leftVertex hX := Subtype.ext hx'
    have hyne : a ≠ y.1 := fun he => P.a_notMem (he.symm ▸ hy')
    have hyne' : y.1 ≠ b := fun he => P.b_notMem (he ▸ hy')
    have hn : c ⟨a,hX P.a_mem⟩ ≠ c y := P.left_ne_mono hX c h hy'
    simp [he₁, leftVertex, hn, hyne, hyne', P.a_notMem, P.ne]
  · have he₁ : x = P.rightVertex hX := Subtype.ext hx'
    have he₂ : y = P.leftVertex hX := Subtype.ext hy'
    simp [he₁, he₂, leftVertex, rightVertex, P.ne.symm, P.b_notMem, eq_comm]
  · have he : x = y := Subtype.ext (hx'.trans hy'.symm)
    simp [he]
  · have he₁ : x = P.rightVertex hX := Subtype.ext hx'
    have hyne : b ≠ y.1 := fun he => P.b_notMem (he.symm ▸ hy')
    have hyne' : y.1 ≠ a := fun he => P.a_notMem (he ▸ hy')
    have hn : c ⟨b,hX P.b_mem⟩ ≠ c y := P.right_ne_mono hX c h hy'
    simp [he₁, rightVertex, hn, hyne, hyne', P.b_notMem, P.ne.symm]
  · have he₂ : y = P.leftVertex hX := Subtype.ext hy'
    have hxne : x.1 ≠ a := fun he => P.a_notMem (he ▸ hx')
    have hxne' : x.1 ≠ b := fun he => P.b_notMem (he ▸ hx')
    have hn : c x ≠ c ⟨a,hX P.a_mem⟩ := (P.left_ne_mono hX c h hx').symm
    simp [he₂, leftVertex, hn, hxne, hxne', P.a_notMem]
  · have he₂ : y = P.rightVertex hX := Subtype.ext hy'
    have hxne : x.1 ≠ a := fun he => P.a_notMem (he ▸ hx')
    have hxne' : x.1 ≠ b := fun he => P.b_notMem (he ▸ hx')
    have hn : c x ≠ c ⟨b,hX P.b_mem⟩ := (P.right_ne_mono hX c h hx').symm
    simp [he₂, rightVertex, hn, hxne, hxne', P.b_notMem]
  · simp [h x y hx' hy', hx', hy']

end BoundaryPair

private theorem recolour_components {X C : Set V} {i j k : Fin 6}
    (c : (G.induce X).Coloring (Fin 6)) (f : V → Fin 6)
    (hij : i ≠ j) (hkj : k ≠ j)
    (hc : ∀ x : X, x.1 ∈ C → c x = i ∨ c x = k)
    (hfC : ∀ x ∈ C, f x = i)
    (hcomp : ∀ x ∈ X \ C, ∀ y ∈ X \ C, G.Adj x y → f x = f y)
    (hcross : ∀ x ∈ C, ∀ y ∈ X \ C, G.Adj x y → f x ≠ f y) :
    ∃ c' : (G.induce X).Coloring (Fin 6),
      (∀ x : X, x.1 ∈ C → c' x = c x) ∧
      (∀ x : X, x.1 ∉ C → f x.1 ≠ k → c x = j → c' x = f x.1) := by
  classical
  let g (x : X) := if x.1 ∈ C ∨ f x.1 = k then c x else Equiv.swap j (f x.1) (c x)
  have cross (x y : X) (hx : x.1 ∈ C) (hy : y.1 ∉ C) (h : G.Adj x.1 y.1) : g x ≠ g y := by
    have hyi : i ≠ f y.1 := hfC x.1 hx ▸ hcross x.1 hx y.1 ⟨y.2,hy⟩ h
    by_cases hyk : f y.1 = k
    · simpa only [g, hx, hyk, true_or, or_true, ite_true] using c.valid h
    · have hfix : Equiv.swap j (f y.1) (c x) = c x := by
        rcases hc x hx with h₁ | h₂
        · rw [h₁, Equiv.swap_apply_of_ne_of_ne hij hyi]
        · rw [h₂, Equiv.swap_apply_of_ne_of_ne hkj (Ne.symm hyk)]
      simp only [g, hx, true_or, hy, hyk, or_self, ite_true, ite_false]
      exact fun he => c.valid h ((Equiv.swap j (f y.1)).injective (hfix.trans he))
  have gvalid (x y : X) (h : (G.induce X).Adj x y) : g x ≠ g y := by
    by_cases hx : x.1 ∈ C <;> by_cases hy : y.1 ∈ C
    · simpa [g,hx,hy] using c.valid h
    · exact cross x y hx hy h
    · exact (cross y x hy hx h.symm).symm
    · have he := hcomp x.1 ⟨x.2,hx⟩ y.1 ⟨y.2,hy⟩ h
      by_cases h' : f y.1 = k <;> simpa [g,hx,hy,he,h'] using c.valid h
  refine ⟨⟨g, gvalid _ _⟩, ?_, ?_⟩
  · intro x hx; change g x = c x; simp [g, hx]
  · intro x hx hf hc; change g x = f x.1; simp [g,hx,hf,hc]

variable [Finite V]

private theorem colour_from_forced_boundary_pair {X Y U : Set V} {a b : V}
    (critical : MinorMinimalNonSixColourable G) (P : BoundaryPair G (X ∩ Y) U a b)
    (hu : U.Nonempty) (hi : G.IsIndepSet U) (hcard : U.ncard ≤ 4)
    (hcover : X ∪ Y = univ) (hsep : ∀ a ∉ Y, ∀ b ∉ X, ¬ G.Adj a b)
    (c : (G.induce X).Coloring (Fin 6)) (hmono : Monochromatic c U)
    (hforce : ∀ c' : (G.induce X).Coloring (Fin 6), Monochromatic c' U →
      c' (P.leftVertex inter_subset_left) = c' (P.rightVertex inter_subset_left)) : False := by
  classical
  let a' : X := P.leftVertex inter_subset_left
  let b' : X := P.rightVertex inter_subset_left
  let i := c a'
  have hb : c b' = i := (hforce c hmono).symm
  obtain ⟨u, hu⟩ := hu
  let u' : X := ⟨u,(P.u_subset hu).1⟩
  let j := c u'
  have hij : i ≠ j := P.left_ne_mono inter_subset_left c hmono hu
  obtain ⟨k,hki,hkj⟩ := third_colour i j
  let Protected : Set X := {x | x.1 ∈ U}
  have hprot (x : X) (hx : x ∈ Protected) : c x ∉ ({i,k} : Set (Fin 6)) := by
    have h := hmono x u' hx hu
    change c x = j at h
    rw [h]
    exact fun h' => h'.elim (fun h => hij h.symm) (fun h => hkj h.symm)
  obtain ⟨D, haD, hbD, hD, hcolD⟩ := kempe_component_of_forced_equality c Protected hki.symm
    (show c a' = i from rfl) hb hprot (fun c' h => hforce c' (fun x y hx hy =>
      (h hx).trans ((hmono x y hx hy).trans (h hy).symm)))
  let C : Set V := Subtype.val '' D
  have hCX : C ⊆ X := by rintro _ ⟨x,_,rfl⟩; exact x.2
  have haC : a ∈ C := ⟨a',haD,rfl⟩
  have hbC : b ∈ C := ⟨b',hbD,rfl⟩
  have hxD (x : X) (hx : x.1 ∈ C) : x ∈ D := by
    obtain ⟨v,hv,he⟩ := hx
    exact (Subtype.ext he : v = x) ▸ hv
  have hCU (x : V) (hx : x ∈ U) : x ∉ C := fun ⟨v,hv,he⟩ =>
    hprot v (show v.1 ∈ U from he.symm ▸ hx) (hcolD v hv)
  have hconn : (G.induce C).Connected := by
    let lift : (G.induce X).induce D →g G.induce C := ⟨fun x => ⟨x.1.1, ⟨x.1,x.2,rfl⟩⟩, fun h => h⟩
    exact hD.map lift (by rintro ⟨_,x,hx,rfl⟩; exact ⟨⟨x,hx⟩,rfl⟩)
  have hYC : Y ∩ C = {a,b} := by
    ext v
    constructor
    · rintro ⟨hv,hvC⟩
      have hs : v ∈ X ∩ Y := ⟨hCX hvC,hv⟩
      rw [P.split] at hs
      rcases hs with h | h | h
      · exact Or.inl h
      · exact Or.inr h
      · exact (hCU v h hvC).elim
    · rintro (rfl | rfl)
      · exact ⟨P.a_mem.2,haC⟩
      · exact ⟨P.b_mem.2,hbC⟩
  have hnab : ¬ G.Adj a b := fun h => c.valid (show (G.induce X).Adj a' b' from h) hb.symm
  have h₁ : G.IsIndepSet (Y ∩ C) := by
    rw [hYC]
    rintro x (rfl | rfl) y (rfl | rfl) hxy h
    · exact hxy rfl
    · exact hnab h
    · exact hnab h.symm
    · exact hxy rfl
  have h₂ : G.IsIndepSet (Y ∩ (X \ C)) := by
    apply hi.mono
    rintro x ⟨hy,hx,hc⟩
    have hs : x ∈ X ∩ Y := ⟨hx,hy⟩
    rw [P.split] at hs
    rcases hs with rfl | rfl | hx
    · exact (hc haC).elim
    · exact (hc hbC).elim
    · exact hx
  obtain ⟨f, hfC, hfcomp, hfcross, hfY⟩ := sixColourable_after_component_contractions critical
    hCX hconn haC hbC P.ne h₁ h₂
  have hs : (insert (f a) (f '' U)).ncard ≤ 5 := by
    have h := Set.ncard_insert_le (f a) (f '' U)
    have hh : (f '' U).ncard ≤ U.ncard := Set.ncard_image_le
    omega
  have hn : insert (f a) (f '' U) ≠ univ := fun h => by simp [h] at hs
  obtain ⟨spare, -, hspare⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr hn)
  obtain ⟨σ,hσa,hσk⟩ := permute_two (fun h => hspare (Or.inl h.symm)) hki.symm
  let g := σ ∘ f
  have hgC (x : V) (hx : x ∈ C) : g x = i := (congrArg σ (hfC x hx a haC)).trans hσa
  obtain ⟨c',hcC,hcU⟩ := recolour_components c g hij hkj (fun x hx => hcolD x (hxD x hx)) hgC
    (fun x hx y hy h => congrArg σ (hfcomp x hx y hy h))
    (fun x hx y hy h => σ.injective.ne (hfcross x hx y hy h))
  let d : (G.induce Y).Coloring (Fin 6) := ⟨fun u => g u.1,
    fun {u v} h => σ.injective.ne (hfY u.1 u.2 v.1 v.2 h)⟩
  have hagree (x : ↥(X ∩ Y)) : c' ⟨x.1,x.2.1⟩ = g x.1 := by
    have hx : x.1 ∈ insert a (insert b U) := by rw [← P.split]; exact x.2
    rcases x with ⟨x,hxXY⟩
    rcases hx with rfl | rfl | hx
    · exact (hcC a' haC).trans (hgC _ haC).symm
    · exact (hcC b' hbC).trans (hb.trans (hgC _ hbC).symm)
    · exact hcU ⟨x,hxXY.1⟩ (hCU x hx)
        (fun h => hspare (Or.inr ⟨x,hx,σ.injective (h.trans hσk.symm)⟩)) (hmono _ u' hx hu)
  exact critical.1 (colour_of_matching_partitions hcover hsep c' d (fun x y => by
    change c' ⟨x.1,x.2.1⟩ = c' ⟨y.1,y.2.1⟩ ↔ g x.1 = g y.1
    rw [hagree x, hagree y]))

/-- Mader's two-vertex complement case. Both shores carry a six-colouring
monochromatic on `U`, obtained by contraction on the opposite shore. -/
theorem critical_no_minimum_boundary_with_two_outside (critical : MinorMinimalNonSixColourable G)
    {A B U : Set V} {a b : V} (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hmin : IsKConnected ((A ∪ B)ᶜ.ncard) G)
    (hU : U.Nonempty) (hi : G.IsIndepSet U) (hcard : U.ncard ≤ 4)
    (hs : (A ∪ B)ᶜ = insert a (insert b U)) (haU : a ∉ U) (hbU : b ∉ U) (hab : a ≠ b)
    (haDom : ∃ u ∈ U, G.Adj a u) (hbDom : ∃ u ∈ U, G.Adj b u) : False := by
  let X := Aᶜ
  let Y := Bᶜ
  have hXY : X ∪ Y = univ := by dsimp [X,Y]; rw [← compl_inter, disjoint_iff_inter_eq_empty.1 hd, compl_empty]
  have hsepXY : ∀ a ∉ Y, ∀ b ∉ X, ¬ G.Adj a b :=
    fun a ha b hb h => hsep b (not_not.mp hb) a (not_not.mp ha) h.symm
  let P : BoundaryPair G (X ∩ Y) U a b := ⟨(compl_union A B).symm.trans hs,haU,hbU,hab,haDom,hbDom⟩
  have hsub : U ⊆ (A ∪ B)ᶜ := fun _ hx => hs.symm ▸ Or.inr (Or.inr hx)
  obtain ⟨cx,hcx⟩ := sixColourable_monochromatic_on_boundary critical ha hb hd hsep hmin hsub hU hi
  obtain ⟨cy,hcy⟩ := sixColourable_monochromatic_on_boundary critical hb ha hd.symm
    (fun b hb a ha h => hsep a ha b hb h.symm) (by rwa [union_comm]) (by rwa [union_comm]) hU hi
  have join (cx : (G.induce X).Coloring (Fin 6)) (cy : (G.induce Y).Coloring (Fin 6))
      (hcx : Monochromatic cx U) (hcy : Monochromatic cy U)
      (he : (cx (P.leftVertex inter_subset_left) = cx (P.rightVertex inter_subset_left)) ↔
        (cy (P.leftVertex inter_subset_right) = cy (P.rightVertex inter_subset_right))) : False := by
    apply critical.1 (colour_of_matching_partitions hXY hsepXY cx cy ?_)
    intro x y
    rw [P.colour_partition inter_subset_left cx hcx _ _ x.2 y.2,
      P.colour_partition inter_subset_right cy hcy _ _ x.2 y.2, he]
  by_cases hx : cx (P.leftVertex inter_subset_left) = cx (P.rightVertex inter_subset_left)
  · apply colour_from_forced_boundary_pair critical P hU hi hcard hXY hsepXY cx hcx
    intro c' hmono
    by_contra hn
    have hy : ¬ (cy (P.leftVertex inter_subset_right) = cy (P.rightVertex inter_subset_right)) :=
      fun h => join cx cy hcx hcy (iff_of_true hx h)
    exact join c' cy hmono hcy (iff_of_false hn hy)
  · have hy : cy (P.leftVertex inter_subset_right) = cy (P.rightVertex inter_subset_right) := by
      by_contra hn
      exact join cx cy hcx hcy (iff_of_false hx hn)
    let Q : BoundaryPair G (Y ∩ X) U a b := inter_comm X Y ▸ P
    apply colour_from_forced_boundary_pair critical Q hU hi hcard (by rwa [union_comm])
      (fun b hb a ha h => hsepXY a ha b hb h.symm) cy hcy
    intro c' hmono
    by_contra hn
    exact join cx c' hcx hmono (iff_of_false hx hn)

/-- A minimum separator of size at most six has no nonempty independent set
whose complement in the separator has at most two vertices. -/
theorem critical_no_minimum_boundary_with_small_complement (critical : MinorMinimalNonSixColourable G)
    {A B U : Set V} (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hmin : IsKConnected ((A ∪ B)ᶜ.ncard) G)
    (hS : (A ∪ B)ᶜ.ncard ≤ 6) (hU : U ⊆ (A ∪ B)ᶜ) (hu : U.Nonempty) (hi : G.IsIndepSet U)
    (hn : ((A ∪ B)ᶜ \ U).ncard ≤ 2) : False := by
  classical
  let S := (A ∪ B)ᶜ
  by_cases h₁ : (S \ U).ncard ≤ 1
  · exact critical_no_almost_independent_minimum_boundary critical ha hb hd hsep hmin hU hu hi h₁
  have h₂ : (S \ U).ncard = 2 := by change (S \ U).ncard ≤ 2 at hn; omega
  obtain ⟨a,b,hab,he⟩ := Set.ncard_eq_two.1 h₂
  have haS : a ∈ S \ U := he.symm ▸ Or.inl rfl
  have hbS : b ∈ S \ U := he.symm ▸ Or.inr rfl
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hU
  change (S \ U).ncard + U.ncard = S.ncard at hcard
  have hdom (x : V) (hx : x ∈ S \ U) : ∃ u ∈ U, G.Adj x u := by
    by_contra! h
    have hsub : insert x U ⊆ S := Set.insert_subset hx.1 hU
    have ht := Set.ncard_sdiff_add_ncard_of_subset hsub
    rw [Set.ncard_insert_of_notMem hx.2] at ht
    apply critical_no_almost_independent_minimum_boundary critical ha hb hd hsep hmin hsub
      ⟨x, Or.inl rfl⟩ ?_ (by change (S \ insert x U).ncard ≤ 1; omega)
    rintro u (rfl | hu') v (rfl | hv') huv hadj
    · exact huv rfl
    · exact h v hv' hadj
    · exact h u hu' hadj.symm
    · exact hi hu' hv' huv hadj
  have heq : S = insert a (insert b U) :=
    calc
      S = (S \ U) ∪ U := (Set.sdiff_union_of_subset hU).symm
      _ = insert a (insert b U) := by rw [he]; ext x; simp [or_assoc]
  exact critical_no_minimum_boundary_with_two_outside critical ha hb hd hsep hmin hu hi
    (by change S.ncard ≤ 6 at hS; omega) heq haS.2 hbS.2 hab (hdom a haS) (hdom b hbS)

theorem critical_fiveConnected (critical : MinorMinimalNonSixColourable G)
    (horder : 5 < order V) : IsKConnected 5 G := by
  have ht := critical_fourConnected critical (by omega)
  refine ⟨horder, ?_⟩
  intro A B ha hb hd hsep
  by_contra! h
  have he : (A ∪ B)ᶜ.ncard = 4 := by have := ht.2 A B ha hb hd hsep; omega
  have hmin : IsKConnected (A ∪ B)ᶜ.ncard G := he.symm ▸ ht
  have hn := critical_no_clique_boundary critical ha hb hd hsep
  rw [SimpleGraph.IsClique, Set.Pairwise] at hn
  push Not at hn
  obtain ⟨a, ha', b, hb', hab, hno⟩ := hn
  have hsub : ({a,b} : Set V) ⊆ (A ∪ B)ᶜ := by rintro _ (rfl | rfl) <;> assumption
  apply critical_no_minimum_boundary_with_small_complement critical ha hb hd hsep hmin
    (by omega) hsub ⟨a, Or.inl rfl⟩
  · rintro x (rfl | rfl) y (rfl | rfl) hxy h
    · exact hxy rfl
    · exact hno h
    · exact hno h.symm
    · exact hxy rfl
  · have h := Set.ncard_sdiff_add_ncard_of_subset hsub
    rw [Set.ncard_pair hab, he] at h
    omega

end Paper2.ExtMader
