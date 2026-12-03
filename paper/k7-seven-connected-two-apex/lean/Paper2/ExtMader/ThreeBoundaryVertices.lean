module

public import Paper2.ExtMader.ComponentColouring
public import Paper2.ExtMader.Kempe
public import Paper2.ExtMader.TwoBoundaryVertices

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private theorem recolour_remainder {X T : Set V} {j : Fin 6} (c : (G.induce X).Coloring (Fin 6))
    (f : V → Fin 6) (R : Set (Fin 6))
    (hcomp : ∀ ⦃x y⦄, x ∈ X \ T → y ∈ X \ T → G.Adj x y → f x = f y)
    (hcross : ∀ (x y : X), x.1 ∈ T → y.1 ∉ T → G.Adj x.1 y.1 → f y.1 ∉ R →
      c x ≠ j ∧ c x ≠ f y.1) :
    ∃ d : (G.induce X).Coloring (Fin 6),
      (∀ x : X, x.1 ∈ T → d x = c x) ∧
      (∀ x : X, x.1 ∉ T → f x.1 ∉ R → c x = j → d x = f x.1) := by
  classical
  let g (x : X) := if x.1 ∈ T ∨ f x.1 ∈ R then c x else Equiv.swap j (f x.1) (c x)
  have hcross' (x y : X) (hx : x.1 ∈ T) (hy : y.1 ∉ T) (h : G.Adj x.1 y.1) : g x ≠ g y := by
    by_cases hR : f y.1 ∈ R
    · simpa [g,hx,hR] using c.valid h
    · obtain ⟨h₁,h₂⟩ := hcross x y hx hy h hR
      have hfix := Equiv.swap_apply_of_ne_of_ne h₁ h₂
      simp only [g, hx, hy, hR, true_or, or_self, ite_true, ite_false]
      exact fun he => c.valid h ((Equiv.swap j (f y.1)).injective (hfix.trans he))
  have hg (x y : X) (h : (G.induce X).Adj x y) : g x ≠ g y := by
    by_cases hx : x.1 ∈ T <;> by_cases hy : y.1 ∈ T
    · simpa [g,hx,hy] using c.valid h
    · exact hcross' x y hx hy h
    · exact (hcross' y x hy hx h.symm).symm
    · have he := hcomp ⟨x.2,hx⟩ ⟨y.2,hy⟩ h
      by_cases hR : f y.1 ∈ R <;> simpa [g,hx,hy,he,hR] using c.valid h
  refine ⟨⟨g,hg _ _⟩, ?_, ?_⟩
  · intro x hx
    change g x = c x
    simp [g,hx]
  · intro x hx hR hj
    change g x = f x.1
    simp [g,hx,hR,hj]

private theorem spare_colours {A : Set (Fin 6)} (h : A.ncard ≤ 4) :
    ∃ p q : Fin 6, p ∉ A ∧ q ∉ A ∧ p ≠ q := by
  have hn : A ≠ univ := fun he => by simp [he] at h
  obtain ⟨p,-,hp⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr hn)
  have hi : (insert p A).ncard ≤ 5 := by rw [Set.ncard_insert_of_notMem hp]; omega
  have hni : insert p A ≠ univ := fun he => by simp [he] at hi
  obtain ⟨q,-,hq⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr hni)
  exact ⟨p,q,hp,fun ht => hq (Or.inr ht),fun he => hq (Or.inl he.symm)⟩

private theorem triple_injective {a b c : Fin 6} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    Function.Injective (![a,b,c] : Fin 3 → Fin 6) := by
  intro x y h
  fin_cases x <;> fin_cases y <;> simp_all

set_option maxHeartbeats 650000 in
/-- Recolour a shore with two disjoint Kempe components. The second component
is taken in the complement of the first. The quotient may give the two
components the same colour when they are anticomplete. -/
theorem recolour_two_boundary_components [Finite V] {X Y C D U : Set V}
    {i j k m : Fin 6} (c : (G.induce X).Coloring (Fin 6))
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (him : i ≠ m) (hjm : j ≠ m) (hkm : k ≠ m)
    (hCD : Disjoint C D) (a b : V)
    (hC : ∀ x : X, x.1 ∈ C → c x = i ∨ c x = k)
    (hD : ∀ x : X, x.1 ∈ D → c x = j ∨ c x = k)
    (hcloseC : ∀ (x y : X), x.1 ∈ C → y.1 ∉ C → G.Adj x.1 y.1 →
      c y ∉ ({i,k} : Set (Fin 6)))
    (hcloseD : ∀ (x y : X), x.1 ∈ D → y.1 ∉ C → y.1 ∉ D → G.Adj x.1 y.1 →
      c y ∉ ({j,k} : Set (Fin 6)))
    (hpart : ∀ x ∈ X ∩ Y, x ∈ C ∨ x ∈ D ∨ x ∈ U)
    (hU : ∀ x : X, x.1 ∈ U → x.1 ∉ C ∧ x.1 ∉ D ∧ c x = m)
    (hrootC : ∀ x : X, x.1 ∈ Y → x.1 ∈ C → c x = i)
    (hrootD : ∀ x : X, x.1 ∈ Y → x.1 ∈ D → c x = j)
    (hsize : U.ncard ≤ 3) (f : V → Fin 6)
    (hfC : ∀ x ∈ C, f x = f a) (hfD : ∀ x ∈ D, f x = f b)
    (hcomp : ∀ ⦃x y⦄, x ∈ X \ (C ∪ D) → y ∈ X \ (C ∪ D) → G.Adj x y → f x = f y)
    (hcross : ∀ ⦃x y⦄, x ∈ C ∪ D → y ∈ X \ (C ∪ D) → G.Adj x y → f x ≠ f y)
    (hcrossCD : ∀ ⦃x y⦄, x ∈ C → y ∈ D → G.Adj x y → f x ≠ f y) :
    ∃ σ : Equiv.Perm (Fin 6), ∃ d : (G.induce X).Coloring (Fin 6),
      ∀ x : X, x.1 ∈ Y → d x = σ (f x.1) := by
  classical
  let T := C ∪ D
  have hC' : ∀ x ∈ C, x ∉ D := fun _ hx hy => Set.disjoint_left.mp hCD hx hy
  have hD' : ∀ x ∈ D, x ∉ C := fun _ hx hy => Set.disjoint_left.mp hCD hy hx
  have hcount : (f '' U).ncard ≤ 3 := (Set.ncard_image_le : (f '' U).ncard ≤ U.ncard).trans hsize
  by_cases hc : f a = f b
  · let A := insert (f a) (f '' U)
    have hA : A.ncard ≤ 4 := (Set.ncard_insert_le (f a) (f '' U)).trans (by omega)
    obtain ⟨p,q,hp,hq,hpq⟩ := spare_colours hA
    have hsrc := triple_injective (fun he => hp (Or.inl he.symm))
      (fun he => hq (Or.inl he.symm)) hpq
    have hdst := triple_injective hik.symm hjk.symm hij
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hsrc hdst
    have hs₁ : σ (f a) = k := hσ 0
    have hs₂ : σ p = i := hσ 1
    have hs₃ : σ q = j := hσ 2
    have hanticomp {x y : X} (hx : x.1 ∈ C) (hy : y.1 ∈ D) : ¬ G.Adj x.1 y.1 := by
      intro he
      exact hcrossCD hx hy he ((hfC _ hx).trans (hc.trans (hfD _ hy).symm))
    let SC : Set X := {x | x.1 ∈ C}
    let SD : Set X := {x | x.1 ∈ D}
    let c₁ := swapOn c i k SC (fun {x y} hx hy h _ => hcloseC x y hx hy h)
    have hc₁D (x : X) (hx : x.1 ∈ D) : c₁ x = c x :=
      swapOn_of_notMem c i k _ (hD' x.1 hx)
    have hswapD : ∀ ⦃x y⦄, x ∈ SD → y ∉ SD → (G.induce X).Adj x y →
        c₁ x ∈ ({j,k} : Set (Fin 6)) → c₁ y ∉ ({j,k} : Set (Fin 6)) := by
      intro x y hx hy h _
      have hyn : y.1 ∉ C := fun hc => hanticomp hc hx h.symm
      rw [show c₁ y = c y from swapOn_of_notMem c i k _ hyn]
      exact hcloseD x y hx hyn hy h
    let c₂ := swapOn c₁ j k SD hswapD
    have hc₂C (x : X) (hx : x.1 ∈ C) : c₂ x = Equiv.swap i k (c x) := by
      rw [show c₂ x = c₁ x from swapOn_of_notMem c₁ j k hswapD (hC' _ hx)]
      exact swapOn_of_mem c i k _ hx
    have hc₂D (x : X) (hx : x.1 ∈ D) : c₂ x = Equiv.swap j k (c x) := by
      rw [show c₂ x = Equiv.swap j k (c₁ x) from swapOn_of_mem c₁ j k hswapD hx, hc₁D x hx]
    have hcol (x : X) (hx : x.1 ∈ T) : c₂ x ∈ ({i,j} : Set (Fin 6)) ∨ c₂ x = k := by
      rcases hx with hx | hx
      · rw [hc₂C x hx]
        rcases hC x hx with h | h <;> simp [h]
      · rw [hc₂D x hx]
        rcases hD x hx with h | h <;> simp [h]
    let g := σ ∘ f
    have hg (x : V) (hx : x ∈ T) : g x = k := by
      rcases hx with hx | hx
      · exact (congrArg σ (hfC x hx)).trans hs₁
      · exact (congrArg σ ((hfD x hx).trans hc.symm)).trans hs₁
    obtain ⟨d, hdT, hdrest⟩ := recolour_remainder (T := T) (j := m) c₂ g {i,j}
      (fun _ _ hx hy h => congrArg σ (hcomp hx hy h)) (by
        intro x y hx hy h hR
        have hne : k ≠ g y.1 := hg x.1 hx ▸ σ.injective.ne (hcross hx ⟨y.2,hy⟩ h)
        rcases hcol x hx with (he | he) | he
        · exact ⟨he.trans_ne him, fun h => hR (Or.inl (h.symm.trans he))⟩
        · exact ⟨he.trans_ne hjm, fun h => hR (Or.inr (h.symm.trans he))⟩
        · exact ⟨he.trans_ne hkm, he.trans_ne hne⟩)
    refine ⟨σ,d,?_⟩
    intro x hx
    rcases hpart x.1 ⟨x.2,hx⟩ with hC' | hD' | hU'
    · rw [hdT x (Or.inl hC'), hc₂C x hC', hrootC x hx hC', Equiv.swap_apply_left]
      exact (hg x.1 (Or.inl hC')).symm
    · rw [hdT x (Or.inr hD'), hc₂D x hD', hrootD x hx hD', Equiv.swap_apply_left]
      exact (hg x.1 (Or.inr hD')).symm
    · obtain ⟨hNC,hND,hm⟩ := hU x hU'
      apply hdrest x (fun h => h.elim hNC hND)
      · intro h
        rcases h with h | h
        · exact hp (Or.inr ⟨x.1,hU',σ.injective (h.trans hs₂.symm)⟩)
        · exact hq (Or.inr ⟨x.1,hU',σ.injective (h.trans hs₃.symm)⟩)
      · exact (swapOn_of_notMem c₁ j k hswapD hND).trans
          ((swapOn_of_notMem c i k _ hNC).trans hm)
  · let A := insert (f a) (insert (f b) (f '' U))
    have hA : A.ncard ≤ 5 := (Set.ncard_insert_le (f a) (insert (f b) (f '' U))).trans (by
      have h₂ := Set.ncard_insert_le (f b) (f '' U)
      omega)
    have hn : A ≠ univ := fun he => by simp [he] at hA
    obtain ⟨p,-,hp⟩ := Set.exists_of_ssubset (Set.ssubset_univ_iff.mpr hn)
    have hsrc := triple_injective hc (fun he => hp (Or.inl he.symm))
      (fun he => hp (Or.inr (Or.inl he.symm)))
    have hdst := triple_injective hij hik hjk
    obtain ⟨σ,hσ⟩ := Equiv.Perm.exists_extending_pair _ _ hsrc hdst
    have hs₁ : σ (f a) = i := hσ 0
    have hs₂ : σ (f b) = j := hσ 1
    have hs₃ : σ p = k := hσ 2
    let g := σ ∘ f
    have hgC (x : V) (hx : x ∈ C) : g x = i := (congrArg σ (hfC x hx)).trans hs₁
    have hgD (x : V) (hx : x ∈ D) : g x = j := (congrArg σ (hfD x hx)).trans hs₂
    obtain ⟨d, hdT, hdrest⟩ := recolour_remainder (T := T) (j := m) c g {k}
      (fun _ _ hx hy h => congrArg σ (hcomp hx hy h)) (by
        intro x y hx hy h hR
        have hne := σ.injective.ne (hcross hx ⟨y.2,hy⟩ h)
        rcases hx with hx | hx
        · rcases hC x hx with he | he
          · exact ⟨he.trans_ne him, he.trans_ne (hgC _ hx ▸ hne)⟩
          · exact ⟨he.trans_ne hkm, fun h => hR (h.symm.trans he)⟩
        · rcases hD x hx with he | he
          · exact ⟨he.trans_ne hjm, he.trans_ne (hgD _ hx ▸ hne)⟩
          · exact ⟨he.trans_ne hkm, fun h => hR (h.symm.trans he)⟩)
    refine ⟨σ,d,?_⟩
    intro x hx
    rcases hpart x.1 ⟨x.2,hx⟩ with hC' | hD' | hU'
    · exact (hdT x (Or.inl hC')).trans ((hrootC x hx hC').trans (hgC _ hC').symm)
    · exact (hdT x (Or.inr hD')).trans ((hrootD x hx hD').trans (hgD _ hD').symm)
    · obtain ⟨hNC,hND,hm⟩ := hU x hU'
      exact hdrest x (fun h => h.elim hNC hND)
        (fun h => hp (Or.inr (Or.inr ⟨x.1,hU',σ.injective (h.trans hs₃.symm)⟩))) hm

variable [Finite V]

private theorem two_boundary_components_glue (critical : MinorMinimalNonSixColourable G)
    {X Y C D U : Set V} {a b d : V} {i j k m : Fin 6} (c : (G.induce X).Coloring (Fin 6))
    (hXY : X ∪ Y = univ) (hsep : ∀ x ∉ Y, ∀ y ∉ X, ¬ G.Adj x y)
    (hCX : C ⊆ X) (hDX : D ⊆ X) (hCD : Disjoint C D)
    (hconnC : (G.induce C).Connected) (hconnD : (G.induce D).Connected)
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b) (hd : d ∈ D)
    (hij : i ≠ j) (hik : i ≠ k) (hjk : j ≠ k)
    (him : i ≠ m) (hjm : j ≠ m) (hkm : k ≠ m)
    (hC : ∀ x : X, x.1 ∈ C → c x = i ∨ c x = k)
    (hD : ∀ x : X, x.1 ∈ D → c x = j ∨ c x = k)
    (hcloseC : ∀ (x y : X), x.1 ∈ C → y.1 ∉ C → G.Adj x.1 y.1 →
      c y ∉ ({i,k} : Set (Fin 6)))
    (hcloseD : ∀ (x y : X), x.1 ∈ D → y.1 ∉ C → y.1 ∉ D → G.Adj x.1 y.1 →
      c y ∉ ({j,k} : Set (Fin 6)))
    (hpart : ∀ x ∈ X ∩ Y, x ∈ C ∨ x ∈ D ∨ x ∈ U)
    (hU : ∀ x : X, x.1 ∈ U → x.1 ∉ C ∧ x.1 ∉ D ∧ c x = m)
    (hrootC : ∀ x : X, x.1 ∈ Y → x.1 ∈ C → c x = i)
    (hrootD : ∀ x : X, x.1 ∈ Y → x.1 ∈ D → c x = j)
    (hsize : U.ncard ≤ 3) : False := by
  classical
  let label (x : V) : Fin 3 := if x ∈ C then 0 else if x ∈ D then 1 else 2
  have hC₀ (x : V) (hx : x ∈ C) : label x = 0 := by simp [label,hx]
  have hD₁ (x : V) (hx : x ∈ D) : label x = 1 := by
    have h : x ∉ C := fun hn => Set.disjoint_left.mp hCD hn hx
    simp [label,h,hx]
  have hrest (x : V) (hx : x ∉ C ∪ D) : label x = 2 := by
    have h₁ : x ∉ C := fun h => hx (Or.inl h)
    have h₂ : x ∉ D := fun h => hx (Or.inr h)
    simp [label,h₁,h₂]
  have hboundary (x : X) (hx : x.1 ∈ Y) : c x = (![i,j,m] : Fin 3 → Fin 6) (label x.1) := by
    rcases hpart x.1 ⟨x.2,hx⟩ with h | h | h
    · rw [hC₀ _ h]; exact hrootC x hx h
    · rw [hD₁ _ h]; exact hrootD x hx h
    · obtain ⟨hNC,hND,hm⟩ := hU x h
      rw [hrest _ (fun ht => ht.elim hNC hND)]
      exact hm
  obtain ⟨f, hconnect, heq, hcross, hfY⟩ := sixColourable_after_label_contractions critical
    label hCX hconnC ha hb hab (fun x hx => (hC₀ x hx).trans (hC₀ a ha).symm) (by
      intro x hx y hy h he
      apply c.valid (show (G.induce X).Adj ⟨x,hx.1⟩ ⟨y,hy.1⟩ from h)
      rw [hboundary ⟨x,hx.1⟩ hx.2, hboundary ⟨y,hy.1⟩ hy.2]
      exact congrArg _ he)
  obtain ⟨σ,col,hagree⟩ := recolour_two_boundary_components c hij hik hjk him hjm hkm
    hCD a d hC hD hcloseC hcloseD hpart hU hrootC hrootD hsize f
    (fun x hx => hconnect C hCX hconnC (fun x hx y hy => (hC₀ x hx).trans (hC₀ y hy).symm) x hx a ha)
    (fun x hx => hconnect D hDX hconnD (fun x hx y hy => (hD₁ x hx).trans (hD₁ y hy).symm) x hx d hd)
    (fun x y hx hy h => heq x hx.1 y hy.1 h ((hrest x hx.2).trans (hrest y hy.2).symm))
    (by
      intro x y hx hy h
      apply hcross x y h
      rw [hrest y hy.2]
      rcases hx with hx | hx
      · simp [hC₀ x hx]
      · simp [hD₁ x hx])
    (by
      intro x y hx hy h
      apply hcross x y h
      simp [hC₀ x hx, hD₁ y hy])
  let colY : (G.induce Y).Coloring (Fin 6) := ⟨fun v => σ (f v.1),
    fun {x y} h => σ.injective.ne (hfY x x.2 y y.2 h)⟩
  exact critical.1 (colour_of_matching_partitions hXY hsep col colY (fun x y => by
    change col ⟨x.1,x.2.1⟩ = col ⟨y.1,y.2.1⟩ ↔ σ (f x.1) = σ (f y.1)
    rw [hagree ⟨x.1,x.2.1⟩ x.2.2, hagree ⟨y.1,y.2.1⟩ y.2.2]))

private theorem one_boundary_component_glues (critical : MinorMinimalNonSixColourable G)
    {X Y C U : Set V} {a b : V} {i k m : Fin 6} (c : (G.induce X).Coloring (Fin 6))
    (hXY : X ∪ Y = univ) (hsep : ∀ x ∉ Y, ∀ y ∉ X, ¬ G.Adj x y)
    (hCX : C ⊆ X) (hconn : (G.induce C).Connected)
    (ha : a ∈ C) (hb : b ∈ C) (hab : a ≠ b)
    (hik : i ≠ k) (him : i ≠ m) (hkm : k ≠ m)
    (hC : ∀ x : X, x.1 ∈ C → c x = i ∨ c x = k)
    (hpart : ∀ x ∈ X ∩ Y, x ∈ C ∨ x ∈ U)
    (hU : ∀ x : X, x.1 ∈ U → x.1 ∉ C ∧ c x = m)
    (hroot : ∀ x : X, x.1 ∈ Y → x.1 ∈ C → c x = i)
    (hsize : U.ncard ≤ 3) : False := by
  have h₁ : G.IsIndepSet (Y ∩ C) := by
    intro x hx y hy _ hadj
    exact c.valid (show (G.induce X).Adj ⟨x,hCX hx.2⟩ ⟨y,hCX hy.2⟩ from hadj)
      ((hroot ⟨x,hCX hx.2⟩ hx.1 hx.2).trans (hroot ⟨y,hCX hy.2⟩ hy.1 hy.2).symm)
  have h₂ : G.IsIndepSet (Y ∩ (X \ C)) := by
    intro x hx y hy _ hadj
    have hxU := (hpart x ⟨hx.2.1,hx.1⟩).resolve_left hx.2.2
    have hyU := (hpart y ⟨hy.2.1,hy.1⟩).resolve_left hy.2.2
    exact c.valid (show (G.induce X).Adj ⟨x,hx.2.1⟩ ⟨y,hy.2.1⟩ from hadj)
      ((hU ⟨x,hx.2.1⟩ hxU).2.trans (hU ⟨y,hy.2.1⟩ hyU).2.symm)
  obtain ⟨f,hfC,heq,hne,hY⟩ := sixColourable_after_component_contractions critical
    hCX hconn ha hb hab h₁ h₂
  let A := insert (f a) (f '' U)
  have hA : A.ncard ≤ 4 := (Set.ncard_insert_le (f a) (f '' U)).trans (by
    have h := (Set.ncard_image_le : (f '' U).ncard ≤ U.ncard)
    omega)
  obtain ⟨p,_,hp,_,_⟩ := spare_colours hA
  obtain ⟨σ,hs₁,hs₂⟩ := permute_two (fun he => hp (Or.inl he.symm)) hik
  let g := σ ∘ f
  have hgC (x : V) (hx : x ∈ C) : g x = i := (congrArg σ (hfC x hx a ha)).trans hs₁
  obtain ⟨d,hdC,hdU⟩ := recolour_components c g him hkm hC hgC
    (fun x hx y hy h => congrArg σ (heq x hx y hy h))
    (fun x hx y hy h => σ.injective.ne (hne x hx y hy h))
  let colY : (G.induce Y).Coloring (Fin 6) := ⟨fun v => g v.1,
    fun {x y} h => σ.injective.ne (hY x x.2 y y.2 h)⟩
  have hagree (x : X) (hx : x.1 ∈ Y) : d x = g x.1 := by
    rcases hpart x.1 ⟨x.2,hx⟩ with h | h
    · exact (hdC x h).trans ((hroot x hx h).trans (hgC x.1 h).symm)
    · have hxU := hU x h
      exact hdU x hxU.1
        (fun he => hp (Or.inr ⟨x.1,h,σ.injective (he.trans hs₂.symm)⟩)) hxU.2
  exact critical.1 (colour_of_matching_partitions hXY hsep d colY (fun x y => by
    change d ⟨x.1,x.2.1⟩ = d ⟨y.1,y.2.1⟩ ↔ g x.1 = g y.1
    rw [hagree ⟨x.1,x.2.1⟩ x.2.2, hagree ⟨y.1,y.2.1⟩ y.2.2]))

private def Mono {X : Set V} (c : (G.induce X).Coloring (Fin 6)) (U : Set V) : Prop :=
  ∀ x y : X, x.1 ∈ U → y.1 ∈ U → c x = c y

omit [Finite V] in
private theorem connected_in_shore {X : Set V} (c : (G.induce X).Coloring (Fin 6))
    (R : Set (Fin 6)) (F : Set V) {a : X} (ha : c a ∈ R) (hF : a.1 ∉ F) :
    ∃ C : Set V, a.1 ∈ C ∧ C ⊆ X ∧ Disjoint C F ∧ (G.induce C).Connected ∧
      (∀ x : X, x.1 ∈ C → c x ∈ R) ∧
      ∀ x y : X, x.1 ∈ C → y.1 ∉ F → y.1 ∉ C → G.Adj x.1 y.1 → c y ∉ R := by
  let Q : Set V := {x | ∃ hx : x ∈ X, x ∉ F ∧ c ⟨x,hx⟩ ∈ R}
  obtain ⟨C,hC,hCQ,hconn,hclose⟩ := closed_component_on (G := G) Q
    (show a.1 ∈ Q from ⟨a.2,hF,ha⟩)
  refine ⟨C,hC,fun x hx => (hCQ hx).choose, Set.disjoint_left.mpr ?_,hconn,?_,?_⟩
  · exact fun x hx hF => (hCQ hx).choose_spec.1 hF
  · exact fun x hx => (hCQ hx).choose_spec.2
  · exact fun x y hx hy hn he hc => hn (hclose hx ⟨y.2,hy,hc⟩ he)

omit [Finite V] in
private theorem colour_outside_mono_ne {X U : Set V} (c : (G.induce X).Coloring (Fin 6))
    (hU : U ⊆ X) (hc : Mono c U) (u v : X) (hu : u.1 ∈ U) (hdom : ∃ x ∈ U, G.Adj v.1 x) :
    c v ≠ c u := by
  obtain ⟨x,hx,he⟩ := hdom
  exact fun h => c.valid (show (G.induce X).Adj v ⟨x,hU hx⟩ from he)
    (h.trans (hc ⟨x,hU hx⟩ u hx hu).symm)

set_option maxHeartbeats 700000 in
private theorem critical_three_outside_one_shore (critical : MinorMinimalNonSixColourable G)
    {X Y U T : Set V} (hXY : X ∪ Y = univ) (hsep : ∀ x ∉ Y, ∀ y ∉ X, ¬ G.Adj x y)
    (hS : X ∩ Y = U ∪ T) (hu : U.Nonempty) (hsize : U.ncard ≤ 3)
    (ht : T.ncard = 3) (hdom : ∀ v ∈ T, ∃ u ∈ U, G.Adj v u)
    (hcol : ∃ c : (G.induce X).Coloring (Fin 6), Mono c U)
    (hforce : ∀ c : (G.induce X).Coloring (Fin 6), Mono c U → ¬ Set.InjOn c (Subtype.val ⁻¹' T)) :
    False := by
  classical
  have hUX : U ⊆ X := fun x hx => (show x ∈ X ∩ Y from hS.symm ▸ Or.inl hx).1
  have hTX : T ⊆ X := fun x hx => (show x ∈ X ∩ Y from hS.symm ▸ Or.inr hx).1
  let R : Set X := Subtype.val ⁻¹' T
  let AllEqual (c : (G.induce X).Coloring (Fin 6)) := ∀ x ∈ R, ∀ y ∈ R, c x = c y
  have ⟨c,hc,hmx⟩ : ∃ c : (G.induce X).Coloring (Fin 6), Mono c U ∧
      (AllEqual c → ∀ d : (G.induce X).Coloring (Fin 6), Mono d U → AllEqual d) := by
    by_cases h : ∃ d : (G.induce X).Coloring (Fin 6), Mono d U ∧ ¬ AllEqual d
    · obtain ⟨d,hd,hn⟩ := h
      exact ⟨d,hd,fun hm => (hn hm).elim⟩
    · obtain ⟨d,hd⟩ := hcol
      exact ⟨d,hd,fun _ d' hd' => by_contra fun hn => h ⟨d',hd',hn⟩⟩
  have hn := hforce c hc
  unfold Set.InjOn at hn
  push Not at hn
  obtain ⟨a,ha,b,hb,he,hab⟩ := hn
  have habV : a.1 ≠ b.1 := fun he => hab (Subtype.ext he)
  have habs : ({a.1,b.1} : Set V) ⊆ T := by rintro x (rfl | rfl) <;> assumption
  have hncard : ({a.1,b.1} : Set V).ncard = 2 := Set.ncard_pair habV
  have hnot : ¬ T ⊆ ({a.1,b.1} : Set V) := fun h => by
    have hle := Set.ncard_le_ncard h
    omega
  obtain ⟨d,hd,hdab⟩ := Set.not_subset.mp hnot
  let d' : X := ⟨d,hTX hd⟩
  have hda : d' ≠ a := fun he => hdab (Or.inl (congrArg Subtype.val he))
  have hdb : d' ≠ b := fun he => hdab (Or.inr (congrArg Subtype.val he))
  have ht' : ({a.1,b.1,d} : Set V) = T := by
    have hs : ({a.1,b.1,d} : Set V) ⊆ T := by rintro x (rfl | rfl | rfl) <;> assumption
    apply Set.eq_of_subset_of_ncard_le hs
    have hcard : ({a.1,b.1,d} : Set V).ncard = 3 :=
      Set.ncard_eq_three.mpr ⟨a.1,b.1,d,habV,fun h => hda (Subtype.ext h.symm),
        fun h => hdb (Subtype.ext h.symm),rfl⟩
    omega
  have hR (x : X) (hx : x ∈ R) : x = a ∨ x = b ∨ x = d' := by
    have hx' : x.1 ∈ ({a.1,b.1,d} : Set V) := ht'.symm ▸ hx
    rcases hx' with hx' | hx' | hx'
    · exact Or.inl (Subtype.ext hx')
    · exact Or.inr (Or.inl (Subtype.ext hx'))
    · exact Or.inr (Or.inr (Subtype.ext hx'))
  obtain ⟨u,hu⟩ := hu
  let u' : X := ⟨u,hUX hu⟩
  let i := c a
  let j := c d'
  let m := c u'
  have him : i ≠ m := colour_outside_mono_ne c hUX hc u' a hu (hdom _ ha)
  have hjm : j ≠ m := colour_outside_mono_ne c hUX hc u' d' hu (hdom _ hd)
  have hA : ({i,j,m} : Set (Fin 6)).ncard ≤ 4 := by
    have h₁ := Set.ncard_insert_le i ({j,m} : Set (Fin 6))
    have h₂ := Set.ncard_pair hjm
    omega
  obtain ⟨k,_,hk,_,_⟩ := spare_colours hA
  have hik : i ≠ k := fun h => hk (Or.inl h.symm)
  have hjk : j ≠ k := fun h => hk (Or.inr (Or.inl h.symm))
  have hkm : k ≠ m := fun h => hk (Or.inr (Or.inr h))
  obtain ⟨C,haC,hCX,_,hconnC,hC,hcloseC⟩ := connected_in_shore c {i,k} ∅
    (a := a) (Or.inl rfl) (by simp)
  let SC : Set X := {x | x.1 ∈ C}
  have hnotU (x : X) (hx : x.1 ∈ U) : x.1 ∉ C := by
    intro he
    have hx' : c x = m := hc x u' hx hu
    rcases hC x he with h | h
    · exact him (h.symm.trans hx')
    · exact hkm (h.symm.trans hx')
  have hclose : ∀ ⦃x y⦄, x ∈ SC → y ∉ SC → (G.induce X).Adj x y →
      c x ∈ ({i,k} : Set (Fin 6)) → c y ∉ ({i,k} : Set (Fin 6)) :=
    fun x y hx hy hadj _ => hcloseC x y hx (Set.notMem_empty _) hy hadj
  let c' := swapOn c i k SC hclose
  have hc'U : Mono c' U := fun x y hx hy => by
    rw [show c' x = c x from swapOn_of_notMem c i k hclose (hnotU x hx),
      show c' y = c y from swapOn_of_notMem c i k hclose (hnotU y hy)]
    exact hc x y hx hy
  have hca : c' a = k := by
    rw [show c' a = Equiv.swap i k (c a) from swapOn_of_mem c i k hclose haC]
    exact Equiv.swap_apply_left _ _
  have hcb (hn : b.1 ∉ C) : c' b = i :=
    (swapOn_of_notMem c i k hclose hn).trans he.symm
  by_cases hij : i = j
  · have hmono : AllEqual c := by
      have hs (x : X) (hx : x ∈ R) : c x = i := by
        rcases hR x hx with rfl | rfl | rfl
        · rfl
        · exact he.symm
        · exact hij.symm
      exact fun x hx y hy => (hs x hx).trans (hs y hy).symm
    have hmem (x : X) (hx : x ∈ R) : x.1 ∈ C := by
      by_contra hn
      have hx' : c' x = i := (swapOn_of_notMem c i k hclose hn).trans (hmono x hx a ha)
      exact hik (hx'.symm.trans ((hmx hmono c' hc'U x hx a ha).trans hca))
    exact one_boundary_component_glues critical c hXY hsep hCX hconnC haC (hmem b hb) habV
      hik him hkm hC (fun x hx => by
        rw [hS] at hx
        exact hx.elim Or.inr fun ht => Or.inl (hmem ⟨x,hTX ht⟩ ht))
      (fun x hx => ⟨hnotU x hx,hc x u' hx hu⟩)
      (fun x hx hxc => by
        have ht : x.1 ∈ U ∪ T := hS ▸ (show x.1 ∈ X ∩ Y from ⟨x.2,hx⟩)
        exact hmono x (ht.resolve_left fun h => hnotU x h hxc) a ha) hsize
  · have hdNC : d ∉ C := fun h => (hC d' h).elim (fun he => hij he.symm) hjk
    have hcd : c' d' = j := swapOn_of_notMem c i k hclose hdNC
    have hbC : b.1 ∈ C := by
      by_contra hn
      apply hforce c' hc'U
      intro x hx y hy h
      have hB := hcb hn
      rcases hR x hx with rfl | rfl | rfl <;> rcases hR y hy with rfl | rfl | rfl
      all_goals simp_all
    obtain ⟨D,hdD,hDX,hDC,hconnD,hD,hcloseD⟩ := connected_in_shore c {j,k} C
      (a := d') (Or.inl rfl) hdNC
    have notD (x : X) (hx : x.1 ∈ U) : x.1 ∉ D := fun h =>
      (hD x h).elim (fun he => hjm (he.symm.trans (hc x u' hx hu)))
        (fun he => hkm (he.symm.trans (hc x u' hx hu)))
    have bpart (x : V) (hx : x ∈ X ∩ Y) : x ∈ C ∨ x ∈ D ∨ x ∈ U := by
      rw [hS] at hx
      rcases hx with h | h
      · exact Or.inr (Or.inr h)
      · have h' : x ∈ ({a.1,b.1,d} : Set V) := ht'.symm ▸ h
        rcases h' with rfl | rfl | rfl
        · exact Or.inl haC
        · exact Or.inl hbC
        · exact Or.inr (Or.inl hdD)
    have hrootC (x : X) (hx : x.1 ∈ Y) (hxc : x.1 ∈ C) : c x = i := by
      have h : x.1 ∈ U ∪ T := hS ▸ (show x.1 ∈ X ∩ Y from ⟨x.2,hx⟩)
      rcases hR x (h.resolve_left fun ht => hnotU x ht hxc) with rfl | rfl | rfl
      · rfl
      · exact he.symm
      · exact (hdNC hxc).elim
    have hrootD (x : X) (hx : x.1 ∈ Y) (hxd : x.1 ∈ D) : c x = j := by
      have h : x.1 ∈ U ∪ T := hS ▸ (show x.1 ∈ X ∩ Y from ⟨x.2,hx⟩)
      rcases hR x (h.resolve_left fun ht => notD x ht hxd) with rfl | rfl | rfl
      · exact (Set.disjoint_left.mp hDC hxd haC).elim
      · exact (Set.disjoint_left.mp hDC hxd hbC).elim
      · rfl
    exact two_boundary_components_glue critical c hXY hsep hCX hDX hDC.symm hconnC hconnD
      haC hbC habV hdD hij hik hjk him hjm hkm hC hD
      (fun x y hx hy h => hclose hx hy h (hC x hx)) hcloseD bpart
      (fun x h => ⟨hnotU x h,notD x h,hc x u' h hu⟩) hrootC hrootD hsize

omit [Finite V] in
private theorem boundary_partition_of_mono_and_inj {X U T : Set V}
    (c : (G.induce X).Coloring (Fin 6)) (huX : U ⊆ X)
    (hc : Mono c U) (hi : Set.InjOn c (Subtype.val ⁻¹' T))
    (hdom : ∀ v ∈ T, ∃ u ∈ U, G.Adj v u)
    (x y : X) (hx : x.1 ∈ U ∪ T) (hy : y.1 ∈ U ∪ T) :
    c x = c y ↔ x = y ∨ x.1 ∈ U ∧ y.1 ∈ U := by
  refine ⟨?_, fun h => h.elim (congrArg c) (fun ⟨hx,hy⟩ => hc x y hx hy)⟩
  intro he
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact Or.inr ⟨hx,hy⟩
  · exact (colour_outside_mono_ne c huX hc x y hx (hdom _ hy) he.symm).elim
  · exact (colour_outside_mono_ne c huX hc y x hy (hdom _ hx) he).elim
  · exact Or.inl (hi hx hy he)

private theorem critical_three_outside_two_shores (critical : MinorMinimalNonSixColourable G)
    {X Y U T : Set V} (hXY : X ∪ Y = univ) (hsep : ∀ x ∉ Y, ∀ y ∉ X, ¬ G.Adj x y)
    (hS : X ∩ Y = U ∪ T) (hu : U.Nonempty) (hsize : U.ncard ≤ 3)
    (ht : T.ncard = 3) (hdom : ∀ v ∈ T, ∃ u ∈ U, G.Adj v u)
    (hcolX : ∃ c : (G.induce X).Coloring (Fin 6), Mono c U)
    (hcolY : ∃ c : (G.induce Y).Coloring (Fin 6), Mono c U) : False := by
  classical
  by_cases hx : ∃ c : (G.induce X).Coloring (Fin 6), Mono c U ∧ Set.InjOn c (Subtype.val ⁻¹' T)
  · by_cases hy : ∃ c : (G.induce Y).Coloring (Fin 6), Mono c U ∧ Set.InjOn c (Subtype.val ⁻¹' T)
    · obtain ⟨c,hc,hi⟩ := hx
      obtain ⟨d,hd,hj⟩ := hy
      have hux : U ⊆ X := fun x hx => (show x ∈ X ∩ Y from hS.symm ▸ Or.inl hx).1
      have huy : U ⊆ Y := fun x hx => (show x ∈ X ∩ Y from hS.symm ▸ Or.inl hx).2
      apply critical.1 (colour_of_matching_partitions hXY hsep c d ?_)
      intro x y
      have hx : x.1 ∈ U ∪ T := hS ▸ x.2
      have hy : y.1 ∈ U ∪ T := hS ▸ y.2
      rw [boundary_partition_of_mono_and_inj c hux hc hi hdom _ _ hx hy,
        boundary_partition_of_mono_and_inj d huy hd hj hdom _ _ hx hy]
      simp only [Subtype.mk.injEq]
    · exact critical_three_outside_one_shore critical (by rwa [union_comm])
        (fun x hx y hy h => hsep y hy x hx h.symm) (by rwa [inter_comm]) hu hsize ht hdom hcolY
        (fun c hc hi => hy ⟨c,hc,hi⟩)
  · exact critical_three_outside_one_shore critical hXY hsep hS hu hsize ht hdom hcolX
      (fun c hc hi => hx ⟨c,hc,hi⟩)

/-- A minimum separator of size at most six has no nonempty independent set
whose complement in the separator has at most three vertices. -/
theorem critical_no_minimum_boundary_with_three_outside (critical : MinorMinimalNonSixColourable G)
    {A B U : Set V} (ha : A.Nonempty) (hb : B.Nonempty) (hd : Disjoint A B)
    (hsep : ∀ a ∈ A, ∀ b ∈ B, ¬ G.Adj a b) (hmin : IsKConnected ((A ∪ B)ᶜ.ncard) G)
    (hS : (A ∪ B)ᶜ.ncard ≤ 6) (hU : U ⊆ (A ∪ B)ᶜ) (hu : U.Nonempty) (hi : G.IsIndepSet U)
    (hn : ((A ∪ B)ᶜ \ U).ncard ≤ 3) : False := by
  classical
  let S := (A ∪ B)ᶜ
  let T := S \ U
  by_cases ht : T.ncard ≤ 2
  · exact critical_no_minimum_boundary_with_small_complement critical ha hb hd hsep hmin hS hU hu hi ht
  have hthree : T.ncard = 3 := by change T.ncard ≤ 3 at hn; omega
  have hcard := Set.ncard_sdiff_add_ncard_of_subset hU
  change T.ncard + U.ncard = S.ncard at hcard
  have hsize : U.ncard ≤ 3 := by change S.ncard ≤ 6 at hS; omega
  have hdom (x : V) (hx : x ∈ T) : ∃ u ∈ U, G.Adj x u := by
    by_contra! h
    have hsub : insert x U ⊆ S := Set.insert_subset hx.1 hU
    have ht := Set.ncard_sdiff_add_ncard_of_subset hsub
    rw [Set.ncard_insert_of_notMem hx.2] at ht
    apply critical_no_minimum_boundary_with_small_complement critical ha hb hd hsep hmin hS hsub
      ⟨x,Or.inl rfl⟩ ?_ (by change (S \ insert x U).ncard ≤ 2; omega)
    rintro u (rfl | hu') v (rfl | hv') huv hadj
    · exact huv rfl
    · exact h v hv' hadj
    · exact h u hu' hadj.symm
    · exact hi hu' hv' huv hadj
  let X := Aᶜ
  let Y := Bᶜ
  have hXY : X ∪ Y = univ := by
    dsimp [X,Y]
    rw [← compl_inter, disjoint_iff_inter_eq_empty.1 hd, compl_empty]
  have hsepXY : ∀ x ∉ Y, ∀ y ∉ X, ¬ G.Adj x y :=
    fun x hx y hy h => hsep y (not_not.mp hy) x (not_not.mp hx) h.symm
  have he : X ∩ Y = U ∪ T := by
    change Aᶜ ∩ Bᶜ = U ∪ (S \ U)
    rw [← compl_union, union_comm U, Set.sdiff_union_of_subset hU]
  obtain ⟨cx,hcx⟩ := sixColourable_monochromatic_on_boundary critical ha hb hd hsep hmin hU hu hi
  obtain ⟨cy,hcy⟩ := sixColourable_monochromatic_on_boundary critical hb ha hd.symm
    (fun b hb a ha h => hsep a ha b hb h.symm) (by rwa [union_comm]) (by rwa [union_comm]) hu hi
  exact critical_three_outside_two_shores critical hXY hsepXY he hu hsize hthree hdom
    ⟨cx,hcx⟩ ⟨cy,hcy⟩

end Paper2.ExtMader
