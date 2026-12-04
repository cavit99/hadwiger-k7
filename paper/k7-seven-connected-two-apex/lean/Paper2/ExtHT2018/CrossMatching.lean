module

public import Paper2.ExtHT2018.TwinEscape
public import Paper2.ExtHT2018.SaturatedTriangles
public import Mathlib.Combinatorics.Hall.Basic

/-! Match a free cross on a rim of at least four segments to distinct
branch vertices. -/

@[expose] public section

namespace Paper2.Surfaces.HegdeThomas.Subdivision

open SimpleGraph Set

variable {U V : Type} {F : SimpleGraph U} {G : SimpleGraph V}

private theorem opposite_of_three_indices :
    ∀ s : Finset (Fin 4), 3 ≤ s.card →
      (0 ∈ s ∧ 2 ∈ s) ∨ (1 ∈ s ∧ 3 ∈ s) := by decide

/-- The four feet of a free cross on a disk with at least four branch
vertices can be assigned to distinct vertices of their carriers.
The first and third feet belong to one leg. -/
theorem exists_free_cross_matching [Finite U] (M : Subdivision F G)
    {C : F.Subgraph} (hc : IsCircuit C) (hcard : 4 ≤ C.verts.ncard)
    (f : Fin 4 ↪ V) (hface : ∀ i, f i ∈ (M.image C).verts)
    (hsingle : ∀ ⦃a b⦄ (h : C.Adj a b),
      ¬ (f 0 ∈ (M.path (C.adj_sub h)).support ∧ f 2 ∈ (M.path (C.adj_sub h)).support) ∧
      ¬ (f 1 ∈ (M.path (C.adj_sub h)).support ∧ f 3 ∈ (M.path (C.adj_sub h)).support))
    (hpair : ∀ ⦃a b c⦄ (h₁ : C.Adj a b) (h₂ : C.Adj a c), b ≠ c →
      ∃ i, f i ∉ (M.path (C.adj_sub h₁)).support ∧ f i ∉ (M.path (C.adj_sub h₂)).support) :
    ∃ (A : Fin 4 → Set U) (g : Fin 4 ↪ U), (∀ i, M.Carrier (f i) (A i)) ∧ ∀ i, g i ∈ A i := by
  classical
  have htop (i : Fin 4) : f i ∈ (M.image ⊤).verts := by
    rcases hface i with ⟨v,_,he⟩ | ⟨a,b,h,hmem⟩
    · exact Or.inl ⟨v,trivial,he⟩
    · exact Or.inr ⟨a,b,C.adj_sub h,hmem⟩
  choose A hA using fun i => M.exists_carrier (htop i)
  let B (i : Fin 4) := (Set.toFinite (A i)).toFinset
  have memB (i : Fin 4) {x : U} : x ∈ B i ↔ x ∈ A i :=
    (Set.toFinite (A i)).mem_toFinset
  have sub (s : Finset (Fin 4)) {i : Fin 4} (hi : i ∈ s) :
      A i ⊆ ↑(s.biUnion B) := fun _ hx => Finset.mem_biUnion.mpr ⟨i,hi,(memB i).mpr hx⟩
  have support {i : Fin 4} {a b : U} (h : C.Adj a b) (hs : A i ⊆ {a,b}) :
      f i ∈ (M.path (C.adj_sub h)).support := by
    have hCarrier := hA i
    generalize A i = K at hCarrier hs
    cases hCarrier with
    | branch v he =>
      rcases hs (show v ∈ ({v} : Set U) from rfl) with rfl | rfl
      · exact he.symm ▸ (M.path (C.adj_sub h)).start_mem_support
      · exact he.symm ▸ (M.path (C.adj_sub h)).end_mem_support
    | @segment x y hxy hf _ _ =>
      rcases (hs (show x ∈ ({x,y} : Set U) from Or.inl rfl)) with rfl | rfl <;>
        rcases (hs (show y ∈ ({x,y} : Set U) from Or.inr rfl)) with rfl | rfl
      · exact (hxy.ne rfl).elim
      · exact hf
      · simpa only [M.reverse (C.adj_sub h),Walk.support_reverse,List.mem_reverse] using hf
      · exact (hxy.ne rfl).elim
  have forbid {s : Finset (Fin 4)} (hs : 3 ≤ s.card) {a b : U} (h : C.Adj a b)
      (hpin : ∀ i ∈ s, A i ⊆ {a,b}) : False := by
    rcases opposite_of_three_indices s hs with ⟨h0,h2⟩ | ⟨h1,h3⟩
    · exact (hsingle h).1 ⟨support h (hpin 0 h0),support h (hpin 2 h2)⟩
    · exact (hsingle h).2 ⟨support h (hpin 1 h1),support h (hpin 3 h3)⟩
  have hsseg {s : Finset (Fin 4)} (hs : (s.biUnion B).card < s.card) :
      ∃ i ∈ s, ∃ a b : U, C.Adj a b ∧ A i = {a,b} := by
    by_contra! hn
    have hbranch (i : s) : ∃ a ∈ s.biUnion B, f i.val = M.branch a := by
      have h := hA i.val
      generalize hK : A i.val = K at h
      cases h with
      | branch a ha =>
        exact ⟨a,sub s i.property (hK.symm ▸ (show a ∈ ({a} : Set U) from rfl)),ha⟩
      | @segment a b he hi ha hb =>
        exact (hn i.val i.property a b (M.disk_adj_of_mem_interior he hi ha hb (hface i.val)) hK).elim
    choose g hg hfg using hbranch
    let pin (i : s) : (s.biUnion B) := ⟨g i,hg i⟩
    have hi : Function.Injective pin := by
      intro i j h
      apply Subtype.ext
      apply f.injective
      exact (hfg i).trans ((congrArg (M.branch ∘ Subtype.val) h).trans (hfg j).symm)
    have hp := Nat.card_le_card_of_injective pin hi
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card,
      Fintype.card_coe, Fintype.card_coe] at hp
    exact (not_le_of_gt hs) hp
  have hHall (s : Finset (Fin 4)) : s.card ≤ (s.biUnion B).card := by
    by_contra! hsmall
    obtain ⟨i,hi,a,b,e,hAB⟩ := hsseg hsmall
    have habN : ({a,b} : Finset U) ⊆ s.biUnion B := by
      intro w hw
      exact (sub s hi) (hAB.symm ▸ (show w ∈ ({a,b} : Set U) from by simpa using hw))
    have hab := Finset.card_le_card habN
    rw [Finset.card_pair e.ne] at hab
    have hbound : s.card ≤ 4 := by simpa using s.card_le_univ
    by_cases hN : (s.biUnion B).card ≤ 2
    · have heq := Finset.eq_of_subset_of_card_le habN (by rw [Finset.card_pair e.ne]; exact hN)
      have hs : 3 ≤ s.card := by omega
      exact forbid hs e (fun i hi _ hu => by
        have h := sub s hi hu
        rw [← heq] at h
        simpa using h)
    have hN₃ : (s.biUnion B).card = 3 := by omega
    have sFull : ∀ i : Fin 4, i ∈ s := by
      have heq : s = Finset.univ := Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by
        simp only [Finset.card_univ,Fintype.card_fin]
        omega)
      intro i
      simp [heq]
    have hn : ¬ (s.biUnion B) ⊆ ({a,b} : Finset U) := by
      intro h
      have hh := Finset.card_le_card h
      rw [Finset.card_pair e.ne,hN₃] at hh
      omega
    obtain ⟨c,hcN,hcab⟩ := Finset.not_subset.mp hn
    have hca : c ≠ a := fun h => hcab (by simp [h])
    have hcb : c ≠ b := fun h => hcab (by simp [h])
    have hNset : ({a,b,c} : Finset U) = s.biUnion B := by
      apply Finset.eq_of_subset_of_card_le
      · intro w hw
        simp only [Finset.mem_insert,Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl
        · exact habN (by simp)
        · exact habN (by simp)
        · exact hcN
      · rw [hN₃]
        exact (Finset.card_eq_three.mpr ⟨a,b,c,e.ne,hca.symm,hcb.symm,rfl⟩).ge
    have own (i : Fin 4) : A i ⊆ ({a,b,c} : Set U) := fun w hw => by
      have h := sub s (sFull i) hw
      rw [← hNset] at h
      simpa using h
    have noTri : ¬ (C.Adj a c ∧ C.Adj b c) := by
      intro h
      have hsubset : C.verts ⊆ ({a,b,c} : Set U) := fun _ hz =>
        mem_of_circuit_triangle hc e h.1 h.2 hz
      have hlen := Set.ncard_le_ncard hsubset
      rw [Set.ncard_eq_three.mpr ⟨a,b,c,e.ne,hca.symm,hcb.symm,rfl⟩] at hlen
      omega
    have foot {x y z : U} {i : Fin 4} (hx : A i ⊆ {x,y,z}) (hNo : ¬ C.Adj y z) :
        A i ⊆ {x,y} ∨ A i ⊆ {x,z} := by
      have hC := hA i
      generalize A i = K at hC hx
      cases hC with
      | branch u he =>
        rcases hx (show u ∈ ({u} : Set U) from rfl) with rfl | rfl | rfl
        · exact Or.inl (Set.singleton_subset_iff.mpr (Or.inl rfl))
        · exact Or.inl (Set.singleton_subset_iff.mpr (Or.inr rfl))
        · exact Or.inr (Set.singleton_subset_iff.mpr (Or.inr rfl))
      | @segment a b hab hmem ha hb =>
        have he := M.disk_adj_of_mem_interior hab hmem ha hb (hface i)
        rcases hx (show a ∈ ({a,b} : Set U) from Or.inl rfl) with rfl | rfl | rfl <;>
          rcases hx (show b ∈ ({a,b} : Set U) from Or.inr rfl) with rfl | rfl | rfl
        all_goals first
          | exact (hab.ne rfl).elim
          | exact (hNo he).elim
          | exact (hNo he.symm).elim
          | exact Or.inl subset_rfl
          | exact Or.inr subset_rfl
          | exact Or.inl (by intro w hw; exact hw.elim Or.inr Or.inl)
          | exact Or.inr (by intro w hw; exact hw.elim Or.inr Or.inl)
    by_cases hac : C.Adj a c
    · obtain ⟨i,hi,hi'⟩ := hpair e hac hcb.symm
      exact (foot (own i) (fun h => noTri ⟨hac,h⟩)).elim
        (fun h => hi (support e h)) (fun h => hi' (support hac h))
    by_cases hbc : C.Adj b c
    · obtain ⟨i,hi,hi'⟩ := hpair e.symm hbc hca.symm
      have own' : A i ⊆ ({b,a,c} : Set U) := fun w hw => by
        rcases own i hw with ha | hb | hc
        · exact Or.inr (Or.inl ha)
        · exact Or.inl hb
        · exact Or.inr (Or.inr hc)
      exact (foot own' hac).elim (fun h => hi (support e.symm h)) (fun h => hi' (support hbc h))
    let good : Finset (Fin 4) := Finset.univ.filter (fun i => A i ⊆ {a,b})
    have off {i : Fin 4} (hi : i ∉ good) : f i = M.branch c := by
      have hbad : ¬ A i ⊆ ({a,b} : Set U) := fun h => hi (Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩)
      have hci := (foot (own i) hbc).resolve_left hbad
      have hA' := hA i
      generalize A i = K at hA' hbad hci
      cases hA' with
      | branch a' he =>
        rcases hci (show a' ∈ ({a'} : Set U) from rfl) with rfl | rfl
        · exact (hbad (Set.singleton_subset_iff.mpr (Or.inl rfl))).elim
        · exact he
      | @segment u w h hx hu hw =>
        have he := M.disk_adj_of_mem_interior h hx hu hw (hface i)
        rcases hci (show u ∈ ({u,w} : Set U) from Or.inl rfl) with rfl | rfl <;>
          rcases hci (show w ∈ ({u,w} : Set U) from Or.inr rfl) with rfl | rfl
        all_goals first | exact (h.ne rfl).elim | exact (hac he).elim | exact (hac he.symm).elim
    have hs' : (Finset.univ \ good : Finset (Fin 4)).card ≤ 1 := by
      by_contra! h
      obtain ⟨i,hi,j,hj,hne⟩ := Finset.one_lt_card.mp h
      exact hne (f.injective ((off (Finset.mem_sdiff.mp hi).2).trans (off (Finset.mem_sdiff.mp hj).2).symm))
    have hg : 3 ≤ good.card := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ good),Finset.card_univ,Fintype.card_fin] at hs'
      omega
    exact forbid hg e (fun i hi => (Finset.mem_filter.mp hi).2)
  obtain ⟨g,hg,hmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective B).mp hHall
  exact ⟨A,⟨g,hg⟩,hA,fun i => (memB i).mp (hmem i)⟩

end Paper2.Surfaces.HegdeThomas.Subdivision
