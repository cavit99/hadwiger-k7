module

public import Paper2.ExtMader.FourSingletonBags
public import Paper2.ExtMader.ComponentColouring

@[expose] public section

namespace Paper2.ExtMader

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

def colourFibre (c : V → Fin 6) (S : Set V) (i : Fin 6) : Set V := {x ∈ S | c x = i}
def pairedColours (c : V → Fin 6) (S : Set V) : Set (Fin 6) :=
  {i | (colourFibre c S i).ncard = 2}
def singleColours (c : V → Fin 6) (S : Set V) : Set (Fin 6) :=
  {i | (colourFibre c S i).ncard = 1}

variable [Finite V]

/-- When a boundary has no independent triple, every used colour occurs
once or twice. Count the vertices and the used colours by these two classes. -/
theorem palette_cardinalities (c : G.Coloring (Fin 6)) (S : Set V)
    (hpair : ∀ T ⊆ S, G.IsIndepSet T → T.ncard ≤ 2) :
    c '' S = pairedColours c S ∪ singleColours c S ∧
      (c '' S).ncard = (pairedColours c S).ncard + (singleColours c S).ncard ∧
      S.ncard = 2 * (pairedColours c S).ncard + (singleColours c S).ncard := by
  classical
  let := Fintype.ofFinite V
  let f := colourFibre c S
  let P := pairedColours c S
  let T := singleColours c S
  have hP (i : Fin 6) : i ∈ P ↔ (f i).ncard = 2 := Iff.rfl
  have hT (i : Fin 6) : i ∈ T ↔ (f i).ncard = 1 := Iff.rfl
  have hbound (i : Fin 6) : (f i).ncard ≤ 2 := by
    apply hpair (f i) (fun _ h => h.1)
    exact fun x hx y hy _ h => c.valid h (hx.2.trans hy.2.symm)
  have heq : c '' S = P ∪ T := by
    ext i
    constructor
    · rintro ⟨x,hx,rfl⟩
      have hpos : 0 < (f (c x)).ncard := (Set.ncard_pos (Set.toFinite _)).mpr ⟨x,hx,rfl⟩
      have hb := hbound (c x)
      change (f (c x)).ncard = 2 ∨ (f (c x)).ncard = 1
      omega
    · intro h
      have hp : 0 < (f i).ncard := by
        change (f i).ncard = 2 ∨ (f i).ncard = 1 at h
        omega
      exact (Set.ncard_pos (Set.toFinite _)).mp hp |>.imp fun x hx => ⟨hx.1,hx.2⟩
  have hd : Disjoint P T := Set.disjoint_left.mpr fun i hp ht => by
    have h := (hP i).mp hp
    have h' := (hT i).mp ht
    omega
  refine ⟨heq, heq ▸ Set.ncard_union_eq hd, ?_⟩
  have hs := Finset.card_eq_sum_card_image c S.toFinset
  have hpal : S.toFinset.image c = P.toFinset ∪ T.toFinset := by
    ext i
    simp only [Finset.mem_image, Set.mem_toFinset, Finset.mem_union]
    change i ∈ c '' S ↔ i ∈ P ∨ i ∈ T
    rw [heq]
    rfl
  have hfilt (i : Fin 6) : S.toFinset.filter (fun a => c a = i) = (f i).toFinset := by
    ext x
    simp [f,colourFibre]
  have hdf : Disjoint P.toFinset T.toFinset := Finset.disjoint_left.mpr fun i hp ht =>
    Set.disjoint_left.mp hd (Set.mem_toFinset.mp hp) (Set.mem_toFinset.mp ht)
  rw [hpal, Finset.sum_union hdf] at hs
  have hp₂ : ∑ i ∈ P.toFinset, (S.toFinset.filter fun a => c a = i).card =
      ∑ _i ∈ P.toFinset, 2 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hfilt, ← Set.ncard_eq_toFinset_card']
    exact (hP i).mp (Set.mem_toFinset.mp hi)
  have ht₁ : ∑ i ∈ T.toFinset, (S.toFinset.filter fun a => c a = i).card =
      ∑ _i ∈ T.toFinset, 1 := by
    apply Finset.sum_congr rfl
    intro i hi
    rw [hfilt, ← Set.ncard_eq_toFinset_card']
    exact (hT i).mp (Set.mem_toFinset.mp hi)
  rw [hp₂,ht₁] at hs
  simpa only [Finset.sum_const, nsmul_eq_mul, ← Set.ncard_eq_toFinset_card', Nat.mul_one, Nat.one_mul, Nat.cast_id,
    Nat.mul_comm, P, T] using hs

/-- A maximally varied colouring of a shore puts each repeated boundary
colour in a connected set using its colour and its assigned unused colour. -/
theorem paired_colour_bags (c : G.Coloring (Fin 6)) (S : Set V)
    (hmax : ∀ c' : G.Coloring (Fin 6), (c' '' S).ncard ≤ (c '' S).ncard)
    (hS : S.ncard ≤ 6) (hpair : ∀ T ⊆ S, G.IsIndepSet T → T.ncard ≤ 2) :
    ∃ spare : pairedColours c S ↪ ↥(c '' S)ᶜ, ∃ B : pairedColours c S → Set V,
      (∀ i, (G.induce (B i)).Connected) ∧
      (∀ (i : pairedColours c S), colourFibre c S i.1 ⊆ B i) ∧
      (∀ i, ∀ x ∈ B i, c x ∈ ({i.1,(spare i).1} : Set (Fin 6))) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) := by
  classical
  let D := pairedColours c S
  let U := (c '' S)ᶜ
  obtain ⟨heq,hused,hcount⟩ := palette_cardinalities c S hpair
  have htotal := Set.ncard_add_ncard_compl (c '' S)
  rw [Nat.card_fin] at htotal
  have hle : D.ncard ≤ U.ncard := by dsimp [D,U]; omega
  let := Fintype.ofFinite D
  let := Fintype.ofFinite U
  obtain ⟨spare⟩ := Function.Embedding.nonempty_of_card_le (show Fintype.card D ≤ Fintype.card U by
    simpa only [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq] using hle)
  have used (i : D) : i.1 ∈ c '' S := heq.symm ▸ Or.inl i.2
  have hb (i : D) : ∃ B : Set V, (G.induce B).Connected ∧ colourFibre c S i ⊆ B ∧
      ∀ x ∈ B, c x ∈ ({i.1,(spare i).1} : Set (Fin 6)) := by
    obtain ⟨x,y,hxy,hf⟩ := Set.ncard_eq_two.mp i.2
    have hx : x ∈ colourFibre c S i := hf.symm ▸ Or.inl rfl
    have hy : y ∈ colourFibre c S i := hf.symm ▸ Or.inr rfl
    let P := c ⁻¹' ({i.1,(spare i).1} : Set (Fin 6))
    have hxP : x ∈ P := Or.inl hx.2
    have hyP : y ∈ P := Or.inl hy.2
    have hreach : (G.induce P).Reachable ⟨x,hxP⟩ ⟨y,hyP⟩ :=
      reachable_of_max_colors c S hmax (spare i).2 hx.1 hy.1 hx.2 hy.2
    obtain ⟨B,hBX,hBP,hconn,hclose⟩ := closed_component_on (G := G) P hxP
    have hBY : y ∈ B := by
      obtain ⟨p⟩ := hreach
      have along {u v : P} (p : (G.induce P).Walk u v) (hu : u.1 ∈ B) : v.1 ∈ B := by
        induction p with
        | nil => exact hu
        | @cons u v w e _ ih => exact ih (hclose hu v.2 e)
      exact along p hBX
    refine ⟨B,hconn,?_,fun _ h => hBP h⟩
    rw [hf]
    rintro _ (rfl | rfl)
    · exact hBX
    · exact hBY
  choose B hc hsub hpal using hb
  refine ⟨spare,B,hc,hsub,hpal,?_⟩
  intro i j hne
  apply Set.disjoint_left.mpr
  intro x hxi hxj
  rcases hpal i x hxi with hi | hi <;> rcases hpal j x hxj with hj | hj
  · exact hne (Subtype.ext (hi.symm.trans hj))
  · exact (spare j).2 (hi.symm.trans hj ▸ used i)
  · exact (spare i).2 (hj.symm.trans hi ▸ used j)
  · exact hne (spare.injective (Subtype.ext (hi.symm.trans hj)))

omit [Finite V] in
private theorem singleton_roots (c : G.Coloring (Fin 6)) (S : Set V) :
    ∃ r : singleColours c S → V,
      ∀ i, colourFibre c S i.1 = {r i} := by
  have h : ∀ i : singleColours c S, ∃ v, colourFibre c S i.1 = {v} :=
    fun i => Set.ncard_eq_one.mp i.2
  choose r hr using h
  exact ⟨r,hr⟩

/-- Choose connected bags for at most four singleton colour classes
and retain all two-colour contacts between their boundary vertices. -/
theorem single_colour_bags (c : G.Coloring (Fin 6)) (S : Set V)
    (hs : (singleColours c S).ncard ≤ 4)
    (hpair : ∀ T ⊆ S, G.IsIndepSet T → T.ncard ≤ 2) :
    ∃ B : singleColours c S → Set V, (∀ i, (G.induce (B i)).Connected) ∧
      (∀ (i : singleColours c S), colourFibre c S i.1 ⊆ B i) ∧
      (∀ i, ∀ v ∈ B i, c v ∈ singleColours c S) ∧
      Pairwise (fun i j => Disjoint (B i) (B j)) ∧
      ∀ (i j : singleColours c S), i ≠ j → ∀ x ∈ colourFibre c S i.1, ∀ y ∈ colourFibre c S j.1,
        (twoColourGraph c i.1 j.1).Reachable x y → HasContact G (B i) (B j) := by
  classical
  let T := singleColours c S
  obtain ⟨r,hr⟩ := singleton_roots c S
  have hrmem (i : T) : r i ∈ colourFibre c S i.1 := by rw [hr]; rfl
  have hfibre (i : T) (x : V) (hx : x ∈ colourFibre c S i.1) : x = r i := by
    rwa [hr] at hx
  by_cases hsmall : T.ncard ≤ 1
  · have hsub := (Set.ncard_le_one_iff_subsingleton (s := T)).mp hsmall
    refine ⟨fun i => {r i},by simp,fun i => (hr i).subset,?_,?_,?_⟩
    · intro i _ hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact (hrmem i).2.symm ▸ i.2
    · exact fun i j he => (he (Subtype.ext (hsub i.2 j.2))).elim
    · exact fun i j he => (he (Subtype.ext (hsub i.2 j.2))).elim
  let Pack {I : Type} (r' : I → V) := ∃ B : I → Set V,
    (∀ i, r' i ∈ B i) ∧ (∀ i, (G.induce (B i)).Connected) ∧
    Pairwise (fun i j => Disjoint (B i) (B j)) ∧
    (∀ i, ∀ x ∈ B i, c x ∈ range (c ∘ r')) ∧
    ∀ i j, i ≠ j → (twoColourGraph c (c (r' i)) (c (r' j))).Reachable (r' i) (r' j) →
      HasContact G (B i) (B j)
  have transport {I : Type} (e : T ≃ I) (h : Pack (r ∘ e.symm)) :
      ∃ B : T → Set V, (∀ i, (G.induce (B i)).Connected) ∧
        (∀ (i : T), colourFibre c S i.1 ⊆ B i) ∧ (∀ i, ∀ v ∈ B i, c v ∈ T) ∧
        Pairwise (fun i j => Disjoint (B i) (B j)) ∧
        ∀ (i j : T), i ≠ j → ∀ x ∈ colourFibre c S i.1, ∀ y ∈ colourFibre c S j.1,
          (twoColourGraph c i.1 j.1).Reachable x y → HasContact G (B i) (B j) := by
    obtain ⟨B,hroot,hconn,hdis,hpal,hreach⟩ := h
    let r' := r ∘ e.symm
    have hcolour (i : I) : c (r' i) = (e.symm i).1 := (hrmem (e.symm i)).2
    have he (i : T) : r' (e i) = r i := by simp [r']
    refine ⟨B ∘ e,fun i => hconn (e i),?_,?_,fun i j hn => hdis (e.injective.ne hn),?_⟩
    · intro i x hx
      rw [hfibre i x hx, ← he i]
      exact hroot (e i)
    · intro i x hx
      obtain ⟨j,hj⟩ := hpal (e i) x hx
      exact ((hcolour j).symm.trans hj) ▸ (e.symm j).2
    · intro i j hn x hx y hy h
      have hrooti : r' (e i) = x := (he i).trans (hfibre i x hx).symm
      have hrootj : r' (e j) = y := (he j).trans (hfibre j y hy).symm
      apply hreach (e i) (e j) (e.injective.ne hn)
      change (twoColourGraph c (c (r' (e i))) (c (r' (e j)))).Reachable (r' (e i)) (r' (e j))
      rw [hrooti,hrootj,hx.2,hy.2]
      exact h
  have hcolour {I : Type} (e : T ≃ I) (i : I) : c ((r ∘ e.symm) i) = (e.symm i).1 :=
    (hrmem (e.symm i)).2
  have hinj {I : Type} (e : T ≃ I) : Function.Injective (c ∘ r ∘ e.symm) := by
    intro i j he
    apply e.symm.injective
    exact Subtype.ext ((hcolour e i).symm.trans (he.trans (hcolour e j)))
  let := Fintype.ofFinite T
  have hcard : Fintype.card T = T.ncard := by rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]
  change T.ncard ≤ 4 at hs
  by_cases htwo : T.ncard = 2
  · let e : T ≃ Fin 2 := Fintype.equivFinOfCardEq (hcard.trans htwo)
    exact transport e (two_singleton_bags c (r ∘ e.symm) (hinj e))
  by_cases hthree : T.ncard = 3
  · let e : T ≃ Fin 3 := Fintype.equivFinOfCardEq (hcard.trans hthree)
    have hsingle (i : Fin 3) (x : V) (hx : x ∈ S) (he : c x = c ((r ∘ e.symm) i)) :
        x = (r ∘ e.symm) i := hfibre (e.symm i) x ⟨hx,he.trans (hcolour e i)⟩
    obtain ⟨B,hroot,hconn,hdis,hpal,_,hreach⟩ := three_singleton_bags c (r ∘ e.symm)
      (fun i => (hrmem (e.symm i)).1) (hinj e) hsingle
    exact transport e ⟨B,hroot,hconn,hdis,hpal,hreach⟩
  have hfour : T.ncard = 4 := by omega
  have hr4 : Fintype.card FourRoots = 4 := by simp [FourRoots,Fintype.card_prod]
  let e : T ≃ FourRoots := Fintype.equivOfCardEq (hcard.trans (hfour.trans hr4.symm))
  let r' := r ∘ e.symm
  have hmem (i : FourRoots) : r' i ∈ S := (hrmem (e.symm i)).1
  have hinjr : Function.Injective r' := fun _ _ h => hinj e (congrArg c h)
  have hsingle (i : FourRoots) (x : V) (hx : x ∈ S) (he : c x = c (r' i)) : x = r' i :=
    hfibre (e.symm i) x ⟨hx,he.trans (hcolour e i)⟩
  apply transport e
  apply four_singleton_bags c r' hmem (hinj e) hsingle
  intro i j l hij hil hjl
  by_contra! h
  let U : Set V := {r' i,r' j,r' l}
  have hUS : U ⊆ S := by rintro _ (rfl | rfl | rfl) <;> exact hmem _
  have hcard : U.ncard = 3 := Set.ncard_eq_three.mpr
    ⟨r' i,r' j,r' l,hinjr.ne hij,hinjr.ne hil,hinjr.ne hjl,rfl⟩
  have hi : G.IsIndepSet U := by
    rintro x (rfl | rfl | rfl) y (rfl | rfl | rfl) hn hadj
    all_goals
      first
      | exact hn rfl
      | exact h.1 hadj
      | exact h.1 hadj.symm
      | exact h.2.1 hadj
      | exact h.2.1 hadj.symm
      | exact h.2.2 hadj
      | exact h.2.2 hadj.symm
  have := hpair U hUS hi
  omega

end Paper2.ExtMader
