module

public import Paper2.ExtMader.SingletonBags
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

omit [Finite V] in
/-- Choose connected bags for the singleton colour classes of a boundary
that has either at most one singleton class or exactly three. -/
theorem single_colour_bags (c : G.Coloring (Fin 6)) (S : Set V)
    (hs : (singleColours c S).ncard ≤ 1 ∨ (singleColours c S).ncard = 3) :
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
  rcases hs with hsmall | hthree
  · have hsub := (Set.ncard_le_one_iff_subsingleton (s := T)).mp hsmall
    refine ⟨fun i => {r i},?_,fun i => (hr i).subset,?_,?_,?_⟩
    · intro i
      simp
    · intro i _ hx
      rcases Set.mem_singleton_iff.mp hx with rfl
      exact (hrmem i).2.symm ▸ i.2
    · exact fun i j he => (he (Subtype.ext (hsub i.2 j.2))).elim
    · exact fun i j he => (he (Subtype.ext (hsub i.2 j.2))).elim
  · let := Fintype.ofFinite T
    let e : T ≃ Fin 3 := Fintype.equivFinOfCardEq (by simpa [← Nat.card_eq_fintype_card] using hthree)
    let r' := r ∘ e.symm
    have hcolour (i : Fin 3) : c (r' i) = (e.symm i).1 := (hrmem (e.symm i)).2
    have hinj : Function.Injective (c ∘ r') := by
      intro i j he
      apply e.symm.injective
      apply Subtype.ext
      exact (hcolour i).symm.trans (he.trans (hcolour j))
    obtain ⟨B,hroot,hconn,hdis,hpal,_,hreach⟩ := three_singleton_bags c r'
      (fun i => (hrmem (e.symm i)).1) hinj (by
        intro i x hx he
        exact hfibre (e.symm i) x ⟨hx,he.trans (hcolour i)⟩)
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
      rw [hrooti,hrootj,hx.2,hy.2]
      exact h

end Paper2.ExtMader
