module

public import Paper2.ExtNT2016.InitialTripodCores

/-! The two connected cores of a weakly free cross on two adjacent arms. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph

variable {V : Type} {G : SimpleGraph V}

private def armInterior {o z : V} (W : G.Walk o z) (n : ℕ) : Set V :=
  {x | x ∈ ((W.take n).dropLast.tail).support}

private theorem armInterior_properties {o z : V} (W : G.Walk o z) (hW : W.IsPath)
    {m n : ℕ} (hm : 0 < m) (hmn : m < n) (hn : n ≤ W.length) :
    armInterior W n ⊆ {x | x ∈ W.support} ∧
      o ∉ armInterior W n ∧ Disjoint (armInterior W n) {x | x ∈ (W.drop n).support} ∧
      W.getVert m ∈ armInterior W n ∧
      (∃ x ∈ armInterior W n, G.Adj x o) ∧
      ∃ x ∈ armInterior W n, G.Adj x (W.getVert n) := by
  let P := W.take n
  let Q := P.dropLast
  have hp : P.length = n := by rw [Walk.take_length, min_eq_left hn]
  have hq : Q.length = n - 1 := by rw [Walk.length_dropLast, hp]
  have hpN : ¬ P.Nil := fun h => by have := h.length_eq_zero; omega
  have hqN : ¬ Q.Nil := fun h => by have := h.length_eq_zero; omega
  have hS : W.support = (o :: Q.tail.support) ++ (W.drop n).support := by
    calc
      W.support = (P.append (W.drop n)).support :=
        congrArg Walk.support (W.append_take_drop_eq n).symm
      _ = _ := by
        rw [Walk.support_append_eq_support_dropLast_append, ← Walk.support_dropLast hpN,
          ← Walk.cons_support_tail hqN]
  have hnodup := hW.support_nodup
  rw [hS] at hnodup
  have hleft := hnodup.of_append_left
  refine ⟨?_, (List.nodup_cons.mp hleft).1, ?_, ?_, ?_, ?_⟩
  · intro x hx
    change x ∈ W.support
    rw [hS, List.mem_append, List.mem_cons]
    exact Or.inl (Or.inr hx)
  · exact Set.disjoint_left.mpr fun _ hx hy =>
      List.disjoint_of_nodup_append hnodup (List.mem_cons.mpr (Or.inr hx)) hy
  · change W.getVert m ∈ Q.tail.support
    apply Walk.mem_support_iff_exists_getVert.mpr
    refine ⟨m - 1, ?_, ?_⟩
    · rw [Walk.getVert_tail, Nat.sub_add_cancel hm, Walk.getVert_dropLast (by omega),
        Walk.take_getVert, min_eq_right hmn.le]
    · rw [Walk.length_tail, hq]
      omega
  · exact ⟨Q.snd, Q.tail.start_mem_support, (Q.adj_snd hqN).symm⟩
  · exact ⟨P.penultimate, Q.tail.end_mem_support, P.adj_penultimate hpN⟩

/-- Two disjoint cross paths between the first two arms form disjoint
tripod cores after adjoining the inner intervals of those arms. The
third common foot is the old centre. -/
theorem exists_tripod_cores_of_adjacent_cross {o : V} {ends : Fin 3 → V} {region : Set V}
    (W : ∀ i, G.Walk o (ends i)) (hW : ∀ i, (W i).IsPath)
    (hmeet : ∀ i j, i ≠ j → ∀ x ∈ (W i).support, x ∈ (W j).support → x = o)
    (σ : Fin 3 ≃ Fin 3) (p : ∀ i, Fin ((W i).length + 1)) (hp : (p (σ 2)).val = 0)
    {r s : ℕ} (hr : 0 < r) (hra : r < (p (σ 0)).val) (hs : 0 < s) (hsd : s < (p (σ 1)).val)
    (P : G.Walk ((W (σ 0)).getVert r) ((W (σ 1)).getVert (p (σ 1)).val))
    (Q : G.Walk ((W (σ 1)).getVert s) ((W (σ 0)).getVert (p (σ 0)).val))
    (hpN : ¬ P.Nil) (hqN : ¬ Q.Nil)
    (hPQ : Disjoint {x | x ∈ P.support} {x | x ∈ Q.support})
    (hP : ∀ i x, x ∈ P.dropLast.support → x ∈ (W i).support → x = (W (σ 0)).getVert r)
    (hQ : ∀ i x, x ∈ Q.dropLast.support → x ∈ (W i).support → x = (W (σ 1)).getVert s)
    (hWR : ∀ i, {x | x ∈ (W i).support} ⊆ region)
    (hPR : walkPrefixVerts P ⊆ region) (hQR : walkPrefixVerts Q ⊆ region) :
    ∃ C : TripodCores G (fun i => (W i).getVert (p i).val) region,
      Disjoint C.first (tripodOuterTails W p) ∧
        Disjoint C.second (tripodOuterTails W p) := by
  let foot (i : Fin 3) := (W i).getVert (p i).val
  let A := armInterior (W (σ 0)) (p (σ 0)).val
  let B := armInterior (W (σ 1)) (p (σ 1)).val
  let U (i : Fin 3) := {x | x ∈ ((W i).drop (p i).val).support}
  have hfoot₂ : foot (σ 2) = o := by simp [foot, hp]
  have hA := armInterior_properties (W (σ 0)) (hW (σ 0)) hr hra (Nat.le_of_lt_succ (p (σ 0)).isLt)
  have hB := armInterior_properties (W (σ 1)) (hW (σ 1)) hs hsd (Nat.le_of_lt_succ (p (σ 1)).isLt)
  obtain ⟨ha', hao, hau, har, havo, hava⟩ := hA
  obtain ⟨hb', hbo, hbu, hbs, hbvo, hbvd⟩ := hB
  have ha : A ⊆ {x | x ∈ (W (σ 0)).support} := ha'
  have hb : B ⊆ {x | x ∈ (W (σ 1)).support} := hb'
  have hu (i : Fin 3) : U i ⊆ {x | x ∈ (W i).support} := by
    intro x hx
    have he := congrArg Walk.support ((W i).append_take_drop_eq (p i).val)
    exact he ▸ Walk.support_subset_support_append_right _ _ hx
  have hd (i j : Fin 3) (hij : i ≠ j) {D : Set V}
      (hdW : D ⊆ {x | x ∈ (W i).support}) (hdo : o ∉ D) : Disjoint D (U j) :=
    Set.disjoint_left.mpr fun x hx hy => hdo (hmeet i j hij x (hdW hx) (hu j hy) ▸ hx)
  have hAU (i : Fin 3) : Disjoint A (U i) := by
    by_cases hi : σ 0 = i
    · subst i
      exact hau
    · exact hd (σ 0) i hi ha hao
  have hBU (i : Fin 3) : Disjoint B (U i) := by
    by_cases hi : σ 1 = i
    · subst i
      exact hbu
    · exact hd (σ 1) i hi hb hbo
  have hPU (i : Fin 3) : Disjoint (walkPrefixVerts P) (U i) :=
    Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (hAU i) ((hP i x hx (hu i hy)).symm ▸ har) hy
  have hQU (i : Fin 3) : Disjoint (walkPrefixVerts Q) (U i) :=
    Set.disjoint_left.mpr fun x hx hy =>
      Set.disjoint_left.mp (hBU i) ((hQ i x hx (hu i hy)).symm ▸ hbs) hy
  have hfirst : Disjoint (A ∪ walkPrefixVerts P) (tripodOuterTails W p) := by
    apply Set.disjoint_left.mpr
    intro t ht htail
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show t ∈ ⋃ i, U i from htail)
    exact ht.elim (fun h => Set.disjoint_left.mp (hAU i) h hi)
      (fun h => Set.disjoint_left.mp (hPU i) h hi)
  have hsecond : Disjoint (B ∪ walkPrefixVerts Q) (tripodOuterTails W p) := by
    apply Set.disjoint_left.mpr
    intro t ht htail
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show t ∈ ⋃ i, U i from htail)
    exact ht.elim (fun h => Set.disjoint_left.mp (hBU i) h hi)
      (fun h => Set.disjoint_left.mp (hQU i) h hi)
  have hUfoot (i : Fin 3) : foot i ∈ U i := ((W i).drop (p i).val).start_mem_support
  have hfeet (i : Fin 3) : foot i ∈ tripodOuterTails W p :=
    mem_iUnion.mpr ⟨i, hUfoot i⟩
  have hfoot_ne (i : Fin 3) (hi : i ≠ σ 2) : foot i ≠ o := by
    have hidx : 0 < (p i).val := by
      obtain ⟨j, rfl⟩ := σ.surjective i
      fin_cases j
      · change 0 < (p (σ 0)).val
        exact hr.trans hra
      · change 0 < (p (σ 1)).val
        exact hs.trans hsd
      · exact (hi rfl).elim
    exact fun h => hidx.ne' (((hW i).getVert_eq_start_iff (Nat.le_of_lt_succ (p i).isLt)).mp h)
  have hbetween : Disjoint (A ∪ walkPrefixVerts P) (B ∪ walkPrefixVerts Q) := by
    have h01 : σ 0 ≠ σ 1 := fun h => (by decide : (0 : Fin 3) ≠ 1) (σ.injective h)
    apply Set.disjoint_left.mpr
    rintro x (hx | hx) (hy | hy)
    · have hxA : x ∈ A := hx
      have hxB : x ∈ B := hy
      have he := hmeet _ _ h01 x (ha hxA) (hb hxB)
      exact hao (Eq.mp (congrArg (fun y : V => y ∈ A) he) hxA)
    · have hxA : x ∈ A := hx
      have hxW : x ∈ (W (σ 0)).support := ha hxA
      have he := hQ (σ 0) x hy hxW
      have hrW : (W (σ 1)).getVert s ∈ (W (σ 1)).support := hb hbs
      have hc := hmeet _ _ h01 x hxW (he.symm ▸ hrW)
      exact hao (Eq.mp (congrArg (fun y : V => y ∈ A) hc) hxA)
    · have hxB : x ∈ B := hy
      have hxW : x ∈ (W (σ 1)).support := hb hxB
      have he := hP (σ 1) x hx hxW
      have hrW : (W (σ 0)).getVert r ∈ (W (σ 0)).support := ha har
      have hc := hmeet _ _ h01.symm x hxW (he.symm ▸ hrW)
      exact hbo (Eq.mp (congrArg (fun y : V => y ∈ B) hc) hxB)
    · exact Set.disjoint_left.mp hPQ ((P.isSubwalk_take _).support_subset hx)
        ((Q.isSubwalk_take _).support_subset hy)
  have hcA : (G.induce A).Connected :=
    ((W (σ 0)).take (p (σ 0)).val).dropLast.tail.connected_induce_support
  have hcB : (G.induce B).Connected :=
    ((W (σ 1)).take (p (σ 1)).val).dropLast.tail.connected_induce_support
  have hcP := induce_union_connected hcA.preconnected P.dropLast.connected_induce_support.preconnected
    ⟨_, har, P.dropLast.start_mem_support⟩
  have hcQ := induce_union_connected hcB.preconnected Q.dropLast.connected_induce_support.preconnected
    ⟨_, hbs, Q.dropLast.start_mem_support⟩
  refine ⟨⟨A ∪ walkPrefixVerts P, B ∪ walkPrefixVerts Q, hcP, hcQ,
    union_subset (ha.trans (hWR (σ 0))) hPR, union_subset (hb.trans (hWR (σ 1))) hQR, hbetween,
    ?_, ?_, ?_, ?_⟩, hfirst, hsecond⟩
  · change Function.Injective foot
    intro i j he
    by_contra hij
    have hi : foot i ∈ (W i).support := hu i (hUfoot i)
    have hj : foot j ∈ (W j).support := hu j (hUfoot j)
    have hio := hmeet i j hij _ hi (he.symm ▸ hj)
    by_cases hi₂ : i = σ 2
    · exact hfoot_ne j (fun hj₂ => hij (hi₂.trans hj₂.symm)) (he.symm.trans hio)
    · exact hfoot_ne i hi₂ hio
  · exact fun i => ⟨fun h => Set.disjoint_left.mp hfirst h (hfeet i),
      fun h => Set.disjoint_left.mp hsecond h (hfeet i)⟩
  · change ∀ i, ∃ x ∈ A ∪ walkPrefixVerts P, G.Adj x (foot i)
    intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    fin_cases j
    · obtain ⟨x, hx, he⟩ := hava
      exact ⟨x, Or.inl hx, he⟩
    · exact ⟨P.penultimate, Or.inr P.dropLast.end_mem_support, P.adj_penultimate hpN⟩
    · change ∃ x ∈ A ∪ walkPrefixVerts P, G.Adj x (foot (σ 2))
      rw [hfoot₂]
      obtain ⟨x, hx, he⟩ := havo
      exact ⟨x, Or.inl hx, he⟩
  · change ∀ i, ∃ x ∈ B ∪ walkPrefixVerts Q, G.Adj x (foot i)
    intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    fin_cases j
    · exact ⟨Q.penultimate, Or.inr Q.dropLast.end_mem_support, Q.adj_penultimate hqN⟩
    · obtain ⟨x, hx, he⟩ := hbvd
      exact ⟨x, Or.inl hx, he⟩
    · change ∃ x ∈ B ∪ walkPrefixVerts Q, G.Adj x (foot (σ 2))
      rw [hfoot₂]
      obtain ⟨x, hx, he⟩ := hbvo
      exact ⟨x, Or.inl hx, he⟩

end Paper2.ExtNT2016
