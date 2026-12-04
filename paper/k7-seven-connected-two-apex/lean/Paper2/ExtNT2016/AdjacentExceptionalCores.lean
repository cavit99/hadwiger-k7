module

public import Paper2.ExtNT2016.AdjacentStarSeed
public import Paper2.ExtNT2016.StarLocalEscape

/-! Paired cores for the adjacent-segment exception to the same-segment splice. -/

@[expose] public section

namespace Paper2.ExtNT2016

open Set SimpleGraph OrdinaryPinwheel

variable {V : Type} {G : SimpleGraph V} {S : LadderSubdivision G} {hubs : Fin 2 ↪ V}

/-- A connector between the interiors of two arms joins their prefixes
into one core. A disjoint exterior set touching the two outer feet and
the branch gives the other core. -/
theorem exists_tripod_cores_of_adjacent_exception {o : V} {ends : Fin 3 → V} {region D : Set V}
    (W : ∀ i, G.Walk o (ends i)) (hW : ∀ i, (W i).IsPath)
    (hmeet : ∀ i j, i ≠ j → ∀ x ∈ (W i).support, x ∈ (W j).support → x = o)
    (σ : Fin 3 ≃ Fin 3) (p : ∀ i, Fin ((W i).length + 1)) (hp : (p (σ 2)).val = 0)
    {r s : ℕ} (hr : 0 < r) (hra : r < (p (σ 0)).val) (hs : 0 < s) (hsd : s < (p (σ 1)).val)
    (P : G.Walk ((W (σ 0)).getVert r) ((W (σ 1)).getVert s))
    (hP : ∀ i x, x ∈ P.support → x ∈ (W i).support →
      x = (W (σ 0)).getVert r ∨ x = (W (σ 1)).getVert s)
    (hWR : ∀ i, {x | x ∈ (W i).support} ⊆ region) (hPR : {x | x ∈ P.support} ⊆ region)
    (hD : (G.induce D).Connected) (hDR : D ⊆ region)
    (hDW : ∀ i, Disjoint D {x | x ∈ (W i).support}) (hDP : Disjoint D {x | x ∈ P.support})
    (hattach : ∀ i, ∃ x ∈ D, G.Adj x ((W i).getVert (p i).val)) :
    ∃ C : TripodCores G (fun i => (W i).getVert (p i).val) region,
      Disjoint C.first (tripodOuterTails W p) ∧ Disjoint C.second (tripodOuterTails W p) := by
  let foot (i : Fin 3) := (W i).getVert (p i).val
  let A := armInterior (W (σ 0)) (p (σ 0)).val
  let B := armInterior (W (σ 1)) (p (σ 1)).val
  let K := {x | x ∈ P.support}
  let U (i : Fin 3) := {x | x ∈ ((W i).drop (p i).val).support}
  obtain ⟨ha', hao, hau, har, havo, hava⟩ :=
    armInterior_properties (W (σ 0)) (hW (σ 0)) hr hra (Nat.le_of_lt_succ (p (σ 0)).isLt)
  obtain ⟨hb', hbo, hbu, hbs, hbvo, hbvd⟩ :=
    armInterior_properties (W (σ 1)) (hW (σ 1)) hs hsd (Nat.le_of_lt_succ (p (σ 1)).isLt)
  have ha : A ⊆ {x | x ∈ (W (σ 0)).support} := ha'
  have hb : B ⊆ {x | x ∈ (W (σ 1)).support} := hb'
  have hfoot₂ : foot (σ 2) = o := by simp [foot, hp]
  have hu (i : Fin 3) : U i ⊆ {x | x ∈ (W i).support} :=
    fun _ hx => (Walk.isSubwalk_drop _ _).support_subset hx
  have hd (i j : Fin 3) (hij : i ≠ j) {D' : Set V}
      (hdW : D' ⊆ {x | x ∈ (W i).support}) (hdo : o ∉ D') : Disjoint D' (U j) :=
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
  have hKU (i : Fin 3) : Disjoint K (U i) := by
    apply Set.disjoint_left.mpr
    intro x hx hy
    rcases hP i x hx (hu i hy) with he | he
    · exact Set.disjoint_left.mp (hAU i) (he.symm ▸ har) hy
    · exact Set.disjoint_left.mp (hBU i) (he.symm ▸ hbs) hy
  have hfirst : Disjoint (A ∪ K ∪ B) (tripodOuterTails W p) := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, U i from ht)
    rcases hx with (hx | hx) | hx
    · exact Set.disjoint_left.mp (hAU i) hx hi
    · exact Set.disjoint_left.mp (hKU i) hx hi
    · exact Set.disjoint_left.mp (hBU i) hx hi
  have hsecond : Disjoint D (tripodOuterTails W p) := by
    apply Set.disjoint_left.mpr
    intro x hx ht
    obtain ⟨i, hi⟩ := mem_iUnion.mp (show x ∈ ⋃ i, U i from ht)
    exact Set.disjoint_left.mp (hDW i) hx (hu i hi)
  have hdisj : Disjoint (A ∪ K ∪ B) D := by
    apply Set.disjoint_left.mpr
    rintro x ((hx | hx) | hx) hy
    · exact Set.disjoint_left.mp (hDW (σ 0)) hy (ha hx)
    · exact Set.disjoint_left.mp hDP hy hx
    · exact Set.disjoint_left.mp (hDW (σ 1)) hy (hb hx)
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
  have hcA : (G.induce A).Connected :=
    ((W (σ 0)).take (p (σ 0)).val).dropLast.tail.connected_induce_support
  have hcB : (G.induce B).Connected :=
    ((W (σ 1)).take (p (σ 1)).val).dropLast.tail.connected_induce_support
  have hcAK := induce_union_connected hcA.preconnected P.connected_induce_support.preconnected
    ⟨_, har, P.start_mem_support⟩
  have hc := induce_union_connected hcAK.preconnected hcB.preconnected
    ⟨_, Or.inr P.end_mem_support, hbs⟩
  refine ⟨⟨A ∪ K ∪ B, D, hc, hD, union_subset (union_subset (ha.trans (hWR _)) hPR) (hb.trans (hWR _)),
    hDR, hdisj, ?_, ?_, ?_, hattach⟩, hfirst, hsecond⟩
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
  · change ∀ i, ∃ x ∈ A ∪ K ∪ B, G.Adj x (foot i)
    intro i
    obtain ⟨j, rfl⟩ := σ.surjective i
    fin_cases j
    · obtain ⟨x, hx, he⟩ := hava
      exact ⟨x, Or.inl (Or.inl hx), he⟩
    · obtain ⟨x, hx, he⟩ := hbvd
      exact ⟨x, Or.inr hx, he⟩
    · change ∃ x ∈ A ∪ K ∪ B, G.Adj x (foot (σ 2))
      rw [hfoot₂]
      obtain ⟨x, hx, he⟩ := havo
      exact ⟨x, Or.inl (Or.inl hx), he⟩

/-- The paired-core endgame handles the local adjacent exception
within a full cast. -/
theorem hasK7Minor_of_local_adjacent_exception [Finite V] (M : FeasibleMould S hubs)
    (hM : ∀ i a, FullLink S.carrier (range hubs) (M.link i a)) (hcon : IsKConnected 6 G)
    (s : Fin 2) (i : Fin 104)
    (σ : Fin 3 ≃ Fin 3) (p : ∀ j, Fin ((starArmAt S s i j).length + 1))
    (hp : (p (σ 2)).val = 0)
    {a b : ℕ} (ha : 0 < a) (ha' : a < (p (σ 0)).val)
    (hb : 0 < b) (hb' : b < (p (σ 1)).val)
    (P : OffLadderPath S ((starArmAt S s i (σ 0)).getVert a) ((starArmAt S s i (σ 1)).getVert b))
    (hP : walkInterior P.walk ⊆ localExterior S hubs (s, i + 1))
    (D : Set V) (hD : (G.induce D).Connected)
    (hDLoc : D ⊆ localExterior S hubs (s, i + 1))
    (hDP : Disjoint D {x | x ∈ P.walk.support})
    (hattach : ∀ j, ∃ x ∈ D, G.Adj x ((starArmAt S s i j).getVert (p j).val)) : HasK7Minor G := by
  let W := starArmAt S s i
  have hstar (j : Fin 3) : {x | x ∈ (W j).support} ⊆ starVertices S (s, i + 1) := by
    intro x hx
    exact ⟨_, (starEdgeAt s i j).property, (starArmAt_mem S s i j x).mp hx⟩
  have hcarrier (j : Fin 3) : {x | x ∈ (W j).support} ⊆ S.carrier.verts := by
    intro x hx
    exact segment_subset S _ ((starArmAt_mem S s i j x).mp hx)
  refine hasK7Minor_of_local_tripod_cores M hM hcon s i ⟨p, ?_⟩
  apply exists_tripod_cores_of_adjacent_exception W (starArmAt_path S s i) (starArmAt_meet S s i)
    σ p hp ha ha' hb hb' P.walk ?_ (fun j => (hstar j).trans subset_union_left) ?_ hD
    (hDLoc.trans subset_union_right) ?_ hDP hattach
  · intro j x hx hxW
    by_cases h₀ : x = (W (σ 0)).getVert a
    · exact Or.inl h₀
    · exact Or.inr (not_not.mp fun h₁ => P.internal_off x hx h₀ h₁ (hcarrier j hxW))
  · intro x hx
    by_cases h₀ : x = (W (σ 0)).getVert a
    · exact Or.inl (h₀.symm ▸ hstar (σ 0) ((W (σ 0)).getVert_mem_support a))
    · by_cases h₁ : x = (W (σ 1)).getVert b
      · exact Or.inl (h₁.symm ▸ hstar (σ 1) ((W (σ 1)).getVert_mem_support b))
      · exact Or.inr (hP ⟨hx, h₀, h₁⟩)
  · intro j
    apply Set.disjoint_left.mpr
    intro x hx hxW
    obtain ⟨C, hC, _⟩ := hDLoc hx
    exact componentVerts_outside C hC (Or.inl (hcarrier j hxW))

end Paper2.ExtNT2016
